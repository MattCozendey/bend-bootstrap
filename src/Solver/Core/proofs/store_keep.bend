import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B

# What a good state keeps
# =======================
#
# More rows, fewer steps, another stamp, and one more row in the store.

def Len(w: Mg.Rows) -> Nat:
  List.length(&2, Mg.Ent, w)

# Numbers
# -------

def pow_fits_go(d: Nat) -> {N.fits(1n+d, P.Pow(d)) == True{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      Q.fits.double(P.Pow(p), 1n+p, pow_fits_go(p))

def pow_fits(+d: Nat, +h: {Nat.is_le(d, 24n) == True{} : Bool}) -> {N.fits(32n, P.Pow(d)) == True{} : Bool}:
  %K.le.sub(1n+d, 32n, K.le.trans(1n+d, 25n, 32n, K.le.both(d, 24n, h), {==})) : {N.fits(_, P.Pow(d)) == True{} : Bool}
  N.fits.more(1n+d, Nat.sub(32n, 1n+d), P.Pow(d), pow_fits_go(d))

def double_le(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n +b:
      K.le.of_zero(Nat.double(b))
    case 1n+a 0n:
      Ar.no({Nat.is_le(Nat.double(1n+a), 0n) == True{} : Bool}, h)
    case 1n+a 1n+b:
      double_le(a, b, h)

def pow_le(d: Nat, e: Nat, h: {Nat.is_le(d, e) == True{} : Bool}) -> {Nat.is_le(P.Pow(d), P.Pow(e)) == True{} : Bool}:
  match d e:
    case 0n +e:
      K.lt.le(0n, P.Pow(e), P.pow_pos(e))
    case 1n+d 0n:
      Ar.no({Nat.is_le(P.Pow(1n+d), 1n) == True{} : Bool}, h)
    case 1n++d 1n++e:
      double_le(P.Pow(d), P.Pow(e), pow_le(d, e, h))

# a place of the store has 24 bits
def place_fits(+d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +p: Nat, +hp: {Nat.is_lt(p, P.Pow(d)) == True{} : Bool}) -> {B.Fits(24n, U.U(p)) == True{} : Bool}:
  B.fits_nat(24n, U.U(p),
    (%Equal.sym(Nat, U32.to_nat(U.U(p)), p, Ix.to.from(p, P.fits_below(p, P.Pow(d), hp, pow_fits(d, hd)))) : {Nat.is_lt(_, P.Pow(24n)) == True{} : Bool};
     K.lt.le.lt(p, P.Pow(d), P.Pow(24n), hp, pow_le(d, 24n, hd))))

def le_ne_lt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Ar.no({Nat.is_lt(0n, 0n) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, g))
    case 0n 1n+_:
      {==}
    case 1n+a 0n:
      Ar.no({Nat.is_lt(1n+a, 0n) == True{} : Bool}, h)
    case 1n+a 1n+b:
      le_ne_lt(a, b, h, g)

def ne_sym(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  %Q.neq.sym(a, b) : {_ == False{} : Bool}
  h

# Stamps
# ------

# the stamp stays, or a later one comes
type Stamp<-g: U32, -g2: U32> is Data:
  Stamp.same{e: {g2 == g : U32}}
  Stamp.more{h: {St.Lt(g, g2) == True{} : Bool}}

def lt_trans(+a: U32, +b: U32, +c: U32, h: {St.Lt(a, b) == True{} : Bool}, g: {St.Lt(b, c) == True{} : Bool}) -> {St.Lt(a, c) == True{} : Bool}:
  K.lt.le.lt(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), h, K.lt.weak(U32.to_nat(b), U32.to_nat(c), g))

def old_stamp(+a: U32, +g: U32, +g2: U32, h: {St.Lt(a, g) == True{} : Bool}, s: Stamp<g, g2>) -> {St.Lt(a, g2) == True{} : Bool}:
  match s:
    case Stamp.same{e}:
      %Equal.sym(U32, g2, g, e) : {St.Lt(a, _) == True{} : Bool}
      h
    case Stamp.more{h2}:
      lt_trans(a, g, g2, h, h2)

# More rows
# ---------

def ext_trans(-a: Mg.Rows, -b: Mg.Rows, -c: Mg.Rows, x: Mg.Ext<a, b>, y: Mg.Ext<b, c>) -> Mg.Ext<a, c>:
  match y:
    case Mg.Ext.same{eq}:
      %Equal.sym(Mg.Rows, c, b, eq) : Mg.Ext<a, _>
      x
    case Mg.Ext.more{h, t, p, eq}:
      Mg.Ext.more{h, t, ext_trans(a, b, t, x, p), eq}

def num_up(-k: Bool, -w: Mg.Rows, -w2: Mg.Rows, x: Mg.Ext<w, w2>, -i: U32, n: St.Num<k, w, i>) -> St.Num<k, w2, i>:
  match n:
    case St.Num.none{e}:
      St.Num.none{e}
    case St.Num.some{+m, +a, +b, +c, nz, in, km, lm, nw, ol}:
      St.Num.some{m, a, b, c, nz, Mg.In.up(w, w2, x, Mg.Ent{Mg.Idx(i), m, a, b, c}, in), km, lm, nw, ol}

def rows_up(-k: Bool, -M: Nat, w: Mg.Rows, -all: Mg.Rows, -all2: Mg.Rows, +x: Mg.Ext<all, all2>, -rows: Ar.Tree<S.Row>, ok: St.Rows.Ok(k, M, w, all, rows)) -> St.Rows.Ok(k, M, w, all2, rows):
  match w ok:
    case Nil{} _:
      Unit{}
    case Con{h, t} St.Row.Ok{i, m, a, b, c, +next, ee, ei, ea, nz, at, op, bo, nx, r}:
      St.Row.Ok{i, m, a, b, c, next, ee, ei, ea, nz, at, op, bo, num_up(k, all, all2, x, next, nx), rows_up(k, M, t, all, all2, x, rows, r)}

def head_up(-k: Bool, -w: Mg.Rows, -w2: Mg.Rows, x: Mg.Ext<w, w2>, +g: U32, +g2: U32, s: Stamp<g, g2>, -h: S.Head, o: St.HeadOk<k, w, g, h>) -> St.HeadOk<k, w2, g2, h>:
  match s o:
    case s St.HeadOk.old{+g3, r, e, lt}:
      St.HeadOk.old{g3, r, e, old_stamp(g3, g, g2, lt, s)}
    case Stamp.same{eg} St.HeadOk.now{+r, e, p}:
      St.HeadOk.now{r, (%Equal.sym(U32, g2, g, eg) : {h == S.Head{_, r} : S.Head}; e), num_up(k, w, w2, x, r, p)}
    case Stamp.more{lt} St.HeadOk.now{r, e, p}:
      St.HeadOk.old{g, r, e, lt}

def heads_up(-k: Bool, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, +g: U32, +g2: U32, +s: Stamp<g, g2>, -a: Ar.Tree<S.Head>, p: Ar.All<S.Head, h => St.HeadOk<k, w, g, h>, a>) -> Ar.All<S.Head, h => St.HeadOk<k, w2, g2, h>, a>:
  match p:
    case Ar.All.leaf{+y, py, e}:
      Ar.All.leaf{y, head_up(k, w, w2, x, g, g2, s, y, py), e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, heads_up(k, w, w2, x, g, g2, s, xs, l), heads_up(k, w, w2, x, g, g2, s, ys, r), e}

# no step comes back
def Dead(-m: St.M, -m2: St.M) -> Data:
  {Bool.or(Bool.not(U32.is_zero(St.M.left(m))), U32.is_zero(St.M.left(m2))) == True{} : Bool}

def dead_go(b: Bool, -d: Bool, h: {Bool.or(Bool.not(b), d) == True{} : Bool}, e: {b == True{} : Bool}) -> {d == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      Ar.no({d == True{} : Bool}, e)

def may_up(+m: St.M, -m2: St.M, dd: Dead(m, m2), -P: Data, p: St.May<m, P>) -> St.May<m2, P>:
  match p:
    case St.May.dead{e}:
      St.May.dead{dead_go(U32.is_zero(St.M.left(m)), U32.is_zero(St.M.left(m2)), dd, e)}
    case St.May.yes{q}:
      St.May.yes{q}

def weak_up(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, +g: U32, +g2: U32, s: Stamp<g, g2>, +m: St.M, -m2: St.M, dd: Dead(m, m2), -h: S.Weak,
  o: St.WeakOk<N, ds, w, g, m, h>
) -> St.WeakOk<N, ds, w2, g2, m2, h>:
  match s o:
    case s St.WeakOk.old{+g3, t, r, e, lt}:
      St.WeakOk.old{g3, t, r, e, old_stamp(g3, g, g2, lt, s)}
    case Stamp.same{eg} St.WeakOk.now{+t, +r, e, +T, +R, pt, pr, q, tr}:
      St.WeakOk.now{
        t, r, (%Equal.sym(U32, g2, g, eg) : {h == S.Weak{_, t, r} : S.Weak}; e), T, R, Mg.Is.up(N, w, w2, x, t, T, pt), Mg.Is.up(N, w, w2, x, r, R, pr),
        may_up(m, m2, dd, MF.Run<ds, T, R>, q), tr}
    case Stamp.more{lt} St.WeakOk.now{t, r, e, T, R, pt, pr, q, tr}:
      St.WeakOk.old{g, t, r, e, lt}

def weaks_up.all(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, +g: U32, +g2: U32, +s: Stamp<g, g2>, +m: St.M, -m2: St.M, +dd: Dead(m, m2), -a: Ar.Tree<S.Weak>,
  p: Ar.All<S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, a>
) -> Ar.All<S.Weak, h => St.WeakOk<N, ds, w2, g2, m2, h>, a>:
  match p:
    case Ar.All.leaf{+y, py, e}:
      Ar.All.leaf{y, weak_up(N, ds, w, w2, x, g, g2, s, m, m2, dd, y, py), e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, weaks_up.all(N, ds, w, w2, x, g, g2, s, m, m2, dd, xs, l), weaks_up.all(N, ds, w, w2, x, g, g2, s, m, m2, dd, ys, r), e}

def same_up(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, +g: U32, +g2: U32, s: Stamp<g, g2>, +m: St.M, -m2: St.M, dd: Dead(m, m2), -h: S.Same,
  o: St.SameOk<N, ds, w, g, m, h>
) -> St.SameOk<N, ds, w2, g2, m2, h>:
  match s o:
    case s St.SameOk.old{+g3, a, b, r, e, lt}:
      St.SameOk.old{g3, a, b, r, e, old_stamp(g3, g, g2, lt, s)}
    case _ St.SameOk.no{g3, a, b, e}:
      St.SameOk.no{g3, a, b, e}
    case Stamp.same{eg} St.SameOk.now{+a, +b, +r, e, +A, +B, pa, pb, q}:
      St.SameOk.now{
        a, b, r, (%Equal.sym(U32, g2, g, eg) : {h == S.Same{_, a, b, r} : S.Same}; e), A, B, Mg.Is.up(N, w, w2, x, a, A, pa), Mg.Is.up(N, w, w2, x, b, B, pb),
        may_up(m, m2, dd, TD.ConvD<ds, A, B>, q)}
    case Stamp.more{lt} St.SameOk.now{a, b, r, e, A, B, pa, pb, q}:
      St.SameOk.old{g, a, b, r, e, lt}

def sames_up.all(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, +g: U32, +g2: U32, +s: Stamp<g, g2>, +m: St.M, -m2: St.M, +dd: Dead(m, m2), -a: Ar.Tree<S.Same>,
  p: Ar.All<S.Same, h => St.SameOk<N, ds, w, g, m, h>, a>
) -> Ar.All<S.Same, h => St.SameOk<N, ds, w2, g2, m2, h>, a>:
  match p:
    case Ar.All.leaf{+y, py, e}:
      Ar.All.leaf{y, same_up(N, ds, w, w2, x, g, g2, s, m, m2, dd, y, py), e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, sames_up.all(N, ds, w, w2, x, g, g2, s, m, m2, dd, xs, l), sames_up.all(N, ds, w, w2, x, g, g2, s, m, m2, dd, ys, r), e}

def factw_up(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, -h: S.Weak, o: St.FactW<N, ds, w, h>) -> St.FactW<N, ds, w2, h>:
  match o:
    case St.FactW.none{e}:
      St.FactW.none{e}
    case St.FactW.is{s, +t, +r, e, nz, +T, +R, pt, pr, q, q2, tr, nn}:
      St.FactW.is{s, t, r, e, nz, T, R, Mg.Is.up(N, w, w2, x, t, T, pt), Mg.Is.up(N, w, w2, x, r, R, pr), q, q2, tr, nn}
    case St.FactW.lost{s, t, r, e, nz, u, nn}:
      St.FactW.lost{s, t, r, e, nz, Mg.Unmeant.up(N, w, w2, x, t, u), nn}

def factws_up(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, -a: Ar.Tree<S.Weak>, p: Ar.All<S.Weak, h => St.FactW<N, ds, w, h>, a>) -> Ar.All<S.Weak, h => St.FactW<N, ds, w2, h>, a>:
  match p:
    case Ar.All.leaf{+y, py, e}:
      Ar.All.leaf{y, factw_up(N, ds, w, w2, x, y, py), e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, factws_up(N, ds, w, w2, x, xs, l), factws_up(N, ds, w, w2, x, ys, r), e}

def facts_one_up(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, -h: S.Same, o: St.FactS<N, ds, w, h>) -> St.FactS<N, ds, w2, h>:
  match o:
    case St.FactS.none{e}:
      St.FactS.none{e}
    case St.FactS.is{s, +a, +b, r, e, nz, +A, +B, pa, pb, q, q2, nn}:
      St.FactS.is{s, a, b, r, e, nz, A, B, Mg.Is.up(N, w, w2, x, a, A, pa), Mg.Is.up(N, w, w2, x, b, B, pb), q, q2, nn}
    case St.FactS.lost{s, a, b, r, e, nz, u, nn}:
      St.FactS.lost{s, a, b, r, e, nz, Mg.Unmeant.up(N, w, w2, x, a, u), nn}
    case St.FactS.lost_b{s, a, b, r, e, nz, u, nn}:
      St.FactS.lost_b{s, a, b, r, e, nz, Mg.Unmeant.up(N, w, w2, x, b, u), nn}

def facts_up(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, -a: Ar.Tree<S.Same>, p: Ar.All<S.Same, h => St.FactS<N, ds, w, h>, a>) -> Ar.All<S.Same, h => St.FactS<N, ds, w2, h>, a>:
  match p:
    case Ar.All.leaf{+y, py, e}:
      Ar.All.leaf{y, facts_one_up(N, ds, w, w2, x, y, py), e}
    case Ar.All.node{+xs, +ys, l, r, e}:
      Ar.All.node{xs, ys, facts_up(N, ds, w, w2, x, xs, l), facts_up(N, ds, w, w2, x, ys, r), e}

# the table of weak heads with more rows: the facts stay
def weaks_up(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, +g: U32, +g2: U32, +s: Stamp<g, g2>, +m: St.M, -m2: St.M, +dd: Dead(m, m2), -a: Ar.Tree<S.Weak>,
  p: St.Weaks<N, ds, w, g, m, a>
) -> St.Weaks<N, ds, w2, g2, m2, a>:
  match p:
    case St.Weaks{+xs, +ys, e, sx, sy, near, far}:
      St.Weaks{xs, ys, e, sx, sy, weaks_up.all(N, ds, w, w2, x, g, g2, s, m, m2, dd, xs, near), factws_up(N, ds, w, w2, x, ys, far)}

def sames_up(
  -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, +g: U32, +g2: U32, +s: Stamp<g, g2>, +m: St.M, -m2: St.M, +dd: Dead(m, m2), -v: St.World,
  p: St.Sames<N, ds, w, g, m, v>
) -> St.Sames<N, ds, w2, g2, m2, v>:
  match p:
    case St.Sames{+xs, +ys, e, sx, sy, near, far, fo}:
      St.Sames{xs, ys, e, sx, sy, sames_up.all(N, ds, w, w2, x, g, g2, s, m, m2, dd, xs, near), facts_up(N, ds, w, w2, x, ys, far), fo}

def def_up(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, -k: U32, -h: S.Def, o: St.DefOk<N, ds, w, k, h>) -> St.DefOk<N, ds, w2, k, h>:
  match o:
    case St.DefOk.none{e}:
      St.DefOk.none{e}
    case St.DefOk.out{kc, hk, no}:
      St.DefOk.out{kc, hk, no}
    case St.DefOk.shut{sh, i, +t, b, f, e, j, +T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      St.DefOk.shut{sh, i, t, b, f, e, j, T, v, hk, nz, pl, gi, gb, gj, Mg.Is.up(N, w, w2, x, t, T, pt), ct, nt, op}
    case St.DefOk.some{i, +t, +b, f, e, j, +T, +v, o, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      St.DefOk.some{i, t, b, f, e, j, T, v, o, hk, nz, pl, gi, gb, gj, Mg.Is.up(N, w, w2, x, t, T, pt), Mg.Is.up(N, w, w2, x, b, v, pb), ct, cv, nt, nb, op, ru}

def defs_up(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, -defs: Ar.Tree<S.Def>, n: Nat, o: St.DefsOk(N, ds, w, defs, n)) -> St.DefsOk(N, ds, w2, defs, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      Ar.Both{l, r} = o
      Ar.Both{def_up(N, ds, w, w2, x, U.U(p), P.At(S.Def, defs, U.U(p)), l), defs_up(N, ds, w, w2, x, defs, p, r)}

def world_up(
  -k: Bool, -N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, +m: St.M, +m2: St.M, s: Stamp<St.M.g(m), St.M.g(m2)>, dd: Dead(m, m2), +v: St.World,
  o: St.WorldOk<k, N, ds, w, m, v>
) -> St.WorldOk<k, N, ds, w2, m2, v>:
  match o:
    case St.WorldOk{hb, +dn, fd, fn, ln, de, sa, so}:
      St.WorldOk{
        heads_up(k, w, w2, x, 1, 1, Stamp.same{{==}}, St.World.book(v), hb), dn, fd, fn, ln, defs_up(N, ds, w, w2, x, St.World.defs(v), P.Pow(dn), de),
        sames_up(N, ds, w, w2, x, St.M.g(m), St.M.g(m2), s, m, m2, dd, v, sa), so}
