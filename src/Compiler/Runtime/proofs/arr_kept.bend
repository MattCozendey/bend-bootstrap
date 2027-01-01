# arrays: the trees that flat arrays stand for, after a collection
# ================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_state.bend as As
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_dir.bend as Ad
import ./arr_sweep.bend as Sw
import ./gc_kept.bend as Ke
import ../../../Shared/proofs/nums.bend as Nu

# no leaf of the tree is a word of an array: the trees of Select's values have none
def Pure(x: Sp.Tree) -> Data:
  match x:
    case Sp.Tree.leaf{+w}:
      {Sp.Wd.is_arr(w) == False{} : Bool}
    case Sp.Tree.nil{}:
      Unit
    case Sp.Tree.con{y, rest}:
      Sp.And(Pure(y), Pure(rest))
    case Sp.Tree.cell{_, _, xs}:
      Pure(xs)

# An address names one version
# ----------------------------

def See(+x: A.Blk, +b: Nat, +t: A.Sh, +a: Nat, +ea: List<&2, A.Row()>) -> Data:
  Sp.And({A.Blk.sh(x) == t : A.Sh}, {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>})

def see.same(+x: A.Blk, +b: Nat, +t: A.Sh, +u: A.Sh, +a: Nat, +ea: List<&2, A.Row()>, +eb: List<&2, A.Row()>, h: See(x, b, t, a, ea), g: See(x, b, u, a, eb)) -> Sp.And({t == u : A.Sh}, {ea == eb : List<&2, A.Row()>}):
  (s, i) = h
  (r, j) = g
  (Equal.trans(A.Sh, t, A.Blk.sh(x), u, Equal.sym(A.Sh, A.Blk.sh(x), t, s), r),
    K.some.inj(List<&2, A.Row()>, ea, eb, Equal.trans(Maybe<&2, List<&2, A.Row()>>, Some{ea}, A.Blk.at(x, b, a), Some{eb}, Equal.sym(Maybe<&2, List<&2, A.Row()>>, A.Blk.at(x, b, a), Some{ea}, i), j)))

def never(a: Nat, h: Sp.Le(1n+a, a)) -> Empty:
  match a:
    case 0n:
      K.ff(Empty, h)
    case 1n+(+p):
      never(p, h)

# a block with a version has words
def see.size(x: A.Blk, +b: Nat, +a: Nat, +ea: List<&2, A.Row()>, at: {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}) -> Sp.Le(1n+b, Nat.add(A.Blk.size(x), b)):
  match x at:
    case A.Blk{+u, +k, +es, +us} _:
      L.le.up(2n+Nat.mul(Nt.Flat.size(k), A.Sh.r(u)), b)
    case A.Gap{+n} e:
      K.none.some(List<&2, A.Row()>, Sp.Le(1n+b, Nat.add(A.Blk.size(A.Gap{n}), b)), ea, e)
    case A.Log{+n, +vs} e:
      K.none.some(List<&2, A.Row()>, Sp.Le(1n+b, Nat.add(A.Blk.size(A.Log{n, vs}), b)), ea, e)

def Out(+t: A.Sh, +u: A.Sh, +ea: List<&2, A.Row()>, +eb: List<&2, A.Row()>) -> Data:
  Sp.And({t == u : A.Sh}, {ea == eb : List<&2, A.Row()>})

def sees.one(+x: A.Blk, +y: A.Blk, +b: Nat, +c: Nat, +t: A.Sh, +u: A.Sh, +a: Nat, +ea: List<&2, A.Row()>, +eb: List<&2, A.Row()>, +h: See(x, b, t, a, ea), +g: See(y, c, u, a, eb), +bc: {b == c : Nat},
  o: Sp.Alt(Sp.And({b == c : Nat}, {x == y : A.Blk}), Sp.Alt(Sp.Le(Nat.add(A.Blk.size(x), b), c), Sp.Le(Nat.add(A.Blk.size(y), c), b)))) -> Out(t, u, ea, eb):
  match o:
    case Inl{Tuple{_, e0}}:
      +e = {e0 : {x == y : A.Blk}}
      see.same(x, b, t, u, a, ea, eb, h, (%Equal.sym(Nat, b, c, bc) : See(x, _, u, a, eb); %Equal.sym(A.Blk, x, y, e) : See(_, c, u, a, eb); g))
    case Inr{Inl{l}}:
      Empty.absurd(Out(t, u, ea, eb), never(b, K.le.trans(1n+b, Nat.add(A.Blk.size(x), b), b, see.size(x, b, a, ea, L.snd({A.Blk.sh(x) == t : A.Sh}, {A.Blk.at(x, b, a) == Some{ea} : Maybe<&2, List<&2, A.Row()>>}, h)),
        (%Equal.sym(Nat, b, c, bc) : Sp.Le(Nat.add(A.Blk.size(x), b), _); l))))
    case Inr{Inr{l}}:
      Empty.absurd(Out(t, u, ea, eb), never(c, K.le.trans(1n+c, Nat.add(A.Blk.size(y), c), c, see.size(y, c, a, eb, L.snd({A.Blk.sh(y) == u : A.Sh}, {A.Blk.at(y, c, a) == Some{eb} : Maybe<&2, List<&2, A.Row()>>}, g)),
        (%bc : Sp.Le(Nat.add(A.Blk.size(y), c), _); l))))

def sees.word(+ds: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +x: A.Blk, +b: Nat, +t: A.Sh, +a: Nat, +ea: List<&2, A.Row()>, +has: A.Dir.has(ds, b, x), h: See(x, b, t, a, ea)) -> A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)):
  (sh, at) = h
  L.fst(A.Is(Nt.Flat.ws(f), a, A.Sh.wd(t, b)), Al.Held(ds, a, 1n), Ag.blk.word(x, ds, Nt.Flat.ws(f), in, a, t, b, ea, Ag.reads.linked(ds, f, b, x, rd, has), has, Al.dir.block(ds, Nt.Flat.ws(f), b, x, in, has), sh, at))

def sees.same(+ds: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +a: Nat, +t: A.Sh, +u: A.Sh, +ea: List<&2, A.Row()>, +eb: List<&2, A.Row()>, h: A.Dir.sees(ds, a, t, ea), g: A.Dir.sees(ds, a, u, eb)) -> Out(t, u, ea, eb):
  (+b, (+x, (+hx, +sx))) = h
  (+c, (+y, (+hy, +sy))) = g
  +ws = Nt.Flat.ws(f)
  sees.one(x, y, b, c, t, u, a, ea, eb, sx, sy, Sw.sh.same(t, u, b, c, A.At(ws, a), sees.word(ds, f, rd, in, x, b, t, a, ea, hx, sx), sees.word(ds, f, rd, in, y, c, u, a, eb, hy, sy)), Ad.apart(ds, b, x, c, y, hx, hy))

# LAW: the word of an array stands for one tree
def arr.same(+ds: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +a: Nat, +s: Nat, +k: Nat, +y: Sp.Tree, +z: Sp.Tree, h: A.Arr(ds, a, s, k, y), g: A.Arr(ds, a, s, k, z)) -> {y == z : Sp.Tree}:
  (+t, (+ea, (h1, (_, (_, ey))))) = h
  (+u, (+eb, (g1, (_, (_, ez))))) = g
  +o = {sees.same(ds, f, rd, in, a, t, u, ea, eb, h1, g1) : Out(t, u, ea, eb)}
  +et = {L.fst({t == u : A.Sh}, {ea == eb : List<&2, A.Row()>}, o) : {t == u : A.Sh}}
  +ee = {L.snd({t == u : A.Sh}, {ea == eb : List<&2, A.Row()>}, o) : {ea == eb : List<&2, A.Row()>}}
  Equal.trans(Sp.Tree, y, A.Els.tree(t, k, s, ea), z, ey, (%Equal.sym(A.Sh, t, u, et) : {A.Els.tree(_, k, s, ea) == z : Sp.Tree}; %Equal.sym(List<&2, A.Row()>, ea, eb, ee) : {A.Els.tree(u, k, s, _) == z : Sp.Tree};
    Equal.sym(Sp.Tree, z, A.Els.tree(u, k, s, eb), ez)))

# Trees
# -----

# a word that stands for a cell is one of an array
def Arr.of(+ds: List<&2, A.Blk>, +z: Sp.Tree, +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => Sp.And({w == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, A.Arr(ds, a, s, k, z))))))

def arr.of(+ds: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, w: Nt.Wd, h: A.Rep(ds, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{w})) -> Arr.of(ds, Sp.Tree.cell{t, d, xs}, w):
  Nv.wd.at.f(Nu.n17(), Data, w,
    u => A.Rep(ds, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{u}), _ => Empty,
    u => R => R -> Arr.of(ds, Sp.Tree.cell{t, d, xs}, u),
    +u => e0 => Empty.absurd(Arr.of(ds, Sp.Tree.cell{t, d, xs}, u), e0),
    {==},
    +a => +s => +k => +u => h0 => (a, (s, (k, (u, ({==}, h0))))))(h)

def valid.arr(+ds: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Arr.of(ds, Sp.Tree.cell{t, d, xs}, w)) -> Ke.Fine(ds, w):
  (+a, (+s, (+k, (+u, (e, arr))))) = h
  Inr{(a, (s, (k, (u, (Sp.Tree.cell{t, d, xs}, (e, arr))))))}

def rep.rec(~C: Data, ~DS: C -> List<&2, A.Blk>, ~P: C -> Sp.Tree -> Sp.Tree -> Type,
  ~fnil: @+c: C -> P(c, Sp.Tree.nil{}, Sp.Tree.nil{}),
  ~fcon: @+c: C -> @+z1: Sp.Tree -> @+zs: Sp.Tree -> @+x1: Sp.Tree -> @+xs: Sp.Tree -> P(c, z1, x1) -> P(c, zs, xs) -> P(c, Sp.Tree.con{z1, zs}, Sp.Tree.con{x1, xs}),
  ~fleaf: @+c: C -> @+zw: Nt.Wd -> @+xw: Nt.Wd -> {zw == xw : Nt.Wd} -> P(c, Sp.Tree.leaf{zw}, Sp.Tree.leaf{xw}),
  ~farr: @+c: C -> @+zt: Nt.Cell -> @+zd: Bool -> @+zk: Sp.Tree -> @+xw: Nt.Wd -> A.Rep(DS(c), Sp.Tree.cell{zt, zd, zk}, Sp.Tree.leaf{xw}) -> P(c, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.leaf{xw}),
  ~fcell: @+c: C -> @+zt: Nt.Cell -> @+zd: Bool -> @+zk: Sp.Tree -> @+xt: Nt.Cell -> @+xd: Bool -> @+xk: Sp.Tree -> {zt == xt : Nt.Cell} -> {zd == xd : Bool} -> P(c, zk, xk) -> P(c, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.cell{xt, xd, xk}),
  +c: C, z: Sp.Tree, x: Sp.Tree, h: A.Rep(DS(c), z, x)) -> P(c, z, x):
  match z x h:
    case Sp.Tree.nil{} Sp.Tree.nil{} _: fnil(c)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.con{+x1, +xs} Tuple{a, b}:
      fcon(c, z1, zs, x1, xs, rep.rec(C, DS, P, fnil, fcon, fleaf, farr, fcell, c, z1, x1, a), rep.rec(C, DS, P, fnil, fcon, fleaf, farr, fcell, c, zs, xs, b))
    case Sp.Tree.leaf{+zw} Sp.Tree.leaf{+xw} e: fleaf(c, zw, xw, e)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.leaf{+xw} h0: farr(c, zt, zd, zk, xw, h0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.cell{+xt, +xd, +xk} Tuple{a, Tuple{b, g}}:
      fcell(c, zt, zd, zk, xt, xd, xk, a, b, rep.rec(C, DS, P, fnil, fcon, fleaf, farr, fcell, c, zk, xk, g))
    case Sp.Tree.nil{} Sp.Tree.con{+x1, +xs} e0: Empty.absurd(P(c, Sp.Tree.nil{}, Sp.Tree.con{x1, xs}), e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+xw} e0: Empty.absurd(P(c, Sp.Tree.nil{}, Sp.Tree.leaf{xw}), e0)
    case Sp.Tree.nil{} Sp.Tree.cell{+xt, +xd, +xk} e0: Empty.absurd(P(c, Sp.Tree.nil{}, Sp.Tree.cell{xt, xd, xk}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.nil{} e0: Empty.absurd(P(c, Sp.Tree.con{z1, zs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.leaf{+xw} e0: Empty.absurd(P(c, Sp.Tree.con{z1, zs}, Sp.Tree.leaf{xw}), e0)
    case Sp.Tree.con{+z1, +zs} Sp.Tree.cell{+xt, +xd, +xk} e0: Empty.absurd(P(c, Sp.Tree.con{z1, zs}, Sp.Tree.cell{xt, xd, xk}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.nil{} e0: Empty.absurd(P(c, Sp.Tree.leaf{zw}, Sp.Tree.nil{}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.con{+x1, +xs} e0: Empty.absurd(P(c, Sp.Tree.leaf{zw}, Sp.Tree.con{x1, xs}), e0)
    case Sp.Tree.leaf{+zw} Sp.Tree.cell{+xt, +xd, +xk} e0: Empty.absurd(P(c, Sp.Tree.leaf{zw}, Sp.Tree.cell{xt, xd, xk}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.nil{} e0: Empty.absurd(P(c, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.nil{}), e0)
    case Sp.Tree.cell{+zt, +zd, +zk} Sp.Tree.con{+x1, +xs} e0: Empty.absurd(P(c, Sp.Tree.cell{zt, zd, zk}, Sp.Tree.con{x1, xs}), e0)

def rep.valid.con(+ds: List<&2, A.Blk>, +z1: Sp.Tree, +zs: Sp.Tree, +x1: Sp.Tree, +xs: Sp.Tree,
  ih1: Pure(z1) -> Ke.Valid(x1, ds), ih2: Pure(zs) -> Ke.Valid(xs, ds),
  p: Pure(Sp.Tree.con{z1, zs})) -> Ke.Valid(Sp.Tree.con{x1, xs}, ds):
  (p1, p2) = p
  (ih1(p1), ih2(p2))

def rep.valid.cell(+ds: List<&2, A.Blk>, +zt: Nt.Cell, +zd: Bool, +zk: Sp.Tree, +xt: Nt.Cell, +xd: Bool, +xk: Sp.Tree,
  a: {zt == xt : Nt.Cell}, b: {zd == xd : Bool}, ih: Pure(zk) -> Ke.Valid(xk, ds),
  p: Pure(Sp.Tree.cell{zt, zd, zk})) -> Ke.Valid(Sp.Tree.cell{xt, xd, xk}, ds):
  ih(p)

def rep.valid(+ds: List<&2, A.Blk>, z: Sp.Tree, x: Sp.Tree, p: Pure(z), h: A.Rep(ds, z, x)) -> Ke.Valid(x, ds):
  rep.rec(List<&2, A.Blk>, d => d, d => a => b => Pure(a) -> Ke.Valid(b, d),
    +_ => _ => Unit{},
    rep.valid.con,
    +_ => +zw => +xw => e => p0 => Inl{(%e : {Sp.Wd.is_arr(_) == False{} : Bool}; p0)},
    +d => +zt => +zd => +zk => +xw => h0 => _ => valid.arr(d, zt, zd, zk, xw, arr.of(d, zt, zd, zk, xw, h0)),
    rep.valid.cell,
    ds, z, x, h)(p)

def Wd.at(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.arr{a, _, _, uw1712}:
      a
    case _:
      0n

def Wd.from(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.arr{_, s, _, uw1713}:
      s
    case _:
      0n

def Wd.size(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.arr{_, _, k, uw1714}:
      k
    case _:
      0n

# a leaf that is no array stays
def leaf.sims(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +x: Nt.Wd, +w: Nt.Wd, +p: {Sp.Wd.is_arr(v) == False{} : Bool}, +e: {v == x : Nt.Wd}, h: Ke.Same(ds, es, x, w)) -> {v == w : Nt.Wd}:
  match h:
    case Inl{Tuple{_, g}}:
      Equal.trans(Nt.Wd, v, x, w, e, Equal.sym(Nt.Wd, w, x, g))
    case Inr{Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+c, Tuple{+j, Tuple{_, Tuple{_, Tuple{+z, Tuple{ex, _}}}}}}}}}}:
      K.ft({v == w : Nt.Wd}, (%ex : {Sp.Wd.is_arr(_) == False{} : Bool}; %e : {Sp.Wd.is_arr(_) == False{} : Bool}; p))

def arr.sims.of(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +w: Nt.Wd, +arr: A.Arr(ds, a, s, k, Sp.Tree.cell{t, d, xs}), h: Ke.Same(ds, es, Nt.Wd.arr{a, s, k, u}, w)) -> A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{w}):
  match h:
    case Inl{Tuple{no, _}}:
      K.ft(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{w}), no)
    case Inr{Tuple{+a2, Tuple{+s2, Tuple{+k2, Tuple{+c, Tuple{+j, Tuple{+u1, Tuple{+u2, Tuple{+z, Tuple{+e, Tuple{ew, Tuple{g, new}}}}}}}}}}}}:
      +ea = {Equal.cong(Nt.Wd, Nat, v => Wd.at(v), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a2, s2, k2, u1}, e) : {a == a2 : Nat}}
      +es2 = {Equal.cong(Nt.Wd, Nat, v => Wd.from(v), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a2, s2, k2, u1}, e) : {s == s2 : Nat}}
      +ek = {Equal.cong(Nt.Wd, Nat, v => Wd.size(v), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{a2, s2, k2, u1}, e) : {k == k2 : Nat}}
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{c, j, k2, u2}, ew) : A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{_})
      %arr.same(ds, f, rd, in, a, s, k, z, Sp.Tree.cell{t, d, xs}, (%Equal.sym(Nat, a, a2, ea) : A.Arr(ds, _, s, k, z); %Equal.sym(Nat, s, s2, es2) : A.Arr(ds, a2, _, k, z); %Equal.sym(Nat, k, k2, ek) : A.Arr(ds, a2, s2, _, z); g), arr) : A.Arr(es, c, j, k2, _)
      new

def arr.sims(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +v: Nt.Wd, +w: Nt.Wd, h: Arr.of(ds, Sp.Tree.cell{t, d, xs}, v), g: Ke.Same(ds, es, v, w)) -> A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{w}):
  (+a, (+s, (+k, (+u, (+e, +arr))))) = h
  arr.sims.of(ds, es, f, rd, in, t, d, xs, a, s, k, u, w, arr, (%e : Ke.Same(ds, es, _, w); g))

def sims.nil(-P: Sp.Tree -> Type, y: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, g: Ke.Sims(Sp.Tree.nil{}, y, ds, es), h: P(Sp.Tree.nil{})) -> P(y):
  match y g:
    case Sp.Tree.nil{} _: h
    case Sp.Tree.con{+y1, +ys} e0: Empty.absurd(P(Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.leaf{+yw} e0: Empty.absurd(P(Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.cell{+yt, +yd, +yk} e0: Empty.absurd(P(Sp.Tree.cell{yt, yd, yk}), e0)

def sims.con(-P: Sp.Tree -> Type, +x1: Sp.Tree, +xs: Sp.Tree, y: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, g: Ke.Sims(Sp.Tree.con{x1, xs}, y, ds, es), h: @+y1: Sp.Tree -> @+ys: Sp.Tree -> Ke.Sims(x1, y1, ds, es) -> Ke.Sims(xs, ys, ds, es) -> P(Sp.Tree.con{y1, ys})) -> P(y):
  match y g:
    case Sp.Tree.con{+y1, +ys} Tuple{c, d}: h(y1, ys, c, d)
    case Sp.Tree.nil{} e0: Empty.absurd(P(Sp.Tree.nil{}), e0)
    case Sp.Tree.leaf{+yw} e0: Empty.absurd(P(Sp.Tree.leaf{yw}), e0)
    case Sp.Tree.cell{+yt, +yd, +yk} e0: Empty.absurd(P(Sp.Tree.cell{yt, yd, yk}), e0)

def sims.leaf(-P: Sp.Tree -> Type, +xw: Nt.Wd, y: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, g: Ke.Sims(Sp.Tree.leaf{xw}, y, ds, es), h: @+yw: Nt.Wd -> Ke.Same(ds, es, xw, yw) -> P(Sp.Tree.leaf{yw})) -> P(y):
  match y g:
    case Sp.Tree.leaf{+yw} g0: h(yw, g0)
    case Sp.Tree.nil{} e0: Empty.absurd(P(Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+y1, +ys} e0: Empty.absurd(P(Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.cell{+yt, +yd, +yk} e0: Empty.absurd(P(Sp.Tree.cell{yt, yd, yk}), e0)

def sims.cell(-P: Sp.Tree -> Type, +xt: Nt.Cell, +xd: Bool, +xk: Sp.Tree, y: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, g: Ke.Sims(Sp.Tree.cell{xt, xd, xk}, y, ds, es), h: @+yt: Nt.Cell -> @+yd: Bool -> @+yk: Sp.Tree -> {xt == yt : Nt.Cell} -> {xd == yd : Bool} -> Ke.Sims(xk, yk, ds, es) -> P(Sp.Tree.cell{yt, yd, yk})) -> P(y):
  match y g:
    case Sp.Tree.cell{+yt, +yd, +yk} Tuple{i, Tuple{j, k}}: h(yt, yd, yk, i, j, k)
    case Sp.Tree.nil{} e0: Empty.absurd(P(Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+y1, +ys} e0: Empty.absurd(P(Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.leaf{+yw} e0: Empty.absurd(P(Sp.Tree.leaf{yw}), e0)

type SimsCtx is Data:
  SimsCtx{ds: List<&2, A.Blk>, es: List<&2, A.Blk>, f: Nt.Wd, rd: Ag.Reads(ds, f), in: A.Dir.in(ds, Nt.Flat.ws(f))}

def SimsCtx.ds(c: SimsCtx) -> List<&2, A.Blk>: match c: case SimsCtx{ds, _, _, _, _}: ds
def SimsCtx.es(c: SimsCtx) -> List<&2, A.Blk>: match c: case SimsCtx{_, es, _, _, _}: es

def rep.sims.arr(c: SimsCtx, +zt: Nt.Cell, +zd: Bool, +zk: Sp.Tree, +xw: Nt.Wd, h0: A.Rep(SimsCtx.ds(c), Sp.Tree.cell{zt, zd, zk}, Sp.Tree.leaf{xw}), y0: Sp.Tree, g0: Ke.Sims(Sp.Tree.leaf{xw}, y0, SimsCtx.ds(c), SimsCtx.es(c))) -> A.Rep(SimsCtx.es(c), Sp.Tree.cell{zt, zd, zk}, y0):
  match c h0 g0:
    case SimsCtx{+d0, +e0, +f0, +r0, +i0} h1 g1:
      sims.leaf(u => A.Rep(e0, Sp.Tree.cell{zt, zd, zk}, u), xw, y0, d0, e0, g1, +yw => g2 => arr.sims(d0, e0, f0, r0, i0, zt, zd, zk, xw, yw, arr.of(d0, zt, zd, zk, xw, h1), g2))

def rep.sims.con(+c: SimsCtx, +z1: Sp.Tree, +zs: Sp.Tree, +x1: Sp.Tree, +xs: Sp.Tree,
  ih1: @y: Sp.Tree -> Pure(z1) -> Ke.Sims(x1, y, SimsCtx.ds(c), SimsCtx.es(c)) -> A.Rep(SimsCtx.es(c), z1, y),
  ih2: @y: Sp.Tree -> Pure(zs) -> Ke.Sims(xs, y, SimsCtx.ds(c), SimsCtx.es(c)) -> A.Rep(SimsCtx.es(c), zs, y),
  y0: Sp.Tree, p: Pure(Sp.Tree.con{z1, zs}), g0: Ke.Sims(Sp.Tree.con{x1, xs}, y0, SimsCtx.ds(c), SimsCtx.es(c))) -> A.Rep(SimsCtx.es(c), Sp.Tree.con{z1, zs}, y0):
  (p1, p2) = p
  sims.con(u => A.Rep(SimsCtx.es(c), Sp.Tree.con{z1, zs}, u), x1, xs, y0, SimsCtx.ds(c), SimsCtx.es(c), g0, +y1 => +ys => c0 => d0 => (ih1(y1, p1, c0), ih2(ys, p2, d0)))

def rep.sims.cell(+c: SimsCtx, +zt: Nt.Cell, +zd: Bool, +zk: Sp.Tree, +xt: Nt.Cell, +xd: Bool, +xk: Sp.Tree,
  a: {zt == xt : Nt.Cell}, b: {zd == xd : Bool},
  ih: @y: Sp.Tree -> Pure(zk) -> Ke.Sims(xk, y, SimsCtx.ds(c), SimsCtx.es(c)) -> A.Rep(SimsCtx.es(c), zk, y),
  y0: Sp.Tree, p0: Pure(Sp.Tree.cell{zt, zd, zk}), g0: Ke.Sims(Sp.Tree.cell{xt, xd, xk}, y0, SimsCtx.ds(c), SimsCtx.es(c))) -> A.Rep(SimsCtx.es(c), Sp.Tree.cell{zt, zd, zk}, y0):
  sims.cell(u => A.Rep(SimsCtx.es(c), Sp.Tree.cell{zt, zd, zk}, u), xt, xd, xk, y0, SimsCtx.ds(c), SimsCtx.es(c), g0, +yt => +yd => +yk => i0 => j0 => k0 => (Equal.trans(Nt.Cell, zt, xt, yt, a, i0), (Equal.trans(Bool, zd, xd, yd, b, j0), ih(yk, p0, k0))))

# LAW: what stands for a tree without arrays in it still does after a collection
def rep.sims(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), z: Sp.Tree, x: Sp.Tree, y: Sp.Tree, p: Pure(z), h: A.Rep(ds, z, x), g: Ke.Sims(x, y, ds, es)) -> A.Rep(es, z, y):
  rep.rec(SimsCtx, c => SimsCtx.ds(c), c => a => b => @y0: Sp.Tree -> Pure(a) -> Ke.Sims(b, y0, SimsCtx.ds(c), SimsCtx.es(c)) -> A.Rep(SimsCtx.es(c), a, y0),
    +c => y0 => _ => g0 => sims.nil(u => A.Rep(SimsCtx.es(c), Sp.Tree.nil{}, u), y0, SimsCtx.ds(c), SimsCtx.es(c), g0, Unit{}),
    rep.sims.con,
    +c => +zw => +xw => e => y0 => p0 => g0 => sims.leaf(u => A.Rep(SimsCtx.es(c), Sp.Tree.leaf{zw}, u), xw, y0, SimsCtx.ds(c), SimsCtx.es(c), g0, +yw => g1 => leaf.sims(SimsCtx.ds(c), SimsCtx.es(c), zw, xw, yw, p0, e, g1)),
    +c => +zt => +zd => +zk => +xw => h0 => y0 => _ => g0 => rep.sims.arr(c, zt, zd, zk, xw, h0, y0, g0),
    rep.sims.cell,
    SimsCtx{ds, es, f, rd, in}, z, x, h)(y, p, g)
