import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk
import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D
import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov
import ./known_terms.bend as Kt
import ./read_rel.bend as Rr
import ./top_shut.bend as Sh
import ./read_keep.bend as Rk
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./read_letter.bend as Rl
import ./read_number.bend as Rm
import ./read_named.bend as Rd
import ./store_labels.bend as Lb
import ./store_is.bend as Si
import ./read_stack.bend as Ss
import ./subst_terms.bend as Tms
import ./store_two.bend as Tw
import ./store_loose.bend as Lo

# The state of the reader
# =======================

# the bodies with a fast rule, when they are read
def KnOk(kp: Maybe<&2, Kn.Known>, -N: Mg.Names, -w: Mg.Rows) -> Data:
  match kp:
    case None{}:
      Unit
    case Some{k}:
      Rr.KnownOk<N, w, k>

# what is under the stack: the names N with the letters l, the defs ds, and the rows w. 2^d terms and 2^dn
# names fit
type Env<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -n: Da.NM, -l: Se.Lts, -count: U32, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>> is Data:
  Env{
    ok: St.Ok<Rr.Cx(N, ds, d), w, m>, tb: Rn.Tb<n, l, N, dn>, fd: P.Full(S.Def, dn, St.World.defs(St.M.w(m))), pl: Rr.Plain(m),
    ec: {count == U.U(List.length(&2, Bk.Def, ds)) : U32}, fl: {Nu.fits(32n, List.length(&2, Bk.Def, ds)) == True{} : Bool},
    fi: Rr.Firsts<N, w>, sd: Fr.Solid(ds), kn: KnOk(kp, N, w)}

# the reader r has the items its on its stack
type On<-its: List<&2, Bk.Item>, -r: R.Reader, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>> is Data:
  On{
    N: Mg.Names, ds: List<&2, Bk.Def>, -w: Mg.Rows, m: St.M, n: Da.NM, l: Se.Lts, st: List<&2, U32>, order: Lf.Leaf<U32>, count: U32,
    e: {r == R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, False{}} : R.Reader},
    en: Env<N, ds, w, m, n, l, count, d, dn, kp>, sk: Ss.Sk(its, st, N, ds, w, l)}

# after a token the compiler's reader has X. Or the core is out of room, or it takes the bytes for no book
type Tk<-X: Maybe<List<&2, Bk.Item>>, -r: R.Reader, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>> is Data:
  Tk.lost{e: {X == None{} : Maybe<List<&2, Bk.Item>>}}
  Tk.over{o: Ov.Over<r>}
  Tk.on{its: List<&2, Bk.Item>, e: {X == Some{its} : Maybe<List<&2, Bk.Item>>}, h: On<its, r, d, dn, kp>}

# When the store grows
# --------------------

def later_defs(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, a: St.Later<w, m, w2, m2>) -> {St.World.defs(St.M.w(m2)) == St.World.defs(St.M.w(m)) : Lf.Leaf<S.Def>}:
  match a:
    case St.Later{x, dd, em, eo, ed}:
      ed

def later_ext(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, a: St.Later<w, m, w2, m2>) -> Mg.Ext<w, w2>:
  match a:
    case St.Later{x, dd, em, eo, ed}:
      x

def firsts_rows(-N: Mg.Names, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, f: Rr.Firsts<N, w>) -> Rr.Firsts<N, w2>:
  match f:
    case Rr.Firsts{t1, t2, qs, ze}:
      Rr.Firsts{
        Mg.Is.up(N, w, w2, x, S.T1(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q1{})}}, t1), Mg.Is.up(N, w, w2, x, S.T2(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}}, t2),
        Mg.Is.up(N, w, w2, x, S.QS(), Bk.Term.Enu{Th.Names.quans()}, qs), Mg.Is.up(N, w, w2, x, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{Mg.Names.get(N, 4)}}, ze)}

def known_rows(kp: Maybe<&2, Kn.Known>, -N: Mg.Names, -w: Mg.Rows, -w2: Mg.Rows, +x: Mg.Ext<w, w2>, k: KnOk(kp, N, w)) -> KnOk(kp, N, w2):
  match kp k:
    case None{} k:
      k
    case Some{+v} Rr.KnownOk{+a, +b, +c, +d, +e, +a2, +b2, +c2, +d2, +e2, +a3, +b3, +c3, eq, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13}:
      Rr.KnownOk{a, b, c, d, e, a2, b2, c2, d2, e2, a3, b3, c3, eq,
        Mg.Is.up(N, w, w2, x, a, Kt.Kt.add(), p1), Mg.Is.up(N, w, w2, x, b, Kt.Kt.double(), p2), Mg.Is.up(N, w, w2, x, c, Kt.Kt.cmp(), p3),
        Mg.Is.up(N, w, w2, x, d, Kt.Kt.sub(), p4), Mg.Is.up(N, w, w2, x, e, Kt.Kt.mul(), p5),
        Mg.Is.up(N, w, w2, x, a2, Kt.Kt.nat(), p6), Mg.Is.up(N, w, w2, x, b2, Kt.Kt.inc(), p7), Mg.Is.up(N, w, w2, x, c2, Kt.Kt.step(), p8), Mg.Is.up(N, w, w2, x, d2, Kt.Kt.u32(0n), p9),
        Mg.Is.up(N, w, w2, x, e2, Kt.Kt.wzero(), p10), Mg.Is.up(N, w, w2, x, a3, Kt.Kt.wnat(), p11),
        Mg.Is.up(N, w, w2, x, b3, Kt.Kt.divgo(), p12), Mg.Is.up(N, w, w2, x, c3, Kt.Kt.divmod(), p13)}

def env_later(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -n: Da.NM, -l: Se.Lts, -count: U32, -d: Nat, -dn: Nat, +kp: Maybe<&2, Kn.Known>, +la: St.Later<w, m, w2, m2>, ok2: St.Ok<Rr.Cx(N, ds, d), w2, m2>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>) ->
  Env<N, ds, w2, m2, n, l, count, d, dn, kp>:
  match en:
    case Env{ok, tb, fd, pl, ec, fl, fi, sd, kn}:
      +e = Equal.sym(Lf.Leaf<S.Def>, St.World.defs(St.M.w(m2)), St.World.defs(St.M.w(m)), later_defs(w, m, w2, m2, la))
      Env{ok2, tb, (%e : P.Full(S.Def, dn, _); fd), (%e : Ar.All<S.Def, x => {Rr.Def.rule(x) == 0 : U32}, _>; pl), ec, fl,
        firsts_rows(N, w, w2, later_ext(w, m, w2, m2, la), fi), sd, known_rows(kp, N, w, w2, later_ext(w, m, w2, m2, la), kn)}

def not_new(b: Bool, h: {Bool.or(False{}, Bool.not(b)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# A made term on the stack
# ------------------------

def tk_made(-r: S.St & U32, +X: Bk.Term, +N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, -d: Nat, -dn: Nat, +kp: Maybe<&2, Kn.Known>,
  +its: List<&2, Bk.Item>, +st: List<&2, U32>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, sk: Ss.Sk(its, st, N, ds, w, l), a: Sl.made(Rr.Cx(N, ds, d), w, m, r, X)) ->
  Tk<Some{Con{Bk.Item.term{X}, its}}, R.Reader.made(r, Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  match a:
    case St.Ran{w2, +m2, +t, T, e, ok2, +la, pt, ol, p, St.May.dead{el}}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : Tk<Some{Con{Bk.Item.term{X}, its}}, R.Reader.made(_, Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>
      Tk.over{Ov.Over.out{m2, n, Con{t, st}, order, count, False{}, Ov.Out.steps{el}, {==}}}
    case St.Ran{w2, +m2, +t, T, e, ok2, +la, pt, ol, p, St.May.yes{q}}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : Tk<Some{Con{Bk.Item.term{X}, its}}, R.Reader.made(_, Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>
      Tk.on{Con{Bk.Item.term{X}, its}, {==},
        On{N, ds, w2, m2, n, l, Con{t, st}, order, count, {==}, env_later(N, ds, w, m, w2, m2, n, l, count, d, dn, kp, la, ok2, en),
          Ss.Top{t, st, {==}, Ss.Tm{(%q : Mg.Is<N, w2, t, _>; pt), not_new(Mg.Ref.is_new(t), ol)}, Ss.sk_rows(its, st, N, ds, w, l, w2, later_ext(w, m, w2, m2, la), sk)}}}

# A number for a name
# -------------------

def solid_parts(-l: Se.Lts, +c: Word(8n), +r: Mg.Name, -i: U32, -b: U32, -p: U32, x: Rn.Parts<l, i, b, p, Con{c, r}>, nb: {U32.is_zero(b) == False{} : Bool}) -> {U32.is_zero(Sd.Byte.to_u32(c)) == False{} : Bool}:
  match x:
    case Rn.Parts.nil{ei, ek}:
      Rn.con_no({U32.is_zero(Sd.Byte.to_u32(c)) == False{} : Bool}, c, r, Con{c, r}, {==}, ek)
    case Rn.Parts.con{c2, r2, ek, eb, pr}:
      %Rn.byte_tail(b, c, r, c2, r2, ek, eb) : {U32.is_zero(_) == False{} : Bool}
      nb

type Bits<-e: Se.Lt> is Data:
  Bits.zero{e: {e == Se.Lt{0, 0, 0, 0, Nil{}} : Se.Lt}}
  Bits.some{h: {U32.is_zero(Rn.Lt.b(e)) == False{} : Bool}}

def bits_of(-e: Se.Lt, -l: Se.Lts, -rows: Lf.Leaf<R.Letter>, c: Se.Cut<e, l, rows>) -> Bits<e>:
  match c:
    case Se.Cut{t, Se.LtOk.zero{ee, et, at, r}, lt, up}:
      Bits.zero{ee}
    case Se.Cut{t, Se.LtOk.next{i, p, n, bt, kp, ee, ei, ti, at, nb, pb, pp, pn, ip, nx, hu, r}, lt, up}:
      Bits.some{(%Equal.sym(Se.Lt, e, Se.Lt{i, Sd.Byte.to_u32(bt), p, n, Con{bt, kp}}, ee) : {U32.is_zero(Rn.Lt.b(_)) == False{} : Bool}; nb)}

def byte_nat(+c: Word(8n), h: {U32.is_zero(Sd.Byte.to_u32(c)) == False{} : Bool}) -> {Nat.is_eq(Word.to_nat(8n, c), 0n) == False{} : Bool}:
  %Nu.to.pad(8n, 24n, c) : {Nat.is_eq(_, 0n) == False{} : Bool}
  %Lo.eq_nat(Sd.Byte.to_u32(c), 0) : {_ == False{} : Bool}
  h

def solid_if(+c: Word(8n), +r: Mg.Name, h: {U32.is_zero(Sd.Byte.to_u32(c)) == False{} : Bool}) -> {Mg.Name.below(Con{c, r}, 0n) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(Word.to_nat(8n, c), 0n), False{}, byte_nat(c, h)) : {Bool.or(Bool.not(_), Nat.is_lt(List.length(&2, Word(8n), r), 0n)) == True{} : Bool}
  {==}

def solid_con(+l: Se.Lts, -rows: Lf.Leaf<R.Letter>, +ok: Se.LtsOk(l, rows), +c: Word(8n), +r: Mg.Name, -i: U32, -b: U32, -p: U32, -n: U32, +in: Se.In<l, Se.Lt{i, b, p, n, Con{c, r}}>, z: Bits<Se.Lt{i, b, p, n, Con{c, r}}>) -> {Mg.Name.below(Con{c, r}, 0n) == True{} : Bool}:
  match z:
    case Bits.zero{e}:
      Rn.con_no({Mg.Name.below(Con{c, r}, 0n) == True{} : Bool}, c, r, Con{c, r}, {==}, Equal.cong(Se.Lt, Mg.Name, x => Rn.Lt.k(x), Se.Lt{i, b, p, n, Con{c, r}}, Se.Lt{0, 0, 0, 0, Nil{}}, e))
    case Bits.some{h}:
      solid_if(c, r, solid_parts(l, c, r, i, b, p, Rn.parts(l, rows, ok, i, b, p, n, Con{c, r}, in), h))

# no name of the reader has a byte 0
def solid(+l: Se.Lts, -rows: Lf.Leaf<R.Letter>, +ok: Se.LtsOk(l, rows), -i: U32, k: Mg.Name, a: Rn.At<l, i, k>) -> {Mg.Name.below(k, 0n) == True{} : Bool}:
  match k a:
    case Nil{} _:
      {==}
    case Con{+c, +r} Rn.At{b, p, n, +in}:
      solid_con(l, rows, ok, c, r, i, b, p, n, in, bits_of(Se.Lt{i, b, p, n, Con{c, r}}, l, rows, Se.cut(l, rows, Se.Lt{i, b, p, n, Con{c, r}}, ok, in)))

def solid_tb(-n: Da.NM, -l: Se.Lts, -M: Mg.Names, -e: Nat, t: Rn.Tb<n, l, M, e>, -i: U32, +k: Mg.Name, a: Rn.At<l, i, k>) -> {Mg.Name.below(k, 0n) == True{} : Bool}:
  match t:
    case Rn.Tb{rows, heads, dense, d, +v, el, en, hd, he, fr, fh, fd, ok, lk, hv, de, cv, bl, ls, l1, m1, ms}:
      solid(v, rows, ok, i, k, (%Equal.sym(Se.Lts, v, l, el) : Rn.At<_, i, k>; a))

def has_6(-N: Mg.Names, no: St.NamesOk<N>) -> {Mg.Names.has(N, 6) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, Kt.Kt.names(), more)}, eq) : {Mg.Names.has(_, 6) == True{} : Bool}
      {==}

def firsts_named(+N: Mg.Names, +no: St.NamesOk<N>, -k: Mg.Name, -w: Mg.Rows, f: Rr.Firsts<N, w>) -> Rr.Firsts<Rk.Named(N, k), w>:
  match f:
    case Rr.Firsts{t1, t2, qs, ze}:
      Rr.Firsts{
        Rk.is_named(N, no, k, w, S.T1(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q1{})}}, t1), Rk.is_named(N, no, k, w, S.T2(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}}, t2),
        Rk.is_named(N, no, k, w, S.QS(), Bk.Term.Enu{Th.Names.quans()}, qs),
        (%Equal.sym(Mg.Name, Mg.Names.get(Rk.Named(N, k), 6), Mg.Names.get(N, 6), Rm.get_app(N, k, 6, has_6(N, no))) : Mg.Is<Rk.Named(N, k), w, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{_}, Bk.Term.Lab{Mg.Names.get(Rk.Named(N, k), 4)}}>;
         %Equal.sym(Mg.Name, Mg.Names.get(Rk.Named(N, k), 4), Mg.Names.get(N, 4), Rm.get_app(N, k, 4, Rd.has_4(N, no))) : Mg.Is<Rk.Named(N, k), w, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{_}}>;
         Rk.is_named(N, no, k, w, S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(N, 6)}, Bk.Term.Lab{Mg.Names.get(N, 4)}}, ze))}

def known_named(kp: Maybe<&2, Kn.Known>, -N: Mg.Names, +no: St.NamesOk<N>, -k0: Mg.Name, -w: Mg.Rows, k: KnOk(kp, N, w)) -> KnOk(kp, Rk.Named(N, k0), w):
  match kp k:
    case None{} k:
      k
    case Some{+v} Rr.KnownOk{+a, +b, +c, +d, +e, +a2, +b2, +c2, +d2, +e2, +a3, +b3, +c3, eq, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13}:
      Rr.KnownOk{a, b, c, d, e, a2, b2, c2, d2, e2, a3, b3, c3, eq,
        Rk.is_named(N, no, k0, w, a, Kt.Kt.add(), p1), Rk.is_named(N, no, k0, w, b, Kt.Kt.double(), p2), Rk.is_named(N, no, k0, w, c, Kt.Kt.cmp(), p3),
        Rk.is_named(N, no, k0, w, d, Kt.Kt.sub(), p4), Rk.is_named(N, no, k0, w, e, Kt.Kt.mul(), p5),
        Rk.is_named(N, no, k0, w, a2, Kt.Kt.nat(), p6), Rk.is_named(N, no, k0, w, b2, Kt.Kt.inc(), p7), Rk.is_named(N, no, k0, w, c2, Kt.Kt.step(), p8), Rk.is_named(N, no, k0, w, d2, Kt.Kt.u32(0n), p9),
        Rk.is_named(N, no, k0, w, e2, Kt.Kt.wzero(), p10), Rk.is_named(N, no, k0, w, a3, Kt.Kt.wnat(), p11),
        Rk.is_named(N, no, k0, w, b3, Kt.Kt.divgo(), p12), Rk.is_named(N, no, k0, w, c3, Kt.Kt.divmod(), p13)}

def env_named(+N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, -n: Da.NM, -n2: Da.NM, +l: Se.Lts, -count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, -i: U32, +k: Mg.Name, a: Rn.At<l, i, k>,
  no2: {Th.Names.has(Rk.Rest(N), k) == False{} : Bool}, lt: {Nat.is_lt(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool}, tb2: Rn.Tb<n2, l, Rk.Named(N, k), dn>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>) ->
  Env<Rk.Named(N, k), ds, w, m, n2, l, count, d, dn, kp>:
  match en:
    case Env{+ok, tb, +fd, pl, ec, fl, fi, sd, kn}:
      +no = Lb.names_ok(Rr.Cx(N, ds, d), w, m, ok)
      Env{Rk.ok_named(N, ds, w, d, m, ok, k, no2, solid_tb(n, l, N, dn, tb, i, k, a), dn, fd, lt), tb2, fd, pl, ec, fl, firsts_named(N, no, k, w, fi), sd, known_named(kp, N, no, k, w, kn)}

# Tokens
# ------

def tk_push(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, -d: Nat, -dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, +it: Bk.Item, +its: List<&2, Bk.Item>, +x: U32, +st: List<&2, U32>, sk: Ss.Sk(Con{it, its}, Con{x, st}, N, ds, w, l)) ->
  Tk<Some{Con{it, its}}, R.Reader.push(St.st(m), Da.na(n), Ar.arr(U32, order), count, st, x), d, dn, kp>:
  Tk.on{Con{it, its}, {==}, On{N, ds, w, m, n, l, Con{x, st}, order, count, {==}, en, sk}}

def ok_en(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -n: Da.NM, -l: Se.Lts, -count: U32, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>) -> St.Ok<Rr.Cx(N, ds, d), w, m>:
  match en:
    case Env{ok, tb, fd, pl, ec, fl, fi, sd, kn}:
      ok

def older(-c: St.Ctx, -t: U32, e: {St.Ctx.checks(c) == False{} : Bool}, h: {Mg.Ref.is_new(t) == False{} : Bool}) -> St.Older(c, t):
  %Equal.sym(Bool, Mg.Ref.is_new(t), False{}, h) : {Bool.or(St.Ctx.checks(c), Bool.not(_)) == True{} : Bool}
  %Equal.sym(Bool, St.Ctx.checks(c), False{}, e) : {Bool.or(_, True{}) == True{} : Bool}
  {==}

# Quantities
# ----------

def quan_of(q: Bk.Quan) -> {Mg.Quan.of(Ss.Qu(q)) == q : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def quan_keep(q: Bk.Quan) -> {S.Mask.keep(Ss.Qu(q)) == Ss.Qu(q) : U32}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def Bm(+q: Bk.Quan, c: Bool) -> U32:
  Bool.pick(U32, c, Ss.Qu(q), U32.or(Ss.Qu(q), 67108864))

def bound_of(q: Bk.Quan, c: Bool) -> {Mg.Quan.of(Bm(q, c)) == q : Bk.Quan}:
  match q c:
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}

def bound_keep(q: Bk.Quan, c: Bool) -> {S.Mask.keep(Bm(q, c)) == Bm(q, c) : U32}:
  match q c:
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}

def bound_named(q: Bk.Quan) -> {S.Mask.named(Bm(q, False{})) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# the bit of the mask says that the variable may be there
def bound_ok(+q: Bk.Quan, c: Bool, -N: Mg.Names, -w: Mg.Rows, +b: U32, +B: Bk.Term, ec: {S.Ref.is_closed(b) == c : Bool}, pb: Mg.Is<N, w, b, B>) -> {Bool.or(S.Mask.named(Bm(q, c)), Mg.Term.lacks(B, 0n)) == True{} : Bool}:
  match c:
    case False{}:
      %Equal.sym(Bool, S.Mask.named(Bm(q, False{})), True{}, bound_named(q)) : {Bool.or(_, Mg.Term.lacks(B, 0n)) == True{} : Bool}
      {==}
    case True{}:
      Rn.or_r(S.Mask.named(Bm(q, True{})), Mg.Term.lacks(B, 0n), Tms.lacks_high(B, 0n,
        (%Equal.sym(Nat, Mg.Term.loose(B), 0n, Si.tight(N, w, b, B, pb, ec)) : {Nat.is_le(_, 0n) == True{} : Bool}; {==})))

# Terms
# -----

def pop_case(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -l: Se.Lts, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>,
  its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l),
  -F: List<&2, Bk.Item> -> Maybe<List<&2, Bk.Item>>, -R0: List<&2, U32> -> R.Reader,
  c0: {F(Nil{}) == None{} : Maybe<List<&2, Bk.Item>>},
  c1: @+I: Bk.Quan -> @+rest: List<&2, Bk.Item> -> @+r: List<&2, U32> -> @sk1: Ss.Sk(rest, r, N, ds, w, l) -> Tk<F(Con{Bk.Item.quan{I}, rest}), R0(Con{Ss.Qu(I), r}), d, dn, kp>,
  c2: @+I: Nat -> @+rest: List<&2, Bk.Item> -> @+r: List<&2, U32> -> @sk1: Ss.Sk(rest, r, N, ds, w, l) -> Tk<F(Con{Bk.Item.nat{I}, rest}), R0(Con{Ss.Cap(I), r}), d, dn, kp>,
  c3: @+I: List<&2, Word(8n)> -> @+rest: List<&2, Bk.Item> -> @+x: U32 -> @+r: List<&2, U32> -> @+a: Rn.At<l, x, I> -> @sk1: Ss.Sk(rest, r, N, ds, w, l) -> Tk<F(Con{Bk.Item.name{I}, rest}), R0(Con{x, r}), d, dn, kp>,
  c4: @+I: List<&2, List<&2, Word(8n)>> -> @+rest: List<&2, Bk.Item> -> @+x: U32 -> @+r: List<&2, U32> -> @+p: Mg.Labs<N, w, Mg.Idx(x), I> -> @+c: {S.Ref.is_closed(x) == True{} : Bool} -> @+o: {Mg.Ref.is_new(x) == False{} : Bool} -> @sk1: Ss.Sk(rest, r, N, ds, w, l) -> Tk<F(Con{Bk.Item.names{I}, rest}), R0(Con{x, r}), d, dn, kp>,
  c5: @+I: Bool -> @+rest: List<&2, Bk.Item> -> @+r: List<&2, U32> -> @sk1: Ss.Sk(rest, r, N, ds, w, l) -> Tk<F(Con{Bk.Item.bool{I}, rest}), R0(Con{Ss.Fl(I), r}), d, dn, kp>,
  c6: @+I: Bk.Term -> @+rest: List<&2, Bk.Item> -> @+x: U32 -> @+r: List<&2, U32> -> @+p: Mg.Is<N, w, x, I> -> @+o: {Mg.Ref.is_new(x) == False{} : Bool} -> @sk1: Ss.Sk(rest, r, N, ds, w, l) -> Tk<F(Con{Bk.Item.term{I}, rest}), R0(Con{x, r}), d, dn, kp>,
  c7: @+K: Mg.Name -> @+T: Bk.Term -> @+v: Bk.Term -> @+o: Bool -> @+rest: List<&2, Bk.Item> -> @+x2: U32 -> @+x3: U32 -> @+x4: U32 -> @+r4: List<&2, U32> -> @+p2: Ss.Tm<N, w, x2, v> -> @+p3: Ss.Tm<N, w, x3, T> -> @+a4: Rn.At<l, x4, K> -> @sk1: Ss.Sk(rest, r4, N, ds, w, l) -> Tk<F(Con{Bk.Item.def{Bk.Def{K, T, v, o}}, rest}), R0(Con{Ss.Fl(o), Con{x2, Con{x3, Con{x4, r4}}}}), d, dn, kp>,
  c8: Tk<F(Con{Bk.Item.defs{ds}, Nil{}}), R0([0]), d, dn, kp>) ->
  Tk<F(its), R0(st), d, dn, kp>:
  match its sk:
    case Nil{} _:
      Tk.lost{c0}
    case Con{Bk.Item.quan{+I}, +rest} Ss.Top{+x, +r, e, +q, sk1}:
      %Equal.sym(List<&2, U32>, st, Con{x, r}, e) : Tk<F(Con{Bk.Item.quan{I}, rest}), R0(_), d, dn, kp>
      %Equal.sym(U32, x, Ss.Qu(I), q) : Tk<F(Con{Bk.Item.quan{I}, rest}), R0(Con{_, r}), d, dn, kp>
      c1(I, rest, r, sk1)
    case Con{Bk.Item.nat{+I}, +rest} Ss.Top{+x, +r, e, +q, sk1}:
      %Equal.sym(List<&2, U32>, st, Con{x, r}, e) : Tk<F(Con{Bk.Item.nat{I}, rest}), R0(_), d, dn, kp>
      %Equal.sym(U32, x, Ss.Cap(I), q) : Tk<F(Con{Bk.Item.nat{I}, rest}), R0(Con{_, r}), d, dn, kp>
      c2(I, rest, r, sk1)
    case Con{Bk.Item.name{+I}, +rest} Ss.Top{+x, +r, e, +a, sk1}:
      %Equal.sym(List<&2, U32>, st, Con{x, r}, e) : Tk<F(Con{Bk.Item.name{I}, rest}), R0(_), d, dn, kp>
      c3(I, rest, x, r, a, sk1)
    case Con{Bk.Item.names{+I}, +rest} Ss.Top{+x, +r, e, Ss.Ls{+p, +c, +o}, sk1}:
      %Equal.sym(List<&2, U32>, st, Con{x, r}, e) : Tk<F(Con{Bk.Item.names{I}, rest}), R0(_), d, dn, kp>
      c4(I, rest, x, r, p, c, o, sk1)
    case Con{Bk.Item.bool{+I}, +rest} Ss.Top{+x, +r, e, +q, sk1}:
      %Equal.sym(List<&2, U32>, st, Con{x, r}, e) : Tk<F(Con{Bk.Item.bool{I}, rest}), R0(_), d, dn, kp>
      %Equal.sym(U32, x, Ss.Fl(I), q) : Tk<F(Con{Bk.Item.bool{I}, rest}), R0(Con{_, r}), d, dn, kp>
      c5(I, rest, r, sk1)
    case Con{Bk.Item.term{+I}, +rest} Ss.Top{+x, +r, e, Ss.Tm{+p, +o}, sk1}:
      %Equal.sym(List<&2, U32>, st, Con{x, r}, e) : Tk<F(Con{Bk.Item.term{I}, rest}), R0(_), d, dn, kp>
      c6(I, rest, x, r, p, o, sk1)
    case Con{Bk.Item.def{Bk.Def{+K, +T, +v, +o}}, +rest} Ss.Top{+x1, +r1, e1, +q1, Ss.Top{+x2, +r2, e2, +p2, Ss.Top{+x3, +r3, e3, +p3, Ss.Top{+x4, +r4, e4, +a4, sk1}}}}:
      %Equal.sym(List<&2, U32>, st, Con{x1, r1}, e1) : Tk<F(Con{Bk.Item.def{Bk.Def{K, T, v, o}}, rest}), R0(_), d, dn, kp>
      %Equal.sym(U32, x1, Ss.Fl(o), q1) : Tk<F(Con{Bk.Item.def{Bk.Def{K, T, v, o}}, rest}), R0(Con{_, r1}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r1, Con{x2, r2}, e2) : Tk<F(Con{Bk.Item.def{Bk.Def{K, T, v, o}}, rest}), R0(Con{Ss.Fl(o), _}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r2, Con{x3, r3}, e3) : Tk<F(Con{Bk.Item.def{Bk.Def{K, T, v, o}}, rest}), R0(Con{Ss.Fl(o), Con{x2, _}}), d, dn, kp>
      %Equal.sym(List<&2, U32>, r3, Con{x4, r4}, e4) : Tk<F(Con{Bk.Item.def{Bk.Def{K, T, v, o}}, rest}), R0(Con{Ss.Fl(o), Con{x2, Con{x3, _}}}), d, dn, kp>
      c7(K, T, v, o, rest, x2, x3, x4, r4, p2, p3, a4, sk1)
    case Con{Bk.Item.defs{+es}, +rest} Ar.Both{e1, Ar.Both{e2, e3}}:
      %Equal.sym(List<&2, Bk.Def>, es, ds, e2) : Tk<F(Con{Bk.Item.defs{_}, rest}), R0(st), d, dn, kp>
      %Equal.sym(List<&2, Bk.Item>, rest, Nil{}, e3) : Tk<F(Con{Bk.Item.defs{ds}, _}), R0(st), d, dn, kp>
      %Equal.sym(List<&2, U32>, st, [0], e1) : Tk<F(Con{Bk.Item.defs{ds}, Nil{}}), R0(_), d, dn, kp>
      c8

def pop_term(-N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -l: Se.Lts, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>,
  its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l),
  -F: List<&2, Bk.Item> -> Maybe<List<&2, Bk.Item>>, -R0: List<&2, U32> -> R.Reader,
  hit: @+I: Bk.Term -> @+rest: List<&2, Bk.Item> -> @+x: U32 -> @+r: List<&2, U32> -> @+p: Mg.Is<N, w, x, I> -> @+o: {Mg.Ref.is_new(x) == False{} : Bool} -> @sk1: Ss.Sk(rest, r, N, ds, w, l) -> Tk<F(Con{Bk.Item.term{I}, rest}), R0(Con{x, r}), d, dn, kp>,
  m0: {F(Nil{}) == None{} : Maybe<List<&2, Bk.Item>>},
  m1: @+z: Bk.Quan -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.quan{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m2: @+z: Nat -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.nat{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m3: @+z: List<&2, Word(8n)> -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.name{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m4: @+z: List<&2, List<&2, Word(8n)>> -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.names{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m5: @+z: Bool -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.bool{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m6: @+z: Bk.Def -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.def{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m7: @+z: List<&2, Bk.Def> -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.defs{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>}) ->
  Tk<F(its), R0(st), d, dn, kp>:
  pop_case(N, ds, w, l, d, dn, kp, its, st, sk, F, R0, m0,
    +z => +r => _ => _ => Tk.lost{m1(z, r)},
    +z => +r => _ => _ => Tk.lost{m2(z, r)},
    +z => +r => _ => _ => _ => _ => Tk.lost{m3(z, r)},
    +z => +r => _ => _ => _ => _ => _ => _ => Tk.lost{m4(z, r)},
    +z => +r => _ => _ => Tk.lost{m5(z, r)},
    hit,
    +K => +T => +v => +o => +r => _ => _ => _ => _ => _ => _ => _ => _ => Tk.lost{m6(Bk.Def{K, T, v, o}, r)},
    Tk.lost{m7(ds, Nil{})})

def pop_quan(-N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, -l: Se.Lts, -d: Nat, -dn: Nat, -kp: Maybe<&2, Kn.Known>,
  its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l),
  -F: List<&2, Bk.Item> -> Maybe<List<&2, Bk.Item>>, -R0: List<&2, U32> -> R.Reader,
  hit: @+I: Bk.Quan -> @+rest: List<&2, Bk.Item> -> @+r: List<&2, U32> -> @sk1: Ss.Sk(rest, r, N, ds, w, l) -> Tk<F(Con{Bk.Item.quan{I}, rest}), R0(Con{Ss.Qu(I), r}), d, dn, kp>,
  m0: {F(Nil{}) == None{} : Maybe<List<&2, Bk.Item>>},
  m1: @+z: Nat -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.nat{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m2: @+z: List<&2, Word(8n)> -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.name{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m3: @+z: List<&2, List<&2, Word(8n)>> -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.names{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m4: @+z: Bool -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.bool{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m5: @+z: Bk.Term -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.term{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m6: @+z: Bk.Def -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.def{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>},
  m7: @+z: List<&2, Bk.Def> -> @+r: List<&2, Bk.Item> -> {F(Con{Bk.Item.defs{z}, r}) == None{} : Maybe<List<&2, Bk.Item>>}) ->
  Tk<F(its), R0(st), d, dn, kp>:
  pop_case(N, ds, w, l, d, dn, kp, its, st, sk, F, R0, m0,
    hit,
    +z => +r => _ => _ => Tk.lost{m1(z, r)},
    +z => +r => _ => _ => _ => _ => Tk.lost{m2(z, r)},
    +z => +r => _ => _ => _ => _ => _ => _ => Tk.lost{m3(z, r)},
    +z => +r => _ => _ => Tk.lost{m4(z, r)},
    +z => +r => _ => _ => _ => _ => _ => Tk.lost{m5(z, r)},
    +K => +T => +v => +o => +r => _ => _ => _ => _ => _ => _ => _ => _ => Tk.lost{m6(Bk.Def{K, T, v, o}, r)},
    Tk.lost{m7(ds, Nil{})})

def t_ann(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.ann(its), R.Token.high(0n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.ann(u), u => R.Token.high(0n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its1 => +x1 => +r1 => +p1 => +o1 => sk1 =>
    pop_term(N, ds, w, l, d, dn, kp, its1, r1, sk1, u => Bk.Book.read.ann(Con{Bk.Item.term{I1}, u}), u => R.Token.high(0n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, u}),
      +I2 => +its => +x2 => +r2 => +p2 => +o2 => sk =>
        tk_made(S.Mk.two(St.st(m), 5, 0, x2, x1, 0), Bk.Term.Ann{I2, I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r2, en, sk,
        Sl.mk_two(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), 5n, 0, x2, x1, I2, I1, {==}, {==}, p2, p1, older(Rr.Cx(N, ds, d), x2, {==}, o2), older(Rr.Cx(N, ds, d), x1, {==}, o1), {==})),
      {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_let(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.let(its), R.Token.high(1n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.let(u), u => R.Token.high(1n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its1 => +x1 => +r1 => +p1 => +o1 => sk1 =>
    pop_term(N, ds, w, l, d, dn, kp, its1, r1, sk1, u => Bk.Book.read.let(Con{Bk.Item.term{I1}, u}), u => R.Token.high(1n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, u}),
      +I2 => +its2 => +x2 => +r2 => +p2 => +o2 => sk2 =>
      pop_quan(N, ds, w, l, d, dn, kp, its2, r2, sk2, u => Bk.Book.read.let(Con{Bk.Item.term{I1}, Con{Bk.Item.term{I2}, u}}), u => R.Token.high(1n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, Con{x2, u}}),
        +I3 => +its => +r3 => sk =>
          tk_made(S.Mk.two(St.st(m), 6, Ss.Qu(I3), x2, x1, 1), Bk.Term.Let{I3, I2, I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r3, en, sk,
        (%quan_of(I3) : Sl.made(Rr.Cx(N, ds, d), w, m, S.Mk.two(St.st(m), 6, Ss.Qu(I3), x2, x1, 1), Bk.Term.Let{_, I2, I1}); Sl.mk_two(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), 6n, Ss.Qu(I3), x2, x1, I2, I1, {==}, quan_keep(I3), p2, p1, older(Rr.Cx(N, ds, d), x2, {==}, o2), older(Rr.Cx(N, ds, d), x1, {==}, o1), {==}))),
        {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
      {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_typ(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.typ(its), R.Token.high(2n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.typ(u), u => R.Token.high(2n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its => +x1 => +r1 => +p1 => +o1 => sk =>
      tk_made(S.Mk.one(St.st(m), 19, 0, x1, 0), Bk.Term.Typ{I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r1, en, sk,
        Sl.mk_one(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), 19n, 0, x1, I1, {==}, {==}, p1, older(Rr.Cx(N, ds, d), x1, {==}, o1))),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_min(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.min(its), R.Token.high(3n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.min(u), u => R.Token.high(3n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its1 => +x1 => +r1 => +p1 => +o1 => sk1 =>
    pop_term(N, ds, w, l, d, dn, kp, its1, r1, sk1, u => Bk.Book.read.min(Con{Bk.Item.term{I1}, u}), u => R.Token.high(3n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, u}),
      +I2 => +its => +x2 => +r2 => +p2 => +o2 => sk =>
        tk_made(S.Mk.two(St.st(m), 8, 0, x2, x1, 0), Bk.Term.Min{I2, I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r2, en, sk,
        Sl.mk_two(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), 8n, 0, x2, x1, I2, I1, {==}, {==}, p2, p1, older(Rr.Cx(N, ds, d), x2, {==}, o2), older(Rr.Cx(N, ds, d), x1, {==}, o1), {==})),
      {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_all(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.all(its), R.Token.high(4n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.all(u), u => R.Token.high(4n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its1 => +x1 => +r1 => +p1 => +o1 => sk1 =>
    pop_term(N, ds, w, l, d, dn, kp, its1, r1, sk1, u => Bk.Book.read.all(Con{Bk.Item.term{I1}, u}), u => R.Token.high(4n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, u}),
      +I2 => +its2 => +x2 => +r2 => +p2 => +o2 => sk2 =>
      pop_quan(N, ds, w, l, d, dn, kp, its2, r2, sk2, u => Bk.Book.read.all(Con{Bk.Item.term{I1}, Con{Bk.Item.term{I2}, u}}), u => R.Token.high(4n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, Con{x2, u}}),
        +I3 => +its => +r3 => sk =>
          tk_made(S.Mk.two(St.st(m), 17, Bm(I3, S.Ref.is_closed(x1)), x2, x1, 1), Bk.Term.All{I3, I2, I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r3, en, sk,
        (%bound_of(I3, S.Ref.is_closed(x1)) : Sl.made(Rr.Cx(N, ds, d), w, m, S.Mk.two(St.st(m), 17, Bm(I3, S.Ref.is_closed(x1)), x2, x1, 1), Bk.Term.All{_, I2, I1}); Sl.mk_two(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), 17n, Bm(I3, S.Ref.is_closed(x1)), x2, x1, I2, I1, {==}, bound_keep(I3, S.Ref.is_closed(x1)), p2, p1, older(Rr.Cx(N, ds, d), x2, {==}, o2), older(Rr.Cx(N, ds, d), x1, {==}, o1), bound_ok(I3, S.Ref.is_closed(x1), N, w, x1, I1, {==}, p1)))),
        {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
      {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_sig(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.sig(its), R.Token.high(7n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.sig(u), u => R.Token.high(7n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its1 => +x1 => +r1 => +p1 => +o1 => sk1 =>
    pop_term(N, ds, w, l, d, dn, kp, its1, r1, sk1, u => Bk.Book.read.sig(Con{Bk.Item.term{I1}, u}), u => R.Token.high(7n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, u}),
      +I2 => +its2 => +x2 => +r2 => +p2 => +o2 => sk2 =>
      pop_quan(N, ds, w, l, d, dn, kp, its2, r2, sk2, u => Bk.Book.read.sig(Con{Bk.Item.term{I1}, Con{Bk.Item.term{I2}, u}}), u => R.Token.high(7n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, Con{x2, u}}),
        +I3 => +its => +r3 => sk =>
          tk_made(S.Mk.two(St.st(m), 18, Bm(I3, S.Ref.is_closed(x1)), x2, x1, 1), Bk.Term.Sig{I3, I2, I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r3, en, sk,
        (%bound_of(I3, S.Ref.is_closed(x1)) : Sl.made(Rr.Cx(N, ds, d), w, m, S.Mk.two(St.st(m), 18, Bm(I3, S.Ref.is_closed(x1)), x2, x1, 1), Bk.Term.Sig{_, I2, I1}); Sl.mk_two(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), 18n, Bm(I3, S.Ref.is_closed(x1)), x2, x1, I2, I1, {==}, bound_keep(I3, S.Ref.is_closed(x1)), p2, p1, older(Rr.Cx(N, ds, d), x2, {==}, o2), older(Rr.Cx(N, ds, d), x1, {==}, o1), bound_ok(I3, S.Ref.is_closed(x1), N, w, x1, I1, {==}, p1)))),
        {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
      {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_lam(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.lam(its), R.Token.high(5n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.lam(u), u => R.Token.high(5n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its1 => +x1 => +r1 => +p1 => +o1 => sk1 =>
    pop_quan(N, ds, w, l, d, dn, kp, its1, r1, sk1, u => Bk.Book.read.lam(Con{Bk.Item.term{I1}, u}), u => R.Token.high(5n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, u}),
      +I2 => +its => +r2 => sk =>
        tk_made(S.Mk.one(St.st(m), 9, Ss.Qu(I2), x1, 1), Bk.Term.Lam{I2, I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r2, en, sk,
        (%quan_of(I2) : Sl.made(Rr.Cx(N, ds, d), w, m, S.Mk.one(St.st(m), 9, Ss.Qu(I2), x1, 1), Bk.Term.Lam{_, I1}); Sl.mk_one(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), 9n, Ss.Qu(I2), x1, I1, {==}, quan_keep(I2), p1, older(Rr.Cx(N, ds, d), x1, {==}, o1)))),
      {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_app(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.app(its), R.Token.high(6n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.app(u), u => R.Token.high(6n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its1 => +x1 => +r1 => +p1 => +o1 => sk1 =>
    pop_term(N, ds, w, l, d, dn, kp, its1, r1, sk1, u => Bk.Book.read.app(Con{Bk.Item.term{I1}, u}), u => R.Token.high(6n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, u}),
      +I2 => +its2 => +x2 => +r2 => +p2 => +o2 => sk2 =>
      pop_quan(N, ds, w, l, d, dn, kp, its2, r2, sk2, u => Bk.Book.read.app(Con{Bk.Item.term{I1}, Con{Bk.Item.term{I2}, u}}), u => R.Token.high(6n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, Con{x2, u}}),
        +I3 => +its => +r3 => sk =>
          tk_made(S.Mk.app(St.st(m), Ss.Qu(I3), x2, x1), Bk.Term.App{I3, I2, I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r3, en, sk,
        (%quan_of(I3) : Sl.made(Rr.Cx(N, ds, d), w, m, S.Mk.app(St.st(m), Ss.Qu(I3), x2, x1), Bk.Term.App{_, I2, I1}); Sl.mk_app(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), Ss.Qu(I3), x2, x1, I2, I1, quan_keep(I3), p2, p1, older(Rr.Cx(N, ds, d), x2, {==}, o2), older(Rr.Cx(N, ds, d), x1, {==}, o1)))),
        {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
      {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_tup(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.tup(its), R.Token.high(8n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.tup(u), u => R.Token.high(8n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its1 => +x1 => +r1 => +p1 => +o1 => sk1 =>
    pop_term(N, ds, w, l, d, dn, kp, its1, r1, sk1, u => Bk.Book.read.tup(Con{Bk.Item.term{I1}, u}), u => R.Token.high(8n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, u}),
      +I2 => +its2 => +x2 => +r2 => +p2 => +o2 => sk2 =>
      pop_quan(N, ds, w, l, d, dn, kp, its2, r2, sk2, u => Bk.Book.read.tup(Con{Bk.Item.term{I1}, Con{Bk.Item.term{I2}, u}}), u => R.Token.high(8n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, Con{x2, u}}),
        +I3 => +its => +r3 => sk =>
          tk_made(S.Mk.tup(St.st(m), Ss.Qu(I3), x2, x1), Bk.Term.Tup{I3, I2, I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r3, en, sk,
        (%quan_of(I3) : Sl.made(Rr.Cx(N, ds, d), w, m, S.Mk.tup(St.st(m), Ss.Qu(I3), x2, x1), Bk.Term.Tup{_, I2, I1}); Sl.mk_tup(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), Ss.Qu(I3), x2, x1, I2, I1, quan_keep(I3), p2, p1, older(Rr.Cx(N, ds, d), x2, {==}, o2), older(Rr.Cx(N, ds, d), x1, {==}, o1)))),
        {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
      {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_prj(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.prj(its), R.Token.high(9n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.prj(u), u => R.Token.high(9n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its => +x1 => +r1 => +p1 => +o1 => sk =>
      tk_made(S.Mk.one(St.st(m), 10, 0, x1, 0), Bk.Term.Prj{I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r1, en, sk,
        Sl.mk_one(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), 10n, 0, x1, I1, {==}, {==}, p1, older(Rr.Cx(N, ds, d), x1, {==}, o1))),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_eql(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.eql(its), R.Token.high(14n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.eql(u), u => R.Token.high(14n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its1 => +x1 => +r1 => +p1 => +o1 => sk1 =>
    pop_term(N, ds, w, l, d, dn, kp, its1, r1, sk1, u => Bk.Book.read.eql(Con{Bk.Item.term{I1}, u}), u => R.Token.high(14n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, u}),
      +I2 => +its2 => +x2 => +r2 => +p2 => +o2 => sk2 =>
      pop_term(N, ds, w, l, d, dn, kp, its2, r2, sk2, u => Bk.Book.read.eql(Con{Bk.Item.term{I1}, Con{Bk.Item.term{I2}, u}}), u => R.Token.high(14n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, Con{x2, u}}),
        +I3 => +its => +x3 => +r3 => +p3 => +o3 => sk =>
          tk_made(S.Mk.three(St.st(m), 21, x3, x2, x1, 0), Bk.Term.Eql{I3, I2, I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r3, en, sk,
        Sl.mk_three(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), 21n, x3, x2, x1, I3, I2, I1, {==}, p3, p2, p1, older(Rr.Cx(N, ds, d), x3, {==}, o3), older(Rr.Cx(N, ds, d), x2, {==}, o2), older(Rr.Cx(N, ds, d), x1, {==}, o1))),
        {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
      {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})

def t_rwt(+N: Mg.Names, +ds: List<&2, Bk.Def>, -w: Mg.Rows, +m: St.M, +n: Da.NM, +l: Se.Lts, +order: Lf.Leaf<U32>, +count: U32, +d: Nat, +dn: Nat, +kp: Maybe<&2, Kn.Known>, en: Env<N, ds, w, m, n, l, count, d, dn, kp>, its: List<&2, Bk.Item>, -st: List<&2, U32>, sk: Ss.Sk(its, st, N, ds, w, l)) ->
  Tk<Bk.Book.read.rwt(its), R.Token.high(16n, St.st(m), Da.na(n), Ar.arr(U32, order), count, st), d, dn, kp>:
  +en = en
  pop_term(N, ds, w, l, d, dn, kp, its, st, sk, u => Bk.Book.read.rwt(u), u => R.Token.high(16n, St.st(m), Da.na(n), Ar.arr(U32, order), count, u),
    +I1 => +its1 => +x1 => +r1 => +p1 => +o1 => sk1 =>
    pop_term(N, ds, w, l, d, dn, kp, its1, r1, sk1, u => Bk.Book.read.rwt(Con{Bk.Item.term{I1}, u}), u => R.Token.high(16n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, u}),
      +I2 => +its2 => +x2 => +r2 => +p2 => +o2 => sk2 =>
      pop_term(N, ds, w, l, d, dn, kp, its2, r2, sk2, u => Bk.Book.read.rwt(Con{Bk.Item.term{I1}, Con{Bk.Item.term{I2}, u}}), u => R.Token.high(16n, St.st(m), Da.na(n), Ar.arr(U32, order), count, Con{x1, Con{x2, u}}),
        +I3 => +its => +x3 => +r3 => +p3 => +o3 => sk =>
          tk_made(S.Mk.three(St.st(m), 7, x3, x2, x1, 2), Bk.Term.Rwt{I3, I2, I1}, N, ds, w, m, n, l, order, count, d, dn, kp, its, r3, en, sk,
        Sl.mk_three(Rr.Cx(N, ds, d), w, m, ok_en(N, ds, w, m, n, l, count, d, dn, kp, en), 7n, x3, x2, x1, I3, I2, I1, {==}, p3, p2, p1, older(Rr.Cx(N, ds, d), x3, {==}, o3), older(Rr.Cx(N, ds, d), x2, {==}, o2), older(Rr.Cx(N, ds, d), x1, {==}, o1))),
        {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
      {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}),
    {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==}, _ => _ => {==})
