import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/free.bend as Fr
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./store_bits.bend as SB
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval.bend as El
import ./check_base.bend as B
import ./check_cod.bend as Cd

# Types in their weak heads
# =========================

# Rows
# ----

def kind_is(+t: U32, +k: U32, h: {S.Ref.is(t, k) == True{} : Bool}) -> {Mg.Knd(t) == U32.to_nat(k) : Nat}:
  Equal.cong(U32, Nat, x => U32.to_nat(x), S.Ref.kind(t), k, Q.eq.of(S.Ref.kind(t), k, h))

# the state and the row of t, which has two parts
type Row2<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  Row2{
    n: U32, a: U32, b: U32, d: U32, X: Bk.Term, Y: Bk.Term, ev: {S.Row.view(St.st(m), t) == S.View{St.st(m), n, a, b, d} : S.View},
    px: St.Is(c, w, a, X), py: St.Is(c, w, b, Y), ok: {Mg.Row.ab.ok(k, n, a, Y) == True{} : Bool}, eq: {T == Mg.Made2(St.Ctx.N(c), k, n, a, X, Y) : Bk.Term}}

def row2.of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, -k: Nat, v: Mg.View2<St.Ctx.N(c), w, t, k, T>) -> Row2<c, w, m, t, k, T>:
  match v:
    case Mg.View2{+n, +a, +b, +d, +X, +Y, r, px, py, ko, eq}:
      Row2{n, a, b, d, X, Y, St.view_is(c, w, m, ok, t, n, a, b, d, T, r), px, py, ko, eq}

def row2(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), -k: Nat, ek: {Mg.Knd(t) == k : Nat}, f: {Mg.Form(k) == 3n : Nat}) -> Row2<c, w, m, t, k, T>:
  row2.of(c, w, m, ok, t, T, k, (%f : Mg.Viewed(St.Ctx.N(c), w, t, _, k, T); Mg.Is.view(St.Ctx.N(c), w, t, T, p, k, ek)))

# one part
type Row1<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  Row1{
    n: U32, a: U32, b: U32, d: U32, X: Bk.Term, ev: {S.Row.view(St.st(m), t) == S.View{St.st(m), n, a, b, d} : S.View},
    px: St.Is(c, w, a, X), eq: {T == Mg.Made1(St.Ctx.N(c), k, n, a, X) : Bk.Term}}

def row1.of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, -k: Nat, v: Mg.View1<St.Ctx.N(c), w, t, k, T>) -> Row1<c, w, m, t, k, T>:
  match v:
    case Mg.View1{+n, +a, +b, +d, +X, r, px, eq}:
      Row1{n, a, b, d, X, St.view_is(c, w, m, ok, t, n, a, b, d, T, r), px, eq}

def row1(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), -k: Nat, ek: {Mg.Knd(t) == k : Nat}, f: {Mg.Form(k) == 1n : Nat}) -> Row1<c, w, m, t, k, T>:
  row1.of(c, w, m, ok, t, T, k, (%f : Mg.Viewed(St.Ctx.N(c), w, t, _, k, T); Mg.Is.view(St.Ctx.N(c), w, t, T, p, k, ek)))

# the second part alone: a run of successors, a variable with a value
type Row1b<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  Row1b{
    n: U32, a: U32, b: U32, d: U32, X: Bk.Term, ev: {S.Row.view(St.st(m), t) == S.View{St.st(m), n, a, b, d} : S.View},
    px: St.Is(c, w, b, X), ok: {Mg.Row.b.ok(k, a, X) == True{} : Bool}, eq: {T == Mg.Made1(St.Ctx.N(c), k, n, a, X) : Bk.Term}}

def row1b.of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, -k: Nat, v: Mg.View1b<St.Ctx.N(c), w, t, k, T>) -> Row1b<c, w, m, t, k, T>:
  match v:
    case Mg.View1b{+n, +a, +b, +d, +X, r, px, ko, eq}:
      Row1b{n, a, b, d, X, St.view_is(c, w, m, ok, t, n, a, b, d, T, r), px, ko, eq}

def row1b(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), -k: Nat, ek: {Mg.Knd(t) == k : Nat}, f: {Mg.Form(k) == 2n : Nat}) -> Row1b<c, w, m, t, k, T>:
  row1b.of(c, w, m, ok, t, T, k, (%f : Mg.Viewed(St.Ctx.N(c), w, t, _, k, T); Mg.Is.view(St.Ctx.N(c), w, t, T, p, k, ek)))

# a λ-match on a label
type Row2b<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  Row2b{
    n: U32, a: U32, b: U32, d: U32, X: Bk.Term, Y: Bk.Term, ev: {S.Row.view(St.st(m), t) == S.View{St.st(m), n, a, b, d} : S.View},
    px: St.Is(c, w, b, X), py: St.Is(c, w, d, Y), ok: {Mg.Names.has(St.Ctx.N(c), a) == True{} : Bool}, eq: {T == Mg.Made2(St.Ctx.N(c), k, n, a, X, Y) : Bk.Term}}

def row2b.of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, -k: Nat, v: Mg.View2b<St.Ctx.N(c), w, t, k, T>) -> Row2b<c, w, m, t, k, T>:
  match v:
    case Mg.View2b{+n, +a, +b, +d, +X, +Y, r, px, py, ko, eq}:
      Row2b{n, a, b, d, X, Y, St.view_is(c, w, m, ok, t, n, a, b, d, T, r), px, py, ko, eq}

def row2b(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), -k: Nat, ek: {Mg.Knd(t) == k : Nat}, f: {Mg.Form(k) == 4n : Nat}) -> Row2b<c, w, m, t, k, T>:
  row2b.of(c, w, m, ok, t, T, k, (%f : Mg.Viewed(St.Ctx.N(c), w, t, _, k, T); Mg.Is.view(St.Ctx.N(c), w, t, T, p, k, ek)))

# three parts
type Row3<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -t: U32, -k: Nat, -T: Bk.Term> is Data:
  Row3{
    n: U32, a: U32, b: U32, d: U32, X: Bk.Term, Y: Bk.Term, Z: Bk.Term, ev: {S.Row.view(St.st(m), t) == S.View{St.st(m), n, a, b, d} : S.View},
    px: St.Is(c, w, a, X), py: St.Is(c, w, b, Y), pz: St.Is(c, w, d, Z), eq: {T == Mg.Made3(k, X, Y, Z) : Bk.Term}}

def row3.of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, -k: Nat, v: Mg.View3<St.Ctx.N(c), w, t, k, T>) -> Row3<c, w, m, t, k, T>:
  match v:
    case Mg.View3{+n, +a, +b, +d, +X, +Y, +Z, r, px, py, pz, eq}:
      Row3{n, a, b, d, X, Y, Z, St.view_is(c, w, m, ok, t, n, a, b, d, T, r), px, py, pz, eq}

def row3(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), -k: Nat, ek: {Mg.Knd(t) == k : Nat}, f: {Mg.Form(k) == 5n : Nat}) -> Row3<c, w, m, t, k, T>:
  row3.of(c, w, m, ok, t, T, k, (%f : Mg.Viewed(St.Ctx.N(c), w, t, _, k, T); Mg.Is.view(St.Ctx.N(c), w, t, T, p, k, ek)))

# Weak heads
# ----------

def tight_covers(-T: Bk.Term, h: Sl.Tight(T)) -> Su.Covers(T, Nil{}):
  %Equal.sym(Nat, Mg.Term.loose(T), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}
  {==}

def valued_tight(-c: St.Ctx, -w: Mg.Rows, -t: U32, +T: Bk.Term, pt: St.Is(c, w, t, T), h: Sl.Tight(T)) -> B.Valued<c, w, t, Nil{}, T>:
  B.Valued{T, Nil{}, pt, Unit{}, tight_covers(T, h), Sb.subst_nil(T, 0n)}

# r is a type to which R runs
type GotIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Got, -R: Bk.Term> is Data:
  GotIs{
    -w2: Mg.Rows, m2: St.M, t: U32, e: List<&2, U32>, R2: Bk.Term, er: {r == Ch.Got{St.st(m2), t, e} : Ch.Got}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    pv: B.Valued<c, w2, t, e, R2>, so: St.May<m2, MF.Run<St.Ctx.ds(c), R, R2>>}

def got_weak.b(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -R: Bk.Term, -R1: Bk.Term, q: St.May<m1, {R1 == R : Bk.Term}>, -r: S.St & U32, p: St.Ran<c, w1, m1, r, X => Sl.Tight(X), X => MF.Run<St.Ctx.ds(c), R1, X>>) -> GotIs<c, w, m, Ch.Got.of(r), R>:
  match p:
    case St.Ran{w2, +m2, +t, +T, e, ok, +l2, pt, ol, tt, so}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : GotIs<c, w, m, Ch.Got.of(_), R>
      GotIs{w2, m2, t, Nil{}, T, {==}, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), valued_tight(c, w2, t, T, pt, tt),
        B.may_two(m2, {R1 == R : Bk.Term}, MF.Run<St.Ctx.ds(c), R1, T>, MF.Run<St.Ctx.ds(c), R, T>, a => r => (%a : MF.Run<St.Ctx.ds(c), _, T>; r), Sl.may_later(w1, m1, w2, m2, {R1 == R : Bk.Term}, l2, q), so)}

def weak_next(s: S.St, -t: U32) -> {E.Weak.of(s, t) == Ch.Weak.next((s, t)) : S.St & U32}:
  {==}

def got_weak(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), ba: Sl.Base<c>, -R: Bk.Term, -r: S.St & U32, p: St.Ran<c, w, m, r, X => Sl.Tight(X), X => {X == R : Bk.Term}>) -> GotIs<c, w, m, Ch.Got.of(Ch.Weak.next(r)), R>:
  match p:
    case St.Ran{w2, +m2, +t, +T, e, +ok, la, pt, ol, tt, so}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : GotIs<c, w, m, Ch.Got.of(Ch.Weak.next(_)), R>
      %weak_next(St.st(m2), t) : GotIs<c, w, m, Ch.Got.of(_), R>
      got_weak.b(c, w, m, w2, m2, la, R, T, so, E.Weak.of(St.st(m2), t), El.weak(c, w2, m2, ok, hc, ba, t, T, pt, tt))

def inst_valued(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), +t: U32, +e: List<&2, U32>, +R: Bk.Term, p: B.Valued<c, w, t, e, R>) -> St.Ran<c, w, m, E.Inst.of(St.st(m), t, e), X => Sl.Tight(X), X => {X == R : Bk.Term}>:
  match p:
    case B.Valued{+T, +es, pt, pe, cv, eT}:
      %Equal.sym(Bk.Term, R, Ev.Term.subst(T, es, 0n), eT) : St.Ran<c, w, m, E.Inst.of(St.st(m), t, e), X => Sl.Tight(X), X => {X == _ : Bk.Term}>
      Su.inst(c, w, m, ok, hc, t, e, T, es, pt, pe, cv)

def got_go(way: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), ba: Sl.Base<c>, +t: U32, +e: List<&2, U32>, +R: Bk.Term, p: B.Valued<c, w, t, e, R>) -> GotIs<c, w, m, Ch.Got.go(way, St.st(m), t, e), R>:
  match way:
    case 0n:
      GotIs{w, m, t, e, R, {==}, ok, Sl.later_refl(w, m), p, St.May.yes{MF.Run.refl{{==}}}}
    case 1n+_:
      got_weak(c, w, m, hc, ba, R, E.Inst.of(St.st(m), t, e), inst_valued(c, w, m, ok, hc, t, e, R, p))

def got_type(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), ba: Sl.Base<c>, +t: U32, +e: List<&2, U32>, +R: Bk.Term, p: B.Valued<c, w, t, e, R>) -> GotIs<c, w, m, Ch.Got.type(St.st(m), t, e), R>:
  got_go(Bool.pick(Nat, Ch.Kind.is_type(S.Ref.kind(t)), 0n, 1n), c, w, m, ok, hc, ba, t, e, R, p)

# The parts of a ∀, of a Σ and of an equation
# -------------------------------------------

def quan_is.at(b0: Bool, b1: Bool) -> B.IsQuan(SB.W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{})):
  match b0 b1:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def quan_is.go(+q: U32, s: SB.Shape2<q>) -> B.IsQuan(q):
  match s:
    case SB.Shape2{+b0, +b1, +e}:
      %Equal.sym(U32, q, SB.W(b0, b1, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), e) : B.IsQuan(_)
      quan_is.at(b0, b1)

# the quantity of a row
def quan_is(+n: U32) -> B.IsQuan(S.Quan.of(n)):
  quan_is.go(S.Quan.of(n), SB.shape2(S.Quan.of(n), SB.mquan_fits(n), SB.bits(S.Quan.of(n))))

def quan_same(+n: U32) -> {Mg.Quan.of(S.Quan.of(n)) == Mg.Quan.of(n) : Bk.Quan}:
  Equal.cong(U32, Bk.Quan, x => Mg.Quan.up(U32.to_nat(x)), S.Quan.of(S.Quan.of(n)), S.Quan.of(n), quan_is(n))

# the parts of a binder {A, C} that needs no index beside es
def bind_a(+A: Bk.Term, +C: Bk.Term, +n: Nat, h: {Nat.is_le(Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(C), 1n)), n) == True{} : Bool}) -> {Nat.is_le(Mg.Term.loose(A), n) == True{} : Bool}:
  Fr.most_l(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(C), 1n), n, h)

def bind_b(+A: Bk.Term, +C: Bk.Term, +n: Nat, h: {Nat.is_le(Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(C), 1n)), n) == True{} : Bool}) -> {Nat.is_le(Mg.Term.loose(C), 1n+n) == True{} : Bool}:
  Fr.under(1n, Mg.Term.loose(C), n, Fr.most_r(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(C), 1n), n, h))

def run_trans(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -d: Bk.Term, r: MF.Run<ds, a, b>, s: MF.Run<ds, b, d>) -> MF.Run<ds, a, d>:
  match r:
    case MF.Run.refl{e}:
      %Equal.sym(Bk.Term, a, b, e) : MF.Run<ds, _, d>
      s
    case MF.Run.step{+m, p, rest}:
      MF.Run.step{m, p, run_trans(ds, m, b, d, rest, s)}

def run_next(-ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, -a: Bk.Term, -b: Bk.Term, -d: Bk.Term, r: St.May<m, MF.Run<ds, a, b>>, s: St.May<m2, MF.Run<ds, b, d>>) -> St.May<m2, MF.Run<ds, a, d>>:
  B.may_two(m2, MF.Run<ds, a, b>, MF.Run<ds, b, d>, MF.Run<ds, a, d>, r => s => run_trans(ds, a, b, d, r, s), Sl.may_later(w, m, w2, m2, MF.Run<ds, a, b>, la, r), s)

# r is a ∀ to which R runs, or it has the quantity 4
type FunGot<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Fun, -R: Bk.Term> is Data:
  FunGot.no{-w2: Mg.Rows, m2: St.M, d: U32, e: List<&2, U32>, k: Ch.Cod, D: Bk.Term, er: {r == Ch.Fun{St.st(m2), 4, d, e, k} : Ch.Fun}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, pd: B.Valued<c, w2, d, e, D>}
  FunGot.yes{
    -w2: Mg.Rows, m2: St.M, q: U32, d: U32, e: List<&2, U32>, k: Ch.Cod, D: Bk.Term, K0: Bk.Term, er: {r == Ch.Fun{St.st(m2), q, d, e, k} : Ch.Fun},
    ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, hq: B.IsQuan(q), pd: B.Valued<c, w2, d, e, D>, pk: B.CodIs(c, w2, k, K0),
    so: St.May<m2, MF.Run<St.Ctx.ds(c), R, Bk.Term.All{Mg.Quan.of(q), D, K0}>>}

def fun_row(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, -R: Bk.Term, +T: Bk.Term, +es: List<&2, Bk.Term>, +pe: Su.Env(c, w, e, es),
  +cv: Su.Covers(T, es), eT: {R == Ev.Term.subst(T, es, 0n) : Bk.Term}, r: Row2<c, w, m, t, 17n, T>
) -> FunGot<c, w, m, Ch.Fun.view(S.Row.view(St.st(m), t), e), R>:
  match r:
    case Row2{+n, +a, +b, +d, +X, +Y, ev, px, py, ko, +eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : FunGot<c, w, m, Ch.Fun.view(_, e), R>
      FunGot.yes{w, m, S.Quan.of(n), a, e, Ch.Cod.at{S.Mask.named(n), b, e}, Ev.Term.subst(X, es, 0n), Ev.Term.subst(Y, es, 1n), {==}, ok, Sl.later_refl(w, m),
        quan_is(n), B.Valued{X, es, px, pe, bind_a(X, Y, List.length(&2, Bk.Term, es), (%eq : Su.Covers(_, es); cv)), {==}},
        B.AtIs{Y, es, py, pe, bind_b(X, Y, List.length(&2, Bk.Term, es), (%eq : Su.Covers(_, es); cv)), ko, {==}},
        St.May.yes{
          %Equal.sym(Bk.Quan, Mg.Quan.of(S.Quan.of(n)), Mg.Quan.of(n), quan_same(n)) : MF.Run<St.Ctx.ds(c), R, Bk.Term.All{_, Ev.Term.subst(X, es, 0n), Ev.Term.subst(Y, es, 1n)}>
          MF.Run.refl{(%eq : {R == Ev.Term.subst(_, es, 0n) : Bk.Term}; eT)}}}

def fun_if(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, eb: {S.Ref.is(t, 17) == b : Bool}, +e: List<&2, U32>, +R: Bk.Term, p: B.Valued<c, w, t, e, R>
) -> FunGot<c, w, m, Ch.Fun.if(b, St.st(m), t, e), R>:
  match b p:
    case True{} B.Valued{+T, +es, pt, pe, cv, eT}:
      fun_row(c, w, m, ok, t, e, R, T, es, pe, cv, eT, row2(c, w, m, ok, t, T, pt, 17n, kind_is(t, 17, eb), {==}))
    case False{} _:
      FunGot.no{w, m, S.RFL(), Nil{}, Ch.Cod.at{False{}, S.RFL(), Nil{}}, Bk.Term.Rfl{}, {==}, ok, Sl.later_refl(w, m), valued_tight(c, w, S.RFL(), Bk.Term.Rfl{}, Sl.is_rfl(c, w), {==})}

def fun_next(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -r: Ch.Fun, -R: Bk.Term, -R1: Bk.Term, q: St.May<m1, MF.Run<St.Ctx.ds(c), R, R1>>,
  p: FunGot<c, w1, m1, r, R1>
) -> FunGot<c, w, m, r, R>:
  match p:
    case FunGot.no{w2, +m2, d, e, k, D, er, ok, l2, pd}:
      FunGot.no{w2, m2, d, e, k, D, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), pd}
    case FunGot.yes{w2, +m2, +q0, +d, +e, +k, +D, +K0, er, ok, +l2, hq, pd, pk, so}:
      FunGot.yes{w2, m2, q0, d, e, k, D, K0, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), hq, pd, pk,
        run_next(St.Ctx.ds(c), w1, m1, w2, m2, l2, R, R1, Bk.Term.All{Mg.Quan.of(q0), D, K0}, q, so)}

def fun_got(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Got, -R: Bk.Term, p: GotIs<c, w, m, r, R>) -> FunGot<c, w, m, Ch.Fun.got(r), R>:
  match p:
    case GotIs{w2, +m2, +t, +e, +R2, er, +ok, la, pv, so}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m2), t, e}, er) : FunGot<c, w, m, Ch.Fun.got(_), R>
      fun_next(c, w, m, w2, m2, la, Ch.Fun.if(S.Ref.is(t, 17), St.st(m2), t, e), R, R2, so, fun_if(S.Ref.is(t, 17), c, w2, m2, ok, t, {==}, e, R2, pv))

# the type y as a ∀
def fun_of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), ba: Sl.Base<c>, y: Ch.Ex, +Y: Bk.Term, p: B.ExIs(c, w, y, Y)) -> FunGot<c, w, m, Ch.Fun.of(St.st(m), y), Y>:
  match y p:
    case Ch.Ex.ty{+t, +e} p:
      fun_got(c, w, m, Ch.Got.type(St.st(m), t, e), Y, got_type(c, w, m, ok, hc, ba, t, e, Y, p))
    case Ch.Ex.fun{+q, +d, +e, +k} B.FunIs{+D, +K0, hq, pd, pk, eY}:
      FunGot.yes{w, m, q, d, e, k, D, K0, {==}, ok, Sl.later_refl(w, m), hq, pd, pk, St.May.yes{MF.Run.refl{eY}}}

# r is a Σ to which R runs, or it has the quantity 4
type SigGot<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Sig, -R: Bk.Term> is Data:
  SigGot.no{-w2: Mg.Rows, m2: St.M, named: Bool, d: U32, p: U32, e: List<&2, U32>, er: {r == Ch.Sig{St.st(m2), 4, named, d, p, e} : Ch.Sig}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>}
  SigGot.yes{
    -w2: Mg.Rows, m2: St.M, q: U32, named: Bool, d: U32, p: U32, e: List<&2, U32>, D: Bk.Term, K0: Bk.Term, er: {r == Ch.Sig{St.st(m2), q, named, d, p, e} : Ch.Sig},
    ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, hq: B.IsQuan(q), pd: B.Valued<c, w2, d, e, D>, pk: B.AtIs<c, w2, named, p, e, K0>,
    so: St.May<m2, MF.Run<St.Ctx.ds(c), R, Bk.Term.Sig{Mg.Quan.of(q), D, K0}>>}

def sig_row(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, -R: Bk.Term, +T: Bk.Term, +es: List<&2, Bk.Term>, +pe: Su.Env(c, w, e, es),
  +cv: Su.Covers(T, es), eT: {R == Ev.Term.subst(T, es, 0n) : Bk.Term}, r: Row2<c, w, m, t, 18n, T>
) -> SigGot<c, w, m, Ch.Sig.view(S.Row.view(St.st(m), t), e), R>:
  match r:
    case Row2{+n, +a, +b, +d, +X, +Y, ev, px, py, ko, +eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : SigGot<c, w, m, Ch.Sig.view(_, e), R>
      SigGot.yes{w, m, S.Quan.of(n), S.Mask.named(n), a, b, e, Ev.Term.subst(X, es, 0n), Ev.Term.subst(Y, es, 1n), {==}, ok, Sl.later_refl(w, m),
        quan_is(n), B.Valued{X, es, px, pe, bind_a(X, Y, List.length(&2, Bk.Term, es), (%eq : Su.Covers(_, es); cv)), {==}},
        B.AtIs{Y, es, py, pe, bind_b(X, Y, List.length(&2, Bk.Term, es), (%eq : Su.Covers(_, es); cv)), ko, {==}},
        St.May.yes{
          %Equal.sym(Bk.Quan, Mg.Quan.of(S.Quan.of(n)), Mg.Quan.of(n), quan_same(n)) : MF.Run<St.Ctx.ds(c), R, Bk.Term.Sig{_, Ev.Term.subst(X, es, 0n), Ev.Term.subst(Y, es, 1n)}>
          MF.Run.refl{(%eq : {R == Ev.Term.subst(_, es, 0n) : Bk.Term}; eT)}}}

def sig_if(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, eb: {S.Ref.is(t, 18) == b : Bool}, +e: List<&2, U32>, +R: Bk.Term, p: B.Valued<c, w, t, e, R>
) -> SigGot<c, w, m, Ch.Sig.if(b, St.st(m), t, e), R>:
  match b p:
    case True{} B.Valued{+T, +es, pt, pe, cv, eT}:
      sig_row(c, w, m, ok, t, e, R, T, es, pe, cv, eT, row2(c, w, m, ok, t, T, pt, 18n, kind_is(t, 18, eb), {==}))
    case False{} _:
      SigGot.no{w, m, False{}, S.RFL(), S.RFL(), Nil{}, {==}, ok, Sl.later_refl(w, m)}

def sig_next(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -r: Ch.Sig, -R: Bk.Term, -R1: Bk.Term, q: St.May<m1, MF.Run<St.Ctx.ds(c), R, R1>>,
  p: SigGot<c, w1, m1, r, R1>
) -> SigGot<c, w, m, r, R>:
  match p:
    case SigGot.no{w2, +m2, nm, d, k, e, er, ok, l2}:
      SigGot.no{w2, m2, nm, d, k, e, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2)}
    case SigGot.yes{w2, +m2, +q0, +nm, +d, +k, +e, +D, +K0, er, ok, +l2, hq, pd, pk, so}:
      SigGot.yes{w2, m2, q0, nm, d, k, e, D, K0, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), hq, pd, pk,
        run_next(St.Ctx.ds(c), w1, m1, w2, m2, l2, R, R1, Bk.Term.Sig{Mg.Quan.of(q0), D, K0}, q, so)}

def sig_got(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Got, -R: Bk.Term, p: GotIs<c, w, m, r, R>) -> SigGot<c, w, m, Ch.Sig.of(r), R>:
  match p:
    case GotIs{w2, +m2, +t, +e, +R2, er, +ok, la, pv, so}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m2), t, e}, er) : SigGot<c, w, m, Ch.Sig.of(_), R>
      sig_next(c, w, m, w2, m2, la, Ch.Sig.if(S.Ref.is(t, 18), St.st(m2), t, e), R, R2, so, sig_if(S.Ref.is(t, 18), c, w2, m2, ok, t, {==}, e, R2, pv))
