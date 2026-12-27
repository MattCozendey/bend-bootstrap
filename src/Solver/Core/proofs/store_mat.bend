import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_mk.bend as Mk
import ./store_loose.bend as Lo
import ./store_two.bend as Tw
import ./store_is.bend as Si

# A λ-match, and the value of a variable
# ======================================

# Small numbers
# -------------

def small_new(-j: U32, s: B.Shape24<j>) -> {Mg.Ref.is_new(j) == False{} : Bool}:
  match s:
    case B.Shape24{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, e}:
      %Equal.sym(U32, j, B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), e) : {Mg.Ref.is_new(_) == False{} : Bool}
      B.is_top(B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}))

def fits_new(+j: U32, h: {B.Fits(24n, j) == True{} : Bool}) -> {Mg.Ref.is_new(j) == False{} : Bool}:
  small_new(j, B.shape24(j, h, B.bits(j)))

# the number of a name has 24 bits
def name_len(-N: Mg.Names, n: Tw.Names<N>, +j: U32, h: {Mg.Names.has(N, j) == True{} : Bool}, +dn: Nat, fn: {Nat.is_le(dn, 24n) == True{} : Bool}, ln: {Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(dn)) == True{} : Bool}) -> {B.Fits(24n, j) == True{} : Bool}:
  match n:
    case Tw.Names{+M, +e}:
      B.fits_nat(24n, j, K.lt.le.lt(U32.to_nat(j), P.Pow(dn), P.Pow(24n),
        K.lt.le.lt(U32.to_nat(j), List.length(&2, Mg.Name, M), P.Pow(dn),
          Mk.and_r(Bool.not(U32.is_zero(j)), Nat.is_lt(U32.to_nat(j), List.length(&2, Mg.Name, M)), (%Equal.sym(Mg.Names, M, N, e) : {Mg.Names.has(_, j) == True{} : Bool}; h)),
          (%Equal.sym(Mg.Names, M, N, e) : {Nat.is_le(List.length(&2, Mg.Name, _), P.Pow(dn)) == True{} : Bool}; ln)),
        Kp.pow_le(dn, 24n, fn)))

def name_fits(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +ok: St.Ok<c, w, m>, +j: U32, h: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}) -> {B.Fits(24n, j) == True{} : Bool}:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, St.WorldOk{hb, +dn, fd, fn, ln, de, sa, so}}:
      name_len(St.Ctx.N(c), Tw.names(c, w, m, ok), j, h, dn, fn, ln)

# a part that is a small number, and no term
def older_small(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>, +j: U32, h: {Mg.Ref.is_new(j) == False{} : Bool}) -> St.Older(c, j):
  match kn:
    case Mk.Knows{x, e}:
      %Equal.sym(Bool, Mg.Ref.is_new(j), False{}, h) : {Bool.or(St.Ctx.checks(c), Bool.not(_)) == True{} : Bool}
      %e : {Bool.or(_, True{}) == True{} : Bool}
      Mk.or_true(x)

def old_small(+j: U32, +b: U32, -d: Bool, h: {Mg.Ref.is_new(j) == False{} : Bool}, g: {Bool.or(Mg.Ref.is_new(b), d) == True{} : Bool}) -> {Bool.or(Mg.Ref.is_new(U32.or(j, b)), d) == True{} : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(j, b)), Bool.or(Mg.Ref.is_new(j), Mg.Ref.is_new(b)), Tw.new_or(j, b)) : {Bool.or(_, d) == True{} : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(j), False{}, h) : {Bool.or(Bool.or(_, Mg.Ref.is_new(b)), d) == True{} : Bool}
  g

# A λ-match
# ---------

def mat_done(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +j: U32, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool},
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), g: Tw.Built<c, w, m, r, 0, 11n, j, a, b, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), j), A, D}>
) -> Tw.Done<c, w, m, r, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), j), A, D}>:
  match g:
    case Tw.Built.dead{w2, m2, e, ok, la, ol, el}:
      Tw.Done.dead{w2, m2, e, ok, la, ol, el}
    case Tw.Built.yes{w2, +m2, +t, e, ok, +la, ol, Tw.Row{+mm, +ek, eq, en, r}}:
      Tw.Done.yes{w2, m2, t, e, ok, la, ol,
        Mg.Is.bc{mm, j, a, b, A, D, (%Equal.sym(Nat, Mg.Knd(t), 11n, ek) : {Mg.Form(_) == 4n : Nat}; {==}), r,
          Tw.up(c, w, m, w2, m2, la, a, A, pa), Tw.up(c, w, m, w2, m2, la, b, D, pb), hj,
          (%Equal.sym(Nat, Mg.Knd(t), 11n, ek) : {Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), j), A, D} == Mg.Made2(St.Ctx.N(c), _, mm, j, A, D) : Bk.Term}; {==})}}

def mat_at(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +j: U32, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, +nj: {Mg.Ref.is_new(j) == False{} : Bool},
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), oa: St.Older(c, a), ob: St.Older(c, b), na: Tw.Old(a, A), nb: Tw.Old(b, D),
  -r: S.St & U32, l: Lo.Loosed<m, r, Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(D), 0n))>
) -> Tw.Done<c, w, m, S.Mk.mat.at(r, j, a, b), Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), j), A, D}>:
  match l:
    case Lo.Loosed{+l, e, nl, fl}:
      %Equal.sym(S.St & U32, r, (St.st(m), l), e) : Tw.Done<c, w, m, S.Mk.mat.at(_, j, a, b), Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), j), A, D}>
      mat_done(c, w, m, S.Mk(St.st(m), U.U(11n), 0, j, a, b, l), j, a, b, A, D, hj, pa, pb,
        Tw.build(c, w, m, ok, 11n, 0, j, a, b, l, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), j), A, D}, {==}, Tw.kind_ok(11n, {==}),
          (%K.sub.zero(Mg.Term.loose(D)) : {U32.to_nat(l) == Mg.Most(Mg.Term.loose(A), _) : Nat}; nl),
          fl, Tw.older_or(j, U32.or(a, b), St.Ctx.checks(c), older_small(c, Mk.knows(c, w, m, ok), j, nj), Tw.older_or(a, b, St.Ctx.checks(c), oa, ob)),
          old_small(j, U32.or(a, b), Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(D, 0n)), nj, Tw.old_or(a, b, Mg.Term.below(A, 0n), Mg.Term.below(D, 0n), na, nb))))

def mat(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +j: U32, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, +hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool},
  +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, D), oa: St.Older(c, a), ob: St.Older(c, b), na: Tw.Old(a, A), nb: Tw.Old(b, D)
) -> Tw.Done<c, w, m, S.Mk.mat(St.st(m), j, a, b), Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), j), A, D}>:
  mat_at(c, w, m, ok, j, a, b, A, D, hj, fits_new(j, name_fits(c, w, m, ok, j, hj)), pa, pb, oa, ob, na, nb, S.Loose.pair(St.st(m), a, b, U.U(0n)),
    Lo.pair(m, a, b, 0n, {==}, Mg.Term.loose(A), Mg.Term.loose(D), Lo.weigh(c, w, m, ok, a, A, pa), Lo.weigh(c, w, m, ok, b, D, pb)))

# The value of a variable
# -----------------------

def flt_done(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +l: U32, +a: U32, +A: Bk.Term, ha: {Mg.Row.b.ok(4n, l, A) == True{} : Bool},
  pa: St.Is(c, w, a, A), g: Tw.Built<c, w, m, r, 0, 4n, l, a, 0, A>
) -> Tw.Done<c, w, m, r, A>:
  match g:
    case Tw.Built.dead{w2, m2, e, ok, la, ol, el}:
      Tw.Done.dead{w2, m2, e, ok, la, ol, el}
    case Tw.Built.yes{w2, +m2, +t, e, ok, +la, ol, Tw.Row{+mm, +ek, eq, en, r}}:
      Tw.Done.yes{w2, m2, t, e, ok, la, ol,
        Mg.Is.b{mm, l, a, 0, A, (%Equal.sym(Nat, Mg.Knd(t), 4n, ek) : {Mg.Form(_) == 2n : Nat}; {==}), r, Tw.up(c, w, m, w2, m2, la, a, A, pa),
          (%Equal.sym(Nat, Mg.Knd(t), 4n, ek) : {Mg.Row.b.ok(_, l, A) == True{} : Bool}; ha),
          (%Equal.sym(Nat, Mg.Knd(t), 4n, ek) : {A == Mg.Made1(St.Ctx.N(c), _, mm, l, A) : Bk.Term}; {==})}}

def flt_ok(+l: U32, -A: Bk.Term, ta: {Mg.Term.loose(A) == 0n : Nat}, ba: {Mg.Term.below(A, U32.to_nat(l)) == True{} : Bool}) -> {Mg.Row.b.ok(4n, l, A) == True{} : Bool}:
  %Equal.sym(Nat, Mg.Term.loose(A), 0n, ta) : {Bool.and(Nat.is_eq(_, 0n), Mg.Term.below(A, U32.to_nat(l))) == True{} : Bool}
  ba

def flt(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +A: Bk.Term, +nl: {Mg.Ref.is_new(l) == False{} : Bool},
  pa: St.Is(c, w, a, A), +ta: {Mg.Term.loose(A) == 0n : Nat}, ba: {Mg.Term.below(A, U32.to_nat(l)) == True{} : Bool}, oa: St.Older(c, a), na: Tw.Old(a, A)
) -> Tw.Done<c, w, m, S.Mk(St.st(m), 4, 0, l, a, 0, 0), A>:
  +kn = Mk.knows(c, w, m, ok)
  flt_done(c, w, m, S.Mk(St.st(m), U.U(4n), 0, l, a, 0, 0), l, a, A, flt_ok(l, A, ta, ba), pa,
    Tw.build(c, w, m, ok, 4n, 0, l, a, 0, 0, A, {==}, Tw.kind_ok(4n, {==}), Equal.sym(Nat, Mg.Term.loose(A), 0n, ta), {==},
      Tw.older_or(l, U32.or(a, 0), St.Ctx.checks(c), older_small(c, kn, l, nl), Tw.older_or(a, 0, St.Ctx.checks(c), oa, Tw.older_zero(c, kn))),
      old_small(l, U32.or(a, 0), Mg.Term.below(A, 0n), nl, Tw.old_right(a, Mg.Term.below(A, 0n), na))))
