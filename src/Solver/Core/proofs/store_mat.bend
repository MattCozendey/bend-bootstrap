import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_mk.bend as Mk
import ./store_loose.bend as Lo
import ./store_two.bend as Tw
import ./rows_bits.bend as Ro
import ./rows_base.bend as Row
import ./store_labels.bend as Sstore_

# A λ-match, and the value of a variable
# ======================================

# Small numbers
# -------------
# the number of a name has 24 bits
def name_len(-N: Mg.Names, n: Tw.Names<N>, +j: U32, h: K.Yes(Mg.Names.has(N, j)), +dn: Nat, fn: K.Yes(Nat.is_le(dn, 24n)), ln: K.Yes(Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(dn)))) -> K.Yes(B.Fits(24n, j)):
  match n:
    case Tw.Names{+M, +e}:
      B.fits_nat(24n, j, K.lt.le.lt(U32.to_nat(j), P.Pow(dn), P.Pow(24n),
        K.lt.le.lt(U32.to_nat(j), List.length(&2, Mg.Name, M), P.Pow(dn),
          K.and.r(Bool.not(U32.is_zero(j)), Nat.is_lt(U32.to_nat(j), List.length(&2, Mg.Name, M)), (%Equal.sym(Mg.Names, M, N, e) : K.Yes(Mg.Names.has(_, j)); h)),
          (%Equal.sym(Mg.Names, M, N, e) : K.Yes(Nat.is_le(List.length(&2, Mg.Name, _), P.Pow(dn))); ln)),
        Kp.pow_le(dn, 24n, fn)))

def name_fits(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +ok: St.Ok<c, w, m>, +j: U32, h: St.Yes.has(c, j)) -> K.Yes(B.Fits(24n, j)):
  match ok:
    case St.Ok{no, _, _, _, _, _, _, _, _, _, _, _, _, _, St.WorldOk{_, +dn, _, fn, ln, _, _, _}}:
      name_len(St.Ctx.N(c), Tw.names(c, w, m, ok), j, h, dn, fn, ln)

# a part that is a small number, and no term

def old_small(+j: U32, +b: U32, -d: Bool, h: K.No(Mg.Ref.is_new(j)), g: K.Yes(Bool.or(Mg.Ref.is_new(b), d))) -> K.Yes(Bool.or(Mg.Ref.is_new(U32.or(j, b)), d)):
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(j, b)), Mg.or.is_new(j, b), Row.new_or(j, b)) : K.Yes(Bool.or(_, d))
  %Equal.sym(Bool, Mg.Ref.is_new(j), False{}, h) : K.Yes(Bool.or(Bool.or(_, Mg.Ref.is_new(b)), d))
  g

def flt(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +A: Bk.Term, +nl: K.No(Mg.Ref.is_new(l)),
  pa: St.Is(c, w, a, A), +ta: {Mg.Term.loose(A) == 0n : Nat}, ba: K.Yes(Mg.Term.below(A, U32.to_nat(l))), oa: St.Older(c, a), na: Tw.Old(a, A)
) -> Tw.Done<c, w, m, S.Mk(St.st(m), 4, 0, l, a, 0, 0), A>:
  +kn = Mk.knows(c, w, m, ok)
  {\{Tw.Built.dead: w2 => m2 => e => ok2 => la => ol => el => Tw.Done.dead{w2, m2, e, ok2, la, ol, el}; \{Tw.Built.yes: w2 => +m2 => +t => e => ok2 => +la => ol => \{Tw.Row: +mm => +ek => _ => _ => r2 => Tw.Done.yes{w2, m2, t, e, ok2, la, ol, Mg.Is.b{mm, l, a, 0, A, (%Equal.sym(Nat, Mg.Knd(t), 4n, ek) : {Mg.Form(_) == 2n : Nat}; {==}), r2, Tw.up(c, w, m, w2, m2, la, a, A, pa), (%Equal.sym(Nat, Mg.Knd(t), 4n, ek) : K.Yes(Mg.Row.b.ok(_, l, A)); (%Equal.sym(Nat, Mg.Term.loose(A), 0n, ta) : K.Yes(Bool.and(Nat.is_eq(_, 0n), Mg.Term.below(A, U32.to_nat(l)))); ba)), (%Equal.sym(Nat, Mg.Knd(t), 4n, ek) : {A == Mg.Made1(St.Ctx.N(c), _, mm, l, A) : Bk.Term}; {==})}}; \{}}; \{}}} : @g2: Tw.Built<c, w, m, S.Mk(St.st(m), U.U(4n), 0, l, a, 0, 0), 0, 4n, l, a, 0, A> -> Tw.Done<c, w, m, S.Mk(St.st(m), U.U(4n), 0, l, a, 0, 0), A>}(Tw.build(c, w, m, ok, 4n, 0, l, a, 0, 0, A, {==}, Tw.kind_ok(4n, {==}), Equal.sym(Nat, Mg.Term.loose(A), 0n, ta), {==}, Tw.older_or(l, U32.or(a, 0), St.Ctx.checks(c), Sstore_.older_small(c, l, kn, nl), Tw.older_or(a, 0, St.Ctx.checks(c), oa, Tw.older_zero(c, kn))), old_small(l, U32.or(a, 0), Mg.Term.below(A, 0n), nl, Tw.old_right(a, Mg.Term.below(A, 0n), na))))
