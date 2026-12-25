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
import ./store_keep.bend as Kp
import ./store_rows.bend as R
import ./store_chain.bend as Ch

import ./store_fill.bend as Fi

import ./store_grow.bend as Gr

import ./store_mk.bend as Mk
import ./store_is.bend as Si

import ./store_raw.bend as Rw
import ./store_loose.bend as Lo
import ./store_two.bend as Tw

# The other terms that are made
# =============================

# Below 2^31
# ----------

def Top(n: Nat) -> Word(1n+n):
  match n:
    case 0n:
      WCon{True{}, WNil{}}
    case 1n+p:
      WCon{False{}, Top(p)}

def top_lt.fin(c: Cmp, b: Bool) -> {Cmp.is_lt(Word.cmp.fin(b, False{}, c)) == Cmp.is_lt(c) : Bool}:
  match c b:
    case LT{} _:
      {==}
    case GT{} _:
      {==}
    case EQ{} True{}:
      {==}
    case EQ{} False{}:
      {==}

def top_zero.fin(c: Cmp, b: Bool) -> {Cmp.is_eq(Word.cmp.fin(Bool.and(b, False{}), False{}, c)) == Cmp.is_eq(c) : Bool}:
  match c b:
    case LT{} _:
      {==}
    case GT{} _:
      {==}
    case EQ{} True{}:
      {==}
    case EQ{} False{}:
      {==}

def top_lt(n: Nat, a: Word(1n+n)) -> {Cmp.is_lt(Word.cmp(1n+n, a, Top(n))) == Cmp.is_eq(Word.cmp(1n+n, Word.and(1n+n, a, Top(n)), Word.zero(1n+n))) : Bool}:
  match n:
    case 0n:
      match a:
        case WCon{b, t}:
          match b:
            case True{}:
              {==}
            case False{}:
              {==}
    case 1n++p:
      match a:
        case WCon{+b, +t}:
          +z = Word.cmp(1n+p, Word.and(1n+p, t, Top(p)), Word.zero(1n+p))
          +l = Word.cmp(1n+p, t, Top(p))
          %Equal.sym(Bool, Cmp.is_lt(Word.cmp.fin(b, False{}, l)), Cmp.is_lt(l), top_lt.fin(l, b)) : {_ == Cmp.is_eq(Word.cmp.fin(Bool.and(b, False{}), False{}, z)) : Bool}
          %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(Bool.and(b, False{}), False{}, z)), Cmp.is_eq(z), top_zero.fin(z, b)) : {Cmp.is_lt(l) == _ : Bool}
          top_lt(p, t)

# below 2^31 or with bit 31
def old_lt(t: U32) -> {U32.is_lt(t, 2147483648) == Bool.not(Mg.Ref.is_new(t)) : Bool}:
  match t:
    case U32{+w}:
      %Equal.sym(Bool, Bool.not(Bool.not(U32.is_zero(U32.and(U32{w}, 2147483648)))), U32.is_zero(U32.and(U32{w}, 2147483648)), U.not.not(U32.is_zero(U32.and(U32{w}, 2147483648)))) : {U32.is_lt(U32{w}, 2147483648) == _ : Bool}
      top_lt(31n, w)

def old_not(+t: U32, h: {U32.is_lt(t, 2147483648) == True{} : Bool}) -> {Bool.not(Mg.Ref.is_new(t)) == True{} : Bool}:
  %old_lt(t) : {_ == True{} : Bool}
  h

# One part
# --------

def one_done(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +q: U32, +k: Nat, +a: U32, +A: Bk.Term, +f: {Mg.Form(k) == 1n : Nat},
  pa: St.Is(c, w, a, A), g: Tw.Built<c, w, m, r, q, k, a, 0, 0, Mg.Made1(St.Ctx.N(c), k, q, a, A)>
) -> Tw.Done<c, w, m, r, Mg.Made1(St.Ctx.N(c), k, q, a, A)>:
  match g:
    case Tw.Built.dead{w2, m2, e, ok, la, ol, el}:
      Tw.Done.dead{w2, m2, e, ok, la, ol, el}
    case Tw.Built.yes{w2, +m2, +t, e, ok, +la, ol, Tw.Row{+mm, +ek, eq, en, r}}:
      Tw.Done.yes{w2, m2, t, e, ok, la, ol,
        Mg.Is.a{mm, a, 0, 0, A, (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Form(_) == 1n : Nat}; f), r, Tw.up(c, w, m, w2, m2, la, a, A, pa),
          (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Made1(St.Ctx.N(c), k, q, a, A) == Mg.Made1(St.Ctx.N(c), _, mm, a, A) : Bk.Term}; Tw.quan_one(k, St.Ctx.N(c), mm, q, a, A, eq, f))}}

def one_at(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +A: Bk.Term, +f: {Mg.Form(k) == 1n : Nat}, hq: {S.Mask.keep(q) == q : U32},
  pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A), -r: S.St & U32, l: Lo.Loosed<m, r, Mg.Term.loose(A)>
) -> Tw.Done<c, w, m, S.Mk.one.at(r, U.U(k), q, a, U.U(Mg.Dep(k))), Mg.Made1(St.Ctx.N(c), k, q, a, A)>:
  match l:
    case Lo.Loosed{+l, e, nl, +fl}:
      %Equal.sym(S.St & U32, r, (St.st(m), l), e) : Tw.Done<c, w, m, S.Mk.one.at(_, U.U(k), q, a, U.U(Mg.Dep(k))), Mg.Made1(St.Ctx.N(c), k, q, a, A)>
      +kn = Mk.knows(c, w, m, ok)
      one_done(c, w, m, S.Mk(St.st(m), U.U(k), q, a, 0, 0, S.U32.less(l, U.U(Mg.Dep(k)))), q, k, a, A, f, pa,
        Tw.build(c, w, m, ok, k, q, a, 0, 0, S.U32.less(l, U.U(Mg.Dep(k))), Mg.Made1(St.Ctx.N(c), k, q, a, A), hq, Tw.kind_ok(k, Tw.not7(k, 1n, f, {==})),
          (%Equal.sym(Nat, Mg.Term.loose(Mg.Made1(St.Ctx.N(c), k, q, a, A)), Nat.sub(Mg.Term.loose(A), Mg.Dep(k)), Tw.loose_one(k, St.Ctx.N(c), q, a, A, f)) : {U32.to_nat(S.U32.less(l, U.U(Mg.Dep(k)))) == _ : Nat};
           %nl : {U32.to_nat(S.U32.less(l, U.U(Mg.Dep(k)))) == Nat.sub(_, Mg.Dep(k)) : Nat};
           Lo.less(l, Mg.Dep(k), Tw.dep_fits(k))),
          Lo.less_24(l, Mg.Dep(k), Tw.dep_fits(k), fl), Tw.older_or(a, 0, St.Ctx.checks(c), oa, Tw.older_zero(c, kn)),
          (%Equal.sym(Bool, Mg.Term.below(Mg.Made1(St.Ctx.N(c), k, q, a, A), 0n), Mg.Term.below(A, 0n), Tw.below_one(k, St.Ctx.N(c), q, a, A, 0n, f)) : {Bool.or(Mg.Ref.is_new(U32.or(a, 0)), _) == True{} : Bool};
           Tw.old_right(a, Mg.Term.below(A, 0n), na))))

def one(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +A: Bk.Term, +f: {Mg.Form(k) == 1n : Nat}, hq: {S.Mask.keep(q) == q : U32},
  +pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A)
) -> Tw.Done<c, w, m, S.Mk.one(St.st(m), U.U(k), q, a, U.U(Mg.Dep(k))), Mg.Made1(St.Ctx.N(c), k, q, a, A)>:
  one_at(c, w, m, ok, k, q, a, A, f, hq, pa, oa, na, S.Loose.of(St.st(m), a), Lo.loosed(m, a, Mg.Term.loose(A), Lo.weigh(c, w, m, ok, a, A, pa)))

# Three parts
# -----------

def three_done(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +k: Nat, +a: U32, +b: U32, +d: U32, +A: Bk.Term, +D: Bk.Term, +E: Bk.Term, +f: {Mg.Form(k) == 5n : Nat},
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), pd: St.Is(c, w, d, E), g: Tw.Built<c, w, m, r, 0, k, a, b, d, Mg.Made3(k, A, D, E)>
) -> Tw.Done<c, w, m, r, Mg.Made3(k, A, D, E)>:
  match g:
    case Tw.Built.dead{w2, m2, e, ok, la, ol, el}:
      Tw.Done.dead{w2, m2, e, ok, la, ol, el}
    case Tw.Built.yes{w2, +m2, +t, e, ok, +la, ol, Tw.Row{+mm, +ek, eq, en, r}}:
      Tw.Done.yes{w2, m2, t, e, ok, la, ol,
        Mg.Is.abc{mm, a, b, d, A, D, E, (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Form(_) == 5n : Nat}; f), r,
          Tw.up(c, w, m, w2, m2, la, a, A, pa), Tw.up(c, w, m, w2, m2, la, b, D, pb), Tw.up(c, w, m, w2, m2, la, d, E, pd),
          (%Equal.sym(Nat, Mg.Knd(t), k, ek) : {Mg.Made3(k, A, D, E) == Mg.Made3(_, A, D, E) : Bk.Term}; {==})}}

def three_c(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +a: U32, +b: U32, +d: U32, +A: Bk.Term, +D: Bk.Term, +E: Bk.Term, +f: {Mg.Form(k) == 5n : Nat},
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), pd: St.Is(c, w, d, E), oa: St.Older(c, a), ob: St.Older(c, b), od: St.Older(c, d), na: Tw.Old(a, A), nb: Tw.Old(b, D), nd: Tw.Old(d, E),
  -r: S.St & U32, -r2: S.St & U32, l: Lo.Loosed<m, r, Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(D), Mg.Dep(k)))>, l2: Lo.Loosed<m, r2, Mg.Term.loose(E)>,
  e0: {S.Loose.of(St.st(m), d) == r2 : S.St & U32}
) -> Tw.Done<c, w, m, S.Mk.three.ab(r, U.U(k), a, b, d), Mg.Made3(k, A, D, E)>:
  match l l2:
    case Lo.Loosed{+l, e, nl, +fl} Lo.Loosed{+j, e2, nj, +fj}:
      %Equal.sym(S.St & U32, r, (St.st(m), l), e) : Tw.Done<c, w, m, S.Mk.three.ab(_, U.U(k), a, b, d), Mg.Made3(k, A, D, E)>
      %Equal.sym(S.St & U32, S.Loose.of(St.st(m), d), (St.st(m), j), Equal.trans(S.St & U32, S.Loose.of(St.st(m), d), r2, (St.st(m), j), e0, e2)) : Tw.Done<c, w, m, S.Mk.three.c(l, U.U(k), a, b, d, _), Mg.Made3(k, A, D, E)>
      three_done(c, w, m, S.Mk(St.st(m), U.U(k), 0, a, b, d, U32.max(l, j)), k, a, b, d, A, D, E, f, pa, pb, pd,
        Tw.build(c, w, m, ok, k, 0, a, b, d, U32.max(l, j), Mg.Made3(k, A, D, E), {==}, Tw.kind_ok(k, Tw.not7(k, 5n, f, {==})),
          (%Equal.sym(Nat, Mg.Term.loose(Mg.Made3(k, A, D, E)), Mg.Most(Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(D), Mg.Dep(k))), Mg.Term.loose(E)), Tw.loose_three(k, A, D, E, f)) : {U32.to_nat(U32.max(l, j)) == _ : Nat};
           %nl : {U32.to_nat(U32.max(l, j)) == Mg.Most(_, Mg.Term.loose(E)) : Nat};
           %nj : {U32.to_nat(U32.max(l, j)) == Mg.Most(U32.to_nat(l), _) : Nat};
           Lo.max(l, j)),
          Lo.max_24(l, j, fl, fj), Tw.older_or(a, U32.or(b, d), St.Ctx.checks(c), oa, Tw.older_or(b, d, St.Ctx.checks(c), ob, od)),
          (%Equal.sym(Bool, Mg.Term.below(Mg.Made3(k, A, D, E), 0n), Bool.and(Mg.Term.below(A, 0n), Bool.and(Mg.Term.below(D, 0n), Mg.Term.below(E, 0n))), Tw.below_three(k, A, D, E, 0n, f)) : {Bool.or(Mg.Ref.is_new(U32.or(a, U32.or(b, d))), _) == True{} : Bool};
           Tw.old_or(a, U32.or(b, d), Mg.Term.below(A, 0n), Bool.and(Mg.Term.below(D, 0n), Mg.Term.below(E, 0n)), na, Tw.old_or(b, d, Mg.Term.below(D, 0n), Mg.Term.below(E, 0n), nb, nd)))))

def three(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +a: U32, +b: U32, +d: U32, +A: Bk.Term, +D: Bk.Term, +E: Bk.Term, +f: {Mg.Form(k) == 5n : Nat},
  +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, D), +pd: St.Is(c, w, d, E), oa: St.Older(c, a), ob: St.Older(c, b), od: St.Older(c, d), na: Tw.Old(a, A), nb: Tw.Old(b, D), nd: Tw.Old(d, E)
) -> Tw.Done<c, w, m, S.Mk.three(St.st(m), U.U(k), a, b, d, U.U(Mg.Dep(k))), Mg.Made3(k, A, D, E)>:
  three_c(c, w, m, ok, k, a, b, d, A, D, E, f, pa, pb, pd, oa, ob, od, na, nb, nd, S.Loose.pair(St.st(m), a, b, U.U(Mg.Dep(k))), S.Loose.of(St.st(m), d),
    Lo.pair(m, a, b, Mg.Dep(k), Tw.dep_fits(k), Mg.Term.loose(A), Mg.Term.loose(D), Lo.weigh(c, w, m, ok, a, A, pa), Lo.weigh(c, w, m, ok, b, D, pb)),
    Lo.loosed(m, d, Mg.Term.loose(E), Lo.weigh(c, w, m, ok, d, E, pd)), {==})

# One step less
# -------------

def step_le(b: Bool, +l: U32, e: {U32.is_zero(l) == b : Bool}) -> {Nat.is_le(U32.to_nat(Bool.pick(U32, b, 0, U32.sub(l, 1))), U32.to_nat(l)) == True{} : Bool}:
  match b:
    case True{}:
      K.le.of_zero(U32.to_nat(l))
    case False{}:
      Mk.pred_le(l, e)

def step_dead(b: Bool, -l: U32) -> {Bool.or(Bool.not(b), U32.is_zero(Bool.pick(U32, b, 0, U32.sub(l, 1)))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# A call
# ------

def app_if(
  v: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +D: Bk.Term, hq: {S.Mask.keep(q) == q : U32},
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, D), oa: St.Older(c, a), ob: St.Older(c, b), na: Tw.Old(a, A), nb: Tw.Old(b, D), ev: {Bool.or(S.Ref.takes(a), S.Ref.is(a, S.K.APL())) == v : Bool}
) -> Tw.Done<c, w, m, S.Mk.two(St.st(m), Bool.pick(U32, v, 2, 1), q, a, b, 0), Bk.Term.App{Mg.Quan.of(q), A, D}>:
  match v:
    case True{}:
      Tw.two(c, w, m, ok, 2n, q, a, b, A, D, {==}, hq, pa, pb, oa, ob, na, nb, ev)
    case False{}:
      Tw.two(c, w, m, ok, 1n, q, a, b, A, D, {==}, hq, pa, pb, oa, ob, na, nb, Equal.cong(Bool, Bool, z => Bool.not(z), Bool.or(S.Ref.takes(a), S.Ref.is(a, S.K.APL())), False{}, ev))

