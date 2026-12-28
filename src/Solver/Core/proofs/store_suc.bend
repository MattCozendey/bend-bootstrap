import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_rows.bend as R
import ./store_mk.bend as Mk
import ./store_loose.bend as Lo
import ./store_two.bend as Tw
import ./store_is.bend as Si
import ./store_ops.bend as Op
import ./store_mat.bend as Ma

# Successors, and the pair that is one
# ====================================

# The number of a run and one before it
# -------------------------------------

def or_left(a: Bool, -b: Bool, h: {Bool.not(Bool.or(a, b)) == True{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or_right(a: Bool, -b: Bool, h: {Bool.not(Bool.or(a, b)) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match a:
    case True{}:
      Ar.no({Bool.not(b) == True{} : Bool}, h)
    case False{}:
      h

def low_or(d: Nat, w: Nat, x: Word(w), y: Word(w), h: {B.Low(d, w, Word.or(w, x, y)) == True{} : Bool}) -> K.P2({B.Low(d, w, x) == True{} : Bool}, {B.Low(d, w, y) == True{} : Bool}):
  match d w x y:
    case 0n 0n WNil{} WNil{}:
      ({==}, {==})
    case 1n+_ 0n WNil{} WNil{}:
      ({==}, {==})
    case 0n 1n++p WCon{+a, +t} WCon{+b, +u}:
      +h2 = h
      +g = low_or(0n, p, t, u, Mk.and_r(Bool.not(Bool.or(a, b)), B.Low(0n, p, Word.or(p, t, u)), h2))
      +s = Mk.and_l(Bool.not(Bool.or(a, b)), B.Low(0n, p, Word.or(p, t, u)), h2)
      (Si.and_two(Bool.not(a), B.Low(0n, p, t), or_left(a, b, s), K.p2.fst({B.Low(0n, p, t) == True{} : Bool}, {B.Low(0n, p, u) == True{} : Bool}, g)),
       Si.and_two(Bool.not(b), B.Low(0n, p, u), or_right(a, b, s), K.p2.snd({B.Low(0n, p, t) == True{} : Bool}, {B.Low(0n, p, u) == True{} : Bool}, g)))
    case 1n++e 1n++p WCon{a, +t} WCon{b, +u}:
      low_or(e, p, t, u, h)

def fits_or(+d: Nat, x: U32, y: U32, h: {B.Fits(d, U32.or(x, y)) == True{} : Bool}) -> K.P2({B.Fits(d, x) == True{} : Bool}, {B.Fits(d, y) == True{} : Bool}):
  match x y:
    case U32{x} U32{y}:
      low_or(d, 32n, x, y, h)

def lt_plus(q: Nat, +i: Nat, +d: Nat, h: {Nat.is_lt(i, d) == True{} : Bool}) -> {Nat.is_lt(Nat.add(q, i), Nat.add(q, d)) == True{} : Bool}:
  match q:
    case 0n:
      h
    case 1n+p:
      lt_plus(p, i, d, h)

def sum_lt(+a: Nat, +b: Nat, +p: Nat, h: {Nat.is_lt(a, p) == True{} : Bool}, g: {Nat.is_lt(b, p) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, b), Nat.double(p)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(p), Nat.add(p, p), Q.twice(p)) : {Nat.is_lt(Nat.add(a, b), _) == True{} : Bool}
  K.lt.le.lt(Nat.add(a, b), Nat.add(a, p), Nat.add(p, p), lt_plus(a, b, p, g),
    (%Equal.sym(Nat, Nat.add(a, p), Nat.add(p, a), K.add.comm(a, p)) : {Nat.is_le(_, Nat.add(p, p)) == True{} : Bool};
     K.le.mono(p, a, p, K.lt.weak(a, p, h))))

def pow_fits(+d: Nat, h: {Nat.is_le(1n+d, 32n) == True{} : Bool}) -> {N.fits(32n, P.Pow(d)) == True{} : Bool}:
  %K.le.sub(1n+d, 32n, h) : {N.fits(_, P.Pow(d)) == True{} : Bool}
  N.fits.more(1n+d, Nat.sub(32n, 1n+d), P.Pow(d), Kp.pow_fits_go(d))

# the sum of two numbers of d bits
type Sum<-n: U32, -k: U32, -d: Nat> is Data:
  Sum{e: {U32.to_nat(U32.add(n, k)) == Nat.add(U32.to_nat(n), U32.to_nat(k)) : Nat}, l: {Nat.is_lt(U32.to_nat(U32.add(n, k)), P.Pow(1n+d)) == True{} : Bool}}

def sum_go(+n: U32, +k: U32, +d: Nat, hd: {Nat.is_le(2n+d, 32n) == True{} : Bool}, +l: {Nat.is_lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), P.Pow(1n+d)) == True{} : Bool}) -> Sum<n, k, d>:
  +a = U32.to_nat(n)
  +b = U32.to_nat(k)
  +e: {U32.to_nat(U32.add(n, k)) == Nat.add(a, b) : Nat} =
    (%Nn.from.to(n) : {U32.to_nat(U32.add(_, k)) == Nat.add(a, b) : Nat};
     %Nn.from.to(k) : {U32.to_nat(U32.add(U.U(a), _)) == Nat.add(a, b) : Nat};
     %Equal.sym(U32, U32.add(U.U(a), U.U(b)), U.U(Nat.add(a, b)), U.add(a, b)) : {U32.to_nat(_) == Nat.add(a, b) : Nat};
     Ix.to.from(Nat.add(a, b), P.fits_below(Nat.add(a, b), P.Pow(1n+d), l, pow_fits(1n+d, hd))))
  Sum{e, (%Equal.sym(Nat, U32.to_nat(U32.add(n, k)), Nat.add(a, b), e) : {Nat.is_lt(_, P.Pow(1n+d)) == True{} : Bool}; l)}

def sum(+n: U32, +k: U32, +d: Nat, hd: {Nat.is_le(2n+d, 32n) == True{} : Bool}, hn: {B.Fits(d, n) == True{} : Bool}, hk: {B.Fits(d, k) == True{} : Bool}) -> Sum<n, k, d>:
  sum_go(n, k, d, hd, sum_lt(U32.to_nat(n), U32.to_nat(k), P.Pow(d), B.nat_fits(d, n, hn), B.nat_fits(d, k, hk)))

# below 2^d
def one_lt(+d: Nat, +x: U32, g: {Nat.is_lt(d, 32n) == True{} : Bool}, h: {Nat.is_lt(U32.to_nat(x), P.Pow(d)) == True{} : Bool}) -> {U32.is_lt(x, U32{Si.One(d, 32n)}) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(x, U32{Si.One(d, 32n)}), Nat.is_lt(U32.to_nat(x), U32.to_nat(U32{Si.One(d, 32n)})), Nn.lt.to(x, U32{Si.One(d, 32n)})) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32{Si.One(d, 32n)}), P.Pow(d), Si.one_nat(d, 32n, g)) : {Nat.is_lt(U32.to_nat(x), _) == True{} : Bool}
  h

type Joined<-n: U32, -k: U32> is Data:
  Joined{e: {U32.to_nat(U32.add(n, k)) == Nat.add(U32.to_nat(n), U32.to_nat(k)) : Nat}, l: {U32.is_lt(U32.add(n, k), 2147483648) == True{} : Bool}}

def joined_sum(+n: U32, +k: U32, s: Sum<n, k, 29n>) -> Joined<n, k>:
  match s:
    case Sum{e, l}:
      Joined{e, one_lt(31n, U32.add(n, k), {==}, K.lt.le.lt(U32.to_nat(U32.add(n, k)), P.Pow(30n), P.Pow(31n), l, Kp.pow_le(30n, 31n, {==})))}

def joined_two(+n: U32, +k: U32, p: K.P2({B.Fits(29n, n) == True{} : Bool}, {B.Fits(29n, k) == True{} : Bool})) -> Joined<n, k>:
  (hn, hk) = p
  joined_sum(n, k, sum(n, k, 29n, {==}, hn, hk))

def joined(+n: U32, +k: U32, h: {U32.is_lt(U32.or(n, k), 536870912) == True{} : Bool}) -> Joined<n, k>:
  joined_two(n, k, fits_or(29n, n, k, Si.fits_one(29n, U32.or(n, k), {==}, h)))

def le_add(a: Nat, +b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Lo.nat_no({1n+p == 0n : Nat}, Nat.add(p, b), h)

# not 0
def more_go(b: Bool, +n: U32, +k: U32, e: {U32.is_zero(U32.add(n, k)) == b : Bool}, s: {U32.to_nat(U32.add(n, k)) == Nat.add(U32.to_nat(n), U32.to_nat(k)) : Nat}, z: {U32.is_zero(n) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, U32.is_zero(n), False{},
        Equal.sym(Bool, U32.is_zero(n), True{}, (%Equal.sym(U32, n, 0, Si.zero_nat(n, le_add(U32.to_nat(n), U32.to_nat(k),
          Equal.trans(Nat, Nat.add(U32.to_nat(n), U32.to_nat(k)), U32.to_nat(U32.add(n, k)), 0n, Equal.sym(Nat, U32.to_nat(U32.add(n, k)), Nat.add(U32.to_nat(n), U32.to_nat(k)), s),
            (%Equal.sym(U32, U32.add(n, k), 0, U.zero.eq(U32.add(n, k), e)) : {U32.to_nat(_) == 0n : Nat}; {==}))))) : {U32.is_zero(_) == True{} : Bool}; {==})), z)

def more(+n: U32, +k: U32, s: {U32.to_nat(U32.add(n, k)) == Nat.add(U32.to_nat(n), U32.to_nat(k)) : Nat}, z: {U32.is_zero(n) == False{} : Bool}) -> {U32.is_zero(U32.add(n, k)) == False{} : Bool}:
  more_go(U32.is_zero(U32.add(n, k)), n, k, {==}, s, z)

# Runs
# ----

def most_zero(a: Nat) -> {Mg.Most(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+a:
      {==}

def and_true(a: Bool) -> {Bool.and(a, True{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def loose_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term) -> {Mg.Term.loose(Mg.Sucs(n, s, u, X)) == Mg.Term.loose(X) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++n:
      %Equal.sym(Nat, Mg.Term.loose(Mg.Sucs(n, s, u, X)), Mg.Term.loose(X), loose_sucs(n, s, u, X)) : {Mg.Most(_, 0n) == Mg.Term.loose(X) : Nat}
      most_zero(Mg.Term.loose(X))

def below_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +l: Nat) -> {Mg.Term.below(Mg.Sucs(n, s, u, X), l) == Mg.Term.below(X, l) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++n:
      %Equal.sym(Bool, Mg.Term.below(Mg.Sucs(n, s, u, X), l), Mg.Term.below(X, l), below_sucs(n, s, u, X, l)) : {Bool.and(_, True{}) == Mg.Term.below(X, l) : Bool}
      and_true(Mg.Term.below(X, l))

def sucs_add(m: Nat, +n: Nat, -s: Mg.Name, -u: Mg.Name, -x: Bk.Term) -> {Mg.Sucs(m, s, u, Mg.Sucs(n, s, u, x)) == Mg.Sucs(Nat.add(m, n), s, u, x) : Bk.Term}:
  match m:
    case 0n:
      {==}
    case 1n++m:
      Equal.cong(Bk.Term, Bk.Term, y => Mg.Suc(s, u, y), Mg.Sucs(m, s, u, Mg.Sucs(n, s, u, x)), Mg.Sucs(Nat.add(m, n), s, u, x), sucs_add(m, n, s, u, x))

def no_true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{}:
      {==}

# a count has no bit 31
def count_new(+n: U32, h: {U32.is_lt(n, 2147483648) == True{} : Bool}) -> {Mg.Ref.is_new(n) == False{} : Bool}:
  no_true(Mg.Ref.is_new(n), Op.old_not(n, h))

def count_ok(+n: U32, h: {U32.is_lt(n, 2147483648) == True{} : Bool}, z: {U32.is_zero(n) == False{} : Bool}, -X: Bk.Term) -> {Mg.Row.b.ok(14n, n, X) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(n), False{}, z) : {Bool.and(Bool.not(_), U32.is_lt(n, 2147483648)) == True{} : Bool}
  h

def run_done(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +n: U32, +a: U32, +A: Bk.Term, ha: {Mg.Row.b.ok(14n, n, A) == True{} : Bool},
  pa: St.Is(c, w, a, A), g: Tw.Built<c, w, m, r, 0, 14n, n, a, 0, Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>
) -> Tw.Done<c, w, m, r, Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  match g:
    case Tw.Built.dead{w2, m2, e, ok, la, ol, el}:
      Tw.Done.dead{w2, m2, e, ok, la, ol, el}
    case Tw.Built.yes{w2, +m2, +t, e, ok, +la, ol, Tw.Row{+mm, +ek, eq, en, r}}:
      Tw.Done.yes{w2, m2, t, e, ok, la, ol,
        Mg.Is.b{mm, n, a, 0, A, (%Equal.sym(Nat, Mg.Knd(t), 14n, ek) : {Mg.Form(_) == 2n : Nat}; {==}), r, Tw.up(c, w, m, w2, m2, la, a, A, pa),
          (%Equal.sym(Nat, Mg.Knd(t), 14n, ek) : {Mg.Row.b.ok(_, n, A) == True{} : Bool}; ha),
          (%Equal.sym(Nat, Mg.Knd(t), 14n, ek) : {Mg.Made1(St.Ctx.N(c), 14n, 0, n, A) == Mg.Made1(St.Ctx.N(c), _, mm, n, A) : Bk.Term}; {==})}}

# a row of n successors
def run_at(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, +hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, hz: {U32.is_zero(n) == False{} : Bool},
  pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A), -r: S.St & U32, l: Lo.Loosed<m, r, Mg.Term.loose(A)>
) -> Tw.Done<c, w, m, S.Mk.suc.at(r, n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  match l:
    case Lo.Loosed{+l, e, nl, fl}:
      %Equal.sym(S.St & U32, r, (St.st(m), l), e) : Tw.Done<c, w, m, S.Mk.suc.at(_, n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>
      +kn = Mk.knows(c, w, m, ok)
      +nn = count_new(n, hn)
      run_done(c, w, m, S.Mk(St.st(m), U.U(14n), 0, n, a, 0, l), n, a, A, count_ok(n, hn, hz, A), pa,
        Tw.build(c, w, m, ok, 14n, 0, n, a, 0, l, Mg.Made1(St.Ctx.N(c), 14n, 0, n, A), {==}, Tw.kind_ok(14n, {==}),
          (%Equal.sym(Nat, Mg.Term.loose(Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)), Mg.Term.loose(A), loose_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), A)) : {U32.to_nat(l) == _ : Nat}; nl), fl,
          Tw.older_or(n, U32.or(a, 0), St.Ctx.checks(c), Ma.older_small(c, kn, n, nn), Tw.older_or(a, 0, St.Ctx.checks(c), oa, Tw.older_zero(c, kn))),
          (%Equal.sym(Bool, Mg.Term.below(Mg.Made1(St.Ctx.N(c), 14n, 0, n, A), 0n), Mg.Term.below(A, 0n), below_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), A, 0n)) : {Bool.or(Mg.Ref.is_new(U32.or(n, U32.or(a, 0))), _) == True{} : Bool};
           Ma.old_small(n, U32.or(a, 0), Mg.Term.below(A, 0n), nn, Tw.old_right(a, Mg.Term.below(A, 0n), na)))))

def run_of(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, hz: {U32.is_zero(n) == False{} : Bool},
  +pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A)
) -> Tw.Done<c, w, m, S.Mk.suc.at(S.Loose.of(St.st(m), a), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  run_at(c, w, m, ok, n, a, A, hn, hz, pa, oa, na, S.Loose.of(St.st(m), a), Lo.loosed(m, a, Mg.Term.loose(A), Lo.weigh(c, w, m, ok, a, A, pa)))

# The parts of a row
# ------------------

def old_if(b: Bool, -c: St.Ctx, -w: Mg.Rows, no: St.NamesOk<St.Ctx.N(c)>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), e: {Mg.Ref.is_new(t) == b : Bool}) -> {Bool.or(b, Mg.Term.below(T, 0n)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Si.old(St.Ctx.N(c), no, w, t, T, p, e)

def old(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T)) -> Tw.Old(t, T):
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      old_if(Mg.Ref.is_new(t), c, w, no, t, T, p, {==})

def bits_l(k: Bool, p: Bool, -q: Bool, h: {Bool.or(k, Bool.not(Bool.or(p, q))) == True{} : Bool}) -> {Bool.or(k, Bool.not(p)) == True{} : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      or_left(p, q, h)

def bits_r(k: Bool, p: Bool, -q: Bool, h: {Bool.or(k, Bool.not(Bool.or(p, q))) == True{} : Bool}) -> {Bool.or(k, Bool.not(q)) == True{} : Bool}:
  match k:
    case True{}:
      {==}
    case False{}:
      or_right(p, q, h)

type Olders<-c: St.Ctx, -a: U32, -b: U32> is Data:
  Olders{a: St.Older(c, a), b: St.Older(c, b)}

def olders(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>, +a: U32, +b: U32, h: St.Older(c, U32.or(a, b))) -> Olders<c, a, b>:
  match kn:
    case Mk.Knows{+x, +e}:
      +g: {Bool.or(x, Bool.not(Bool.or(Mg.Ref.is_new(a), Mg.Ref.is_new(b)))) == True{} : Bool} =
        (%Tw.new_or(a, b) : {Bool.or(x, Bool.not(_)) == True{} : Bool};
         %Equal.sym(Bool, x, St.Ctx.checks(c), e) : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, b)))) == True{} : Bool};
         h)
      Olders{(%e : {Bool.or(_, Bool.not(Mg.Ref.is_new(a))) == True{} : Bool}; bits_l(x, Mg.Ref.is_new(a), Mg.Ref.is_new(b), g)),
        (%e : {Bool.or(_, Bool.not(Mg.Ref.is_new(b))) == True{} : Bool}; bits_r(x, Mg.Ref.is_new(a), Mg.Ref.is_new(b), g))}

def whole_older(-c: St.Ctx, -w: Mg.Rows, -m: St.M, kn: Mk.Knows<St.Ctx.checks(c)>, -i: U32, +mm: U32, +a: U32, +b: U32, +cc: U32, o: R.Whole<St.Ctx.checks(c), w, St.M.rows(m), i, mm, a, b, cc>) -> St.Older(c, U32.or(a, U32.or(b, cc))):
  match kn o:
    case Mk.Knows{+x, +e} R.Whole{next, eo, op, nx, _, _}:
      %e : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc))))) == True{} : Bool}
      Mk.and_l(Bool.or(x, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc))))), Bool.or(Bool.not(U32.is_eq(U32.shrn(mm, 27n), 24)), S.Ref.is_closed(b)),
        (%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {St.Parts.ok(_, mm, a, b, cc) == True{} : Bool}; op))

# what a row says of its parts
type Row2<-c: St.Ctx, -m: St.M, -t: U32, -mm: U32, -a: U32, -b: U32, -cc: U32> is Data:
  Row2{v: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, cc} : S.View}, a: St.Older(c, a), b: St.Older(c, b)}

def row_b(-c: St.Ctx, -m: St.M, -t: U32, -mm: U32, -a: U32, -b: U32, -cc: U32, v: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, cc} : S.View}, x: St.Older(c, a), h: Olders<c, b, cc>) -> Row2<c, m, t, mm, a, b, cc>:
  match h:
    case Olders{y, z}:
      Row2{v, x, y}

def row_two(-c: St.Ctx, -m: St.M, -t: U32, -mm: U32, +a: U32, +b: U32, +cc: U32, +kn: Mk.Knows<St.Ctx.checks(c)>, v: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, cc} : S.View}, h: Olders<c, a, U32.or(b, cc)>) -> Row2<c, m, t, mm, a, b, cc>:
  match h:
    case Olders{x, y}:
      row_b(c, m, t, mm, a, b, cc, v, x, olders(c, kn, b, cc, y))

def row(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +mm: U32, +a: U32, +b: U32, +cc: U32, -T: Bk.Term, r: Mg.Rowed<w, t, mm, a, b, cc, T>) -> Row2<c, m, t, mm, a, b, cc>:
  match r:
    case Mg.Rowed{+in, km, lm, cl, nf}:
      +kn = Mk.knows(c, w, m, ok)
      row_two(c, m, t, mm, a, b, cc, kn, St.view_is(c, w, m, ok, t, mm, a, b, cc, T, Mg.Rowed{in, km, lm, cl, nf}),
        olders(c, kn, a, U32.or(b, cc), whole_older(c, w, m, kn, Mg.Idx(t), mm, a, b, cc, R.whole(St.Ctx.checks(c), St.Mark(m), w, w, St.M.rows(m), Mg.Idx(t), mm, a, b, cc, in, St.ok_rows(c, w, m, ok)))))

# n successors of any term
# ------------------------

def suc_zero(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, hz: {U32.is_zero(n) == True{} : Bool}, pa: St.Is(c, w, a, A), oa: St.Older(c, a)
) -> Tw.Done<c, w, m, (St.st(m), a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  %Equal.sym(U32, n, 0, U.zero.eq(n, hz)) : Tw.Done<c, w, m, (St.st(m), a), Mg.Made1(St.Ctx.N(c), 14n, 0, _, A)>
  Tw.Done.yes{w, m, a, {==}, ok, Si.refl(w, m), oa, pa}

# a run whose term needs no index
def suc_join(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +k: U32, +y: U32, +Y: Bk.Term, -A: Bk.Term, hz: {U32.is_zero(n) == False{} : Bool},
  +py: St.Is(c, w, y, Y), oy: St.Older(c, y), ty: {S.Ref.is_closed(y) == True{} : Bool}, j: Joined<n, k>, eq: {A == Mg.Made1(St.Ctx.N(c), 14n, 0, k, Y) : Bk.Term}
) -> Tw.Done<c, w, m, S.Mk.suc.at((St.st(m), 0), U32.add(n, k), y), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  match j:
    case Joined{+e, l}:
      %Equal.sym(Bk.Term, A, Mg.Made1(St.Ctx.N(c), 14n, 0, k, Y), eq) : Tw.Done<c, w, m, S.Mk.suc.at((St.st(m), 0), U32.add(n, k), y), Mg.Made1(St.Ctx.N(c), 14n, 0, n, _)>
      %Equal.sym(Bk.Term, Mg.Sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Mg.Sucs(U32.to_nat(k), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y)), Mg.Sucs(Nat.add(U32.to_nat(n), U32.to_nat(k)), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y),
        sucs_add(U32.to_nat(n), U32.to_nat(k), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y)) : Tw.Done<c, w, m, S.Mk.suc.at((St.st(m), 0), U32.add(n, k), y), _>
      %e : Tw.Done<c, w, m, S.Mk.suc.at((St.st(m), 0), U32.add(n, k), y), Mg.Sucs(_, Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y)>
      run_at(c, w, m, ok, U32.add(n, k), y, Y, l, more(n, k, e, hz), py, oy, old(c, w, m, ok, y, Y, py), (St.st(m), 0),
        Lo.Loosed{0, {==}, Equal.sym(Nat, Mg.Term.loose(Y), 0n, Si.tight(St.Ctx.N(c), w, y, Y, py, ty)), {==}})

def suc_joins(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +k: U32, +y: U32, +Y: Bk.Term, +A: Bk.Term, hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, hz: {U32.is_zero(n) == False{} : Bool},
  pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A), py: St.Is(c, w, y, Y), oy: St.Older(c, y), eq: {A == Mg.Made1(St.Ctx.N(c), 14n, 0, k, Y) : Bk.Term},
  +eb: {Bool.and(S.Ref.is_closed(y), U32.is_lt(U32.or(n, k), 536870912)) == b : Bool}
) -> Tw.Done<c, w, m, S.Mk.suc.join(b, St.st(m), n, a, k, y), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  match b:
    case True{}:
      suc_join(c, w, m, ok, n, k, y, Y, A, hz, py, oy, Mk.and_l(S.Ref.is_closed(y), U32.is_lt(U32.or(n, k), 536870912), eb),
        joined(n, k, Mk.and_r(S.Ref.is_closed(y), U32.is_lt(U32.or(n, k), 536870912), eb)), eq)
    case False{}:
      run_of(c, w, m, ok, n, a, A, hn, hz, pa, oa, na)

def suc_row(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +mm: U32, +k: U32, +y: U32, +cc: U32, +Y: Bk.Term, +A: Bk.Term, hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, hz: {U32.is_zero(n) == False{} : Bool},
  pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A), py: St.Is(c, w, y, Y), eq: {A == Mg.Made1(St.Ctx.N(c), 14n, 0, k, Y) : Bk.Term}, r: Row2<c, m, a, mm, k, y, cc>
) -> Tw.Done<c, w, m, S.Mk.suc.view(S.Row.view(St.st(m), a), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  match r:
    case Row2{v, ok2, oy}:
      %Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), mm, k, y, cc}, v) : Tw.Done<c, w, m, S.Mk.suc.view(_, n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>
      suc_joins(Bool.and(S.Ref.is_closed(y), U32.is_lt(U32.or(n, k), 536870912)), c, w, m, ok, n, a, k, y, Y, A, hn, hz, pa, oa, na, py, oy, eq, {==})

def suc_view(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, hz: {U32.is_zero(n) == False{} : Bool},
  pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A), v: Mg.View1b<St.Ctx.N(c), w, a, 14n, A>
) -> Tw.Done<c, w, m, S.Mk.suc.view(S.Row.view(St.st(m), a), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  match v:
    case Mg.View1b{+mm, +k, +y, +cc, +Y, r, py, hb, eq}:
      suc_row(c, w, m, ok, n, a, mm, k, y, cc, Y, A, hn, hz, pa, oa, na, py, eq, row(c, w, m, ok, a, mm, k, y, cc, A, r))

def suc_go(
  b: Bool, b2: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, hn: {U32.is_lt(n, 2147483648) == True{} : Bool},
  +pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A), eb: {U32.is_zero(n) == b : Bool}, e2: {S.Ref.is(a, S.K.SUC()) == b2 : Bool}
) -> Tw.Done<c, w, m, S.Mk.suc.go(Bool.pick(Nat, b, 0n, Bool.pick(Nat, b2, 1n, 2n)), St.st(m), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  match b b2:
    case True{} _:
      suc_zero(c, w, m, ok, n, a, A, eb, pa, oa)
    case False{} True{}:
      suc_view(c, w, m, ok, n, a, A, hn, eb, pa, oa, na,
        Mg.Is.view(St.Ctx.N(c), w, a, A, pa, 14n, Equal.cong(U32, Nat, z => U32.to_nat(z), S.Ref.kind(a), 14, Q.eq.of(S.Ref.kind(a), 14, e2))))
    case False{} False{}:
      run_of(c, w, m, ok, n, a, A, hn, eb, pa, oa, na)

def suc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A)
) -> Tw.Done<c, w, m, S.Mk.suc(St.st(m), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  suc_go(U32.is_zero(n), S.Ref.is(a, S.K.SUC()), c, w, m, ok, n, a, A, hn, pa, oa, na, {==}, {==})

# A pair
# ------

type Looks<-a: U32, -q: U32, -b: U32> is Data:
  Looks{a: {a == S.Lab.succ() : U32}, q: {q == 1 : U32}, b: {Mg.Knd(b) == 13n : Nat}}

def looks(+a: U32, +q: U32, +b: U32, +h: {Bool.and(Bool.and(U32.is_eq(a, S.Lab.succ()), U32.is_eq(q, 1)), S.Ref.is(b, S.K.TUP())) == True{} : Bool}) -> Looks<a, q, b>:
  +x = U32.is_eq(a, S.Lab.succ())
  +y = U32.is_eq(q, 1)
  +g = Mk.and_l(Bool.and(x, y), S.Ref.is(b, S.K.TUP()), h)
  Looks{Q.eq.of(a, S.Lab.succ(), Mk.and_l(x, y, g)), Q.eq.of(q, 1, Mk.and_r(x, y, g)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), S.Ref.kind(b), 13, Q.eq.of(S.Ref.kind(b), 13, Mk.and_r(Bool.and(x, y), S.Ref.is(b, S.K.TUP()), h)))}

# the terms of two labels
def label_of(-c: St.Ctx, -t: U32, -T: Bk.Term, -i: U32, ea: {S.Ref.at(t) == i : U32}, v: Mg.View0<St.Ctx.N(c), t, 15n, T>) -> {T == Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), i)} : Bk.Term}:
  match v:
    case Mg.View0{ok, eq, cu0}:
      %ea : {T == Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), _)} : Bk.Term}
      eq

def label_is(-c: St.Ctx, -w: Mg.Rows, -t: U32, -T: Bk.Term, -i: U32, ek: {Mg.Knd(t) == 15n : Nat}, ea: {S.Ref.at(t) == i : U32}, p: St.Is(c, w, t, T)) -> {T == Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), i)} : Bk.Term}:
  label_of(c, t, T, i, ea, Mg.Is.view(St.Ctx.N(c), w, t, T, p, 15n, ek))

def tup_suc(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -mm: U32, -A: Bk.Term, -D: Bk.Term, -X: Bk.Term, -Z: Bk.Term, ea: {A == Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)} : Bk.Term}, ed: {D == Bk.Term.Tup{Mg.Quan.of(mm), X, Z} : Bk.Term},
  eq: {S.Quan.of(mm) == 1 : U32}, ez: {Z == Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 4)} : Bk.Term}, g: Tw.Done<c, w, m, r, Mg.Made1(St.Ctx.N(c), 14n, 0, 1, X)>
) -> Tw.Done<c, w, m, r, Bk.Term.Tup{Bk.Quan.Q1{}, A, D}>:
  %Equal.sym(Bk.Term, A, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}, ea) : Tw.Done<c, w, m, r, Bk.Term.Tup{Bk.Quan.Q1{}, _, D}>
  %Equal.sym(Bk.Term, D, Bk.Term.Tup{Mg.Quan.of(mm), X, Z}, ed) : Tw.Done<c, w, m, r, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}, _}>
  %Equal.sym(U32, S.Quan.of(mm), 1, eq) : Tw.Done<c, w, m, r, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}, Bk.Term.Tup{Mg.Quan.up(U32.to_nat(_)), X, Z}}>
  %Equal.sym(Bk.Term, Z, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 4)}, ez) : Tw.Done<c, w, m, r, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}, Bk.Term.Tup{Bk.Quan.Q1{}, X, _}}>
  g

def tup_if(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +d: U32, +x: U32, +u: U32, +mm: U32, +A: Bk.Term, +D: Bk.Term, +X: Bk.Term, -Z: Bk.Term,
  +pa: St.Is(c, w, S.Lab.succ(), A), +pd: St.Is(c, w, d, D), oa: St.Older(c, S.Lab.succ()), od: St.Older(c, d), +px: St.Is(c, w, x, X), ox: St.Older(c, x), pu: St.Is(c, w, u, Z), ed: {D == Bk.Term.Tup{Mg.Quan.of(mm), X, Z} : Bk.Term},
  +eb: {Bool.and(U32.is_eq(S.Quan.of(mm), 1), U32.is_eq(u, S.Lab.unit())) == b : Bool}
) -> Tw.Done<c, w, m, S.Mk.tup.if(b, St.st(m), x, d), Bk.Term.Tup{Bk.Quan.Q1{}, A, D}>:
  match b:
    case True{}:
      +eu = Q.eq.of(u, S.Lab.unit(), Mk.and_r(U32.is_eq(S.Quan.of(mm), 1), U32.is_eq(u, S.Lab.unit()), eb))
      tup_suc(c, w, m, S.Mk.suc(St.st(m), 1, x), mm, A, D, X, Z, label_is(c, w, S.Lab.succ(), A, 5, {==}, {==}, pa), ed,
        Q.eq.of(S.Quan.of(mm), 1, Mk.and_l(U32.is_eq(S.Quan.of(mm), 1), U32.is_eq(u, S.Lab.unit()), eb)),
        label_is(c, w, S.Lab.unit(), Z, 4, {==}, {==}, (%eu : St.Is(c, w, _, Z); pu)),
        suc(c, w, m, ok, 1, x, X, {==}, px, ox, old(c, w, m, ok, x, X, px)))
    case False{}:
      Tw.two(c, w, m, ok, 13n, 1, S.Lab.succ(), d, A, D, {==}, {==}, pa, pd, oa, od, old(c, w, m, ok, S.Lab.succ(), A, pa), old(c, w, m, ok, d, D, pd), {==})

def tup_row(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +d: U32, +mm: U32, +x: U32, +u: U32, +cc: U32, +A: Bk.Term, +D: Bk.Term, +X: Bk.Term, -Z: Bk.Term,
  pa: St.Is(c, w, S.Lab.succ(), A), pd: St.Is(c, w, d, D), oa: St.Older(c, S.Lab.succ()), od: St.Older(c, d), px: St.Is(c, w, x, X), pu: St.Is(c, w, u, Z), ed: {D == Bk.Term.Tup{Mg.Quan.of(mm), X, Z} : Bk.Term},
  r: Row2<c, m, d, mm, x, u, cc>
) -> Tw.Done<c, w, m, S.Mk.tup.view(S.Row.view(St.st(m), d), d), Bk.Term.Tup{Bk.Quan.Q1{}, A, D}>:
  match r:
    case Row2{v, ox, ou}:
      %Equal.sym(S.View, S.Row.view(St.st(m), d), S.View{St.st(m), mm, x, u, cc}, v) : Tw.Done<c, w, m, S.Mk.tup.view(_, d), Bk.Term.Tup{Bk.Quan.Q1{}, A, D}>
      tup_if(Bool.and(U32.is_eq(S.Quan.of(mm), 1), U32.is_eq(u, S.Lab.unit())), c, w, m, ok, d, x, u, mm, A, D, X, Z, pa, pd, oa, od, px, ox, pu, ed, {==})

def tup_view(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +d: U32, +A: Bk.Term, +D: Bk.Term,
  pa: St.Is(c, w, S.Lab.succ(), A), pd: St.Is(c, w, d, D), oa: St.Older(c, S.Lab.succ()), od: St.Older(c, d), v: Mg.View2<St.Ctx.N(c), w, d, 13n, D>
) -> Tw.Done<c, w, m, S.Mk.tup.view(S.Row.view(St.st(m), d), d), Bk.Term.Tup{Bk.Quan.Q1{}, A, D}>:
  match v:
    case Mg.View2{+mm, +x, +u, +cc, +X, Z, r, px, pu, hb, ed}:
      tup_row(c, w, m, ok, d, mm, x, u, cc, A, D, X, Z, pa, pd, oa, od, px, pu, ed, row(c, w, m, ok, d, mm, x, u, cc, D, r))

def tup_looks(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -q: U32, -a: U32, +d: U32, +A: Bk.Term, +D: Bk.Term,
  pa: St.Is(c, w, a, A), +pd: St.Is(c, w, d, D), oa: St.Older(c, a), od: St.Older(c, d), l: Looks<a, q, d>
) -> Tw.Done<c, w, m, S.Mk.tup.view(S.Row.view(St.st(m), d), d), Bk.Term.Tup{Mg.Quan.of(q), A, D}>:
  match l:
    case Looks{+ea, eq, ek}:
      %Equal.sym(U32, q, 1, eq) : Tw.Done<c, w, m, S.Mk.tup.view(S.Row.view(St.st(m), d), d), Bk.Term.Tup{Mg.Quan.of(_), A, D}>
      tup_view(c, w, m, ok, d, A, D, (%ea : St.Is(c, w, _, A); pa), pd, (%ea : St.Older(c, _); oa), od, Mg.Is.view(St.Ctx.N(c), w, d, D, pd, 13n, ek))

def tup_go(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +a: U32, +d: U32, +A: Bk.Term, +D: Bk.Term, hq: {S.Mask.keep(q) == q : U32},
  +pa: St.Is(c, w, a, A), +pd: St.Is(c, w, d, D), oa: St.Older(c, a), od: St.Older(c, d), eb: {Bool.and(Bool.and(U32.is_eq(a, S.Lab.succ()), U32.is_eq(q, 1)), S.Ref.is(d, S.K.TUP())) == b : Bool}
) -> Tw.Done<c, w, m, S.Mk.tup.go(b, St.st(m), q, a, d), Bk.Term.Tup{Mg.Quan.of(q), A, D}>:
  match b:
    case True{}:
      tup_looks(c, w, m, ok, q, a, d, A, D, pa, pd, oa, od, looks(a, q, d, eb))
    case False{}:
      Tw.two(c, w, m, ok, 13n, q, a, d, A, D, {==}, hq, pa, pd, oa, od, old(c, w, m, ok, a, A, pa), old(c, w, m, ok, d, D, pd), {==})

def tup(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +a: U32, +d: U32, +A: Bk.Term, +D: Bk.Term, hq: {S.Mask.keep(q) == q : U32},
  pa: St.Is(c, w, a, A), pd: St.Is(c, w, d, D), oa: St.Older(c, a), od: St.Older(c, d)
) -> Tw.Done<c, w, m, S.Mk.tup(St.st(m), q, a, d), Bk.Term.Tup{Mg.Quan.of(q), A, D}>:
  tup_go(Bool.and(Bool.and(U32.is_eq(a, S.Lab.succ()), U32.is_eq(q, 1)), S.Ref.is(d, S.K.TUP())), c, w, m, ok, q, a, d, A, D, hq, pa, pd, oa, od, {==})
