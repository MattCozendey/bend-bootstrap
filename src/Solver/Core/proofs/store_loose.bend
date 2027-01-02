import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_chain.bend as Ch

import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/table.bend as Tb
import ./store_rows.bend as Sto
import ../../../Shared/proofs/double.bend as Do
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/arith.bend as A
import ../../../Shared/proofs/logic.bend as Lo

# How many indexes a term needs, by its number
# ============================================

# Numbers
# -------
def min_go(b: Bool, x: U32, e: {U32.is_lt(x, 3) == b : Bool}) -> {U32.min(x, 3) == Bool.pick(U32, b, x, 3) : U32}:
  match x:
    case U32{_}:
      %e : {Bool.pick(U32, U32.is_lt(x, 3), x, 3) == Bool.pick(U32, _, x, 3) : U32}
      {==}

# The number of a term
# --------------------

# P holds, unless b
type Far<-b: Bool, -P: Data> is Data:
  Far.near{e: K.Yes(b)}
  Far.yes{p: P}

def far_is(-b: Bool, -P: Data, f: Far<b, P>, h: K.No(b)) -> P:
  match f:
    case Far.near{e}:
      K.ff(P, (%h : {_ == True{} : Bool}; e))
    case Far.yes{p}:
      p

# l: what the number t or its row says. n: how many indexes the term needs
type Weight<-m: St.M, -t: U32, -n: Nat> is Data:
  Weight{
    l: U32, el: {S.Ref.loose(t) == U32.min(l, 3) : U32}, nl: {U32.to_nat(l) == n : Nat}, fl: K.Yes(B.Fits(24n, l)),
    far: Far<U32.is_lt(l, 3), {S.Loose.go(Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n), St.st(m), t) == (St.st(m), l) : S.St & U32}>}

type Loosed<-m: St.M, -r: S.St & U32, -n: Nat> is Data:
  Loosed{l: U32, e: {r == (St.st(m), l) : S.St & U32}, nl: {U32.to_nat(l) == n : Nat}, fl: K.Yes(B.Fits(24n, l))}

def loosed(+m: St.M, +t: U32, -n: Nat, w: Weight<m, t, n>) -> Loosed<m, S.Loose.of(St.st(m), t), n>:
  match w:
    case Weight{+l, +el, +nl, +fl, far}:
      -t2 = S.Ref.loose(t)
      -t1 = Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n)
      By.bool.of(U32.is_lt(l, 3), b => Loosed<m, S.Loose.of(St.st(m), t), n>, +eb => (+e2 = Equal.trans(U32, t2, U32.min(l, 3), l, el, min_go(True{}, l, eb)); Loosed{l, (%Equal.sym(U32, t2, l, e2) : {S.Loose.go(Bool.pick(Nat, U32.is_lt(_, 3), 0n, t1), St.st(m), t) == (St.st(m), l) : S.St & U32}; %Equal.sym(Bool, U32.is_lt(l, 3), True{}, eb) : {S.Loose.go(Bool.pick(Nat, _, 0n, t1), St.st(m), t) == (St.st(m), l) : S.St & U32}; %Equal.sym(U32, t2, l, e2) : {(St.st(m), _) == (St.st(m), l) : S.St & U32}; {==}), nl, fl}), +eb => Loosed{l, (%Equal.sym(U32, t2, 3, (%min_go(False{}, l, eb) : {t2 == _ : U32}; el)) : {S.Loose.go(Bool.pick(Nat, U32.is_lt(_, 3), 0n, t1), St.st(m), t) == (St.st(m), l) : S.St & U32}; far_is(U32.is_lt(l, 3), {S.Loose.go(t1, St.st(m), t) == (St.st(m), l) : S.St & U32}, far, eb)), nl, fl})

def closed_zero(+t: U32, h: K.Yes(S.Ref.is_closed(t))) -> {S.Ref.loose(t) == 0 : U32}:
  Q.eq.of(S.Ref.loose(t), 0, (%B.closed_loose(t) : {_ == True{} : Bool}; h))

# no index bits: no index
def weight_zero(-m: St.M, +t: U32, -n: Nat, w: Weight<m, t, n>, h: K.Yes(S.Ref.is_closed(t))) -> {n == 0n : Nat}:
  match w:
    case Weight{+l, el, nl, _, _}:
      %nl : {_ == 0n : Nat}
      %By.bool(U32.is_lt(l, 3), b => @h2: {Bool.pick(U32, b, l, 3) == 0 : U32} -> {l == 0 : U32}, h2 => h2, h2 => K.ff({l == 0 : U32}, Equal.cong(U32, Bool, z2 => U32.is_zero(z2), 3, 0, h2)))(Equal.trans(U32, Bool.pick(U32, U32.is_lt(l, 3), l, 3), U32.min(l, 3), 0, Equal.sym(U32, U32.min(l, 3), Bool.pick(U32, U32.is_lt(l, 3), l, 3), min_go(U32.is_lt(l, 3), l, {==})), (%el : {_ == 0 : U32}; closed_zero(t, h)))) : {U32.to_nat(l) == U32.to_nat(_) : Nat}
      {==}

def tight(-m: St.M, +t: U32, h: K.Yes(S.Ref.is_closed(t))) -> Weight<m, t, 0n>:
  Weight{0, closed_zero(t, h), {==}, {==}, Far.near{{==}}}

def weight_eq(-m: St.M, -t: U32, -T: Bk.Term, -T2: Bk.Term, e: {T == T2 : Bk.Term}, w: Weight<m, t, Mg.Term.loose(T2)>) -> Weight<m, t, Mg.Term.loose(T)>:
  %Equal.sym(Bk.Term, T, T2, e) : Weight<m, t, Mg.Term.loose(_)>
  w

def weight_leaf(k: Nat, -m: St.M, -N: Mg.Names, +t: U32, ek: {Mg.Knd(t) == k : Nat}, f: {Mg.Form(k) == 0n : Nat}, +ok: K.Yes(Mg.Leaf.ok(N, k, t))) -> Weight<m, t, Mg.Term.loose(Mg.Leaf(N, k, S.Ref.at(t)))>:
  -t7 = S.Ref.is(t, S.K.VAR())
  -t6 = U32.is_lt(S.Ref.at(t), S.LEVELS())
  +t5 = Mg.Ref.is_new(t)
  -t4 = Mg.Names.has(N, S.Ref.at(t))
  +t3 = S.Ref.is_closed(t)
  Tb.of(~Mg.Form, 0n, k => @ek: {Mg.Knd(t) == k : Nat} -> @+ok: K.Yes(Mg.Leaf.ok(N, k, t)) -> Weight<m, t, Mg.Term.loose(Mg.Leaf(N, k, S.Ref.at(t)))>, k, f, m => {==}, ((ek => ok => tight(m, t, K.and.l(t3, t4, K.and.r(Bool.not(t5), Bool.and(t3, t4), ok)))), (ek => ok => tight(m, t, K.and.r(Bool.not(t5), t3, ok))), (ek => ok => tight(m, t, K.and.l(t3, t4, K.and.r(Bool.not(t5), Bool.and(t3, t4), ok)))), (ek => ok => tight(m, t, K.and.l(t3, t5, ok))), (ek => ok => tight(m, t, K.and.r(Bool.not(t5), t3, ok))), (ek => +ok => (+t1 = K.and.r(Bool.not(t5), Bool.and(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)), t6), ok); +t2 = K.and.r(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)), t6, t1); (+x = S.Ref.at(t); +en = Na.inc.to(x, 4294967295, Q.lt.trans(x, S.LEVELS(), 4294967295, t2, {==})); Weight{U32.inc(x), Q.eq.of(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3), K.and.l(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)), t6, t1)), en, B.fits_nat(24n, U32.inc(x), (%Equal.sym(Nat, U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), en) : K.Yes(Nat.is_lt(_, P.Pow(24n))); K.le_lt(1n+U32.to_nat(x), U32.to_nat(S.LEVELS()), P.Pow(24n), K.lt.le(U32.to_nat(x), U32.to_nat(S.LEVELS()), Q.lt.nat(x, S.LEVELS(), t2)), B.nat_fits(24n, S.LEVELS(), {==})))), Far.yes{(%Equal.sym(Bool, t7, True{}, (%{{==} : {Nat.is_eq(23n, U32.to_nat(S.K.VAR())) == True{} : Bool}} : {t7 == _ : Bool}; %ek : {t7 == Nat.is_eq(_, U32.to_nat(S.K.VAR())) : Bool}; Na.eq.to(S.Ref.kind(t), S.K.VAR()))) : {S.Loose.go(Bool.pick(Nat, _, 1n, 2n), St.st(m), t) == (St.st(m), U32.inc(x)) : S.St & U32}; {==})}}))), Unit{}))(ek)(ok)

def weight_row(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +j: Nat, f: {Mg.Form(Mg.Knd(t)) == 1n+j : Nat}, +mm: U32, +a: U32, +b: U32, +cc: U32, -T: Bk.Term, +r: Mg.Rowed<w, t, mm, a, b, cc, T>
) -> Weight<m, t, Mg.Term.loose(T)>:
  match r:
    case Mg.Rowed{+in, +km, +lm, +cl, +nf}:
      Weight{S.Mask.loose(mm), lm, cl, B.mloose_fits(mm),
        Far.yes{(%Equal.sym(Bool, S.Ref.is(t, S.K.VAR()), False{}, By.bool.of(S.Ref.is(t, S.K.VAR()), b2 => K.No(b2), h => K.succ.zero(K.No(True{}), j, Equal.sym(Nat, 0n, 1n+j, (%Q.eq.of(S.Ref.kind(t), S.K.VAR(), h) : {Mg.Form(U32.to_nat(_)) == 1n+j : Nat}; f))), h => {==})) : {S.Loose.go(Bool.pick(Nat, _, 1n, 2n), St.st(m), t) == (St.st(m), S.Mask.loose(mm)) : S.St & U32};
              %Equal.sym(S.View, S.Row.view(St.st(m), t), St.View.st(m, mm, a, b, cc), St.view_is(c, w, m, ok, t, mm, a, b, cc, T, r)) : {S.Loose.row(_) == (St.st(m), S.Mask.loose(mm)) : S.St & U32};
              {==})}}

def weigh(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T)) -> Weight<m, t, Mg.Term.loose(T)>:
  match p:
    case Mg.Is.leaf{f, lo, eq, _}:
      weight_eq(m, t, T, Mg.Leaf(St.Ctx.N(c), Mg.Knd(t), S.Ref.at(t)), eq, weight_leaf(Mg.Knd(t), m, St.Ctx.N(c), t, {==}, f, lo))
    case Mg.Is.a{mm, a, b, cc, X, f, r, _, _}:
      weight_row(c, w, m, ok, t, 0n, f, mm, a, b, cc, T, r)
    case Mg.Is.b{mm, a, b, cc, X, f, r, _, _, _}:
      weight_row(c, w, m, ok, t, 1n, f, mm, a, b, cc, T, r)
    case Mg.Is.ab{mm, a, b, cc, X, Y, f, r, _, _, _, _}:
      weight_row(c, w, m, ok, t, 2n, f, mm, a, b, cc, T, r)
    case Mg.Is.bc{mm, a, b, cc, X, Y, f, r, _, _, _, _}:
      weight_row(c, w, m, ok, t, 3n, f, mm, a, b, cc, T, r)
    case Mg.Is.abc{mm, a, b, cc, X, Y, Z, f, r, _, _, _, _}:
      weight_row(c, w, m, ok, t, 4n, f, mm, a, b, cc, T, r)
    case Mg.Is.labs{+ks, _, h, _, eq}:
      weight_eq(m, t, T, Bk.Term.Enu{ks}, eq, tight(m, t, h))

# Of two parts
# ------------

def fits_zero(+x: U32, h: K.Yes(B.Fits(0n, x))) -> K.Yes(U32.is_zero(x)):
  %Equal.sym(Bool, U32.is_zero(x), Nat.is_eq(U32.to_nat(x), 0n), Na.eq.to(x, 0)) : K.Yes(_)
  %Equal.sym(Nat, U32.to_nat(x), 0n, K.lt.one(U32.to_nat(x), B.nat_fits(0n, x, h))) : K.Yes(Nat.is_eq(_, 0n))
  {==}

def gt_le(a: Nat, b: Nat, h: K.Yes(Nat.is_gt(a, b))) -> K.Yes(Nat.is_le(b, a)):
  match a b:
    case 0n 0n:
      K.ff(K.Yes(Nat.is_le(0n, 0n)), h)
    case 0n 1n++b:
      K.ff(K.Yes(Nat.is_le(1n+b, 0n)), h)
    case 1n++a 0n:
      {==}
    case 1n+a 1n+b:
      gt_le(a, b, h)

def gt_sub(a: Nat, b: Nat, h: K.No(Nat.is_gt(a, b))) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n++a 0n:
      K.ff({Nat.sub(1n+a, 0n) == 0n : Nat}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+a 1n+b:
      gt_sub(a, b, h)

def less(+x: U32, +d: Nat, +fd: K.Yes(N.fits(32n, d))) -> {U32.to_nat(S.U32.less(x, U.U(d))) == Nat.sub(U32.to_nat(x), d) : Nat}:
  -t1 = Nat.sub(U32.to_nat(x), d)
  %Equal.sym(Bool, U32.is_gt(x, U.U(d)), Nat.is_gt(U32.to_nat(x), d), (%U321.to.from(d, fd) : {U32.is_gt(x, U.U(d)) == Nat.is_gt(U32.to_nat(x), _) : Bool}; {\{U32: +a => \{U32: +b2 => (%Q.cmp.to(32n, a, b2) : {Cmp.is_gt(Word.cmp(32n, a, b2)) == Cmp.is_gt(_) : Bool}; {==}); \{}}; \{}} : @x2: U32 -> @y2: U32 -> {U32.is_gt(x2, y2) == Nat.is_gt(U32.to_nat(x2), U32.to_nat(y2)) : Bool}}(x, U.U(d)))) : {U32.to_nat(Bool.pick(U32, _, U32.sub(x, U.U(d)), 0)) == t1 : Nat}
  By.bool.of(Nat.is_gt(U32.to_nat(x), d), b => {U32.to_nat(Bool.pick(U32, b, U32.sub(x, U.U(d)), 0)) == t1 : Nat}, h => (+n = U32.to_nat(x); %U321.back(x) : {U32.to_nat(U32.sub(_, U.U(d))) == Nat.sub(n, d) : Nat}; %Equal.sym(U32, U32.sub(U.U(n), U.U(d)), U.U(Nat.sub(n, d)), U.sub(n, d, gt_le(n, d, h))) : {U32.to_nat(_) == Nat.sub(n, d) : Nat}; U321.to.from(Nat.sub(n, d), N.fits.le(32n, Nat.sub(n, d), n, A.sub.le(n, d), Do.fits.u32(x)))), h => Equal.sym(Nat, t1, 0n, gt_sub(U32.to_nat(x), d, h)))

def most_if(b: Bool, a: Nat, c: Nat, h: {Nat.is_lt(a, c) == b : Bool}) -> {Bool.pick(Nat, b, c, a) == Nat.max(a, c) : Nat}:
  match b a c:
    case True{} 0n _:
      {==}
    case False{} _ 0n:
      {==}
    case False{} 0n 1n++c:
      K.ff({0n == 1n+c : Nat}, Equal.sym(Bool, True{}, b, h))
    case True{} 1n++a 0n:
      K.ff({0n == 1n+a : Nat}, h)
    case True{} 1n++a 1n++c:
      %most_if(b, a, c, h) : {1n+c == 1n+_ : Nat}
      {==}
    case False{} 1n++a 1n++c:
      %most_if(b, a, c, h) : {1n+a == 1n+_ : Nat}
      {==}

def max(+x: U32, +y: U32) -> {U32.to_nat(U32.max(x, y)) == Nat.max(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  %Equal.sym(U32, U32.max(x, y), Bool.pick(U32, U32.is_lt(x, y), y, x), U321.max.is(x, y)) : {U32.to_nat(_) == Nat.max(U32.to_nat(x), U32.to_nat(y)) : Nat}
  %Equal.sym(Nat, U32.to_nat(Bool.pick(U32, U32.is_lt(x, y), y, x)), Bool.pick(Nat, U32.is_lt(x, y), U32.to_nat(y), U32.to_nat(x)), By.bool(U32.is_lt(x, y), b => {U32.to_nat(Bool.pick(U32, b, y, x)) == Bool.pick(Nat, b, U32.to_nat(y), U32.to_nat(x)) : Nat}, {==}, {==})) : {_ == Nat.max(U32.to_nat(x), U32.to_nat(y)) : Nat}
  most_if(U32.is_lt(x, y), U32.to_nat(x), U32.to_nat(y), Equal.sym(Bool, U32.is_lt(x, y), Nat.is_lt(U32.to_nat(x), U32.to_nat(y)), Na.lt.to(x, y)))

def max_24(+x: U32, +y: U32, fx: K.Yes(B.Fits(24n, x)), fy: K.Yes(B.Fits(24n, y))) -> K.Yes(B.Fits(24n, U32.max(x, y))):
  %Equal.sym(U32, U32.max(x, y), Bool.pick(U32, U32.is_lt(x, y), y, x), U321.max.is(x, y)) : K.Yes(B.Fits(24n, _))
  By.bool(U32.is_lt(x, y), b => K.Yes(B.Fits(24n, Bool.pick(U32, b, y, x))), fy, fx)

def less_24(+x: U32, +d: Nat, +fd: K.Yes(N.fits(32n, d)), fx: K.Yes(B.Fits(24n, x))) -> K.Yes(B.Fits(24n, S.U32.less(x, U.U(d)))):
  B.fits_nat(24n, S.U32.less(x, U.U(d)),
    (%Equal.sym(Nat, U32.to_nat(S.U32.less(x, U.U(d))), Nat.sub(U32.to_nat(x), d), less(x, d, fd)) : K.Yes(Nat.is_lt(_, P.Pow(24n)));
     K.le_lt(Nat.sub(U32.to_nat(x), d), U32.to_nat(x), P.Pow(24n), A.sub.le(U32.to_nat(x), d), B.nat_fits(24n, x, fx))))

# of a, and of b under d binders
def pair(
  +m: St.M, +a: U32, +b: U32, +d: Nat, +fd: K.Yes(N.fits(32n, d)), -x: Nat, -y: Nat, +wa: Weight<m, a, x>, +wb: Weight<m, b, y>
) -> Loosed<m, S.Loose.pair(St.st(m), a, b, U.U(d)), Nat.max(x, Nat.sub(y, d))>:
  -t6 = S.Loose.of(St.st(m), a)
  -t5 = K.Yes(S.Ref.is_closed(b))
  -t4 = K.Yes(S.Ref.is_closed(a))
  -t2 = Nat.max(x, Nat.sub(y, d))
  By.bool.of(S.Ref.is_closed(U32.or(a, b)), z => Loosed<m, S.Loose.pair.if(z, St.st(m), a, b, U.U(d)), t2>, +ez => (+q = {(+x2 = U32.and(a, 1610612736); +y2 = U32.and(b, 1610612736); +q2 = Ch.or_zero(x2, y2, Ch.zero_fits(U32.or(x2, y2), (%Lo.u32.and.or(a, b, 1610612736) : K.Yes(U32.is_zero(_)); ez))); (fits_zero(x2, K.p2.fst(K.Yes(B.Fits(0n, x2)), K.Yes(B.Fits(0n, y2)), q2)), fits_zero(y2, K.p2.snd(K.Yes(B.Fits(0n, x2)), K.Yes(B.Fits(0n, y2)), q2)))) : K.P2(t4, t5)}; Loosed{0, {==}, (%Equal.sym(Nat, x, 0n, weight_zero(m, a, x, wa, K.p2.fst(t4, t5, q))) : {0n == Nat.max(_, Nat.sub(y, d)) : Nat}; %Equal.sym(Nat, y, 0n, weight_zero(m, b, y, wb, K.p2.snd(t4, t5, q))) : {0n == Nat.sub(_, d) : Nat}; Equal.sym(Nat, Nat.sub(0n, d), 0n, By.nat(d, d2 => {Nat.sub(0n, d2) == 0n : Nat}, {==}, _ => {==}))), {==}}), ez => {\{Loosed: +l => e => nl => fl => \{Loosed: +l2 => e2 => nl2 => fl2 => (+t1 = S.U32.less(l2, U.U(d)); -t3 = U32.to_nat(U32.max(l, t1)); (%Equal.sym(S.St & U32, t6, (St.st(m), l), e) : Loosed<m, S.Loose.pair.a(b, U.U(d), _), t2>; %Equal.sym(S.St & U32, S.Loose.of(St.st(m), b), (St.st(m), l2), e2) : Loosed<m, S.Loose.pair.b(l, U.U(d), _), t2>; Loosed{U32.max(l, t1), {==}, (%nl : {t3 == Nat.max(_, Nat.sub(y, d)) : Nat}; %nl2 : {t3 == Nat.max(U32.to_nat(l), Nat.sub(_, d)) : Nat}; %less(l2, d, fd) : {t3 == Nat.max(U32.to_nat(l), _) : Nat}; max(l, t1)), max_24(l, t1, fl, less_24(l2, d, fd, fl2))})); \{}}; \{}} : @la2: Loosed<m, t6, x> -> @lb2: Loosed<m, S.Loose.of(St.st(m), b), y> -> Loosed<m, S.Loose.pair.a(b, U.U(d), t6), t2>}(loosed(m, a, x, wa), loosed(m, b, y, wb)))
