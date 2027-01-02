import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../../Shared/proofs/nat.bend as Nn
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
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By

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
      Ar.no({Bool.not(b) == a : Bool}, h)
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
    case 1n++e 1n++p WCon{_, +t} WCon{_, +u}:
      low_or(e, p, t, u, h)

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

# the sum of two numbers of d bits
type Sum<-n: U32, -k: U32, -d: Nat> is Data:
  Sum{e: {U32.to_nat(U32.add(n, k)) == Nat.add(U32.to_nat(n), U32.to_nat(k)) : Nat}, l: {Nat.is_lt(U32.to_nat(U32.add(n, k)), P.Pow(1n+d)) == True{} : Bool}}

type Joined<-n: U32, -k: U32> is Data:
  Joined{e: {U32.to_nat(U32.add(n, k)) == Nat.add(U32.to_nat(n), U32.to_nat(k)) : Nat}, l: {U32.is_lt(U32.add(n, k), 2147483648) == True{} : Bool}}

def joined(+n: U32, +k: U32, h: {U32.is_lt(U32.or(n, k), 536870912) == True{} : Bool}) -> Joined<n, k>:
  {\{Tuple: +hn => +hk => {\{Sum: e2 => l => Joined{e2, (%Equal.sym(Bool, U32.is_lt(U32.add(n, k), U32{Si.One(31n, 32n)}), Nat.is_lt(U32.to_nat(U32.add(n, k)), U32.to_nat(U32{Si.One(31n, 32n)})), Nn.lt.to(U32.add(n, k), U32{Si.One(31n, 32n)})) : {_ == True{} : Bool}; %Equal.sym(Nat, U32.to_nat(U32{Si.One(31n, 32n)}), P.Pow(31n), Si.one_nat(31n, 32n, {==})) : {Nat.is_lt(U32.to_nat(U32.add(n, k)), _) == True{} : Bool}; K.lt.le.lt(U32.to_nat(U32.add(n, k)), P.Pow(30n), P.Pow(31n), l, Kp.pow_le(30n, 31n, {==})))}; \{}} : @s2: Sum<n, k, 29n> -> Joined<n, k>}((+a = U32.to_nat(n); +b = U32.to_nat(k); +e: {U32.to_nat(U32.add(n, k)) == Nat.add(a, b) : Nat} = (%Nn.from.to(n) : {U32.to_nat(U32.add(_, k)) == Nat.add(a, b) : Nat}; %Nn.from.to(k) : {U32.to_nat(U32.add(U.U(a), _)) == Nat.add(a, b) : Nat}; %Equal.sym(U32, U32.add(U.U(a), U.U(b)), U.U(Nat.add(a, b)), U.add(a, b)) : {U32.to_nat(_) == Nat.add(a, b) : Nat}; U321.to.from(Nat.add(a, b), P.fits_below(Nat.add(a, b), P.Pow(1n+29n), sum_lt(U32.to_nat(n), U32.to_nat(k), P.Pow(29n), B.nat_fits(29n, n, hn), B.nat_fits(29n, k, hk)), (%K.le.sub(1n+(1n+29n), 32n, {==}) : {N.fits(_, P.Pow(1n+29n)) == True{} : Bool}; N.fits.more(1n+(1n+29n), Nat.sub(32n, 1n+(1n+29n)), P.Pow(1n+29n), Kp.pow_fits_go(1n+29n)))))); Sum{e, (%Equal.sym(Nat, U32.to_nat(U32.add(n, k)), Nat.add(a, b), e) : {Nat.is_lt(_, P.Pow(1n+29n)) == True{} : Bool}; sum_lt(U32.to_nat(n), U32.to_nat(k), P.Pow(29n), B.nat_fits(29n, n, hn), B.nat_fits(29n, k, hk)))})); \{}} : @p2: K.P2({B.Fits(29n, n) == True{} : Bool}, {B.Fits(29n, k) == True{} : Bool}) -> Joined<n, k>}({\{U32: x2 => \{U32: y2 => h2 => low_or(29n, 32n, x2, y2, h2); \{}}; \{}} : @x3: U32 -> @y3: U32 -> @h2: {B.Fits(29n, U32.or(x3, y3)) == True{} : Bool} -> K.P2({B.Fits(29n, x3) == True{} : Bool}, {B.Fits(29n, y3) == True{} : Bool})}(n, k, Si.fits_one(29n, U32.or(n, k), {==}, h)))

def loose_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term) -> {Mg.Term.loose(Mg.Sucs(n, s, u, X)) == Mg.Term.loose(X) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++n:
      %Equal.sym(Nat, Mg.Term.loose(Mg.Sucs(n, s, u, X)), Mg.Term.loose(X), loose_sucs(n, s, u, X)) : {Mg.Most(_, 0n) == Mg.Term.loose(X) : Nat}
      By.nat(Mg.Term.loose(X), a => {Mg.Most(a, 0n) == a : Nat}, {==}, a => {==})

def below_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +l: Nat) -> {Mg.Term.below(Mg.Sucs(n, s, u, X), l) == Mg.Term.below(X, l) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++n:
      %Equal.sym(Bool, Mg.Term.below(Mg.Sucs(n, s, u, X), l), Mg.Term.below(X, l), below_sucs(n, s, u, X, l)) : {Bool.and(_, True{}) == Mg.Term.below(X, l) : Bool}
      By.bool(Mg.Term.below(X, l), a => {Bool.and(a, True{}) == a : Bool}, {==}, {==})

def sucs_add(m: Nat, +n: Nat, -s: Mg.Name, -u: Mg.Name, -x: Bk.Term) -> {Mg.Sucs(m, s, u, Mg.Sucs(n, s, u, x)) == Mg.Sucs(Nat.add(m, n), s, u, x) : Bk.Term}:
  match m:
    case 0n:
      {==}
    case 1n++m:
      Equal.cong(Bk.Term, Bk.Term, y => Mg.Suc(s, u, y), Mg.Sucs(m, s, u, Mg.Sucs(n, s, u, x)), Mg.Sucs(Nat.add(m, n), s, u, x), sucs_add(m, n, s, u, x))

# a row of n successors
def run_at(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, +hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, hz: {U32.is_zero(n) == False{} : Bool},
  pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A), -r: S.St & U32, l: Lo.Loosed<m, r, Mg.Term.loose(A)>
) -> Tw.Done<c, w, m, S.Mk.suc.at(r, n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  match l:
    case Lo.Loosed{+l, e, nl, fl}:
      %Equal.sym(S.St & U32, r, (St.st(m), l), e) : Tw.Done<c, w, m, S.Mk.suc.at(_, n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>
      +kn = Mk.knows(c, w, m, ok)
      +nn = By.bool(Mg.Ref.is_new(n), b => @h2: {Bool.not(b) == True{} : Bool} -> {b == False{} : Bool}, h2 => Equal.sym(Bool, False{}, True{}, h2), h2 => {==})(Op.old_not(n, hn))
      {\{Tw.Built.dead: w2 => m2 => e2 => ok2 => la => ol => el => Tw.Done.dead{w2, m2, e2, ok2, la, ol, el}; \{Tw.Built.yes: w2 => +m2 => +t => e2 => ok2 => +la => ol => \{Tw.Row: +mm => +ek => _ => _ => r2 => Tw.Done.yes{w2, m2, t, e2, ok2, la, ol, Mg.Is.b{mm, n, a, 0, A, (%Equal.sym(Nat, Mg.Knd(t), 14n, ek) : {Mg.Form(_) == 2n : Nat}; {==}), r2, Tw.up(c, w, m, w2, m2, la, a, A, pa), (%Equal.sym(Nat, Mg.Knd(t), 14n, ek) : {Mg.Row.b.ok(_, n, A) == True{} : Bool}; (%Equal.sym(Bool, U32.is_zero(n), False{}, hz) : {Bool.and(Bool.not(_), U32.is_lt(n, 2147483648)) == True{} : Bool}; hn)), (%Equal.sym(Nat, Mg.Knd(t), 14n, ek) : {Mg.Made1(St.Ctx.N(c), 14n, 0, n, A) == Mg.Made1(St.Ctx.N(c), _, mm, n, A) : Bk.Term}; {==})}}; \{}}; \{}}} : @g2: Tw.Built<c, w, m, S.Mk(St.st(m), U.U(14n), 0, n, a, 0, l), 0, 14n, n, a, 0, Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)> -> Tw.Done<c, w, m, S.Mk(St.st(m), U.U(14n), 0, n, a, 0, l), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>}(Tw.build(c, w, m, ok, 14n, 0, n, a, 0, l, Mg.Made1(St.Ctx.N(c), 14n, 0, n, A), {==}, Tw.kind_ok(14n, {==}), (%Equal.sym(Nat, Mg.Term.loose(Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)), Mg.Term.loose(A), loose_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), A)) : {U32.to_nat(l) == _ : Nat}; nl), fl, Tw.older_or(n, U32.or(a, 0), St.Ctx.checks(c), Ma.older_small(c, kn, n, nn), Tw.older_or(a, 0, St.Ctx.checks(c), oa, Tw.older_zero(c, kn))), (%Equal.sym(Bool, Mg.Term.below(Mg.Made1(St.Ctx.N(c), 14n, 0, n, A), 0n), Mg.Term.below(A, 0n), below_sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), A, 0n)) : {Bool.or(Mg.Ref.is_new(U32.or(n, U32.or(a, 0))), _) == True{} : Bool}; Ma.old_small(n, U32.or(a, 0), Mg.Term.below(A, 0n), nn, Tw.old_right(a, Mg.Term.below(A, 0n), na)))))

def run_of(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, hz: {U32.is_zero(n) == False{} : Bool},
  +pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A)
) -> Tw.Done<c, w, m, S.Mk.suc.at(S.Loose.of(St.st(m), a), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  run_at(c, w, m, ok, n, a, A, hn, hz, pa, oa, na, S.Loose.of(St.st(m), a), Lo.loosed(m, a, Mg.Term.loose(A), Lo.weigh(c, w, m, ok, a, A, pa)))

def old(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T)) -> Tw.Old(t, T):
  match ok:
    case St.Ok{no, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      By.bool.of(Mg.Ref.is_new(t), b => {Bool.or(b, Mg.Term.below(T, 0n)) == True{} : Bool}, e => {==}, e => Si.old(St.Ctx.N(c), no, w, t, T, p, e))

type Olders<-c: St.Ctx, -a: U32, -b: U32> is Data:
  Olders{a: St.Older(c, a), b: St.Older(c, b)}

def olders(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>, +a: U32, +b: U32, h: St.Older(c, U32.or(a, b))) -> Olders<c, a, b>:
  match kn:
    case Mk.Knows{+x, +e}:
      +g: {Bool.or(x, Bool.not(Bool.or(Mg.Ref.is_new(a), Mg.Ref.is_new(b)))) == True{} : Bool} =
        (%Tw.new_or(a, b) : {Bool.or(x, Bool.not(_)) == True{} : Bool};
         %Equal.sym(Bool, x, St.Ctx.checks(c), e) : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, b)))) == True{} : Bool};
         h)
      Olders{(%e : {Bool.or(_, Bool.not(Mg.Ref.is_new(a))) == True{} : Bool}; By.bool(x, k => @h2: {Bool.or(k, Bool.not(Bool.or(Mg.Ref.is_new(a), Mg.Ref.is_new(b)))) == True{} : Bool} -> {Bool.or(k, Bool.not(Mg.Ref.is_new(a))) == True{} : Bool}, h2 => {==}, h2 => or_left(Mg.Ref.is_new(a), Mg.Ref.is_new(b), h2))(g)),
        (%e : {Bool.or(_, Bool.not(Mg.Ref.is_new(b))) == True{} : Bool}; By.bool(x, k2 => @h3: {Bool.or(k2, Bool.not(Bool.or(Mg.Ref.is_new(a), Mg.Ref.is_new(b)))) == True{} : Bool} -> {Bool.or(k2, Bool.not(Mg.Ref.is_new(b))) == True{} : Bool}, h3 => {==}, h3 => or_right(Mg.Ref.is_new(a), Mg.Ref.is_new(b), h3))(g))}

# what a row says of its parts
type Row2<-c: St.Ctx, -m: St.M, -t: U32, -mm: U32, -a: U32, -b: U32, -cc: U32> is Data:
  Row2{v: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, cc} : S.View}, a: St.Older(c, a), b: St.Older(c, b)}

def row(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +mm: U32, +a: U32, +b: U32, +cc: U32, -T: Bk.Term, r: Mg.Rowed<w, t, mm, a, b, cc, T>) -> Row2<c, m, t, mm, a, b, cc>:
  match r:
    case Mg.Rowed{+in, _, _, _, _}:
      +kn = Mk.knows(c, w, m, ok)
      {\{Olders: x2 => y => {\{Olders: y2 => _ => Row2{St.view_is(c, w, m, ok, t, mm, a, b, cc, T, r), x2, y2}; \{}} : @h2: Olders<c, b, cc> -> Row2<c, m, t, mm, a, b, cc>}(olders(c, kn, b, cc, y)); \{}} : @h3: Olders<c, a, U32.or(b, cc)> -> Row2<c, m, t, mm, a, b, cc>}(olders(c, kn, a, U32.or(b, cc), {\{Mk.Knows: +x => +e => \{R.Whole: _ => _ => op => _ => _ => _ => (%e : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc))))) == True{} : Bool}; Mk.and_l(Bool.or(x, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc))))), Bool.or(Bool.not(U32.is_eq(U32.shrn(mm, 27n), 24)), S.Ref.is_closed(b)), (%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {St.Parts.ok(_, mm, a, b, cc) == True{} : Bool}; op))); \{}}; \{}} : @kn2: Mk.Knows<St.Ctx.checks(c)> -> @o2: R.Whole<St.Ctx.checks(c), w, St.M.rows(m), Mg.Idx(t), mm, a, b, cc> -> St.Older(c, U32.or(a, U32.or(b, cc)))}(kn, R.whole(St.Ctx.checks(c), St.Mark(m), w, w, St.M.rows(m), Mg.Idx(t), mm, a, b, cc, in, St.ok_rows(c, w, m, ok)))))

# n successors of any term
# ------------------------

def suc_zero(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, hz: {U32.is_zero(n) == True{} : Bool}, pa: St.Is(c, w, a, A), oa: St.Older(c, a)
) -> Tw.Done<c, w, m, (St.st(m), a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  %Equal.sym(U32, n, 0, U.zero.eq(n, hz)) : Tw.Done<c, w, m, (St.st(m), a), Mg.Made1(St.Ctx.N(c), 14n, 0, _, A)>
  Tw.Done.yes{w, m, a, {==}, ok, Si.refl(w, m), oa, pa}

def suc_view(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, +hz: {U32.is_zero(n) == False{} : Bool},
  pa: St.Is(c, w, a, A), oa: St.Older(c, a), na: Tw.Old(a, A), v: Mg.View1b<St.Ctx.N(c), w, a, 14n, A>
) -> Tw.Done<c, w, m, S.Mk.suc.view(S.Row.view(St.st(m), a), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  match v:
    case Mg.View1b{+mm, +k, +y, +cc, +Y, r, +py, _, eq}:
      {\{Row2: v2 => _ => oy => (%Equal.sym(S.View, S.Row.view(St.st(m), a), S.View{St.st(m), mm, k, y, cc}, v2) : Tw.Done<c, w, m, S.Mk.suc.view(_, n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>; By.bool.of(Bool.and(S.Ref.is_closed(y), U32.is_lt(U32.or(n, k), 536870912)), b => Tw.Done<c, w, m, S.Mk.suc.join(b, St.st(m), n, a, k, y), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>, +eb => {\{Joined: +e => l => (%Equal.sym(Bk.Term, A, Mg.Made1(St.Ctx.N(c), 14n, 0, k, Y), eq) : Tw.Done<c, w, m, S.Mk.suc.at((St.st(m), 0), U32.add(n, k), y), Mg.Made1(St.Ctx.N(c), 14n, 0, n, _)>; %Equal.sym(Bk.Term, Mg.Sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Mg.Sucs(U32.to_nat(k), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y)), Mg.Sucs(Nat.add(U32.to_nat(n), U32.to_nat(k)), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y), sucs_add(U32.to_nat(n), U32.to_nat(k), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y)) : Tw.Done<c, w, m, S.Mk.suc.at((St.st(m), 0), U32.add(n, k), y), _>; %e : Tw.Done<c, w, m, S.Mk.suc.at((St.st(m), 0), U32.add(n, k), y), Mg.Sucs(_, Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y)>; run_at(c, w, m, ok, U32.add(n, k), y, Y, l, By.bool.of(U32.is_zero(U32.add(n, k)), b2 => {b2 == False{} : Bool}, e2 => Equal.trans(Bool, True{}, U32.is_zero(n), False{}, Equal.sym(Bool, U32.is_zero(n), True{}, (%Equal.sym(U32, n, 0, Si.zero_nat(n, By.nat(U32.to_nat(n), a2 => @h: {Nat.add(a2, U32.to_nat(k)) == 0n : Nat} -> {a2 == 0n : Nat}, h => {==}, p => h => Lo.nat_no({1n+p == 0n : Nat}, Nat.add(p, U32.to_nat(k)), h))(Equal.trans(Nat, Nat.add(U32.to_nat(n), U32.to_nat(k)), U32.to_nat(U32.add(n, k)), 0n, Equal.sym(Nat, U32.to_nat(U32.add(n, k)), Nat.add(U32.to_nat(n), U32.to_nat(k)), e), (%Equal.sym(U32, U32.add(n, k), 0, U.zero.eq(U32.add(n, k), e2)) : {U32.to_nat(_) == 0n : Nat}; {==}))))) : {U32.is_zero(_) == True{} : Bool}; {==})), hz), e2 => {==}), py, oy, old(c, w, m, ok, y, Y, py), (St.st(m), 0), Lo.Loosed{0, {==}, Equal.sym(Nat, Mg.Term.loose(Y), 0n, Si.tight(St.Ctx.N(c), w, y, Y, py, Mk.and_l(S.Ref.is_closed(y), U32.is_lt(U32.or(n, k), 536870912), eb))), {==}})); \{}} : @j2: Joined<n, k> -> Tw.Done<c, w, m, S.Mk.suc.at((St.st(m), 0), U32.add(n, k), y), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>}(joined(n, k, Mk.and_r(S.Ref.is_closed(y), U32.is_lt(U32.or(n, k), 536870912), eb))), +eb => run_of(c, w, m, ok, n, a, A, hn, hz, pa, oa, na))); \{}} : @r2: Row2<c, m, a, mm, k, y, cc> -> Tw.Done<c, w, m, S.Mk.suc.view(S.Row.view(St.st(m), a), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>}(row(c, w, m, ok, a, mm, k, y, cc, A, r))

def suc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term, +hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, +pa: St.Is(c, w, a, A), +oa: St.Older(c, a), +na: Tw.Old(a, A)
) -> Tw.Done<c, w, m, S.Mk.suc(St.st(m), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>:
  By.bool.of(U32.is_zero(n), b => Tw.Done<c, w, m, S.Mk.suc.go(Bool.pick(Nat, b, 0n, Bool.pick(Nat, S.Ref.is(a, S.K.SUC()), 1n, 2n)), St.st(m), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>, +eb => By.bool.of(S.Ref.is(a, S.K.SUC()), b2 => Tw.Done<c, w, m, S.Mk.suc.go(Bool.pick(Nat, True{}, 0n, Bool.pick(Nat, b2, 1n, 2n)), St.st(m), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>, e2 => suc_zero(c, w, m, ok, n, a, A, eb, pa, oa), e2 => suc_zero(c, w, m, ok, n, a, A, eb, pa, oa)), +eb => By.bool.of(S.Ref.is(a, S.K.SUC()), b2 => Tw.Done<c, w, m, S.Mk.suc.go(Bool.pick(Nat, False{}, 0n, Bool.pick(Nat, b2, 1n, 2n)), St.st(m), n, a), Mg.Made1(St.Ctx.N(c), 14n, 0, n, A)>, e2 => suc_view(c, w, m, ok, n, a, A, hn, eb, pa, oa, na, Mg.Is.view(St.Ctx.N(c), w, a, A, pa, 14n, Equal.cong(U32, Nat, z => U32.to_nat(z), S.Ref.kind(a), 14, Q.eq.of(S.Ref.kind(a), 14, e2)))), e2 => run_of(c, w, m, ok, n, a, A, hn, eb, pa, oa, na)))

# A pair
# ------

type Looks<-a: U32, -q: U32, -b: U32> is Data:
  Looks{a: {a == S.Lab.succ() : U32}, q: {q == 1 : U32}, b: {Mg.Knd(b) == 13n : Nat}}

def label_is(-c: St.Ctx, -w: Mg.Rows, -t: U32, -T: Bk.Term, -i: U32, ek: {Mg.Knd(t) == 15n : Nat}, ea: {S.Ref.at(t) == i : U32}, p: St.Is(c, w, t, T)) -> {T == Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), i)} : Bk.Term}:
  {\{Mg.View0: _ => eq => _ => (%ea : {T == Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), _)} : Bk.Term}; eq); \{}} : @v2: Mg.View0<St.Ctx.N(c), t, 15n, T> -> {T == Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), i)} : Bk.Term}}(Mg.Is.view(St.Ctx.N(c), w, t, T, p, 15n, ek))

def tup_view(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +d: U32, +A: Bk.Term, +D: Bk.Term,
  +pa: St.Is(c, w, S.Lab.succ(), A), +pd: St.Is(c, w, d, D), oa: St.Older(c, S.Lab.succ()), od: St.Older(c, d), v: Mg.View2<St.Ctx.N(c), w, d, 13n, D>
) -> Tw.Done<c, w, m, S.Mk.tup.view(S.Row.view(St.st(m), d), d), Bk.Term.Tup{Bk.Quan.Q1{}, A, D}>:
  match v:
    case Mg.View2{+mm, +x, +u, +cc, +X, Z, r, +px, pu, _, ed}:
      {\{Row2: v2 => ox => _ => (%Equal.sym(S.View, S.Row.view(St.st(m), d), S.View{St.st(m), mm, x, u, cc}, v2) : Tw.Done<c, w, m, S.Mk.tup.view(_, d), Bk.Term.Tup{Bk.Quan.Q1{}, A, D}>; By.bool.of(Bool.and(U32.is_eq(S.Quan.of(mm), 1), U32.is_eq(u, S.Lab.unit())), b => Tw.Done<c, w, m, S.Mk.tup.if(b, St.st(m), x, d), Bk.Term.Tup{Bk.Quan.Q1{}, A, D}>, +eb => (+eu = Q.eq.of(u, S.Lab.unit(), Mk.and_r(U32.is_eq(S.Quan.of(mm), 1), U32.is_eq(u, S.Lab.unit()), eb)); (%Equal.sym(Bk.Term, A, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}, label_is(c, w, S.Lab.succ(), A, 5, {==}, {==}, pa)) : Tw.Done<c, w, m, S.Mk.suc(St.st(m), 1, x), Bk.Term.Tup{Bk.Quan.Q1{}, _, D}>; %Equal.sym(Bk.Term, D, Bk.Term.Tup{Mg.Quan.of(mm), X, Z}, ed) : Tw.Done<c, w, m, S.Mk.suc(St.st(m), 1, x), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}, _}>; %Equal.sym(U32, S.Quan.of(mm), 1, Q.eq.of(S.Quan.of(mm), 1, Mk.and_l(U32.is_eq(S.Quan.of(mm), 1), U32.is_eq(u, S.Lab.unit()), eb))) : Tw.Done<c, w, m, S.Mk.suc(St.st(m), 1, x), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}, Bk.Term.Tup{Mg.Quan.up(U32.to_nat(_)), X, Z}}>; %Equal.sym(Bk.Term, Z, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 4)}, label_is(c, w, S.Lab.unit(), Z, 4, {==}, {==}, (%eu : St.Is(c, w, _, Z); pu))) : Tw.Done<c, w, m, S.Mk.suc(St.st(m), 1, x), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 5)}, Bk.Term.Tup{Bk.Quan.Q1{}, X, _}}>; suc(c, w, m, ok, 1, x, X, {==}, px, ox, old(c, w, m, ok, x, X, px)))), +eb => Tw.two(c, w, m, ok, 13n, 1, S.Lab.succ(), d, A, D, {==}, {==}, pa, pd, oa, od, old(c, w, m, ok, S.Lab.succ(), A, pa), old(c, w, m, ok, d, D, pd), {==}))); \{}} : @r2: Row2<c, m, d, mm, x, u, cc> -> Tw.Done<c, w, m, S.Mk.tup.view(S.Row.view(St.st(m), d), d), Bk.Term.Tup{Bk.Quan.Q1{}, A, D}>}(row(c, w, m, ok, d, mm, x, u, cc, D, r))

def tup(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +a: U32, +d: U32, +A: Bk.Term, +D: Bk.Term, hq: {S.Mask.keep(q) == q : U32},
  +pa: St.Is(c, w, a, A), +pd: St.Is(c, w, d, D), +oa: St.Older(c, a), +od: St.Older(c, d)
) -> Tw.Done<c, w, m, S.Mk.tup(St.st(m), q, a, d), Bk.Term.Tup{Mg.Quan.of(q), A, D}>:
  By.bool.of(Bool.and(Bool.and(U32.is_eq(a, S.Lab.succ()), U32.is_eq(q, 1)), S.Ref.is(d, S.K.TUP())), b => Tw.Done<c, w, m, S.Mk.tup.go(b, St.st(m), q, a, d), Bk.Term.Tup{Mg.Quan.of(q), A, D}>, +eb => {\{Looks: +ea => eq => ek => (%Equal.sym(U32, q, 1, eq) : Tw.Done<c, w, m, S.Mk.tup.view(S.Row.view(St.st(m), d), d), Bk.Term.Tup{Mg.Quan.of(_), A, D}>; tup_view(c, w, m, ok, d, A, D, (%ea : St.Is(c, w, _, A); pa), pd, (%ea : St.Older(c, _); oa), od, Mg.Is.view(St.Ctx.N(c), w, d, D, pd, 13n, ek))); \{}} : @l2: Looks<a, q, d> -> Tw.Done<c, w, m, S.Mk.tup.view(S.Row.view(St.st(m), d), d), Bk.Term.Tup{Mg.Quan.of(q), A, D}>}((+x = U32.is_eq(a, S.Lab.succ()); +y = U32.is_eq(q, 1); +g = Mk.and_l(Bool.and(x, y), S.Ref.is(d, S.K.TUP()), eb); Looks{Q.eq.of(a, S.Lab.succ(), Mk.and_l(x, y, g)), Q.eq.of(q, 1, Mk.and_r(x, y, g)), Equal.cong(U32, Nat, z => U32.to_nat(z), S.Ref.kind(d), 13, Q.eq.of(S.Ref.kind(d), 13, Mk.and_r(Bool.and(x, y), S.Ref.is(d, S.K.TUP()), eb)))})), eb => Tw.two(c, w, m, ok, 13n, q, a, d, A, D, {==}, hq, pa, pd, oa, od, old(c, w, m, ok, a, A, pa), old(c, w, m, ok, d, D, pd), {==}))
