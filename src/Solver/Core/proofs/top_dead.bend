import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../store.bend as S
import ../read.bend as R
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./top_data.bend as Da
import ../../../Shared/proofs/split.bend as By

# No step comes back
# ==================
#
# A store that has no step left makes no term, and none of the functions that the reader uses gives it one.

def Dead(s: S.St) -> Bool:
  match s:
    case S.St{_, left, _}:
      U32.is_zero(left)

def DeadP(r: S.St & U32) -> Bool:
  (s, _) = r
  Dead(s)

def is_succ(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+_:
      Unit

# What reads the store only
# -------------------------

# the store stays, and x is the number
type Same<-m: St.M, -r: S.St & U32> is Data:
  Same{x: U32, e: {r == (St.st(m), x) : S.St & U32}}

# the row of any number
type Row<-m: St.M, -t: U32> is Data:
  Row{mm: U32, a: U32, b: U32, c: U32, h: St.Held<St.M.rows(m), S.Ref.at(t), mm, a, b, c>}

def row(+m: St.M, +t: U32) -> Row<m, t>:
  {\{S.Row: +mm => +a => +b => +c => +next => e2 => Row{mm, a, b, c, St.Held{next, e2}}; \{}} : @x2: S.Row -> @e2: {P.At(S.Row, St.M.rows(m), S.Ref.at(t)) == x2 : S.Row} -> Row<m, t>}(P.At(S.Row, St.M.rows(m), S.Ref.at(t)), {==})

def loose_go(way: Nat, +m: St.M, +t: U32, r: Row<m, t>) -> Same<m, S.Loose.go(way, St.st(m), t)>:
  match way r:
    case 0n _:
      Same{S.Ref.loose(t), {==}}
    case 1n _:
      Same{U32.inc(S.Ref.at(t)), {==}}
    case 2n+_ Row{+mm, a, b, c, h}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, c}, St.row_view(m, t, mm, a, b, c, h)) : Same<m, S.Loose.row(_)>
      Same{S.Mask.loose(mm), {==}}

def loose(+m: St.M, +t: U32) -> Same<m, S.Loose.of(St.st(m), t)>:
  loose_go(Bool.pick(Nat, U32.is_lt(S.Ref.loose(t), 3), 0n, Bool.pick(Nat, S.Ref.is(t, S.K.VAR()), 1n, 2n)), m, t, row(m, t))

# the store m2 and the number x are the result, and there is no step
type Gone<-r: S.St & U32> is Data:
  Gone{m: St.M, x: U32, e: {r == (St.st(m), x) : S.St & U32}, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}}

def dead_st(m: St.M) -> {Dead(St.st(m)) == U32.is_zero(St.M.left(m)) : Bool}:
  match m:
    case St.M{_, _, _, _, _, _, _, _, _}:
      {==}

def mk_gone(+m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +k: U32, +q: U32, +a: U32, +b: U32, +c: U32, +l: U32) -> Gone<S.Mk(St.st(m), k, q, a, b, c, l)>:
  {\{Da.PairOf: +m2 => x => +e => Gone{m2, x, e, (%dead_st(m2) : {_ == True{} : Bool}; %e : {DeadP(_) == True{} : Bool}; {\{S.St: +rows => +left => \{S.Stay: +heads => +mask => +weak => +n => +g => +new => +w => h3 => (+far = U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c)), 2147483648)); By.nat(Bool.pick(Nat, U32.is_zero(left), 0n, Bool.pick(Nat, far, 1n, 2n)), way => @h2: {way == 0n : Nat} -> {DeadP(S.Mk.go(way, rows, heads, mask, weak, n, g, new, U32.sub(left, 1), w, S.Hash.of(U32.or(k, U32.shln(q, 5n)), a, b, c), U32.or(q, U32.or(U32.shln(l, 2n), U32.shln(k, 27n))), a, b, c, S.Ref.of(k, 0, l, new))) == True{} : Bool}, h2 => {==}, p => h2 => Empty.absurd({DeadP(S.Mk.go(1n+p, rows, heads, mask, weak, n, g, new, U32.sub(left, 1), w, S.Hash.of(U32.or(k, U32.shln(q, 5n)), a, b, c), U32.or(q, U32.or(U32.shln(l, 2n), U32.shln(k, 27n))), a, b, c, S.Ref.of(k, 0, l, new))) == True{} : Bool}, (%h2 : is_succ(_); Unit{})))((%Equal.sym(Bool, U32.is_zero(left), True{}, h3) : {Bool.pick(Nat, _, 0n, Bool.pick(Nat, far, 1n, 2n)) == 0n : Nat}; {==}))); \{}}; \{}} : @s2: S.St -> @h3: {Dead(s2) == True{} : Bool} -> {DeadP(S.Mk(s2, k, q, a, b, c, l)) == True{} : Bool}}(St.st(m), (%Equal.sym(Bool, Dead(St.st(m)), U32.is_zero(St.M.left(m)), dead_st(m)) : {_ == True{} : Bool}; d)))}; \{}} : @p2: Da.PairOf<S.Mk(St.st(m), k, q, a, b, c, l)> -> Gone<S.Mk(St.st(m), k, q, a, b, c, l)>}(Da.pair_of(S.Mk(St.st(m), k, q, a, b, c, l)))

def pair(+m: St.M, +a: U32, +b: U32, +d: U32) -> Same<m, S.Loose.pair(St.st(m), a, b, d)>:
  By.bool(S.Ref.is_closed(U32.or(a, b)), closed => Same<m, S.Loose.pair.if(closed, St.st(m), a, b, d)>, Same{0, {==}}, {\{Same: +x => e => (%Equal.sym(S.St & U32, S.Loose.of(St.st(m), a), (St.st(m), x), e) : Same<m, S.Loose.pair.a(b, d, _)>; {\{Same: +x2 => e2 => (%Equal.sym(S.St & U32, S.Loose.of(St.st(m), b), (St.st(m), x2), e2) : Same<m, S.Loose.pair.b(x, d, _)>; Same{U32.max(x, S.U32.less(x2, d)), {==}}); \{}} : @h2: Same<m, S.Loose.of(St.st(m), b)> -> Same<m, S.Loose.pair.b(x, d, S.Loose.of(St.st(m), b))>}(loose(m, b))); \{}} : @h3: Same<m, S.Loose.of(St.st(m), a)> -> Same<m, S.Loose.pair.a(b, d, S.Loose.of(St.st(m), a))>}(loose(m, a)))

def two(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +k: U32, +q: U32, +a: U32, +b: U32, +n: U32) -> Gone<S.Mk.two(St.st(m), k, q, a, b, n)>:
  {\{Same: +x => e => (%Equal.sym(S.St & U32, S.Loose.pair(St.st(m), a, b, n), (St.st(m), x), e) : Gone<S.Mk.two.at(_, k, q, a, b)>; mk_gone(m, d, k, q, a, b, 0, x)); \{}} : @h2: Same<m, S.Loose.pair(St.st(m), a, b, n)> -> Gone<S.Mk.two.at(S.Loose.pair(St.st(m), a, b, n), k, q, a, b)>}(pair(m, a, b, n))

def one(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +k: U32, +q: U32, +a: U32, +n: U32) -> Gone<S.Mk.one(St.st(m), k, q, a, n)>:
  {\{Same: +x => e => (%Equal.sym(S.St & U32, S.Loose.of(St.st(m), a), (St.st(m), x), e) : Gone<S.Mk.one.at(_, k, q, a, n)>; mk_gone(m, d, k, q, a, 0, 0, S.U32.less(x, n))); \{}} : @h2: Same<m, S.Loose.of(St.st(m), a)> -> Gone<S.Mk.one.at(S.Loose.of(St.st(m), a), k, q, a, n)>}(loose(m, a))

def app(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +q: U32, +f: U32, +x: U32) -> Gone<S.Mk.app(St.st(m), q, f, x)>:
  two(m, d, Bool.pick(U32, Bool.or(S.Ref.takes(f), S.Ref.is(f, S.K.APL())), 2, 1), q, f, x, 0)

def three(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +k: U32, +a: U32, +b: U32, +c: U32, +n: U32) -> Gone<S.Mk.three(St.st(m), k, a, b, c, n)>:
  {\{Same: +x => e => (%Equal.sym(S.St & U32, S.Loose.pair(St.st(m), a, b, n), (St.st(m), x), e) : Gone<S.Mk.three.ab(_, k, a, b, c)>; {\{Same: +x2 => e2 => (%Equal.sym(S.St & U32, S.Loose.of(St.st(m), c), (St.st(m), x2), e2) : Gone<S.Mk.three.c(x, k, a, b, c, _)>; mk_gone(m, d, k, 0, a, b, c, U32.max(x, x2))); \{}} : @h2: Same<m, S.Loose.of(St.st(m), c)> -> Gone<S.Mk.three.c(x, k, a, b, c, S.Loose.of(St.st(m), c))>}(loose(m, c))); \{}} : @h3: Same<m, S.Loose.pair(St.st(m), a, b, n)> -> Gone<S.Mk.three.ab(S.Loose.pair(St.st(m), a, b, n), k, a, b, c)>}(pair(m, a, b, n))

def mat(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +k: U32, +a: U32, +b: U32) -> Gone<S.Mk.mat(St.st(m), k, a, b)>:
  {\{Same: +x => e => (%Equal.sym(S.St & U32, S.Loose.pair(St.st(m), a, b, 0), (St.st(m), x), e) : Gone<S.Mk.mat.at(_, k, a, b)>; mk_gone(m, d, 11, 0, k, a, b, x)); \{}} : @h2: Same<m, S.Loose.pair(St.st(m), a, b, 0)> -> Gone<S.Mk.mat.at(S.Loose.pair(St.st(m), a, b, 0), k, a, b)>}(pair(m, a, b, 0))

def suc_at(+m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, -r: S.St & U32, +n: U32, +a: U32, h: Same<m, r>) -> Gone<S.Mk.suc.at(r, n, a)>:
  match h:
    case Same{+x, e}:
      %Equal.sym(S.St & U32, r, (St.st(m), x), e) : Gone<S.Mk.suc.at(_, n, a)>
      mk_gone(m, d, 14, 0, n, a, 0, x)

def suc_go(way: Nat, +m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +n: U32, +x: U32, r: Row<m, x>) -> Gone<S.Mk.suc.go(way, St.st(m), n, x)>:
  match way r:
    case 0n _:
      Gone{m, x, {==}, d}
    case 1n Row{+mm, +a, +b, c, h}:
      %Equal.sym(S.View, S.Row.view(St.st(m), x), S.View{St.st(m), mm, a, b, c}, St.row_view(m, x, mm, a, b, c, h)) : Gone<S.Mk.suc.view(_, n, x)>
      By.bool(Bool.and(S.Ref.is_closed(b), U32.is_lt(U32.or(n, a), 536870912)), fits => Gone<S.Mk.suc.join(fits, St.st(m), n, x, a, b)>, suc_at(m, d, (St.st(m), 0), U32.add(n, a), b, Same{0, {==}}), suc_at(m, d, S.Loose.of(St.st(m), x), n, x, loose(m, x)))
    case 2n+_ _:
      suc_at(m, d, S.Loose.of(St.st(m), x), n, x, loose(m, x))

def tup(+m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +q: U32, +a: U32, +b: U32) -> Gone<S.Mk.tup(St.st(m), q, a, b)>:
  {\{True: \{Row: +mm => +x => +u => c => h => (%Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), mm, x, u, c}, St.row_view(m, b, mm, x, u, c, h)) : Gone<S.Mk.tup.view(_, b)>; By.bool(Bool.and(U32.is_eq(S.Quan.of(mm), 1), U32.is_eq(u, S.Lab.unit())), is_suc => Gone<S.Mk.tup.if(is_suc, St.st(m), x, b)>, suc_go(Bool.pick(Nat, U32.is_zero(1), 0n, Bool.pick(Nat, S.Ref.is(x, S.K.SUC()), 1n, 2n)), m, d, 1, x, row(m, x)), two(m, d, 13, 1, S.Lab.succ(), b, 0))); \{}}; \{False: _ => two(m, d, 13, q, a, b, 0); \{}}} : @looks2: Bool -> @r2: Row<m, b> -> Gone<S.Mk.tup.go(looks2, St.st(m), q, a, b)>}(Bool.and(Bool.and(U32.is_eq(a, S.Lab.succ()), U32.is_eq(q, 1)), S.Ref.is(b, S.K.TUP())), row(m, b))
