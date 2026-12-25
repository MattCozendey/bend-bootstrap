import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/shared/wasm/kit.bend as K
import ../store.bend as S
import ../read.bend as R
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./top_data.bend as Da

# No step comes back
# ==================
#
# A store that has no step left makes no term, and none of the functions that the reader uses gives it one.

def Dead(s: S.St) -> Bool:
  match s:
    case S.St{_, _, _, _, _, _, _, left, _}:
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

def mk_go(
  way: Nat, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32, left: U32, w: S.World,
  hash: U32, m: U32, a: U32, b: U32, c: U32, k: U32, loose: U32, h: {way == 0n : Nat}
) -> {DeadP(S.Mk.go(way, rows, heads, mask, weak, n, g, new, left, w, hash, m, a, b, c, k, loose)) == True{} : Bool}:
  match way:
    case 0n:
      {==}
    case 1n+p:
      Empty.absurd({DeadP(S.Mk.go(1n+p, rows, heads, mask, weak, n, g, new, left, w, hash, m, a, b, c, k, loose)) == True{} : Bool}, (%h : is_succ(_); Unit{}))

def mk(s: S.St, +k: U32, +q: U32, +a: U32, +b: U32, +c: U32, +loose: U32, h: {Dead(s) == True{} : Bool}) -> {DeadP(S.Mk(s, k, q, a, b, c, loose)) == True{} : Bool}:
  match s:
    case S.St{rows, heads, mask, weak, n, g, +new, +left, w}:
      +far = U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c)), 2147483648))
      mk_go(Bool.pick(Nat, U32.is_zero(left), 0n, Bool.pick(Nat, far, 1n, 2n)),
        rows, heads, mask, weak, n, g, new, U32.sub(left, 1), w,
        S.Hash.of(U32.or(k, U32.shln(q, 5n)), a, b, c),
        U32.or(q, U32.or(U32.shln(loose, 2n), U32.shln(k, 27n))), a, b, c, k, loose,
        (%Equal.sym(Bool, U32.is_zero(left), True{}, h) : {Bool.pick(Nat, _, 0n, Bool.pick(Nat, far, 1n, 2n)) == 0n : Nat}; {==}))

# the store m2 and the number x are the result, and there is no step
type Gone<-r: S.St & U32> is Data:
  Gone{m: St.M, x: U32, e: {r == (St.st(m), x) : S.St & U32}, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}}

def dead_st(m: St.M) -> {Dead(St.st(m)) == U32.is_zero(St.M.left(m)) : Bool}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, w}:
      {==}

def st_dead(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}) -> {Dead(St.st(m)) == True{} : Bool}:
  %Equal.sym(Bool, Dead(St.st(m)), U32.is_zero(St.M.left(m)), dead_st(m)) : {_ == True{} : Bool}
  d

def gone_of(-r: S.St & U32, p: Da.PairOf<r>, h: {DeadP(r) == True{} : Bool}) -> Gone<r>:
  match p:
    case Da.PairOf{+m, x, +e}:
      Gone{m, x, e,
        (%dead_st(m) : {_ == True{} : Bool};
         %e : {DeadP(_) == True{} : Bool}; h)}

def mk_gone(+m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +k: U32, +q: U32, +a: U32, +b: U32, +c: U32, +l: U32) -> Gone<S.Mk(St.st(m), k, q, a, b, c, l)>:
  gone_of(S.Mk(St.st(m), k, q, a, b, c, l), Da.pair_of(S.Mk(St.st(m), k, q, a, b, c, l)), mk(St.st(m), k, q, a, b, c, l, st_dead(m, d)))

# What reads the store only
# -------------------------

# the store stays, and x is the number
type Same<-m: St.M, -r: S.St & U32> is Data:
  Same{x: U32, e: {r == (St.st(m), x) : S.St & U32}}

# the row of any number
type Row<-m: St.M, -t: U32> is Data:
  Row{mm: U32, a: U32, b: U32, c: U32, h: St.Held<St.M.rows(m), S.Ref.at(t), mm, a, b, c>}

def row_go(-m: St.M, -t: U32, x: S.Row, e: {P.At(S.Row, St.M.rows(m), S.Ref.at(t)) == x : S.Row}) -> Row<m, t>:
  match x:
    case S.Row{+mm, +a, +b, +c, +next}:
      Row{mm, a, b, c, St.Held{next, e}}

def row(+m: St.M, +t: U32) -> Row<m, t>:
  row_go(m, t, P.At(S.Row, St.M.rows(m), S.Ref.at(t)), {==})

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

def pair_b(-m: St.M, +a: U32, +d: U32, -r: S.St & U32, h: Same<m, r>) -> Same<m, S.Loose.pair.b(a, d, r)>:
  match h:
    case Same{+x, e}:
      %Equal.sym(S.St & U32, r, (St.st(m), x), e) : Same<m, S.Loose.pair.b(a, d, _)>
      Same{U32.max(a, S.U32.less(x, d)), {==}}

def pair_a(+m: St.M, +b: U32, +d: U32, -r: S.St & U32, h: Same<m, r>) -> Same<m, S.Loose.pair.a(b, d, r)>:
  match h:
    case Same{+x, e}:
      %Equal.sym(S.St & U32, r, (St.st(m), x), e) : Same<m, S.Loose.pair.a(b, d, _)>
      pair_b(m, x, d, S.Loose.of(St.st(m), b), loose(m, b))

def pair_if(closed: Bool, +m: St.M, +a: U32, +b: U32, +d: U32) -> Same<m, S.Loose.pair.if(closed, St.st(m), a, b, d)>:
  match closed:
    case True{}:
      Same{0, {==}}
    case False{}:
      pair_a(m, b, d, S.Loose.of(St.st(m), a), loose(m, a))

def pair(+m: St.M, +a: U32, +b: U32, +d: U32) -> Same<m, S.Loose.pair(St.st(m), a, b, d)>:
  pair_if(S.Ref.is_closed(U32.or(a, b)), m, a, b, d)

# Terms
# -----

def two_at(+m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, -r: S.St & U32, +k: U32, +q: U32, +a: U32, +b: U32, h: Same<m, r>) -> Gone<S.Mk.two.at(r, k, q, a, b)>:
  match h:
    case Same{+x, e}:
      %Equal.sym(S.St & U32, r, (St.st(m), x), e) : Gone<S.Mk.two.at(_, k, q, a, b)>
      mk_gone(m, d, k, q, a, b, 0, x)

def two(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +k: U32, +q: U32, +a: U32, +b: U32, +n: U32) -> Gone<S.Mk.two(St.st(m), k, q, a, b, n)>:
  two_at(m, d, S.Loose.pair(St.st(m), a, b, n), k, q, a, b, pair(m, a, b, n))

def one_at(+m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, -r: S.St & U32, +k: U32, +q: U32, +a: U32, +n: U32, h: Same<m, r>) -> Gone<S.Mk.one.at(r, k, q, a, n)>:
  match h:
    case Same{+x, e}:
      %Equal.sym(S.St & U32, r, (St.st(m), x), e) : Gone<S.Mk.one.at(_, k, q, a, n)>
      mk_gone(m, d, k, q, a, 0, 0, S.U32.less(x, n))

def one(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +k: U32, +q: U32, +a: U32, +n: U32) -> Gone<S.Mk.one(St.st(m), k, q, a, n)>:
  one_at(m, d, S.Loose.of(St.st(m), a), k, q, a, n, loose(m, a))

def app(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +q: U32, +f: U32, +x: U32) -> Gone<S.Mk.app(St.st(m), q, f, x)>:
  two(m, d, Bool.pick(U32, Bool.or(S.Ref.takes(f), S.Ref.is(f, S.K.APL())), 2, 1), q, f, x, 0)

def three_c(+m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +ab: U32, +k: U32, +a: U32, +b: U32, +c: U32, -r: S.St & U32, h: Same<m, r>) -> Gone<S.Mk.three.c(ab, k, a, b, c, r)>:
  match h:
    case Same{+x, e}:
      %Equal.sym(S.St & U32, r, (St.st(m), x), e) : Gone<S.Mk.three.c(ab, k, a, b, c, _)>
      mk_gone(m, d, k, 0, a, b, c, U32.max(ab, x))

def three_ab(+m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, -r: S.St & U32, +k: U32, +a: U32, +b: U32, +c: U32, h: Same<m, r>) -> Gone<S.Mk.three.ab(r, k, a, b, c)>:
  match h:
    case Same{+x, e}:
      %Equal.sym(S.St & U32, r, (St.st(m), x), e) : Gone<S.Mk.three.ab(_, k, a, b, c)>
      three_c(m, d, x, k, a, b, c, S.Loose.of(St.st(m), c), loose(m, c))

def three(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +k: U32, +a: U32, +b: U32, +c: U32, +n: U32) -> Gone<S.Mk.three(St.st(m), k, a, b, c, n)>:
  three_ab(m, d, S.Loose.pair(St.st(m), a, b, n), k, a, b, c, pair(m, a, b, n))

def mat_at(+m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, -r: S.St & U32, +k: U32, +a: U32, +b: U32, h: Same<m, r>) -> Gone<S.Mk.mat.at(r, k, a, b)>:
  match h:
    case Same{+x, e}:
      %Equal.sym(S.St & U32, r, (St.st(m), x), e) : Gone<S.Mk.mat.at(_, k, a, b)>
      mk_gone(m, d, 11, 0, k, a, b, x)

def mat(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +k: U32, +a: U32, +b: U32) -> Gone<S.Mk.mat(St.st(m), k, a, b)>:
  mat_at(m, d, S.Loose.pair(St.st(m), a, b, 0), k, a, b, pair(m, a, b, 0))

def suc_at(+m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, -r: S.St & U32, +n: U32, +a: U32, h: Same<m, r>) -> Gone<S.Mk.suc.at(r, n, a)>:
  match h:
    case Same{+x, e}:
      %Equal.sym(S.St & U32, r, (St.st(m), x), e) : Gone<S.Mk.suc.at(_, n, a)>
      mk_gone(m, d, 14, 0, n, a, 0, x)

def suc_join(fits: Bool, +m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +n: U32, +x: U32, +k: U32, +y: U32) -> Gone<S.Mk.suc.join(fits, St.st(m), n, x, k, y)>:
  match fits:
    case True{}:
      suc_at(m, d, (St.st(m), 0), U32.add(n, k), y, Same{0, {==}})
    case False{}:
      suc_at(m, d, S.Loose.of(St.st(m), x), n, x, loose(m, x))

def suc_go(way: Nat, +m: St.M, +d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +n: U32, +x: U32, r: Row<m, x>) -> Gone<S.Mk.suc.go(way, St.st(m), n, x)>:
  match way r:
    case 0n _:
      Gone{m, x, {==}, d}
    case 1n Row{+mm, +a, +b, c, h}:
      %Equal.sym(S.View, S.Row.view(St.st(m), x), S.View{St.st(m), mm, a, b, c}, St.row_view(m, x, mm, a, b, c, h)) : Gone<S.Mk.suc.view(_, n, x)>
      suc_join(Bool.and(S.Ref.is_closed(b), U32.is_lt(U32.or(n, a), 536870912)), m, d, n, x, a, b)
    case 2n+_ _:
      suc_at(m, d, S.Loose.of(St.st(m), x), n, x, loose(m, x))

def suc(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +n: U32, +x: U32) -> Gone<S.Mk.suc(St.st(m), n, x)>:
  suc_go(Bool.pick(Nat, U32.is_zero(n), 0n, Bool.pick(Nat, S.Ref.is(x, S.K.SUC()), 1n, 2n)), m, d, n, x, row(m, x))

def tup_if(is_suc: Bool, +m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +x: U32, +b: U32) -> Gone<S.Mk.tup.if(is_suc, St.st(m), x, b)>:
  match is_suc:
    case True{}:
      suc(m, d, 1, x)
    case False{}:
      two(m, d, 13, 1, S.Lab.succ(), b, 0)

def tup_go(looks: Bool, +m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +q: U32, +a: U32, +b: U32, r: Row<m, b>) -> Gone<S.Mk.tup.go(looks, St.st(m), q, a, b)>:
  match looks r:
    case True{} Row{+mm, +x, +u, c, h}:
      %Equal.sym(S.View, S.Row.view(St.st(m), b), S.View{St.st(m), mm, x, u, c}, St.row_view(m, b, mm, x, u, c, h)) : Gone<S.Mk.tup.view(_, b)>
      tup_if(Bool.and(U32.is_eq(S.Quan.of(mm), 1), U32.is_eq(u, S.Lab.unit())), m, d, x, b)
    case False{} _:
      two(m, d, 13, q, a, b, 0)

def tup(+m: St.M, d: {U32.is_zero(St.M.left(m)) == True{} : Bool}, +q: U32, +a: U32, +b: U32) -> Gone<S.Mk.tup(St.st(m), q, a, b)>:
  tup_go(Bool.and(Bool.and(U32.is_eq(a, S.Lab.succ()), U32.is_eq(q, 1)), S.Ref.is(b, S.K.TUP())), m, d, q, a, b, row(m, b))
