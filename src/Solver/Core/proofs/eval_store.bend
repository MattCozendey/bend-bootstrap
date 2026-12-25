import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../eval.bend as E
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl

# What the evaluator asks of the state
# ====================================
#
# Weak heads that are known, and defs with their log. Both change the state in places that no other part
# speaks of.

# Numbers
# -------

def from_to(x: U32) -> {U.U(U32.to_nat(x)) == x : U32}:
  match x:
    case U32{+w}:
      %Equal.sym(U32, U.U(N.to(32n, w)), U32{N.from(32n, N.to(32n, w))}, N.u32.from(N.to(32n, w))) : {_ == U32{w} : U32}
      Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w))

def left_of(-A: Data, -B: Data, p: Ar.Both<A, B>) -> A:
  match p:
    case Ar.Both{l, _}:
      l

def right_of(-A: Data, -B: Data, p: Ar.Both<A, B>) -> B:
  match p:
    case Ar.Both{_, r}:
      r

def bit_tail(-p: Nat, w: Word(1n+p)) -> Word(p):
  match w:
    case WCon{_, t}:
      t

def bit_head(-p: Nat, w: Word(1n+p)) -> Bool:
  match w:
    case WCon{b, _}:
      b

def same_bit(a: Bool, b: Bool, -c: Bool, h: {Bool.or(Bool.xor(a, b), c) == False{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Kt.ft({True{} == False{} : Bool}, h)
    case False{} True{}:
      Kt.ft({False{} == True{} : Bool}, h)

def or_swap(a: Bool, b: Bool) -> {Bool.or(a, b) == Bool.or(b, a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}

def differ_none(w: Nat, a: Word(w), b: Word(w), c: Word(w), d: Word(w), +h: {Word.or(w, Word.xor(w, a, b), Word.xor(w, c, d)) == Word.zero(w) : Word(w)}) -> Ar.Both<{a == b : Word(w)}, {c == d : Word(w)}>:
  match w a b c d:
    case 0n WNil{} WNil{} WNil{} WNil{}:
      Ar.Both{{==}, {==}}
    case 1n++p WCon{+a0, +a} WCon{+b0, +b} WCon{+c0, +c} WCon{+d0, +d}:
      +hh = Equal.cong(Word(1n+p), Bool, x => bit_head(p, x), WCon{Bool.or(Bool.xor(a0, b0), Bool.xor(c0, d0)), Word.or(p, Word.xor(p, a, b), Word.xor(p, c, d))}, Word.zero(1n+p), h)
      +lr = differ_none(p, a, b, c, d, Equal.cong(Word(1n+p), Word(p), x => bit_tail(p, x), WCon{Bool.or(Bool.xor(a0, b0), Bool.xor(c0, d0)), Word.or(p, Word.xor(p, a, b), Word.xor(p, c, d))}, Word.zero(1n+p), h))
      Ar.Both{
        (%same_bit(a0, b0, Bool.xor(c0, d0), hh) : {WCon{a0, a} == WCon{_, b} : Word(1n+p)}; %left_of({a == b : Word(p)}, {c == d : Word(p)}, lr) : {WCon{a0, a} == WCon{a0, _} : Word(1n+p)}; {==}),
        (%same_bit(c0, d0, Bool.xor(a0, b0), (%or_swap(Bool.xor(a0, b0), Bool.xor(c0, d0)) : {_ == False{} : Bool}; hh)) : {WCon{c0, c} == WCon{_, d} : Word(1n+p)}; %right_of({a == b : Word(p)}, {c == d : Word(p)}, lr) : {WCon{c0, c} == WCon{c0, _} : Word(1n+p)}; {==})}

def word_of(x: U32) -> Word(32n):
  match x:
    case U32{w}:
      w

def zero_word(a: U32, b: U32, c: U32, d: U32, h: {U32.is_zero(U32.or(U32.xor(a, b), U32.xor(c, d))) == True{} : Bool}) -> Ar.Both<{a == b : U32}, {c == d : U32}>:
  match a b c d:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      +lr = differ_none(32n, a, b, c, d, Equal.cong(U32, Word(32n), x => word_of(x), U32{Word.or(32n, Word.xor(32n, a, b), Word.xor(32n, c, d))}, 0, U.zero.eq(U32{Word.or(32n, Word.xor(32n, a, b), Word.xor(32n, c, d))}, h)))
      Ar.Both{Equal.cong(Word(32n), U32, w => U32{w}, a, b, left_of({a == b : Word(32n)}, {c == d : Word(32n)}, lr)), Equal.cong(Word(32n), U32, w => U32{w}, c, d, right_of({a == b : Word(32n)}, {c == d : Word(32n)}, lr))}

def lt_irrefl(+a: Nat, -G: Type, h: {Nat.is_lt(a, a) == True{} : Bool}) -> G:
  Kt.ft(G, Equal.trans(Bool, True{}, Nat.is_lt(a, a), False{}, Equal.sym(Bool, Nat.is_lt(a, a), True{}, h), (%Equal.sym(Cmp, Nat.cmp(a, a), EQ{}, Kt.cmp.refl(a)) : {Cmp.is_lt(_) == False{} : Bool}; {==})))

# The same state but for weak heads and the log
# ---------------------------------------------

def may_same(-m: St.M, -m2: St.M, -P: Data, e: {St.M.left(m) == St.M.left(m2) : U32}, p: St.May<m, P>) -> St.May<m2, P>:
  match p:
    case St.May.dead{h}:
      St.May.dead{(%e : {U32.is_zero(_) == True{} : Bool}; h)}
    case St.May.yes{q}:
      St.May.yes{q}

def weak_one(-c: St.Ctx, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -x: S.Weak, e: {St.M.left(m) == St.M.left(m2) : U32}, p: St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, x>) -> St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, x>:
  match p:
    case St.WeakOk.old{g2, t, r, ex, lt}:
      St.WeakOk.old{g2, t, r, ex, lt}
    case St.WeakOk.now{t, r, ex, +T, +R, pt, pr, q, tr}:
      St.WeakOk.now{t, r, ex, T, R, pt, pr, may_same(m, m2, MF.Run<St.Ctx.ds(c), T, R>, e, q), tr}

def weak_all(-c: St.Ctx, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -a: Ar.Tree<S.Weak>, +e: {St.M.left(m) == St.M.left(m2) : U32}, p: Ar.All<S.Weak, h => St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, h>, a>) -> Ar.All<S.Weak, h => St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, ea}:
      Ar.All.leaf{x, weak_one(c, w, g, m, m2, x, e, px), ea}
    case Ar.All.node{+xs, +ys, l, r, ea}:
      Ar.All.node{xs, ys, weak_all(c, w, g, m, m2, xs, e, l), weak_all(c, w, g, m, m2, ys, e, r), ea}

def same_one(-c: St.Ctx, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -x: S.Same, e: {St.M.left(m) == St.M.left(m2) : U32}, p: St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, x>) -> St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, x>:
  match p:
    case St.SameOk.old{g2, a, b, r, ex, lt}:
      St.SameOk.old{g2, a, b, r, ex, lt}
    case St.SameOk.no{g2, a, b, ex}:
      St.SameOk.no{g2, a, b, ex}
    case St.SameOk.now{a, b, r, ex, +A, +B, pa, pb, q}:
      St.SameOk.now{a, b, r, ex, A, B, pa, pb, may_same(m, m2, TD.ConvD<St.Ctx.ds(c), A, B>, e, q)}

def same_all(-c: St.Ctx, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -a: Ar.Tree<S.Same>, +e: {St.M.left(m) == St.M.left(m2) : U32}, p: Ar.All<S.Same, h => St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, h>, a>) -> Ar.All<S.Same, h => St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, ea}:
      Ar.All.leaf{x, same_one(c, w, g, m, m2, x, e, px), ea}
    case Ar.All.node{+xs, +ys, l, r, ea}:
      Ar.All.node{xs, ys, same_all(c, w, g, m, m2, xs, e, l), same_all(c, w, g, m, m2, ys, e, r), ea}

def touch_based(
  -c: St.Ctx, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -weak2: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32,
  -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -open: Bool,
  -seen2: Ar.Tree<U32>, -log2: Ar.Tree<U32>, -logged2: U32,
  p: St.Based<c, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open}}>
) -> St.Based<c, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, open}}>:
  match p:
    case St.Based.read{e}:
      St.Based.read{e}
    case St.Based.check{e, em, rk, hb, dn, fd, fn, ln, de}:
      St.Based.check{e, em, rk, hb, dn, fd, fn, ln, de}

def touch_world(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -m2: St.M, eg: {St.M.g(m) == St.M.g(m2) : U32}, el: {St.M.left(m) == St.M.left(m2) : U32},
  -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -open: Bool,
  -seen2: Ar.Tree<U32>, -log2: Ar.Tree<U32>, -logged2: U32,
  p: St.WorldOk<St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, m, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open}>
) -> St.WorldOk<St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, m2, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, open}>:
  match p:
    case St.WorldOk{hb, dn, fd, fn, ln, de, sa}:
      St.WorldOk{hb, dn, fd, fn, ln, de, (%eg : Ar.All<S.Same, h => St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, _, m2, h>, same>; same_all(c, w, St.M.g(m), m, m2, same, el, sa))}

# the numbers of a state stay symbols here
def touch_small(-m: St.M, -m2: St.M, ek: {St.M.mask(m) == St.M.mask(m2) : U32}, eg: {St.M.g(m) == St.M.g(m2) : U32}, h: {Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(St.M.g(m), 4294967290)) == True{} : Bool}) -> {Bool.or(Bool.not(U32.is_eq(St.M.mask(m2), S.Mask.small())), St.Lt(St.M.g(m2), 4294967290)) == True{} : Bool}:
  %ek : {Bool.or(Bool.not(U32.is_eq(_, S.Mask.small())), St.Lt(St.M.g(m2), 4294967290)) == True{} : Bool}
  %eg : {Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(_, 4294967290)) == True{} : Bool}
  h

def touch(
  -c: St.Ctx, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -weak2: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32,
  -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -open: Bool,
  -seen2: Ar.Tree<U32>, -log2: Ar.Tree<U32>, -logged2: U32,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open}}>,
  ws2: Ar.All<S.Weak, h => St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, open}}, h>, weak2>
) -> St.Ok<c, w, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, open}}>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws2, nw,
        touch_small(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open}}, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, open}}, {==}, {==}, gb), mk,
        touch_based(c, rows, heads, mask, weak, weak2, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, open, seen2, log2, logged2, ml),
        touch_world(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open}}, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, open}}, {==}, {==}, book, bm, defs, same, seen, log, logged, turn, mark, open, seen2, log2, logged2, wk)}

def ok_weak(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Ar.All<S.Weak, h => St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m), m, h>, St.M.weak(m)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      ws

def ok_names(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.NamesOk<St.Ctx.N(c)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      no

def ok_ext(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Mg.Ext<St.Ctx.w0(c), w>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      x0

def dead_refl(b: Bool) -> {Bool.or(Bool.not(b), b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Weak heads that are known
# -------------------------

# x is 0, or the weak head of T
type Known<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T: Bk.Term, -x: U32> is Data:
  Known.none{e: {x == 0 : U32}}
  Known.some{R: Bk.Term, pr: St.Is(c, w, x, R), tr: Sl.Tight(R), q: St.May<m, MF.Run<St.Ctx.ds(c), T, R>>}

type WeakGot<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T: Bk.Term, -r: S.St & U32> is Data:
  WeakGot{x: U32, e: {r == (St.st(m), x) : S.St & U32}, k: Known<c, w, m, T, x>}

# a state with the same rows and the same steps
type Kept<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St> is Data:
  Kept{
    m2: St.M, e: {r == St.st(m2) : S.St}, ok: St.Ok<c, w, m2>, el: {St.M.left(m) == St.M.left(m2) : U32},
    em: {St.World.mark(St.M.w(m2)) == St.World.mark(St.M.w(m)) : U32}, eo: {St.World.open(St.M.w(m2)) == St.World.open(St.M.w(m)) : Bool}}

def same_later(-w: Mg.Rows, +m: St.M, -m2: St.M, el: {St.M.left(m) == St.M.left(m2) : U32}, em: {St.World.mark(St.M.w(m2)) == St.World.mark(St.M.w(m)) : U32}, eo: {St.World.open(St.M.w(m2)) == St.World.open(St.M.w(m)) : Bool}) -> St.Later<w, m, w, m2>:
  St.Later{Mg.Ext.same{{==}}, (%el : {Bool.or(Bool.not(U32.is_zero(St.M.left(m))), U32.is_zero(_)) == True{} : Bool}; dead_refl(U32.is_zero(St.M.left(m)))), em, eo}

def hit_no(b: Bool, +g2: U32, +g: U32, +t: U32, +t2: U32, -r: U32, e: {U32.is_zero(U32.or(U32.xor(g, g2), U32.xor(t, t2))) == b : Bool}, no: {g == g2 : U32} -> Empty) -> {Bool.pick(U32, b, r, 0) == 0 : U32}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({r == 0 : U32}, no(left_of({g == g2 : U32}, {t == t2 : U32}, zero_word(g, g2, t, t2, e))))

def known_hit(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T: Bk.Term, +t: U32, +t2: U32, -T2: Bk.Term, +g: U32, +R: Bk.Term, -r: U32, b: Bool, e: {U32.is_zero(U32.or(U32.xor(g, g), U32.xor(t, t2))) == b : Bool}, ok: St.Ok<c, w, m>, pt: St.Is(c, w, t, T), pt2: St.Is(c, w, t2, T2), pr: St.Is(c, w, r, R), tr: Sl.Tight(R), q: St.May<m, MF.Run<St.Ctx.ds(c), T2, R>>) -> Known<c, w, m, T, Bool.pick(U32, b, r, 0)>:
  match b:
    case False{}:
      Known.none{{==}}
    case True{}:
      +et = right_of({g == g : U32}, {t == t2 : U32}, zero_word(g, g, t, t2, e))
      Known.some{R, pr, tr, (%Sl.is_one(c, w, m, ok, t, T2, T, (%Equal.sym(U32, t, t2, et) : St.Is(c, w, _, T2); pt2), pt) : St.May<m, MF.Run<St.Ctx.ds(c), _, R>>; q)}

def weak_hit(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T: Bk.Term, -x: S.Weak, +g: U32, +t: U32, ok: St.Ok<c, w, m>, pt: St.Is(c, w, t, T), p: St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, x>) -> Known<c, w, m, T, E.Weak.hit(x, g, t)>:
  match p:
    case St.WeakOk.old{+g2, +t2, +r, ex, +lt}:
      %Equal.sym(S.Weak, x, S.Weak{g2, t2, r}, ex) : Known<c, w, m, T, E.Weak.hit(_, g, t)>
      Known.none{hit_no(U32.is_zero(U32.or(U32.xor(g, g2), U32.xor(t, t2))), g2, g, t, t2, r, {==}, eg => lt_irrefl(U32.to_nat(g), Empty, (%Equal.sym(U32, g, g2, eg) : {Nat.is_lt(U32.to_nat(_), U32.to_nat(g)) == True{} : Bool}; lt)))}
    case St.WeakOk.now{+t2, +r, ex, +T2, +R, pt2, pr, q, tr}:
      %Equal.sym(S.Weak, x, S.Weak{g, t2, r}, ex) : Known<c, w, m, T, E.Weak.hit(_, g, t)>
      known_hit(c, w, m, T, t, t2, T2, g, R, r, U32.is_zero(U32.or(U32.xor(g, g), U32.xor(t, t2))), {==}, ok, pt, pt2, pr, tr, q)

def weak_get(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, pt: St.Is(c, w, t, T)) -> WeakGot<c, w, m, T, E.Weak.get(St.st(m), t)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +x}:
      +i = E.Weak.slot(t)
      %Equal.sym(Array<S.Weak> & S.Weak, Array.get(S.Weak, Ar.arr(S.Weak, weak), i), (Ar.arr(S.Weak, weak), P.At(S.Weak, weak, i)), P.get_is(S.Weak, weak, i)) : WeakGot<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T, E.Weak.got(_, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, n, g, new, left, St.wo(x), t)>
      WeakGot{E.Weak.hit(P.At(S.Weak, weak, i), g, t), {==},
        weak_hit(c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T, P.At(S.Weak, weak, i), g, t, ok, pt,
          P.at_all(S.Weak, h => St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak, n, g, new, left, x}, h>, weak, i, ok_weak(c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, ok)))}

def weak_keep(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +r: U32, +T: Bk.Term, +R: Bk.Term, pt: St.Is(c, w, t, T), pr: St.Is(c, w, r, R), tr: Sl.Tight(R),
  q: St.May<m, MF.Run<St.Ctx.ds(c), T, R>>
) -> Kept<c, w, m, E.Weak.keep(St.st(m), t, r)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +x}:
      match x:
        case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +open}:
          +i = E.Weak.slot(t)
          +m1 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open}} : St.M}
          +weak2 = P.With(S.Weak, weak, i, S.Weak{g, t, r})
          +m2 = {St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open}} : St.M}
          Kept{m2, Equal.cong(Array<S.Weak>, S.St, a => S.St{Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, a, n, g, new, left, St.wo(St.World{book, bm, defs, same, seen, log, logged, turn, mark, open})}, Array.set(S.Weak, Ar.arr(S.Weak, weak), i, S.Weak{g, t, r}), Ar.arr(S.Weak, weak2), P.set_is(S.Weak, weak, i, S.Weak{g, t, r})),
            touch(c, w, rows, heads, mask, weak, weak2, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, open, seen, log, logged, ok,
              P.with_all(S.Weak, h => St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, h>, weak, i, S.Weak{g, t, r},
                weak_all(c, w, g, m1, m2, weak, {==}, ok_weak(c, w, m1, ok)),
                St.WeakOk.now{t, r, {==}, T, R, pt, pr, may_same(m1, m2, MF.Run<St.Ctx.ds(c), T, R>, {==}, q), tr})),
            {==}, {==}, {==}}
