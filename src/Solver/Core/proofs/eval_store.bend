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
import ./known_terms.bend as K
import ./state.bend as St
import ./rows_bits.bend as Rb
import ./store.bend as Sl
import ./subst.bend as Su
import ./facts.bend as Fa
import ./sealed.bend as Se
import ./heads_typed.bend as Ht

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

def weaks_left(-c: St.Ctx, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -a: Ar.Tree<S.Weak>, +e: {St.M.left(m) == St.M.left(m2) : U32}, p: St.Weaks<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, a>) -> St.Weaks<St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, a>:
  match p:
    case St.Weaks{+xs, ys, ea, sx, sy, near, far}:
      St.Weaks{xs, ys, ea, sx, sy, weak_all(c, w, g, m, m2, xs, e, near), far}

def sames_left(-c: St.Ctx, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -x: St.World, -x2: St.World, es: {St.World.same(x2) == St.World.same(x) : Ar.Tree<S.Same>}, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32},
  +e: {St.M.left(m) == St.M.left(m2) : U32}, p: St.Sames<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, x>) -> St.Sames<St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, x2>:
  match p:
    case St.Sames{+xs, +ys, ea, sx, sy, near, far, fo}:
      St.Sames{xs, ys, Equal.trans(Ar.Tree<S.Same>, St.World.same(x2), St.World.same(x), Ar.Node{xs, ys}, es, ea), sx, sy, same_all(c, w, g, m, m2, xs, e, near), far, Fa.facts_world(St.Ctx.ds(c), x, x2, eo, ee, fo)}

# no entry in a table of weak heads, as while the book is read
def None(-a: Ar.Tree<S.Weak>) -> Data:
  Ar.All<S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, a>

def touch_based(
  -c: St.Ctx, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -weak2: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32,
  -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -wtop: U32, -wera: U32, -open: Bool,
  -seen2: Ar.Tree<U32>, -log2: Ar.Tree<U32>, -logged2: U32,
  p: St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>,
  z: {St.Ctx.checks(c) == False{} : Bool} -> None(weak) -> None(weak2)
) -> St.Based<c, w, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}}>:
  match p:
    case St.Based.read{+e, fr, eg, zw, zs, zb, uc, mz, nc, ze}:
      St.Based.read{e, fr, eg, z(e, zw), zs, zb, uc, mz, nc, ze}
    case St.Based.check{e, fr, et, tm, b0, ob, dn, fd, fn, ln, de}:
      St.Based.check{e, fr, et, tm, b0, ob, dn, fd, fn, ln, de}

def touch_world(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -m2: St.M, eg: {St.M.g(m) == St.M.g(m2) : U32}, el: {St.M.left(m) == St.M.left(m2) : U32},
  -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -wtop: U32, -wera: U32, -open: Bool,
  -seen2: Ar.Tree<U32>, -log2: Ar.Tree<U32>, -logged2: U32,
  p: St.WorldOk<St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, m, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}>
) -> St.WorldOk<St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, m2, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}>:
  match p:
    case St.WorldOk{hb, dn, fd, fn, ln, de, sa, so}:
      St.WorldOk{hb, dn, fd, fn, ln, de, (%eg : St.Sames<St.Ctx.N(c), St.Ctx.ds(c), w, _, m2, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}>; sames_left(c, w, St.M.g(m), m, m2, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}, {==}, {==}, {==}, el, sa)), so}

# the numbers of a state stay symbols here
def touch_small(-m: St.M, -m2: St.M, ek: {St.M.mask(m) == St.M.mask(m2) : U32}, eg: {St.M.g(m) == St.M.g(m2) : U32}, h: {Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(St.M.g(m), 4294967290)) == True{} : Bool}) -> {Bool.or(Bool.not(U32.is_eq(St.M.mask(m2), S.Mask.small())), St.Lt(St.M.g(m2), 4294967290)) == True{} : Bool}:
  %ek : {Bool.or(Bool.not(U32.is_eq(_, S.Mask.small())), St.Lt(St.M.g(m2), 4294967290)) == True{} : Bool}
  %eg : {Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(_, 4294967290)) == True{} : Bool}
  h

def touch(
  -c: St.Ctx, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -weak2: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32,
  -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -wtop: U32, -wera: U32, -open: Bool,
  -seen2: Ar.Tree<U32>, -log2: Ar.Tree<U32>, -logged2: U32,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>,
  ws2: St.Weaks<St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}}, weak2>,
  z: {St.Ctx.checks(c) == False{} : Bool} -> None(weak) -> None(weak2)
) -> St.Ok<c, w, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}}>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws2, nw,
        touch_small(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}}, {==}, {==}, gb), mk,
        touch_based(c, w, rows, heads, mask, weak, weak2, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, seen2, log2, logged2, ml, z),
        touch_world(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}}, {==}, {==}, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, seen2, log2, logged2, wk)}

def ok_weak(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.Weaks<St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m), m, St.M.weak(m)>:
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
    em: {St.World.mark(St.M.w(m2)) == St.World.mark(St.M.w(m)) : U32}, eo: {St.World.open(St.M.w(m2)) == St.World.open(St.M.w(m)) : Bool}, ed: {St.World.defs(St.M.w(m2)) == St.World.defs(St.M.w(m)) : Ar.Tree<S.Def>}}

def same_later(-w: Mg.Rows, +m: St.M, -m2: St.M, el: {St.M.left(m) == St.M.left(m2) : U32}, em: {St.World.mark(St.M.w(m2)) == St.World.mark(St.M.w(m)) : U32}, eo: {St.World.open(St.M.w(m2)) == St.World.open(St.M.w(m)) : Bool}, ed: {St.World.defs(St.M.w(m2)) == St.World.defs(St.M.w(m)) : Ar.Tree<S.Def>}) -> St.Later<w, m, w, m2>:
  St.Later{Mg.Ext.same{{==}}, St.Kept.same{(%el : {U32.is_zero(_) == U32.is_zero(St.M.left(m)) : Bool}; {==})}, em, eo, ed}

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

# what a fact says of t: what it says holds in the book with heads, so in this one
def known_fact(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T: Bk.Term, +t: U32, +t2: U32, -T2: Bk.Term, +stamp: U32, +s: U32, +R: Bk.Term, -r: U32, b: Bool, e: {U32.is_zero(U32.or(U32.xor(stamp, s), U32.xor(t, t2))) == b : Bool},
  ok: St.Ok<c, w, m>, pt: St.Is(c, w, t, T), pt2: St.Is(c, w, t2, T2), pr: St.Is(c, w, r, R), tr: Sl.Tight(R), q: MF.Run<St.Ctx.ds(c), T2, R>) -> Known<c, w, m, T, Bool.pick(U32, b, r, 0)>:
  match b:
    case False{}:
      Known.none{{==}}
    case True{}:
      +et = right_of({stamp == s : U32}, {t == t2 : U32}, zero_word(stamp, s, t, t2, e))
      Known.some{R, pr, tr,
        St.May.yes{(%Sl.is_one(c, w, m, ok, t, T2, T, (%Equal.sym(U32, t, t2, et) : St.Is(c, w, _, T2); pt2), pt) : MF.Run<St.Ctx.ds(c), _, R>; q)}}

# a fact on a number without meaning is of no number that the check has
def lost_hit(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T: Bk.Term, +t: U32, +t2: U32, +stamp: U32, +s: U32, -r: U32, b: Bool, e: {U32.is_zero(U32.or(U32.xor(stamp, s), U32.xor(t, t2))) == b : Bool},
  ok: St.Ok<c, w, m>, pt: St.Is(c, w, t, T), u: Mg.Unmeant<St.Ctx.N(c), w, t2>) -> Known<c, w, m, T, Bool.pick(U32, b, r, 0)>:
  match b:
    case False{}:
      Known.none{{==}}
    case True{}:
      +et = right_of({stamp == s : U32}, {t == t2 : U32}, zero_word(stamp, s, t, t2, e))
      Empty.absurd(Known<c, w, m, T, r>, Sl.unmeant_ok(c, w, m, ok, t, T, (%Equal.sym(U32, t, t2, et) : Mg.Unmeant<St.Ctx.N(c), w, _>; u), pt))

def far_hit(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T: Bk.Term, -x: S.Weak, +stamp: U32, +t: U32, ok: St.Ok<c, w, m>, pt: St.Is(c, w, t, T), p: St.FactW<St.Ctx.N(c), St.Ctx.ds(c), w, x>) -> Known<c, w, m, T, E.Weak.hit(x, stamp, t)>:
  match p:
    case St.FactW.none{ex}:
      %Equal.sym(S.Weak, x, S.Weak{0, 0, 0}, ex) : Known<c, w, m, T, E.Weak.hit(_, stamp, t)>
      Known.none{Fa.pick_zero(U32.is_zero(U32.or(U32.xor(stamp, 0), U32.xor(t, 0))))}
    case St.FactW.is{+s, +t2, +r, ex, nz, +T2, +R, pt2, pr, q0, q, tr, _}:
      %Equal.sym(S.Weak, x, S.Weak{s, t2, r}, ex) : Known<c, w, m, T, E.Weak.hit(_, stamp, t)>
      known_fact(c, w, m, T, t, t2, T2, stamp, s, R, r, U32.is_zero(U32.or(U32.xor(stamp, s), U32.xor(t, t2))), {==}, ok, pt, pt2, pr, tr, q)
    case St.FactW.lost{+s, +t2, +r, ex, nz, u, _}:
      %Equal.sym(S.Weak, x, S.Weak{s, t2, r}, ex) : Known<c, w, m, T, E.Weak.hit(_, stamp, t)>
      lost_hit(c, w, m, T, t, t2, stamp, s, r, U32.is_zero(U32.or(U32.xor(stamp, s), U32.xor(t, t2))), {==}, ok, pt, u)

def weak_got_far(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +x: St.World,
  +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}>, +t: U32, -T: Bk.Term, pt: St.Is(c, w, t, T)
) -> WeakGot<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T,
  E.Weak.of.all(E.World.stamp(St.wo(x), E.FACT.weak()), Ar.arr(S.Weak, weak), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, n, g, new, left, t)>:
    match x:
      case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}:
        +stamp = Bool.pick(U32, Bool.or(open, U32.is_zero(wera)), 0, U32.add(U32.shln(wera, 2n), E.FACT.weak()))
        +i = E.Weak.far(t)
        %Equal.sym(Array<S.Weak> & S.Weak, Array.get(S.Weak, Ar.arr(S.Weak, weak), i), (Ar.arr(S.Weak, weak), P.At(S.Weak, weak, i)), P.get_is(S.Weak, weak, i)) :
          WeakGot<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, T, E.Weak.all(_, stamp, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, n, g, new, left, St.wo(St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}), t)>
        WeakGot{E.Weak.hit(P.At(S.Weak, weak, i), stamp, t), {==},
          far_hit(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, T, P.At(S.Weak, weak, i), stamp, t, ok, pt,
            Fa.weaks_far(St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, weak, ok_weak(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok), t))}


def weak_got(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +x: St.World,
  +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}>, +t: U32, -T: Bk.Term, pt: St.Is(c, w, t, T), z: Bool
) -> WeakGot<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T,
  E.Weak.near(z, E.Weak.hit(P.At(S.Weak, weak, E.Weak.slot(t)), g, t), Ar.arr(S.Weak, weak), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, n, g, new, left, St.wo(x), t)>:
  match z:
    case False{}:
      WeakGot{E.Weak.hit(P.At(S.Weak, weak, E.Weak.slot(t)), g, t), {==},
        weak_hit(c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T, P.At(S.Weak, weak, E.Weak.slot(t)), g, t, ok, pt, Fa.weaks_near(St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak, n, g, new, left, x}, weak, ok_weak(c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, ok), t))}
    case True{}:
      weak_got_far(c, w, rows, heads, mask, weak, n, g, new, left, x, ok, t, T, pt)

def weak_get(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, pt: St.Is(c, w, t, T)) -> WeakGot<c, w, m, T, E.Weak.get(St.st(m), t)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +x}:
      +i = E.Weak.slot(t)
      %Equal.sym(Array<S.Weak> & S.Weak, Array.get(S.Weak, Ar.arr(S.Weak, weak), i), (Ar.arr(S.Weak, weak), P.At(S.Weak, weak, i)), P.get_is(S.Weak, weak, i)) : WeakGot<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T, E.Weak.got(_, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, n, g, new, left, St.wo(x), t)>
      weak_got(c, w, rows, heads, mask, weak, n, g, new, left, x, ok, t, T, pt, Bool.and(U32.is_zero(E.Weak.hit(P.At(S.Weak, weak, i), g, t)), E.Fact.is_far(t)))

def ok_facts(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.Facts<St.Ctx.ds(c), St.M.w(m)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, St.WorldOk{hb, dn, fd, fn, ln, de, sa, so}}:
      Fa.sames_fo(St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m), m, St.M.w(m), sa)

# a stamp that is not 0 is that of a check that keeps facts: in the book with heads
def kept_run(-ds: List<&2, Bk.Def>, -x: St.World, +open: Bool, +era: U32, eo: {St.World.open(x) == open : Bool}, ee: {St.World.era(x) == era : U32}, f: St.Facts<ds, x>,
  nz: {U32.is_zero(Bool.pick(U32, Bool.or(open, U32.is_zero(era)), 0, U32.add(U32.shln(era, 2n), E.FACT.weak()))) == False{} : Bool}, -T: Bk.Term, -R: Bk.Term, q: MF.Run<ds, T, R>) -> MF.Run<Se.Sealed(ds), T, R>:
  match f:
    case St.Facts.on{e}:
      %Equal.sym(List<&2, Bk.Def>, Se.Sealed(ds), ds, e) : MF.Run<_, T, R>
      q
    case St.Facts.off{e}:
      +e2 : {Bool.or(open, U32.is_zero(era)) == True{} : Bool} = (%eo : {Bool.or(_, U32.is_zero(era)) == True{} : Bool}; %ee : {Bool.or(St.World.open(x), U32.is_zero(_)) == True{} : Bool}; e)
      Kt.ff(MF.Run<Se.Sealed(ds), T, R>, Equal.sym(Bool, True{}, False{}, (%e2 : {U32.is_zero(Bool.pick(U32, _, 0, U32.add(U32.shln(era, 2n), E.FACT.weak()))) == False{} : Bool}; nz)))

def may_run(-m: St.M, +left: U32, el: {St.M.left(m) == left : U32}, nz: {U32.is_zero(left) == False{} : Bool}, -P: Data, q: St.May<m, P>) -> P:
  match q:
    case St.May.dead{e}:
      Kt.ff(P, Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, U32.is_zero(left), False{}, (%el : {True{} == U32.is_zero(_) : Bool}; Equal.sym(Bool, U32.is_zero(St.M.left(m)), True{}, e)), nz)))
    case St.May.yes{p}:
      p

def weak_keep.if(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +weak2: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open: Bool,
  +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>, hc: Su.Checks(c), +t: U32, +r: U32, +T: Bk.Term, +R: Bk.Term, +pt: St.Is(c, w, t, T), +pr: St.Is(c, w, r, R), +tr: Sl.Tight(R),
  +q: St.May<St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, MF.Run<St.Ctx.ds(c), T, R>>,
  ws2: St.Weaks<St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, weak2>, z: Bool,
  +ez: {Bool.and(Bool.not(U32.is_zero(U32.mul(Bool.pick(U32, Bool.or(open, U32.is_zero(wera)), 0, U32.add(U32.shln(wera, 2n), E.FACT.weak())), left))), E.Fact.is_far(U32.or(t, r))) == z : Bool}
) -> Kept<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}},
  S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, E.Weak.keep.if(z, Ar.arr(S.Weak, weak2), Bool.pick(U32, Bool.or(open, U32.is_zero(wera)), 0, U32.add(U32.shln(wera, 2n), E.FACT.weak())), t, r), n, g, new, St.wo(St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open})}}>:
  match z:
    case False{}:
      Kept{St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, {==},
        touch(c, w, rows, heads, mask, weak, weak2, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, seen, log, logged, ok, ws2,
          e => zw => Kt.ft(None(weak2), Equal.trans(Bool, True{}, St.Ctx.checks(c), False{}, Equal.sym(Bool, St.Ctx.checks(c), True{}, hc), e))),
        {==}, {==}, {==}, {==}}
    case True{}:
      +stamp = Bool.pick(U32, Bool.or(open, U32.is_zero(wera)), 0, U32.add(U32.shln(wera, 2n), E.FACT.weak()))
      +m1 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}} : St.M}
      +hm = Kt.not.t(U32.is_zero(U32.mul(stamp, left)), Kt.and.l(Bool.not(U32.is_zero(U32.mul(stamp, left))), E.Fact.is_far(U32.or(t, r)), ez))
      +v = {S.Weak{stamp, t, r} : S.Weak}
      +weak3 = P.With(S.Weak, weak2, E.Weak.far(t), v)
      +run = may_run(m1, left, {==}, Fa.mul_nz_r(stamp, left, hm), MF.Run<St.Ctx.ds(c), T, R>, q)
      %Equal.sym(Array<S.Weak>, Array.set(S.Weak, Ar.arr(S.Weak, weak2), E.Weak.far(t), v), Ar.arr(S.Weak, weak3), P.set_is(S.Weak, weak2, E.Weak.far(t), v)) :
        Kept<c, w, m1, S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, _, n, g, new, St.wo(St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open})}}>
      Kept{St.M{rows, heads, mask, weak3, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, {==},
        touch(c, w, rows, heads, mask, weak, weak3, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, seen, log, logged, ok,
          Fa.weaks_keep(St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak3, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, weak2, weaks_left(c, w, g, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak3, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, weak2, {==}, ws2), t, v,
            St.FactW.is{stamp, t, r, {==}, Fa.mul_nz_l(stamp, left, hm), T, R, pt, pr, kept_run(St.Ctx.ds(c), St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}, open, wera, {==}, {==}, ok_facts(c, w, m1, ok), Fa.mul_nz_l(stamp, left, hm), T, R, run), run, tr, Rb.far_new(U32.or(t, r), Kt.and.r(Bool.not(U32.is_zero(U32.mul(stamp, left))), E.Fact.is_far(U32.or(t, r)), ez))}),
          e => zw => Kt.ft(None(weak3), Equal.trans(Bool, True{}, St.Ctx.checks(c), False{}, Equal.sym(Bool, St.Ctx.checks(c), True{}, hc), e))),
        {==}, {==}, {==}, {==}}

def weak_keep(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), +t: U32, +r: U32, +T: Bk.Term, +R: Bk.Term, +pt: St.Is(c, w, t, T), +pr: St.Is(c, w, r, R), +tr: Sl.Tight(R),
  +q: St.May<m, MF.Run<St.Ctx.ds(c), T, R>>
) -> Kept<c, w, m, E.Weak.keep(St.st(m), t, r)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +x}:
      match x:
        case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}:
          +i = E.Weak.slot(t)
          +m1 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}} : St.M}
          +weak2 = P.With(S.Weak, weak, i, S.Weak{g, t, r})
          +m2 = {St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}} : St.M}
          +stamp = Bool.pick(U32, Bool.or(open, U32.is_zero(wera)), 0, U32.add(U32.shln(wera, 2n), E.FACT.weak()))
          %Equal.sym(Array<S.Weak>, Array.set(S.Weak, Ar.arr(S.Weak, weak), i, S.Weak{g, t, r}), Ar.arr(S.Weak, weak2), P.set_is(S.Weak, weak, i, S.Weak{g, t, r})) :
            Kept<c, w, m1, S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, E.Weak.keep.if(Bool.and(Bool.not(U32.is_zero(U32.mul(stamp, left))), E.Fact.is_far(U32.or(t, r))), _, stamp, t, r), n, g, new, St.wo(St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open})}}>
          weak_keep.if(c, w, rows, heads, mask, weak, weak2, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, ok, hc, t, r, T, R, pt, pr, tr, q,
            Fa.weaks_put(St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, weak, weaks_left(c, w, g, m1, m2, weak, {==}, ok_weak(c, w, m1, ok)), t, S.Weak{g, t, r},
              St.WeakOk.now{t, r, {==}, T, R, pt, pr, may_same(m1, m2, MF.Run<St.Ctx.ds(c), T, R>, {==}, q), tr}),
            Bool.and(Bool.not(U32.is_zero(U32.mul(stamp, left))), E.Fact.is_far(U32.or(t, r))), {==})

# Defs
# ----

type Lower<-a: Nat, -b: Nat> is Data:
  Lower.top{e: {a == b : Nat}}
  Lower.less{h: {Nat.is_lt(a, b) == True{} : Bool}}

def lower_up(-a: Nat, -b: Nat, x: Lower<a, b>) -> Lower<1n+a, 1n+b>:
  match x:
    case Lower.top{e}:
      Lower.top{Equal.cong(Nat, Nat, n => 1n+n, a, b, e)}
    case Lower.less{h}:
      Lower.less{h}

def lower(a: Nat, b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> Lower<a, b>:
  match a b:
    case 0n 0n:
      Lower.top{{==}}
    case 0n 1n+b:
      Lower.less{{==}}
    case 1n+a 0n:
      Kt.lt.zero(Lower<1n+a, 0n>, a, h)
    case 1n+a 1n+b:
      lower_up(a, b, lower(a, b, h))

def defs_pick(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -defs: Ar.Tree<S.Def>, -p: Nat, -k: Nat, x: Lower<k, p>, d: Ar.Both<St.DefOk<N, ds, w, U.U(p), P.At(S.Def, defs, U.U(p))>, St.DefsOk(N, ds, w, defs, p)>, rec: {Nat.is_lt(k, p) == True{} : Bool} -> St.DefsOk(N, ds, w, defs, p) -> St.DefOk<N, ds, w, U.U(k), P.At(S.Def, defs, U.U(k))>) -> St.DefOk<N, ds, w, U.U(k), P.At(S.Def, defs, U.U(k))>:
  match x d:
    case Lower.top{e} Ar.Both{l, _}:
      %Equal.sym(Nat, k, p, e) : St.DefOk<N, ds, w, U.U(_), P.At(S.Def, defs, U.U(_))>
      l
    case Lower.less{h} Ar.Both{_, r}:
      rec(h, r)

def defs_at(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -defs: Ar.Tree<S.Def>, n: Nat, +k: Nat, h: {Nat.is_lt(k, n) == True{} : Bool}, d: St.DefsOk(N, ds, w, defs, n)) -> St.DefOk<N, ds, w, U.U(k), P.At(S.Def, defs, U.U(k))>:
  match n:
    case 0n:
      Kt.lt.zero(St.DefOk<N, ds, w, U.U(k), P.At(S.Def, defs, U.U(k))>, k, h)
    case 1n++p:
      defs_pick(N, ds, w, defs, p, k, lower(k, p, h), d, h2 => d2 => defs_at(N, ds, w, defs, p, k, h2, d2))

# the names of a good state, as a list that can be read
type Read<-N: Mg.Names> is Data:
  Read{M: Mg.Names, e: {N == M : Mg.Names}}

def names_read(-N: Mg.Names, no: St.NamesOk<N>) -> Read<N>:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      Read{Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, eq}

def name_below(-N: Mg.Names, r: Read<N>, +k: U32, +d: Nat, hk: {Mg.Names.has(N, k) == True{} : Bool}, ln: {Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(d)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(k), P.Pow(d)) == True{} : Bool}:
  match r:
    case Read{+M, +e}:
      Kt.lt.le.lt(U32.to_nat(k), List.length(&2, Mg.Name, M), P.Pow(d),
        Kt.and.r(Bool.not(U32.is_zero(k)), Nat.is_lt(U32.to_nat(k), List.length(&2, Mg.Name, M)), (%e : {Mg.Names.has(_, k) == True{} : Bool}; hk)),
        (%e : {Nat.is_le(List.length(&2, Mg.Name, _), P.Pow(d)) == True{} : Bool}; ln))

def world_def(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -x: St.World, no: St.NamesOk<St.Ctx.N(c)>, +k: U32, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, wk: St.WorldOk<St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, m, x>) -> St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, P.At(S.Def, St.World.defs(x), k)>:
  match wk:
    case St.WorldOk{hb, +dn, fd, fn, ln, de, sa, so}:
      %from_to(k) : St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, _, P.At(S.Def, St.World.defs(x), _)>
      defs_at(St.Ctx.N(c), St.Ctx.ds(c), w, St.World.defs(x), P.Pow(dn), U32.to_nat(k), name_below(St.Ctx.N(c), names_read(St.Ctx.N(c), no), k, dn, hk, ln), de)

def ok_def(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, +k: U32, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}) -> St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, P.At(S.Def, St.World.defs(St.M.w(m)), k)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      world_def(c, w, m, St.M.w(m), no, k, hk, wk)

# a world that may be open has no mark that says that it is not
def ok_open(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> {Bool.and(St.Shut(St.Ctx.N(c)), St.World.open(St.M.w(m))) == False{} : Bool}:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, St.WorldOk{hb, dn, fd, fn, ln, de, sa, so}}:
      so

# The log
# -------

type Logged<
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32, -r: S.World> is Data:
  Logged{x: St.World, e: {r == St.wo(x) : S.World}, ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}>,
    em: {St.World.mark(x) == St.World.mark(St.M.w(m)) : U32}, eo: {St.World.open(x) == St.World.open(St.M.w(m)) : Bool}, ed: {St.World.defs(x) == St.World.defs(St.M.w(m)) : Ar.Tree<S.Def>}}

def log_if(
  -c: St.Ctx, -w: Mg.Rows, old: Bool, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open: Bool, +k: U32,
  +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>
) -> Logged<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, rows, heads, mask, weak, n, g, new, left,
  E.Log.if(old, Ar.arr(U32, seen), Ar.arr(U32, log), logged, k, turn, Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), mark, wtop, wera, open)>:
  match old:
    case True{}:
      Logged{St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}, {==}, ok, {==}, {==}, {==}}
    case False{}:
      +seen2 = P.With(U32, seen, k, turn)
      +log2 = P.With(U32, log, logged, k)
      +logged2 = U32.inc(logged)
      +m1 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}} : St.M}
      +m2 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}} : St.M}
      Logged{St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open},
        (%Equal.sym(Array<U32>, Array.set(U32, Ar.arr(U32, seen), k, turn), Ar.arr(U32, seen2), P.set_is(U32, seen, k, turn)) : {S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), _, Array.set(U32, Ar.arr(U32, log), logged, k), logged2, turn, mark, wtop, wera, open} == St.wo(St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}) : S.World};
         %Equal.sym(Array<U32>, Array.set(U32, Ar.arr(U32, log), logged, k), Ar.arr(U32, log2), P.set_is(U32, log, logged, k)) : {S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen2), _, logged2, turn, mark, wtop, wera, open} == St.wo(St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}) : S.World};
         {==}),
        touch(c, w, rows, heads, mask, weak, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, seen2, log2, logged2, ok,
          weaks_left(c, w, g, m1, m2, weak, {==}, ok_weak(c, w, m1, ok)), e => zw => zw),
        {==}, {==}, {==}}

# What a def gives
# ----------------

# its number: the type when body is False, else the body, or 0 when it stays opaque
def Part(body: Bool, open: Bool, x: S.Def) -> U32:
  match x:
    case S.Def{_, ty, v, +f}:
      Bool.pick(U32, body, Bool.pick(U32, Bool.and(Bool.not(open), U32.is_eq(U32.and(f, 1), 1)), 0, v), ty)

# a world that may not be open
def shut_world(-N: Mg.Names, -o: Bool, sh: {St.Shut(N) == True{} : Bool}, so: {Bool.and(St.Shut(N), o) == False{} : Bool}) -> {o == False{} : Bool}:
  %sh : {Bool.and(_, o) == False{} : Bool}
  so

# there the body of an opaque def is not given
def part_shut(-N: Mg.Names, -o: Bool, -i: U32, -t: U32, -b: U32, -f: U32, sh: {St.Shut(N) == True{} : Bool}, so: {Bool.and(St.Shut(N), o) == False{} : Bool}, op: {U32.is_eq(U32.and(f, 1), 1) == True{} : Bool}) -> {Part(True{}, o, S.Def{i, t, b, f}) == 0 : U32}:
  %Equal.sym(Bool, o, False{}, shut_world(N, o, sh, so)) : {Part(True{}, _, S.Def{i, t, b, f}) == 0 : U32}
  %Equal.sym(Bool, U32.is_eq(U32.and(f, 1), 1), True{}, op) : {Bool.pick(U32, _, 0, b) == 0 : U32}
  {==}

def Rule(x: S.Def) -> U32:
  match x:
    case S.Def{_, _, _, f}:
      U32.shr(f)

type Viewed<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: U32, -body: Bool, -r: E.Got> is Data:
  Viewed{x: S.Def, d: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, x>, m2: St.M, o: Bool, e: {r == E.Got{St.st(m2), Part(body, o, x), Rule(x)} : E.Got}, so: {Bool.and(St.Shut(St.Ctx.N(c)), o) == False{} : Bool}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>}

def viewed_log(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +x0: St.World,
  -k: U32, -body: Bool, +open: Bool, +i: U32, +ty: U32, +v: U32, +f: U32, d: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, S.Def{i, ty, v, f}>, so: {Bool.and(St.Shut(St.Ctx.N(c)), open) == False{} : Bool}, -r: S.World,
  l: Logged<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x0}, rows, heads, mask, weak, n, g, new, left, r>
) -> Viewed<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x0}, k, body,
  E.Got{S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, r}},
    Bool.pick(U32, body, Bool.pick(U32, Bool.and(Bool.not(open), U32.is_eq(U32.and(f, 1), 1)), 0, v), ty), U32.shr(f)}>:
  match l:
    case Logged{+x, e, ok, em, eo, ed}:
      Viewed{S.Def{i, ty, v, f}, d, St.M{rows, heads, mask, weak, n, g, new, left, x}, open,
        Equal.cong(S.World, E.Got, a => E.Got{S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, a}},
          Bool.pick(U32, body, Bool.pick(U32, Bool.and(Bool.not(open), U32.is_eq(U32.and(f, 1), 1)), 0, v), ty), U32.shr(f)}, r, St.wo(x), e), so,
        ok, same_later(w, St.M{rows, heads, mask, weak, n, g, new, left, x0}, St.M{rows, heads, mask, weak, n, g, new, left, x}, {==}, em, eo, ed)}

def viewed_at(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +wtop: U32, +wera: U32, +open: Bool, +k: U32, +part: U32, +body: Bool,
  +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>, +x: S.Def, d: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, x>
) -> Viewed<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, k, body,
  E.Def.seen(E.Def.view((Ar.arr(S.Def, defs), x), k, part, body, Ar.arr(S.Head, book), bm, Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left)>:
  match x:
    case S.Def{+i, +ty, +v, +f}:
      +key = U32.add(U32.shl(k), part)
      %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, seen), key), (Ar.arr(U32, seen), P.At(U32, seen, key)), P.get_is(U32, seen, key)) : Viewed<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, k, body,
        E.Got{S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, E.Log.at(_, Ar.arr(U32, log), logged, key, turn, Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), mark, wtop, wera, open)}},
          Bool.pick(U32, body, Bool.pick(U32, Bool.and(Bool.not(open), U32.is_eq(U32.and(f, 1), 1)), 0, v), ty), U32.shr(f)}>
      viewed_log(c, w, rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}, k, body, open, i, ty, v, f, d, ok_open(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok),
        E.Log.if(U32.is_eq(P.At(U32, seen, key), turn), Ar.arr(U32, seen), Ar.arr(U32, log), logged, key, turn, Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), mark, wtop, wera, open),
        log_if(c, w, U32.is_eq(P.At(U32, seen, key), turn), rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, key, ok))

def Def.ask(s: S.St, k: U32, part: U32, body: Bool) -> E.Got:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      E.Def.seen(E.Def.world(w, k, part, body), rows, heads, mask, weak, n, g, new, left)

def ask_type(s: S.St, -k: U32) -> {Def.ask(s, k, 0, False{}) == E.Def.type(s, k) : E.Got}:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      {==}

def ask_body(s: S.St, -k: U32) -> {Def.ask(s, k, 1, True{}) == E.Def.body(s, k) : E.Got}:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      {==}

def viewed(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: U32, +part: U32, +body: Bool, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}) -> Viewed<c, w, m, k, body, Def.ask(St.st(m), k, part, body)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +x}:
      match x:
        case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}:
          +m1 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}} : St.M}
          %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, Ar.arr(S.Def, defs), k), (Ar.arr(S.Def, defs), P.At(S.Def, defs, k)), P.get_is(S.Def, defs, k)) : Viewed<c, w, m1, k, body, E.Def.seen(E.Def.view(_, k, part, body, Ar.arr(S.Head, book), bm, Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left)>
          viewed_at(c, w, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, k, part, body, ok, P.At(S.Def, defs, k), ok_def(c, w, m1, ok, k, hk))
