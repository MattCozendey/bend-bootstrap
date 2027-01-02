import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/sums.bend as U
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
import ../../../Shared/proofs/split.bend as By
import ./store_grow.bend as Sto
import ./live_theory.bend as Li
import ./conv_table.bend as Co
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/u32.bend as U3
import ./live_ref.bend as Slive_r

# What the evaluator asks of the state
# ====================================
#
# Weak heads that are known, and defs with their log. Both change the state in places that no other part
# speaks of.

# Numbers
# -------
def pick.of2(open: Bool, +wera: U32) -> U32:
  Bool.pick(U32, Bool.or(open, U32.is_zero(wera)), 0, U32.add(U32.shln(wera, 2n), E.FACT.weak()))

def same_bit(a: Bool, b: Bool, -c: Bool, h: Kt.No(Bool.or(Bool.xor(a, b), c))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Kt.ft({a == b : Bool}, h)
    case False{} True{}:
      Kt.ft({a == b : Bool}, h)

def differ_none(w: Nat, a: Word(w), b: Word(w), c: Word(w), d: Word(w), +h: {Word.or(w, Word.xor(w, a, b), Word.xor(w, c, d)) == Word.zero(w) : Word(w)}) -> Ar.Both<{a == b : Word(w)}, {c == d : Word(w)}>:
  match w a b c d:
    case 0n WNil{} WNil{} WNil{} WNil{}:
      Ar.Both{{==}, {==}}
    case 1n++p WCon{+a0, +a} WCon{+b0, +b} WCon{+c0, +c} WCon{+d0, +d}:
      -t1 = Word.or(p, Word.xor(p, a, b), Word.xor(p, c, d))
      +hh = Equal.cong(Word(1n+p), Bool, x => {\{WCon: b2 => _ => b2; \{}} : @w3: Word(1n+p) -> Bool}(x), WCon{Bool.or(Bool.xor(a0, b0), Bool.xor(c0, d0)), t1}, Word.zero(1n+p), h)
      +lr = differ_none(p, a, b, c, d, Equal.cong(Word(1n+p), Word(p), x => {\{WCon: _ => t => t; \{}} : @w2: Word(1n+p) -> Word(p)}(x), WCon{Bool.or(Bool.xor(a0, b0), Bool.xor(c0, d0)), t1}, Word.zero(1n+p), h))
      Ar.Both{
        (%same_bit(a0, b0, Bool.xor(c0, d0), hh) : {WCon{a0, a} == WCon{_, b} : Word(1n+p)}; %Li.fst({a == b : Word(p)}, {c == d : Word(p)}, lr) : {WCon{a0, a} == WCon{a0, _} : Word(1n+p)}; {==}),
        (%same_bit(c0, d0, Bool.xor(a0, b0), (%{\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @a2: Bool -> @b3: Bool -> {Bool.or(a2, b3) == Bool.or(b3, a2) : Bool}}(Bool.xor(a0, b0), Bool.xor(c0, d0)) : Kt.No(_); hh)) : {WCon{c0, c} == WCon{_, d} : Word(1n+p)}; %Li.snd({a == b : Word(p)}, {c == d : Word(p)}, lr) : {WCon{c0, c} == WCon{c0, _} : Word(1n+p)}; {==})}

def zero_word(a: U32, b: U32, c: U32, d: U32, h: Kt.Yes(U32.is_zero(U32.or(U32.xor(a, b), U32.xor(c, d))))) -> Ar.Both<{a == b : U32}, {c == d : U32}>:
  match a b c d:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      +lr = differ_none(32n, a, b, c, d, Equal.cong(U32, Word(32n), x => {\{U32: w2 => w2; \{}} : @x2: U32 -> Word(32n)}(x), U32{Word.or(32n, Word.xor(32n, a, b), Word.xor(32n, c, d))}, 0, Q.eq.of(U32{Word.or(32n, Word.xor(32n, a, b), Word.xor(32n, c, d))}, 0, h)))
      Ar.Both{Equal.cong(Word(32n), U32, w => U32{w}, a, b, Li.fst({a == b : Word(32n)}, {c == d : Word(32n)}, lr)), (%Li.snd({a == b : Word(32n)}, {c == d : Word(32n)}, lr) : {U32{c} == U32{_} : U32}; {==})}

def lt_irrefl(+a: Nat, -G: Type, h: Kt.Yes(Nat.is_lt(a, a))) -> G:
  Kt.ft(G, (%h : {_ == False{} : Bool}; (%Equal.sym(Cmp, Nat.cmp(a, a), EQ{}, Kt.cmp.refl(a)) : Kt.No(Cmp.is_lt(_)); {==})))

# The same state but for weak heads and the log
# ---------------------------------------------

def weak_one(-c: St.Ctx, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -x: S.Weak, e: {St.M.left(m) == St.M.left(m2) : U32}, p: St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, x>) -> St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, x>:
  match p:
    case St.WeakOk.old{_, _, _, _, _}:
      p
    case St.WeakOk.now{t, r, ex, +T, +R, pt, pr, q, tr}:
      St.WeakOk.now{t, r, ex, T, R, pt, pr, Co.may_at(m, m2, MF.Run<St.Ctx.ds(c), T, R>, e, q), tr}

def weak_all(-c: St.Ctx, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -a: Ar.Tree<S.Weak>, +e: {St.M.left(m) == St.M.left(m2) : U32}, p: Ar.All<S.Weak, h => St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, h>, a>) -> Ar.All<S.Weak, h => St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, ea}:
      Ar.All.leaf{x, weak_one(c, w, g, m, m2, x, e, px), ea}
    case Ar.All.node{+xs, +ys, l, r, ea}:
      Ar.All.node{xs, ys, weak_all(c, w, g, m, m2, xs, e, l), weak_all(c, w, g, m, m2, ys, e, r), ea}

def same_one(-c: St.Ctx, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -x: S.Same, e: {St.M.left(m) == St.M.left(m2) : U32}, p: St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, x>) -> St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, x>:
  match p:
    case St.SameOk.old{_, _, _, _, _, _}:
      p
    case St.SameOk.no{_, _, _, _}:
      p
    case St.SameOk.now{a, b, r, ex, +A, +B, pa, pb, q}:
      St.SameOk.now{a, b, r, ex, A, B, pa, pb, Co.may_at(m, m2, TD.ConvD<St.Ctx.ds(c), A, B>, e, q)}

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

# no entry in a table of weak heads, as while the book is read
def None(-a: Ar.Tree<S.Weak>) -> Data:
  Ar.All<S.Weak, h => {h == S.Weak{0, 0, 0} : S.Weak}, a>

def touch_world(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -m2: St.M, eg: {St.M.g(m) == St.M.g(m2) : U32}, el: {St.M.left(m) == St.M.left(m2) : U32},
  -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -wtop: U32, -wera: U32, -open: Bool,
  -seen2: Ar.Tree<U32>, -log2: Ar.Tree<U32>, -logged2: U32,
  p: St.WorldOk<St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, m, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}>
) -> St.WorldOk<St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, m2, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}>:
  match p:
    case St.WorldOk{hb, dn, fd, fn, ln, de, sa, so}:
      St.WorldOk{hb, dn, fd, fn, ln, de, (%eg : St.Sames<St.Ctx.N(c), St.Ctx.ds(c), w, _, m2, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}>; {\{St.Sames: +xs => ys => ea => sx => sy => near => far => fo => St.Sames{xs, ys, (%ea : {St.World.same(St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}) == _ : Ar.Tree<S.Same>}; {==}), sx, sy, same_all(c, w, St.M.g(m), m, m2, xs, el, near), far, Fa.facts_world(St.Ctx.ds(c), St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}, {==}, {==}, fo)}; \{}} : @p2: St.Sames<St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m), m, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}> -> St.Sames<St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m), m2, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}>}(sa)), so}
def touch(
  -c: St.Ctx, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -weak2: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32,
  -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -wtop: U32, -wera: U32, -open: Bool,
  -seen2: Ar.Tree<U32>, -log2: Ar.Tree<U32>, -logged2: U32,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>,
  ws2: St.Weaks<St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}}, weak2>,
  z: Kt.No(St.Ctx.checks(c)) -> None(weak) -> None(weak2)
) -> St.Ok<c, w, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}}>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, _, nw, gb, mk, ml, wk}:
      St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws2, nw,
        Sto.small_same(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}}, {==}, {==}, gb), mk,
        {\{St.Based.read: +e => fr2 => eg => zw => zs => zb => uc => mz => nc => ze => St.Based.read{e, fr2, eg, z(e, zw), zs, zb, uc, mz, nc, ze}; \{St.Based.check: w3238 => w3239 => w3240 => w3241 => w3242 => w3243 => w3244 => w3245 => w3246 => w3247 => w3248 => St.Based.check{w3238, w3239, w3240, w3241, w3242, w3243, w3244, w3245, w3246, w3247, w3248}; \{}}} : @p2: St.Based<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}> -> St.Based<c, w, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}}>}(ml),
        touch_world(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}}, {==}, {==}, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, seen2, log2, logged2, wk)}

def ok_weak(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.Weaks<St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m), m, St.M.weak(m)>:
  match ok:
    case St.Ok{_, _, _, _, _, _, _, _, _, ws, _, _, _, _, _}:
      ws

def ok_ext(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Mg.Ext<St.Ctx.w0(c), w>:
  match ok:
    case St.Ok{_, x0, _, _, _, _, _, _, _, _, _, _, _, _, _}:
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

def weak_hit(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T: Bk.Term, -x: S.Weak, +g: U32, +t: U32, ok: St.Ok<c, w, m>, pt: St.Is(c, w, t, T), p: St.WeakOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, m, x>) -> Known<c, w, m, T, E.Weak.hit(x, g, t)>:
  match p:
    case St.WeakOk.old{+g2, +t2, +r, ex, +lt}:
      %Equal.sym(S.Weak, x, S.Weak{g2, t2, r}, ex) : Known<c, w, m, T, E.Weak.hit(_, g, t)>
      Known.none{By.bool.of(U32.is_zero(U32.or(U32.xor(g, g2), U32.xor(t, t2))), b => {Bool.pick(U32, b, r, 0) == 0 : U32}, e => Empty.absurd({r == 0 : U32}, lt_irrefl(U32.to_nat(g), Empty, (%Equal.sym(U32, g, g2, Li.fst({g == g2 : U32}, {t == t2 : U32}, zero_word(g, g2, t, t2, e))) : Kt.Yes(Nat.is_lt(U32.to_nat(_), U32.to_nat(g))); lt))), e => {==})}
    case St.WeakOk.now{+t2, +r, ex, +T2, +R, pt2, pr, q, tr}:
      %Equal.sym(S.Weak, x, S.Weak{g, t2, r}, ex) : Known<c, w, m, T, E.Weak.hit(_, g, t)>
      By.bool.of(U32.is_zero(U32.or(U32.xor(g, g), U32.xor(t, t2))), b2 => Known<c, w, m, T, Bool.pick(U32, b2, r, 0)>, e2 => (+et = Li.snd({g == g : U32}, {t == t2 : U32}, zero_word(g, g, t, t2, e2)); Known.some{R, pr, tr, (%Sl.is_one(c, w, m, ok, t, T2, T, (%Equal.sym(U32, t, t2, et) : St.Is(c, w, _, T2); pt2), pt) : St.May<m, MF.Run<St.Ctx.ds(c), _, R>>; q)}), e2 => Known.none{{==}})

def far_hit(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -T: Bk.Term, -x: S.Weak, +stamp: U32, +t: U32, ok: St.Ok<c, w, m>, pt: St.Is(c, w, t, T), p: St.FactW<St.Ctx.N(c), St.Ctx.ds(c), w, x>) -> Known<c, w, m, T, E.Weak.hit(x, stamp, t)>:
  match p:
    case St.FactW.none{ex}:
      %Equal.sym(S.Weak, x, S.Weak{0, 0, 0}, ex) : Known<c, w, m, T, E.Weak.hit(_, stamp, t)>
      Known.none{Bo.pick.same(U32, U32.is_zero(U32.or(U32.xor(stamp, 0), U32.xor(t, 0))), 0)}
    case St.FactW.is{+s, +t2, +r, ex, _, +T2, +R, pt2, pr, _, q, tr, _}:
      %Equal.sym(S.Weak, x, S.Weak{s, t2, r}, ex) : Known<c, w, m, T, E.Weak.hit(_, stamp, t)>
      By.bool.of(U32.is_zero(U32.or(U32.xor(stamp, s), U32.xor(t, t2))), b => Known<c, w, m, T, Bool.pick(U32, b, r, 0)>, e => (+et = Li.snd({stamp == s : U32}, {t == t2 : U32}, zero_word(stamp, s, t, t2, e)); Known.some{R, pr, tr, St.May.yes{(%Sl.is_one(c, w, m, ok, t, T2, T, (%Equal.sym(U32, t, t2, et) : St.Is(c, w, _, T2); pt2), pt) : MF.Run<St.Ctx.ds(c), _, R>; q)}}), e => Known.none{{==}})
    case St.FactW.lost{+s, +t2, +r, ex, _, u, _}:
      %Equal.sym(S.Weak, x, S.Weak{s, t2, r}, ex) : Known<c, w, m, T, E.Weak.hit(_, stamp, t)>
      By.bool.of(U32.is_zero(U32.or(U32.xor(stamp, s), U32.xor(t, t2))), b2 => Known<c, w, m, T, Bool.pick(U32, b2, r, 0)>, e2 => (+et2 = Li.snd({stamp == s : U32}, {t == t2 : U32}, zero_word(stamp, s, t, t2, e2)); Empty.absurd(Known<c, w, m, T, r>, Sl.unmeant_ok(c, w, m, ok, t, T, (%Equal.sym(U32, t, t2, et2) : Mg.Unmeant<St.Ctx.N(c), w, _>; u), pt))), e2 => Known.none{{==}})

def weak_got_far(
  -c: St.Ctx, -w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +x: St.World,
  +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}>, +t: U32, -T: Bk.Term, pt: St.Is(c, w, t, T)
) -> WeakGot<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T,
  E.Weak.of.all(E.World.stamp(St.wo(x), E.FACT.weak()), Ar.arr(S.Weak, weak), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, n, g, new, left, t)>:
    match x:
      case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}:
        +stamp = pick.of2(open, wera)
        +i = E.Weak.far(t)
        %Equal.sym(Array<S.Weak> & S.Weak, Array.get(S.Weak, Ar.arr(S.Weak, weak), i), (Ar.arr(S.Weak, weak), P.At(S.Weak, weak, i)), P.get_is(S.Weak, weak, i)) :
          WeakGot<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T, E.Weak.all(_, stamp, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, n, g, new, left, St.wo(x), t)>
        WeakGot{E.Weak.hit(P.At(S.Weak, weak, i), stamp, t), {==},
          far_hit(c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T, P.At(S.Weak, weak, i), stamp, t, ok, pt,
            Fa.weaks_far(St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak, n, g, new, left, x}, weak, ok_weak(c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, ok), t))}

def weak_get(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, -T: Bk.Term, +pt: St.Is(c, w, t, T)) -> WeakGot<c, w, m, T, E.Weak.get(St.st(m), t)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +x}:
      +t1 = E.Weak.hit(P.At(S.Weak, weak, E.Weak.slot(t)), g, t)
      +i = E.Weak.slot(t)
      %Equal.sym(Array<S.Weak> & S.Weak, Array.get(S.Weak, Ar.arr(S.Weak, weak), i), (Ar.arr(S.Weak, weak), P.At(S.Weak, weak, i)), P.get_is(S.Weak, weak, i)) : WeakGot<c, w, m, T, E.Weak.got(_, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, n, g, new, left, St.wo(x), t)>
      By.bool(Bool.and(U32.is_zero(E.Weak.hit(P.At(S.Weak, weak, i), g, t)), E.Fact.is_far(t)), z => WeakGot<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T, E.Weak.near(z, t1, Ar.arr(S.Weak, weak), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, n, g, new, left, St.wo(x), t)>, weak_got_far(c, w, rows, heads, mask, weak, n, g, new, left, x, ok, t, T, pt), WeakGot{t1, {==}, weak_hit(c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, T, P.At(S.Weak, weak, E.Weak.slot(t)), g, t, ok, pt, Fa.weaks_near(St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak, n, g, new, left, x}, weak, ok_weak(c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}, ok), t))})

# a stamp that is not 0 is that of a check that keeps facts: in the book with heads
def kept_run(-ds: List<&2, Bk.Def>, -x: St.World, +open: Bool, +era: U32, eo: {St.World.open(x) == open : Bool}, ee: {St.World.era(x) == era : U32}, f: St.Facts<ds, x>,
  nz: Kt.No(U32.is_zero(pick.of2(open, era))), -T: Bk.Term, -R: Bk.Term, q: MF.Run<ds, T, R>) -> MF.Run<Se.Sealed(ds), T, R>:
  match f:
    case St.Facts.on{e}:
      %Equal.sym(List<&2, Bk.Def>, Se.Sealed(ds), ds, e) : MF.Run<_, T, R>
      q
    case St.Facts.off{e}:
      +e2 : Kt.Yes(Bool.or(open, U32.is_zero(era))) = (%eo : Kt.Yes(Bool.or(_, U32.is_zero(era))); %ee : Kt.Yes(Bool.or(St.World.open(x), U32.is_zero(_))); e)
      Kt.ff(MF.Run<Se.Sealed(ds), T, R>, Equal.sym(Bool, True{}, False{}, (%e2 : Kt.No(U32.is_zero(Bool.pick(U32, _, 0, U32.add(U32.shln(era, 2n), E.FACT.weak())))); nz)))
def weak_keep(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +t: U32, +r: U32, +T: Bk.Term, +R: Bk.Term, +pt: St.Is(c, w, t, T), +pr: St.Is(c, w, r, R), +tr: Sl.Tight(R),
  +q: St.May<m, MF.Run<St.Ctx.ds(c), T, R>>
) -> Kept<c, w, m, E.Weak.keep(St.st(m), t, r)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +x}:
      match x:
        case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}:
          +t3 = pick.of2(open, wera)
          -t2 = St.wo(St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open})
          +t1 = E.Fact.is_far(U32.or(t, r))
          +i = E.Weak.slot(t)
          +m1 = {m : St.M}
          +weak2 = P.With(S.Weak, weak, i, S.Weak{g, t, r})
          -t4 = Ar.arr(S.Weak, weak2)
          +m2 = {St.M{rows, heads, mask, weak2, n, g, new, left, x} : St.M}
          +stamp = t3
          %Equal.sym(Array<S.Weak>, Array.set(S.Weak, Ar.arr(S.Weak, weak), i, S.Weak{g, t, r}), t4, P.set_is(S.Weak, weak, i, S.Weak{g, t, r})) :
            Kept<c, w, m1, S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, E.Weak.keep.if(Bool.and(Bool.not(U32.is_zero(U32.mul(stamp, left))), t1), _, stamp, t, r), n, g, new, St.wo(x)}}>
          By.bool(Bool.and(Bool.not(U32.is_zero(U32.mul(stamp, left))), t1), z => @+ez: {Bool.and(Bool.not(U32.is_zero(U32.mul(t3, left))), t1) == z : Bool} -> Kept<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, E.Weak.keep.if(z, t4, t3, t, r), n, g, new, t2}}>, +ez => (+stamp2 = t3; +m12 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}} : St.M}; +hm = Kt.not.t(U32.is_zero(U32.mul(stamp2, left)), Kt.and.l(Bool.not(U32.is_zero(U32.mul(stamp2, left))), t1, ez)); +v = {S.Weak{stamp2, t, r} : S.Weak}; +weak3 = P.With(S.Weak, weak2, E.Weak.far(t), v); +run = Co.may_get(m12, left, {==}, Fa.mul_nz_r(stamp2, left, hm), MF.Run<St.Ctx.ds(c), T, R>, q); %Equal.sym(Array<S.Weak>, Array.set(S.Weak, t4, E.Weak.far(t), v), Ar.arr(S.Weak, weak3), P.set_is(S.Weak, weak2, E.Weak.far(t), v)) : Kept<c, w, m12, S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, _, n, g, new, t2}}>; Kept{St.M{rows, heads, mask, weak3, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, {==}, touch(c, w, rows, heads, mask, weak, weak3, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, seen, log, logged, ok, Fa.weaks_keep(St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak3, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, weak2, weaks_left(c, w, g, St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak3, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, weak2, {==}, Fa.weaks_put(St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, weak, weaks_left(c, w, g, m1, m2, weak, {==}, ok_weak(c, w, m1, ok)), t, S.Weak{g, t, r}, St.WeakOk.now{t, r, {==}, T, R, pt, pr, Co.may_at(m1, m2, MF.Run<St.Ctx.ds(c), T, R>, {==}, q), tr})), t, v, St.FactW.is{stamp2, t, r, {==}, Fa.mul_nz_l(stamp2, left, hm), T, R, pt, pr, kept_run(St.Ctx.ds(c), St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}, open, wera, {==}, {==}, {\{St.Ok: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => \{St.WorldOk: _ => _ => _ => _ => _ => _ => sa => _ => Fa.sames_fo(St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m12), m12, St.M.w(m12), sa); \{}}; \{}} : @ok2: St.Ok<c, w, m12> -> St.Facts<St.Ctx.ds(c), St.M.w(m12)>}(ok), Fa.mul_nz_l(stamp2, left, hm), T, R, run), run, tr, Rb.far_new(U32.or(t, r), Kt.and.r(Bool.not(U32.is_zero(U32.mul(stamp2, left))), t1, ez))}), e => zw => Kt.ft(None(weak3), (%hc : {_ == False{} : Bool}; e))), {==}, {==}, {==}, {==}}), ez => Kept{St.M{rows, heads, mask, weak2, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, {==}, touch(c, w, rows, heads, mask, weak, weak2, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, seen, log, logged, ok, Fa.weaks_put(St.Ctx.N(c), St.Ctx.ds(c), w, g, m2, weak, weaks_left(c, w, g, m1, m2, weak, {==}, ok_weak(c, w, m1, ok)), t, S.Weak{g, t, r}, St.WeakOk.now{t, r, {==}, T, R, pt, pr, Co.may_at(m1, m2, MF.Run<St.Ctx.ds(c), T, R>, {==}, q), tr}), e => zw => Kt.ft(None(weak2), (%hc : {_ == False{} : Bool}; e))), {==}, {==}, {==}, {==}})({==})

# Defs
# ----

type Lower<-a: Nat, -b: Nat> is Data:
  Lower.top{e: {a == b : Nat}}
  Lower.less{h: Kt.Yes(Nat.is_lt(a, b))}

def lower(a: Nat, b: Nat, h: Kt.Yes(Nat.is_lt(a, 1n+b))) -> Lower<a, b>:
  match a b:
    case 0n 0n:
      Lower.top{{==}}
    case 0n 1n+b:
      Lower.less{{==}}
    case 1n+a 0n:
      Kt.lt.zero(Lower<1n+a, 0n>, a, h)
    case 1n+a 1n+b:
      {\{Lower.top: e => Lower.top{Equal.cong(Nat, Nat, n => 1n+n, a, b, e)}; \{Lower.less: w3249 => Lower.less{w3249}; \{}}} : @x2: Lower<a, b> -> Lower<1n+a, 1n+b>}(lower(a, b, h))

# the names of a good state, as a list that can be read
type Read<-N: Mg.Names> is Data:
  Read{M: Mg.Names, e: {N == M : Mg.Names}}

def name_below(-N: Mg.Names, r: Read<N>, +k: U32, +d: Nat, hk: Kt.Yes(Mg.Names.has(N, k)), ln: Kt.Yes(Nat.is_le(List.length(&2, Mg.Name, N), P.Pow(d)))) -> Kt.Yes(Nat.is_lt(U32.to_nat(k), P.Pow(d))):
  match r:
    case Read{+M, +e}:
      Kt.lt.le.lt(U32.to_nat(k), List.length(&2, Mg.Name, M), P.Pow(d),
        Kt.and.r(Bool.not(U32.is_zero(k)), Nat.is_lt(U32.to_nat(k), List.length(&2, Mg.Name, M)), (%e : Kt.Yes(Mg.Names.has(_, k)); hk)),
        (%e : Kt.Yes(Nat.is_le(List.length(&2, Mg.Name, _), P.Pow(d))); ln))

# a world that may be open has no mark that says that it is not
def ok_open(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Kt.No(Bool.and(St.Shut(St.Ctx.N(c)), St.World.open(St.M.w(m)))):
  match ok:
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, _, St.WorldOk{_, _, _, _, _, _, _, so}}:
      so

# The log
# -------

type Logged<
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32, -r: S.World> is Data:
  Logged{x: St.World, e: {r == St.wo(x) : S.World}, ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, x}>,
    em: {St.World.mark(x) == St.World.mark(St.M.w(m)) : U32}, eo: {St.World.open(x) == St.World.open(St.M.w(m)) : Bool}, ed: {St.World.defs(x) == St.World.defs(St.M.w(m)) : Ar.Tree<S.Def>}}

# What a def gives
# ----------------

# its number: the type when body is False, else the body, or 0 when it stays opaque
def Part(body: Bool, open: Bool, x: S.Def) -> U32:
  match x:
    case S.Def{_, ty, v, +f}:
      Bool.pick(U32, body, Bool.pick(U32, Bool.and(Bool.not(open), U32.is_eq(U32.and(f, 1), 1)), 0, v), ty)

# a world that may not be open
def shut_world(-N: Mg.Names, -o: Bool, sh: Kt.Yes(St.Shut(N)), so: Kt.No(Bool.and(St.Shut(N), o))) -> Kt.No(o):
  %sh : Kt.No(Bool.and(_, o))
  so

# there the body of an opaque def is not given
def part_shut(-N: Mg.Names, -o: Bool, -i: U32, -t: U32, -b: U32, -f: U32, sh: Kt.Yes(St.Shut(N)), so: Kt.No(Bool.and(St.Shut(N), o)), op: Kt.Yes(U32.is_eq(U32.and(f, 1), 1))) -> {Part(True{}, o, S.Def{i, t, b, f}) == 0 : U32}:
  %Equal.sym(Bool, o, False{}, shut_world(N, o, sh, so)) : {Part(True{}, _, S.Def{i, t, b, f}) == 0 : U32}
  %Equal.sym(Bool, U32.is_eq(U32.and(f, 1), 1), True{}, op) : {Bool.pick(U32, _, 0, b) == 0 : U32}
  {==}

def Rule(x: S.Def) -> U32:
  match x:
    case S.Def{_, _, _, f}:
      U32.shr(f)

type Viewed<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: U32, -body: Bool, -r: E.Got> is Data:
  Viewed{x: S.Def, d: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, x>, m2: St.M, o: Bool, e: {r == E.Got{St.st(m2), Part(body, o, x), Rule(x)} : E.Got}, so: Kt.No(Bool.and(St.Shut(St.Ctx.N(c)), o)), ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>}

def Def.ask(s: S.St, k: U32, part: U32, body: Bool) -> E.Got:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      E.Def.seen(E.Def.world(w, k, part, body), rows, heads, mask, weak, n, g, new, left)

def ask_type(s: S.St, -k: U32) -> {Def.ask(s, k, 0, False{}) == E.Def.type(s, k) : E.Got}:
  match s:
    case S.St{_, _, S.Stay{_, _, _, _, _, _, _}}:
      {==}

def ask_body(s: S.St, -k: U32) -> {Def.ask(s, k, 1, True{}) == E.Def.body(s, k) : E.Got}:
  match s:
    case S.St{_, _, S.Stay{_, _, _, _, _, _, _}}:
      {==}

def viewed(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: U32, +part: U32, +body: Bool, hk: St.Yes.has(c, k)) -> Viewed<c, w, m, k, body, Def.ask(St.st(m), k, part, body)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +x}:
      match x:
        case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}:
          -t11 = Ar.arr(S.Row, rows)
          -t10 = Ar.arr(S.Weak, weak)
          -t9 = Ar.arr(S.Head, heads)
          -t8 = Ar.arr(U32, log)
          -t7 = Ar.arr(U32, seen)
          -t5 = Ar.arr(S.Same, same)
          -t4 = Ar.arr(S.Head, book)
          -t3 = Ar.arr(S.Def, defs)
          +m1 = {m : St.M}
          -t12 = St.World.defs(St.M.w(m1))
          %Equal.sym(Array<S.Def> & S.Def, Array.get(S.Def, t3, k), (t3, P.At(S.Def, defs, k)), P.get_is(S.Def, defs, k)) : Viewed<c, w, m1, k, body, E.Def.seen(E.Def.view(_, k, part, body, t4, bm, t5, t7, t8, logged, turn, mark, wtop, wera, open), t11, t9, mask, t10, n, g, new, left)>
          {\{S.Def: i => +ty => +v => +f => d2 => (-t2 = Bool.pick(U32, body, Bool.pick(U32, Bool.and(Bool.not(open), U32.is_eq(U32.and(f, 1), 1)), 0, v), ty); (+key = U32.add(U32.shl(k), part); -t1 = E.Log.if(U32.is_eq(P.At(U32, seen, key), turn), t7, t8, logged, key, turn, t4, bm, t3, t5, mark, wtop, wera, open); %Equal.sym(Array<U32> & U32, Array.get(U32, t7, key), (t7, P.At(U32, seen, key)), P.get_is(U32, seen, key)) : Viewed<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, k, body, E.Got{S.St{t11, left, S.Stay{t9, mask, t10, n, g, new, E.Log.at(_, t8, logged, key, turn, t4, bm, t3, t5, mark, wtop, wera, open)}}, t2, U32.shr(f)}>; {\{Logged: +x2 => e2 => ok22 => em => eo => ed => Viewed{S.Def{i, ty, v, f}, d2, St.M{rows, heads, mask, weak, n, g, new, left, x2}, open, Equal.cong(S.World, E.Got, a => E.Got{S.St{t11, left, S.Stay{t9, mask, t10, n, g, new, a}}, t2, U32.shr(f)}, t1, St.wo(x2), e2), ok_open(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok), ok22, same_later(w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak, n, g, new, left, x2}, {==}, em, eo, ed)}; \{}} : @l2: Logged<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, rows, heads, mask, weak, n, g, new, left, t1> -> Viewed<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, k, body, E.Got{S.St{t11, left, S.Stay{t9, mask, t10, n, g, new, t1}}, t2, U32.shr(f)}>}(By.bool(U32.is_eq(P.At(U32, seen, key), turn), old => Logged<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, rows, heads, mask, weak, n, g, new, left, E.Log.if(old, t7, t8, logged, key, turn, t4, bm, t3, t5, mark, wtop, wera, open)>, Logged{St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}, {==}, ok, {==}, {==}, {==}}, (+seen2 = P.With(U32, seen, key, turn); +log2 = P.With(U32, log, logged, key); +logged2 = U32.inc(logged); -t6 = St.wo(St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}); +m12 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}} : St.M}; +m2 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}} : St.M}; Logged{St.World{book, bm, defs, same, seen2, log2, logged2, turn, mark, wtop, wera, open}, (%Equal.sym(Array<U32>, Array.set(U32, t7, key, turn), Ar.arr(U32, seen2), P.set_is(U32, seen, key, turn)) : {S.World{t4, bm, t3, t5, _, Array.set(U32, t8, logged, key), logged2, turn, mark, wtop, wera, open} == t6 : S.World}; %Equal.sym(Array<U32>, Array.set(U32, t8, logged, key), Ar.arr(U32, log2), P.set_is(U32, log, logged, key)) : {S.World{t4, bm, t3, t5, Ar.arr(U32, seen2), _, logged2, turn, mark, wtop, wera, open} == t6 : S.World}; {==}), touch(c, w, rows, heads, mask, weak, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, seen2, log2, logged2, ok, weaks_left(c, w, g, m12, m2, weak, {==}, ok_weak(c, w, m12, ok)), e => zw => zw), {==}, {==}, {==}}))))); \{}} : @+x3: S.Def -> @d2: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, x3> -> Viewed<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, k, body, E.Def.seen(E.Def.view((t3, x3), k, part, body, t4, bm, t5, t7, t8, logged, turn, mark, wtop, wera, open), t11, t9, mask, t10, n, g, new, left)>}(P.At(S.Def, defs, k), {\{St.Ok: no => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => \{St.WorldOk: _ => +dn => _ => _ => ln => de => _ => _ => (%U3.back(k) : St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, _, P.At(S.Def, t12, _)>; Slive_r.defs_at(St.Ctx.N(c), St.Ctx.ds(c), w, t12, P.Pow(dn), U32.to_nat(k), name_below(St.Ctx.N(c), {\{St.NamesOk: k0 => more => eq => _ => _ => Read{Con{k0, K.append.of2(more)}, eq}; \{}} : @no2: St.NamesOk<St.Ctx.N(c)> -> Read<St.Ctx.N(c)>}(no), k, dn, hk, ln), de)); \{}}; \{}} : @ok2: St.Ok<c, w, m1> -> St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, P.At(S.Def, t12, k)>}(ok))
