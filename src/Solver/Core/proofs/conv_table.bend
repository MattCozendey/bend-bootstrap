import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as Us
import ../store.bend as S
import ../conv.bend as Cv
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl

# The table of comparisons
# ========================
#
# What Same.keep writes is true, and what Same.get finds is.

# Equal numbers
# -------------

def hd(n: Nat, w: Word(1n+n)) -> Bool:
  match w:
    case WCon{b, _}:
      b

def tl(n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{_, r}:
      r

def or_l(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or_r(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Ar.no({b == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      h

def xor_eq(a: Bool, b: Bool, h: {Bool.xor(a, b) == False{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      h
    case False{} True{}:
      Equal.sym(Bool, True{}, False{}, h)

def con_eq(-n: Nat, -a: Bool, -b: Bool, -x: Word(n), -y: Word(n), e: {a == b : Bool}, f: {x == y : Word(n)}) -> {WCon{a, x} == WCon{b, y} : Word(1n+n)}:
  %e : {WCon{a, x} == WCon{_, y} : Word(1n+n)}
  %f : {WCon{a, x} == WCon{a, _} : Word(1n+n)}
  {==}

def w_or_l(n: Nat, a: Word(n), b: Word(n), h: {Word.or(n, a, b) == Word.zero(n) : Word(n)}) -> {a == Word.zero(n) : Word(n)}:
  match n a b:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      +z = h
      con_eq(p, x, False{}, t, Word.zero(p),
        or_l(x, y, Equal.cong(Word(1n+p), Bool, w => hd(p, w), WCon{Bool.or(x, y), Word.or(p, t, u)}, WCon{False{}, Word.zero(p)}, z)),
        w_or_l(p, t, u, Equal.cong(Word(1n+p), Word(p), w => tl(p, w), WCon{Bool.or(x, y), Word.or(p, t, u)}, WCon{False{}, Word.zero(p)}, z)))

def w_or_r(n: Nat, a: Word(n), b: Word(n), h: {Word.or(n, a, b) == Word.zero(n) : Word(n)}) -> {b == Word.zero(n) : Word(n)}:
  match n a b:
    case 0n _ WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      +z = h
      con_eq(p, y, False{}, u, Word.zero(p),
        or_r(x, y, Equal.cong(Word(1n+p), Bool, w => hd(p, w), WCon{Bool.or(x, y), Word.or(p, t, u)}, WCon{False{}, Word.zero(p)}, z)),
        w_or_r(p, t, u, Equal.cong(Word(1n+p), Word(p), w => tl(p, w), WCon{Bool.or(x, y), Word.or(p, t, u)}, WCon{False{}, Word.zero(p)}, z)))

def w_xor(n: Nat, a: Word(n), b: Word(n), h: {Word.xor(n, a, b) == Word.zero(n) : Word(n)}) -> {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      +z = h
      con_eq(p, x, y, t, u,
        xor_eq(x, y, Equal.cong(Word(1n+p), Bool, w => hd(p, w), WCon{Bool.xor(x, y), Word.xor(p, t, u)}, WCon{False{}, Word.zero(p)}, z)),
        w_xor(p, t, u, Equal.cong(Word(1n+p), Word(p), w => tl(p, w), WCon{Bool.xor(x, y), Word.xor(p, t, u)}, WCon{False{}, Word.zero(p)}, z)))

def bits_of(x: U32) -> Word(32n):
  match x:
    case U32{w}:
      w

def is_u(-a: Word(32n), -b: Word(32n), e: {a == b : Word(32n)}) -> {U32{a} == U32{b} : U32}:
  %e : {U32{a} == U32{_} : U32}
  {==}

def u_or_l(a: U32, b: U32, h: {U32.is_zero(U32.or(a, b)) == True{} : Bool}) -> {U32.is_zero(a) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(U32, U32{x}, 0, is_u(x, Word.zero(32n), w_or_l(32n, x, y, Equal.cong(U32, Word(32n), bits_of, U32{Word.or(32n, x, y)}, 0, Us.zero.eq(U32{Word.or(32n, x, y)}, h))))) : {U32.is_zero(_) == True{} : Bool}
      {==}

def u_or_r(a: U32, b: U32, h: {U32.is_zero(U32.or(a, b)) == True{} : Bool}) -> {U32.is_zero(b) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(U32, U32{y}, 0, is_u(y, Word.zero(32n), w_or_r(32n, x, y, Equal.cong(U32, Word(32n), bits_of, U32{Word.or(32n, x, y)}, 0, Us.zero.eq(U32{Word.or(32n, x, y)}, h))))) : {U32.is_zero(_) == True{} : Bool}
      {==}

def u_xor(a: U32, b: U32, h: {U32.is_zero(U32.xor(a, b)) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      is_u(x, y, w_xor(32n, x, y, Equal.cong(U32, Word(32n), bits_of, U32{Word.xor(32n, x, y)}, 0, Us.zero.eq(U32{Word.xor(32n, x, y)}, h))))

# States that differ in the table alone
# -------------------------------------

def may_at(-m: St.M, -m2: St.M, -P: Data, e: {St.M.left(m) == St.M.left(m2) : U32}, p: St.May<m, P>) -> St.May<m2, P>:
  match p:
    case St.May.dead{h}:
      St.May.dead{(%e : {U32.is_zero(_) == True{} : Bool}; h)}
    case St.May.yes{q}:
      St.May.yes{q}

def weak_at(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -x: S.Weak, e: {St.M.left(m) == St.M.left(m2) : U32}, p: St.WeakOk<N, ds, w, g, m, x>) -> St.WeakOk<N, ds, w, g, m2, x>:
  match p:
    case St.WeakOk.old{g2, t, r, h, lt}:
      St.WeakOk.old{g2, t, r, h, lt}
    case St.WeakOk.now{t, r, h, +T, +R, pt, pr, q, tr}:
      St.WeakOk.now{t, r, h, T, R, pt, pr, may_at(m, m2, MF.Run<ds, T, R>, e, q), tr}

def same_at(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -x: S.Same, e: {St.M.left(m) == St.M.left(m2) : U32}, p: St.SameOk<N, ds, w, g, m, x>) -> St.SameOk<N, ds, w, g, m2, x>:
  match p:
    case St.SameOk.old{g2, a, b, r, h, lt}:
      St.SameOk.old{g2, a, b, r, h, lt}
    case St.SameOk.no{g2, a, b, h}:
      St.SameOk.no{g2, a, b, h}
    case St.SameOk.now{a, b, r, h, +A, +B, pa, pb, q}:
      St.SameOk.now{a, b, r, h, A, B, pa, pb, may_at(m, m2, TD.ConvD<ds, A, B>, e, q)}

def weaks_at(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -a: Ar.Tree<S.Weak>, +e: {St.M.left(m) == St.M.left(m2) : U32}, p: Ar.All<S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Weak, h => St.WeakOk<N, ds, w, g, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, h}:
      Ar.All.leaf{x, weak_at(N, ds, w, g, m, m2, x, e, px), h}
    case Ar.All.node{+xs, +ys, l, r, h}:
      Ar.All.node{xs, ys, weaks_at(N, ds, w, g, m, m2, xs, e, l), weaks_at(N, ds, w, g, m, m2, ys, e, r), h}

def sames_at(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, -m2: St.M, -a: Ar.Tree<S.Same>, +e: {St.M.left(m) == St.M.left(m2) : U32}, p: Ar.All<S.Same, h => St.SameOk<N, ds, w, g, m, h>, a>) -> Ar.All<S.Same, h => St.SameOk<N, ds, w, g, m2, h>, a>:
  match p:
    case Ar.All.leaf{+x, px, h}:
      Ar.All.leaf{x, same_at(N, ds, w, g, m, m2, x, e, px), h}
    case Ar.All.node{+xs, +ys, l, r, h}:
      Ar.All.node{xs, ys, sames_at(N, ds, w, g, m, m2, xs, e, l), sames_at(N, ds, w, g, m, m2, ys, e, r), h}

# Keeping a result
# ----------------

def Placed(m: St.M, i: U32, x: S.Same) -> St.M:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}:
      St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, P.With(S.Same, same, i, x), seen, log, logged, turn, mark, wtop, wera, open}}

def set_later(-w: Mg.Rows, m: St.M, -i: U32, -x: S.Same) -> St.Later<w, m, w, Placed(m, i, x)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}}:
      St.Later{Mg.Ext.same{{==}}, St.Kept.same{{==}}, {==}, {==}, {==}}

def set_based(-c: St.Ctx, hc: {St.Ctx.checks(c) == True{} : Bool}, m: St.M, -i: U32, -x: S.Same, p: St.Based<c, m>) -> St.Based<c, Placed(m, i, x)>:
  match m p:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}} St.Based.read{e, fr, eg, zw, zs, zb, uc}:
      Ar.no(St.Based<c, Placed(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, i, x)>, (%e : {_ == True{} : Bool}; hc))
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}} St.Based.check{e, fr, em, rk, hb, dn, fd, fn, ln, de}:
      St.Based.check{e, fr, em, rk, hb, dn, fd, fn, ln, de}

def set_small(-m: St.M, -m2: St.M, ek: {St.M.mask(m) == St.M.mask(m2) : U32}, eg: {St.M.g(m) == St.M.g(m2) : U32}, h: {Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(St.M.g(m), 4294967290)) == True{} : Bool}) -> {Bool.or(Bool.not(U32.is_eq(St.M.mask(m2), S.Mask.small())), St.Lt(St.M.g(m2), 4294967290)) == True{} : Bool}:
  %ek : {Bool.or(Bool.not(U32.is_eq(_, S.Mask.small())), St.Lt(St.M.g(m2), 4294967290)) == True{} : Bool}
  %eg : {Bool.or(Bool.not(U32.is_eq(St.M.mask(m), S.Mask.small())), St.Lt(_, 4294967290)) == True{} : Bool}
  h

def set_go(
  -c: St.Ctx, -w: Mg.Rows, hc: {St.Ctx.checks(c) == True{} : Bool}, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -new: U32, -left: U32, -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -wtop: U32, -wera: U32, -open: Bool,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}>, -same2: Ar.Tree<S.Same>,
  sa2: Ar.All<S.Same, h => St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same2, seen, log, logged, turn, mark, wtop, wera, open}}, h>, same2>,
  ml2: St.Based<c, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same2, seen, log, logged, turn, mark, wtop, wera, open}}>
) -> St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same2, seen, log, logged, turn, mark, wtop, wera, open}}>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, St.WorldOk{hb, dn, fd, fn, ln, de, sa, so}}:
      St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, weaks_at(St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same2, seen, log, logged, turn, mark, wtop, wera, open}}, weak, {==}, ws), nw,
        set_small(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same2, seen, log, logged, turn, mark, wtop, wera, open}}, {==}, {==}, gb), mk, ml2, St.WorldOk{hb, dn, fd, fn, ln, de, sa2, so}}

def ok_same(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Ar.All<S.Same, h => St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m), m, h>, St.World.same(St.M.w(m))>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, St.WorldOk{hb, dn, fd, fn, ln, de, sa, so}}:
      sa

def ok_based(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.Based<c, m>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      ml

def set_ok(-c: St.Ctx, -w: Mg.Rows, +hc: {St.Ctx.checks(c) == True{} : Bool}, m: St.M, +ok: St.Ok<c, w, m>, +i: U32, +x: S.Same, px: St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m), m, x>) -> St.Ok<c, w, Placed(m, i, x)>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}}:
      set_go(c, w, hc, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open, ok, P.With(S.Same, same, i, x),
        sames_at(St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, P.With(S.Same, same, i, x), seen, log, logged, turn, mark, wtop, wera, open}}, P.With(S.Same, same, i, x), {==},
          P.with_all(S.Same, h => St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, g, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, h>, same, i, x, ok_same(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok), px)),
        set_based(c, hc, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, i, x, ok_based(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}, ok)))

def set_may(m: St.M, -i: U32, -x: S.Same, -P: Data, p: St.May<m, P>) -> St.May<Placed(m, i, x), P>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}}:
      +m1: St.M = St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}
      may_at(m1, Placed(m1, i, x), P, {==}, p)

def set_is(m: St.M, +a: U32, +b: U32, +r: U32) -> {Cv.Same.keep(St.st(m), a, b, r) == St.st(Placed(m, Cv.Same.slot(a, b), S.Same{St.M.g(m), a, b, r})) : S.St}:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}}:
      %P.set_is(S.Same, same, Cv.Same.slot(a, b), S.Same{g, a, b, r}) : {S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Array.set(S.Same, Ar.arr(S.Same, same), Cv.Same.slot(a, b), S.Same{g, a, b, r}), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open}}} == S.St{Ar.arr(S.Row, rows), left, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), _, Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open}}} : S.St}
      {==}

# a comparison that ended goes to the table
def keep(
  -c: St.Ctx, -w: Mg.Rows, +hc: {St.Ctx.checks(c) == True{} : Bool}, +m: St.M, ok: St.Ok<c, w, m>, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term,
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B), r: Bool, q: St.If<r, St.May<m, TD.ConvD<St.Ctx.ds(c), A, B>>>
) -> St.Said<c, w, m, Cv.Ask.keep((St.st(m), r), a, b), TD.ConvD<St.Ctx.ds(c), A, B>>:
  match r q:
    case False{} _:
      +x: S.Same = S.Same{St.M.g(m), a, b, 0}
      +i = Cv.Same.slot(a, b)
      St.Said{w, Placed(m, i, x), False{},
        (%set_is(m, a, b, 0) : {(Cv.Same.keep(St.st(m), a, b, 0), False{}) == (_, False{}) : S.St & Bool}; {==}),
        set_ok(c, w, hc, m, ok, i, x, St.SameOk.no{St.M.g(m), a, b, {==}}), set_later(w, m, i, x), St.If.no{{==}}}
    case True{} St.If.no{e}:
      Ar.no(St.Said<c, w, m, Cv.Ask.keep((St.st(m), True{}), a, b), TD.ConvD<St.Ctx.ds(c), A, B>>, Equal.sym(Bool, True{}, False{}, e))
    case True{} St.If.yes{+v}:
      +x: S.Same = S.Same{St.M.g(m), a, b, 1}
      +i = Cv.Same.slot(a, b)
      St.Said{w, Placed(m, i, x), True{},
        (%set_is(m, a, b, 1) : {(Cv.Same.keep(St.st(m), a, b, 1), True{}) == (_, True{}) : S.St & Bool}; {==}),
        set_ok(c, w, hc, m, ok, i, x, St.SameOk.now{a, b, 1, {==}, A, B, pa, pb, v}), set_later(w, m, i, x),
        St.If.yes{set_may(m, i, x, TD.ConvD<St.Ctx.ds(c), A, B>, v)}}

def lt_no(+a: U32, -b: U32, -G: Type, h: {St.Lt(a, b) == True{} : Bool}, e: {b == a : U32}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_eq(U32.to_nat(a), U32.to_nat(a)), True{},
    Equal.sym(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(a)), False{}, K.lt.ne(U32.to_nat(a), U32.to_nat(a), (%e : {St.Lt(a, _) == True{} : Bool}; h))), K.eq.refl(U32.to_nat(a))))
