import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/kit.bend as Kt
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./sealed.bend as Se
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/word.bend as Wo
import ../../../Shared/proofs/logic.bend as Lo1

# Facts of all defs
# =================
#
# The upper half of the table of weak heads and of the table of comparisons (eval.bend, Facts): the place of a
# fact is in the upper half, the place of an entry of one check in the lower one.

# Bits
# ----
# a with fewer bits is not above
def and_le(n: Nat, y: Word(n), m: Word(n)) -> Kt.No(Cmp.is_gt(Word.cmp(n, Word.and(n, y, m), m))):
  match n y m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +yt} WCon{+b, +mt}:
      By.cmp(Word.cmp(p, Word.and(p, yt, mt), mt), t => @ht: Kt.No(Cmp.is_gt(t)) -> Kt.No(Cmp.is_gt(Word.cmp.fin(Bool.and(a, b), b, t))), ht => {==}, ht => {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> Kt.No(Cmp.is_gt(Bool.cmp(Bool.and(a2, b2), b2)))}(a, b), ht => ht)(and_le(p, yt, mt))

# with more bits it is not below
def or_ge(n: Nat, y: Word(n), c: Word(n)) -> Kt.No(Cmp.is_lt(Word.cmp(n, Word.or(n, y, c), c))):
  match n y c:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +yt} WCon{+b, +ct}:
      By.cmp(Word.cmp(p, Word.or(p, yt, ct), ct), t => @ht: Kt.No(Cmp.is_lt(t)) -> Kt.No(Cmp.is_lt(Word.cmp.fin(Bool.or(a, b), b, t))), ht => ht, ht => {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> Kt.No(Cmp.is_lt(Bool.cmp(Bool.or(a2, b2), b2)))}(a, b), ht => {==})(or_ge(p, yt, ct))

def u_or_ge(y: U32, c: U32) -> Kt.No(U32.is_lt(U32.or(y, c), c)):
  match y c:
    case U32{+a} U32{+b}:
      or_ge(32n, a, b)

# The places
# ----------

# the first place of a term in the table of weak heads is in the lower half, its fact in the upper one
def weak_near(+t: U32) -> Kt.Yes(U32.is_lt(U32.and(U32.and(t, 1048575), 2097151), 1048576)):
  %Equal.sym(U32, U32.and(U32.and(t, 1048575), 2097151), U32.and(t, U32.and(1048575, 2097151)), {\{U32: +x => \{U32: +y => \{U32: +z => (%Lo1.and.assoc(32n, x, y, z) : {U32{Word.and(32n, Word.and(32n, x, y), z)} == U32{_} : U32}; {==}); \{}}; \{}}; \{}} : @a2: U32 -> @b2: U32 -> @c2: U32 -> {U32.and(U32.and(a2, b2), c2) == U32.and(a2, U32.and(b2, c2)) : U32}}(t, 1048575, 2097151)) : Kt.Yes(U32.is_lt(_, 1048576))
  Q.le.lt.trans(U32.and(t, 1048575), 1048575, 1048576, {\{U32: +a => \{U32: +b => By.cmp(Word.cmp(32n, Word.and(32n, a, b), b), c => @h: Kt.No(Cmp.is_gt(c)) -> Kt.Yes(Cmp.is_le(c)), h => {==}, h => {==}, h => Equal.sym(Bool, True{}, False{}, h))(and_le(32n, a, b)); \{}}; \{}} : @y2: U32 -> @m2: U32 -> Kt.Yes(U32.is_le(U32.and(y2, m2), m2))}(t, 1048575), {==})

def weak_far(+t: U32) -> Kt.No(U32.is_lt(U32.and(U32.or(U32.and(t, 1048575), 1048576), 2097151), 1048576)):
  %Equal.sym(U32, U32.and(U32.or(U32.and(t, 1048575), 1048576), 2097151), U32.or(U32.and(U32.and(t, 1048575), 2097151), U32.and(1048576, 2097151)), Lo1.u32.and.or(U32.and(t, 1048575), 1048576, 2097151)) : Kt.No(U32.is_lt(_, 1048576))
  u_or_ge(U32.and(U32.and(t, 1048575), 2097151), 1048576)

def same_far(+h: U32) -> Kt.No(U32.is_lt(U32.and(U32.or(U32.and(h, 524286), 524288), 1048575), 524288)):
  %Equal.sym(U32, U32.and(U32.or(U32.and(h, 524286), 524288), 1048575), U32.or(U32.and(U32.and(h, 524286), 1048575), U32.and(524288, 1048575)), Lo1.u32.and.or(U32.and(h, 524286), 524288, 1048575)) : Kt.No(U32.is_lt(_, 524288))
  u_or_ge(U32.and(U32.and(h, 524286), 1048575), 524288)

def same_near.at(+h: U32, r: B.Bits<h>) -> Kt.Yes(U32.is_lt(U32.and(U32.shrn(h, 16n), 1048575), 524288)):
  match r:
    case B.Bits{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, +b24, +b25, +b26, +b27, +b28, +b29, +b30, +b31, e}:
      %Equal.sym(U32, h, B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), e) : Kt.Yes(U32.is_lt(U32.and(U32.shrn(_, 16n), 1048575), 524288))
      {==}

def same_near(+h: U32) -> Kt.Yes(U32.is_lt(U32.and(U32.shrn(h, 16n), 1048575), 524288)):
  same_near.at(h, B.bits(h))

# The halves of a table
# ---------------------

# the place i of a table of two halves of H cells, and the place in its half
def Lo(+H: U32, +i: U32) -> U32:
  P.Wrap(U32.shl(H), i)

def Hi(+H: U32, +i: U32) -> U32:
  U32.sub(P.Wrap(U32.shl(H), i), U32.shr(U32.shl(H)))

def Lo.in(+H: U32, +i: U32) -> Bool:
  U32.is_lt(Lo(H, i), U32.shr(U32.shr(U32.shl(H))))

def Hi.in(+H: U32, +i: U32) -> Bool:
  U32.is_lt(Hi(H, i), U32.shr(U32.shr(U32.shl(H))))

def lo_at(-T: Data, -P: T -> Data, +xs: Ar.Tree<T>, +ys: Ar.Tree<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32,
  hf: Kt.Yes(P.First(U32.shl(H), P.Wrap(U32.shl(H), i))), p: Ar.All<T, P, xs>) -> P(P.At(T, Ar.Node{xs, ys}, i)):
  %Equal.sym(U32, P.Size(T, xs), H, sx) : P(Ar.Look(T, Ar.Node{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), P.First(U32.shl(_), P.Wrap(U32.shl(_), i))))
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), True{}, hf) : P(Ar.Look(T, Ar.Node{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), _))
  Ar.look_all(T, P, xs, p, U32.shr(U32.shl(H)), Lo(H, i), Lo.in(H, i))

def hi_at(-T: Data, -P: T -> Data, +xs: Ar.Tree<T>, +ys: Ar.Tree<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32,
  hf: Kt.No(P.First(U32.shl(H), P.Wrap(U32.shl(H), i))), p: Ar.All<T, P, ys>) -> P(P.At(T, Ar.Node{xs, ys}, i)):
  %Equal.sym(U32, P.Size(T, xs), H, sx) : P(Ar.Look(T, Ar.Node{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), P.First(U32.shl(_), P.Wrap(U32.shl(_), i))))
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), False{}, hf) : P(Ar.Look(T, Ar.Node{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), _))
  Ar.look_all(T, P, ys, p, U32.shr(U32.shl(H)), Hi(H, i), Hi.in(H, i))

def lo_with(-T: Data, +xs: Ar.Tree<T>, +ys: Ar.Tree<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32, +v: T,
  hf: Kt.Yes(P.First(U32.shl(H), P.Wrap(U32.shl(H), i)))) -> {P.With(T, Ar.Node{xs, ys}, i, v) == Ar.Node{Ar.Put(T, xs, U32.shr(U32.shl(H)), Lo(H, i), v, Lo.in(H, i)), ys} : Ar.Tree<T>}:
  -t1 = Ar.Put(T, xs, U32.shr(U32.shl(H)), Lo(H, i), v, Lo.in(H, i))
  %Equal.sym(U32, P.Size(T, xs), H, sx) : {Ar.Put(T, Ar.Node{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), v, P.First(U32.shl(_), P.Wrap(U32.shl(_), i))) == Ar.Node{t1, ys} : Ar.Tree<T>}
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), True{}, hf) : {Ar.Put(T, Ar.Node{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), v, _) == Ar.Node{t1, ys} : Ar.Tree<T>}
  {==}

def hi_with(-T: Data, +xs: Ar.Tree<T>, +ys: Ar.Tree<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32, +v: T,
  hf: Kt.No(P.First(U32.shl(H), P.Wrap(U32.shl(H), i)))) -> {P.With(T, Ar.Node{xs, ys}, i, v) == Ar.Node{xs, Ar.Put(T, ys, U32.shr(U32.shl(H)), Hi(H, i), v, Hi.in(H, i))} : Ar.Tree<T>}:
  -t1 = Ar.Put(T, ys, U32.shr(U32.shl(H)), Hi(H, i), v, Hi.in(H, i))
  %Equal.sym(U32, P.Size(T, xs), H, sx) : {Ar.Put(T, Ar.Node{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), v, P.First(U32.shl(_), P.Wrap(U32.shl(_), i))) == Ar.Node{xs, t1} : Ar.Tree<T>}
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), False{}, hf) : {Ar.Put(T, Ar.Node{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), v, _) == Ar.Node{xs, t1} : Ar.Tree<T>}
  {==}

# The table of weak heads
# -----------------------

def weaks_near(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, +a: Ar.Tree<S.Weak>, p: St.Weaks<N, ds, w, g, m, a>, +t: U32) -> St.WeakOk<N, ds, w, g, m, P.At(S.Weak, a, E.Weak.slot(t))>:
  match p:
    case St.Weaks{+xs, +ys, e, sx, _, near, _}:
      %Equal.sym(Ar.Tree<S.Weak>, a, Ar.Node{xs, ys}, e) : St.WeakOk<N, ds, w, g, m, P.At(S.Weak, _, E.Weak.slot(t))>
      lo_at(S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, xs, ys, 1048576, sx, E.Weak.slot(t), weak_near(t), near)

def weaks_far(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, +a: Ar.Tree<S.Weak>, p: St.Weaks<N, ds, w, g, m, a>, +t: U32) -> St.FactW<N, ds, w, P.At(S.Weak, a, E.Weak.far(t))>:
  match p:
    case St.Weaks{+xs, +ys, e, sx, _, _, far}:
      %Equal.sym(Ar.Tree<S.Weak>, a, Ar.Node{xs, ys}, e) : St.FactW<N, ds, w, P.At(S.Weak, _, E.Weak.far(t))>
      hi_at(S.Weak, h => St.FactW<N, ds, w, h>, xs, ys, 1048576, sx, E.Weak.far(t), weak_far(t), far)

# the entry v of this check at the place of t
def weaks_put(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, +a: Ar.Tree<S.Weak>, p: St.Weaks<N, ds, w, g, m, a>, +t: U32, +v: S.Weak, pv: St.WeakOk<N, ds, w, g, m, v>) -> St.Weaks<N, ds, w, g, m, P.With(S.Weak, a, E.Weak.slot(t), v)>:
  match p:
    case St.Weaks{+xs, +ys, e, +sx, +sy, near, far}:
      +t1 = E.Weak.slot(t)
      %Equal.sym(Ar.Tree<S.Weak>, a, Ar.Node{xs, ys}, e) : St.Weaks<N, ds, w, g, m, P.With(S.Weak, _, t1, v)>
      +n = U32.shr(U32.shl(1048576))
      +t2 = Ar.Put(S.Weak, xs, n, Lo(1048576, t1), v, Lo.in(1048576, t1))
      St.Weaks{t2, ys,
        lo_with(S.Weak, xs, ys, 1048576, sx, t1, v, weak_near(t)),
        (%sx : {P.Size(S.Weak, t2) == _ : U32}; P.put_size(S.Weak, xs, n, Lo(1048576, t1), v, Lo.in(1048576, t1))),
        sy, Ar.put_all(S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, xs, near, n, Lo(1048576, t1), v, Lo.in(1048576, t1), pv), far}

# the fact v at the place of the fact of t
def weaks_keep(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, +a: Ar.Tree<S.Weak>, p: St.Weaks<N, ds, w, g, m, a>, +t: U32, +v: S.Weak, pv: St.FactW<N, ds, w, v>) -> St.Weaks<N, ds, w, g, m, P.With(S.Weak, a, E.Weak.far(t), v)>:
  match p:
    case St.Weaks{+xs, +ys, e, +sx, +sy, near, far}:
      +t3 = Hi(1048576, E.Weak.far(t))
      +t2 = Hi.in(1048576, E.Weak.far(t))
      %Equal.sym(Ar.Tree<S.Weak>, a, Ar.Node{xs, ys}, e) : St.Weaks<N, ds, w, g, m, P.With(S.Weak, _, E.Weak.far(t), v)>
      +n = U32.shr(U32.shl(1048576))
      +t1 = Ar.Put(S.Weak, ys, n, t3, v, t2)
      St.Weaks{xs, t1,
        hi_with(S.Weak, xs, ys, 1048576, sx, E.Weak.far(t), v, weak_far(t)), sx,
        (%sy : {P.Size(S.Weak, t1) == _ : U32}; P.put_size(S.Weak, ys, n, t3, v, t2)),
        near, Ar.put_all(S.Weak, h => St.FactW<N, ds, w, h>, ys, far, n, t3, v, t2, pv)}

# The table of comparisons
# ------------------------

def facts_world(-ds: List<&2, Bk.Def>, -x: St.World, -x2: St.World, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}, f: St.Facts<ds, x>) -> St.Facts<ds, x2>:
  match f:
    case St.Facts.off{e}:
      St.Facts.off{(%Equal.sym(Bool, St.World.open(x2), St.World.open(x), eo) : Kt.Yes(Bool.or(_, U32.is_zero(St.World.era(x2)))); %Equal.sym(U32, St.World.era(x2), St.World.era(x), ee) : Kt.Yes(Bool.or(St.World.open(x), U32.is_zero(_))); e)}
    case St.Facts.on{_}:
      f

def sames_near(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, +x: St.World, p: St.Sames<N, ds, w, g, m, x>, +a: U32, +b: U32) -> St.SameOk<N, ds, w, g, m, P.At(S.Same, St.World.same(x), Cv.Same.slot(a, b))>:
  match p:
    case St.Sames{+xs, +ys, e, sx, _, near, _, _}:
      %Equal.sym(Ar.Tree<S.Same>, St.World.same(x), Ar.Node{xs, ys}, e) : St.SameOk<N, ds, w, g, m, P.At(S.Same, _, Cv.Same.slot(a, b))>
      lo_at(S.Same, h => St.SameOk<N, ds, w, g, m, h>, xs, ys, 524288, sx, Cv.Same.slot(a, b), same_near(S.Hash.of(9, a, b, 0)), near)

def sames_far(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, +x: St.World, p: St.Sames<N, ds, w, g, m, x>, +k: U32, +a: U32, +b: U32) -> St.FactS<N, ds, w, P.At(S.Same, St.World.same(x), E.Fact.slot(k, a, b))>:
  match p:
    case St.Sames{+xs, +ys, e, sx, _, _, far, _}:
      %Equal.sym(Ar.Tree<S.Same>, St.World.same(x), Ar.Node{xs, ys}, e) : St.FactS<N, ds, w, P.At(S.Same, _, E.Fact.slot(k, a, b))>
      hi_at(S.Same, h => St.FactS<N, ds, w, h>, xs, ys, 524288, sx, E.Fact.slot(k, a, b), same_far(S.Hash.of(U32.add(9, k), a, b, 0)), far)

def sames_fo(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, -x: St.World, p: St.Sames<N, ds, w, g, m, x>) -> St.Facts<ds, x>:
  match p:
    case St.Sames{_, _, _, _, _, _, _, fo}:
      fo

# the entry v of this check for a and b, in the world x2
def sames_put(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, +x: St.World, p: St.Sames<N, ds, w, g, m, x>, +a: U32, +b: U32, +v: S.Same, pv: St.SameOk<N, ds, w, g, m, v>,
  -x2: St.World, es: {St.World.same(x2) == P.With(S.Same, St.World.same(x), Cv.Same.slot(a, b), v) : Ar.Tree<S.Same>}, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}
) -> St.Sames<N, ds, w, g, m, x2>:
  match p:
    case St.Sames{+xs, +ys, e, +sx, +sy, near, far, fo}:
      +i = Cv.Same.slot(a, b)
      +n = U32.shr(U32.shl(524288))
      +t1 = Ar.Put(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i))
      St.Sames{t1, ys,
        Equal.trans(Ar.Tree<S.Same>, St.World.same(x2), P.With(S.Same, St.World.same(x), i, v), Ar.Node{t1, ys}, es,
          (%Equal.sym(Ar.Tree<S.Same>, St.World.same(x), Ar.Node{xs, ys}, e) : {P.With(S.Same, _, i, v) == Ar.Node{t1, ys} : Ar.Tree<S.Same>};
           lo_with(S.Same, xs, ys, 524288, sx, i, v, same_near(S.Hash.of(9, a, b, 0))))),
        (%sx : {P.Size(S.Same, t1) == _ : U32}; P.put_size(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i))),
        sy, Ar.put_all(S.Same, h => St.SameOk<N, ds, w, g, m, h>, xs, near, n, Lo(524288, i), v, Lo.in(524288, i), pv), far, facts_world(ds, x, x2, eo, ee, fo)}

# the fact v of the kind k for a and b, in the world x2
def sames_keep(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, +x: St.World, p: St.Sames<N, ds, w, g, m, x>, +k: U32, +a: U32, +b: U32, +v: S.Same, pv: St.FactS<N, ds, w, v>,
  -x2: St.World, es: {St.World.same(x2) == P.With(S.Same, St.World.same(x), E.Fact.slot(k, a, b), v) : Ar.Tree<S.Same>}, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}
) -> St.Sames<N, ds, w, g, m, x2>:
  match p:
    case St.Sames{+xs, +ys, e, +sx, +sy, near, far, fo}:
      +i = E.Fact.slot(k, a, b)
      +n = U32.shr(U32.shl(524288))
      +t1 = Ar.Put(S.Same, ys, n, Hi(524288, i), v, Hi.in(524288, i))
      St.Sames{xs, t1,
        Equal.trans(Ar.Tree<S.Same>, St.World.same(x2), P.With(S.Same, St.World.same(x), i, v), Ar.Node{xs, t1}, es,
          (%Equal.sym(Ar.Tree<S.Same>, St.World.same(x), Ar.Node{xs, ys}, e) : {P.With(S.Same, _, i, v) == Ar.Node{xs, t1} : Ar.Tree<S.Same>};
           hi_with(S.Same, xs, ys, 524288, sx, i, v, same_far(S.Hash.of(U32.add(9, k), a, b, 0))))),
        sx, (%sy : {P.Size(S.Same, t1) == _ : U32}; P.put_size(S.Same, ys, n, Hi(524288, i), v, Hi.in(524288, i))),
        near, Ar.put_all(S.Same, h => St.FactS<N, ds, w, h>, ys, far, n, Hi(524288, i), v, Hi.in(524288, i), pv), facts_world(ds, x, x2, eo, ee, fo)}

# A product with a factor 0
# -------------------------

def shl_zero(n: Nat) -> {Word.shl(n, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Wo.put.zero(p) : {WCon{False{}, Word.shl.put(p, False{}, Word.zero(p))} == WCon{False{}, _} : Word(1n+p)}
      {==}
def mul_go_zero(+n: Nat, m: Nat, a: Word(m), +acc: Word(n)) -> {Word.mul.go(n, m, a, Word.zero(n), acc) == acc : Word(n)}:
  match m a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, +at}:
      %Equal.sym(Word(n), Word.shl(n, Word.zero(n)), Word.zero(n), shl_zero(n)) : {Word.mul.go(n, p, at, _, acc) == acc : Word(n)}
      mul_go_zero(n, p, at, acc)
    case 1n+p WCon{True{}, +at}:
      %Equal.sym(Word(n), Word.shl(n, Word.zero(n)), Word.zero(n), shl_zero(n)) : {Word.mul.go(n, p, at, _, Word.add(n, acc, Word.zero(n))) == acc : Word(n)}
      %Equal.sym(Word(n), Word.adc(n, acc, Word.zero(n), False{}, False{}), acc, Wo.adc.zero(n, acc)) : {Word.mul.go(n, p, at, Word.zero(n), _) == acc : Word(n)}
      mul_go_zero(n, p, at, acc)

def mul_nz_r(+a: U32, +b: U32, h: Kt.No(U32.is_zero(U32.mul(a, b)))) -> Kt.No(U32.is_zero(b)):
  By.bool.of(U32.is_zero(b), z => Kt.No(z), ez => (+eb = Q.eq.of(b, 0, ez); %{\{U32: +x => (%mul_go_zero(32n, 32n, x, Word.zero(32n)) : {U32{Word.mul.go(32n, 32n, x, Word.zero(32n), Word.zero(32n))} == U32{_} : U32}; {==}); \{}} : @a2: U32 -> {U32.mul(a2, 0) == 0 : U32}}(a) : Kt.No(U32.is_zero(_)); %eb : Kt.No(U32.is_zero(U32.mul(a, _))); h), ez => {==})

def mul_nz_l(+a: U32, +b: U32, h: Kt.No(U32.is_zero(U32.mul(a, b)))) -> Kt.No(U32.is_zero(a)):
  By.bool.of(U32.is_zero(a), z => Kt.No(z), ez => (+ea = Q.eq.of(a, 0, ez); %{\{U32: _ => {==}; \{}} : @b2: U32 -> {U32.mul(0, b2) == 0 : U32}}(b) : Kt.No(U32.is_zero(_)); %ea : Kt.No(U32.is_zero(U32.mul(_, b))); h), ez => {==})

# a stamp of the kind k that is not 0 is that of a check in the book with heads
def sealed_eq(-ds: List<&2, Bk.Def>, -x: St.World, +open: Bool, +era: U32, +k: U32, eo: {St.World.open(x) == open : Bool}, ee: {St.World.era(x) == era : U32}, f: St.Facts<ds, x>,
  nz: Kt.No(U32.is_zero(Bool.pick(U32, Bool.or(open, U32.is_zero(era)), 0, U32.add(U32.shln(era, 2n), k))))) -> {Se.Sealed(ds) == ds : List<&2, Bk.Def>}:
  match f:
    case St.Facts.on{e}:
      e
    case St.Facts.off{e}:
      +e2 : Kt.Yes(Bool.or(open, U32.is_zero(era))) = (%eo : Kt.Yes(Bool.or(_, U32.is_zero(era))); %ee : Kt.Yes(Bool.or(St.World.open(x), U32.is_zero(_))); e)
      Kt.ff({Se.Sealed(ds) == ds : List<&2, Bk.Def>}, Equal.sym(Bool, True{}, False{}, (%e2 : Kt.No(U32.is_zero(Bool.pick(U32, _, 0, U32.add(U32.shln(era, 2n), k)))); nz)))
