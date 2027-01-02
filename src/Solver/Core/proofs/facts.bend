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

# Facts of all defs
# =================
#
# The upper half of the table of weak heads and of the table of comparisons (eval.bend, Facts): the place of a
# fact is in the upper half, the place of an entry of one check in the lower one.

# Bits
# ----

def con_eq(-p: Nat, -x: Bool, -y: Bool, -a: Word(p), -b: Word(p), ex: {x == y : Bool}, ea: {a == b : Word(p)}) -> {WCon{x, a} == WCon{y, b} : Word(1n+p)}:
  %ex : {WCon{x, a} == WCon{_, b} : Word(1n+p)}
  %ea : {WCon{x, a} == WCon{x, _} : Word(1n+p)}
  {==}

def and_assoc(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.and(n, Word.and(n, a, b), c) == Word.and(n, a, Word.and(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +at} WCon{+y, +bt} WCon{+z, +ct}:
      con_eq(p, Bool.and(Bool.and(x, y), z), Bool.and(x, Bool.and(y, z)), Word.and(p, Word.and(p, at, bt), ct), Word.and(p, at, Word.and(p, bt, ct)),
        By.bool(x, x2 => {Bool.and(Bool.and(x2, y), z) == Bool.and(x2, Bool.and(y, z)) : Bool}, {==}, {==}), and_assoc(p, at, bt, ct))

def and_or(n: Nat, y: Word(n), c: Word(n), m: Word(n)) -> {Word.and(n, Word.or(n, y, c), m) == Word.or(n, Word.and(n, y, m), Word.and(n, c, m)) : Word(n)}:
  match n y c m:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +yt} WCon{+b, +ct} WCon{+d, +mt}:
      con_eq(p, Bool.and(Bool.or(a, b), d), Bool.or(Bool.and(a, d), Bool.and(b, d)), Word.and(p, Word.or(p, yt, ct), mt), Word.or(p, Word.and(p, yt, mt), Word.and(p, ct, mt)),
        {\{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}} : @y2: Bool -> @c2: Bool -> @m2: Bool -> {Bool.and(Bool.or(y2, c2), m2) == Bool.or(Bool.and(y2, m2), Bool.and(c2, m2)) : Bool}}(a, b, d), and_or(p, yt, ct, mt))

# a with fewer bits is not above
def and_le(n: Nat, y: Word(n), m: Word(n)) -> {Cmp.is_gt(Word.cmp(n, Word.and(n, y, m), m)) == False{} : Bool}:
  match n y m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +yt} WCon{+b, +mt}:
      By.cmp(Word.cmp(p, Word.and(p, yt, mt), mt), t => @ht: {Cmp.is_gt(t) == False{} : Bool} -> {Cmp.is_gt(Word.cmp.fin(Bool.and(a, b), b, t)) == False{} : Bool}, ht => {==}, ht => {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {Cmp.is_gt(Bool.cmp(Bool.and(a2, b2), b2)) == False{} : Bool}}(a, b), ht => ht)(and_le(p, yt, mt))

# with more bits it is not below
def or_ge(n: Nat, y: Word(n), c: Word(n)) -> {Cmp.is_lt(Word.cmp(n, Word.or(n, y, c), c)) == False{} : Bool}:
  match n y c:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +yt} WCon{+b, +ct}:
      By.cmp(Word.cmp(p, Word.or(p, yt, ct), ct), t => @ht: {Cmp.is_lt(t) == False{} : Bool} -> {Cmp.is_lt(Word.cmp.fin(Bool.or(a, b), b, t)) == False{} : Bool}, ht => ht, ht => {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {Cmp.is_lt(Bool.cmp(Bool.or(a2, b2), b2)) == False{} : Bool}}(a, b), ht => {==})(or_ge(p, yt, ct))

def u_and_or(y: U32, c: U32, m: U32) -> {U32.and(U32.or(y, c), m) == U32.or(U32.and(y, m), U32.and(c, m)) : U32}:
  match y c m:
    case U32{+a} U32{+b} U32{+d}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.or(32n, a, b), d), Word.or(32n, Word.and(32n, a, d), Word.and(32n, b, d)), and_or(32n, a, b, d))

def u_or_ge(y: U32, c: U32) -> {U32.is_lt(U32.or(y, c), c) == False{} : Bool}:
  match y c:
    case U32{+a} U32{+b}:
      or_ge(32n, a, b)

# The places
# ----------

# the first place of a term in the table of weak heads is in the lower half, its fact in the upper one
def weak_near(+t: U32) -> {U32.is_lt(U32.and(U32.and(t, 1048575), 2097151), 1048576) == True{} : Bool}:
  %Equal.sym(U32, U32.and(U32.and(t, 1048575), 2097151), U32.and(t, U32.and(1048575, 2097151)), {\{U32: +x => \{U32: +y => \{U32: +z => Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.and(32n, x, y), z), Word.and(32n, x, Word.and(32n, y, z)), and_assoc(32n, x, y, z)); \{}}; \{}}; \{}} : @a2: U32 -> @b2: U32 -> @c2: U32 -> {U32.and(U32.and(a2, b2), c2) == U32.and(a2, U32.and(b2, c2)) : U32}}(t, 1048575, 2097151)) : {U32.is_lt(_, 1048576) == True{} : Bool}
  Q.le.lt.trans(U32.and(t, 1048575), 1048575, 1048576, {\{U32: +a => \{U32: +b => By.cmp(Word.cmp(32n, Word.and(32n, a, b), b), c => @h: {Cmp.is_gt(c) == False{} : Bool} -> {Cmp.is_le(c) == True{} : Bool}, h => {==}, h => {==}, h => Equal.sym(Bool, True{}, False{}, h))(and_le(32n, a, b)); \{}}; \{}} : @y2: U32 -> @m2: U32 -> {U32.is_le(U32.and(y2, m2), m2) == True{} : Bool}}(t, 1048575), {==})

def weak_far(+t: U32) -> {U32.is_lt(U32.and(U32.or(U32.and(t, 1048575), 1048576), 2097151), 1048576) == False{} : Bool}:
  %Equal.sym(U32, U32.and(U32.or(U32.and(t, 1048575), 1048576), 2097151), U32.or(U32.and(U32.and(t, 1048575), 2097151), U32.and(1048576, 2097151)), u_and_or(U32.and(t, 1048575), 1048576, 2097151)) : {U32.is_lt(_, 1048576) == False{} : Bool}
  u_or_ge(U32.and(U32.and(t, 1048575), 2097151), 1048576)

def same_far(+h: U32) -> {U32.is_lt(U32.and(U32.or(U32.and(h, 524286), 524288), 1048575), 524288) == False{} : Bool}:
  %Equal.sym(U32, U32.and(U32.or(U32.and(h, 524286), 524288), 1048575), U32.or(U32.and(U32.and(h, 524286), 1048575), U32.and(524288, 1048575)), u_and_or(U32.and(h, 524286), 524288, 1048575)) : {U32.is_lt(_, 524288) == False{} : Bool}
  u_or_ge(U32.and(U32.and(h, 524286), 1048575), 524288)

def same_near.at(+h: U32, r: B.Bits<h>) -> {U32.is_lt(U32.and(U32.shrn(h, 16n), 1048575), 524288) == True{} : Bool}:
  match r:
    case B.Bits{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, +b24, +b25, +b26, +b27, +b28, +b29, +b30, +b31, e}:
      %Equal.sym(U32, h, B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), e) : {U32.is_lt(U32.and(U32.shrn(_, 16n), 1048575), 524288) == True{} : Bool}
      {==}

def same_near(+h: U32) -> {U32.is_lt(U32.and(U32.shrn(h, 16n), 1048575), 524288) == True{} : Bool}:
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
  hf: {P.First(U32.shl(H), P.Wrap(U32.shl(H), i)) == True{} : Bool}, p: Ar.All<T, P, xs>) -> P(P.At(T, Ar.Node{xs, ys}, i)):
  %Equal.sym(U32, P.Size(T, xs), H, sx) : P(Ar.Look(T, Ar.Node{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), P.First(U32.shl(_), P.Wrap(U32.shl(_), i))))
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), True{}, hf) : P(Ar.Look(T, Ar.Node{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), _))
  Ar.look_all(T, P, xs, p, U32.shr(U32.shl(H)), Lo(H, i), Lo.in(H, i))

def hi_at(-T: Data, -P: T -> Data, +xs: Ar.Tree<T>, +ys: Ar.Tree<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32,
  hf: {P.First(U32.shl(H), P.Wrap(U32.shl(H), i)) == False{} : Bool}, p: Ar.All<T, P, ys>) -> P(P.At(T, Ar.Node{xs, ys}, i)):
  %Equal.sym(U32, P.Size(T, xs), H, sx) : P(Ar.Look(T, Ar.Node{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), P.First(U32.shl(_), P.Wrap(U32.shl(_), i))))
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), False{}, hf) : P(Ar.Look(T, Ar.Node{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), _))
  Ar.look_all(T, P, ys, p, U32.shr(U32.shl(H)), Hi(H, i), Hi.in(H, i))

def lo_with(-T: Data, +xs: Ar.Tree<T>, +ys: Ar.Tree<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32, +v: T,
  hf: {P.First(U32.shl(H), P.Wrap(U32.shl(H), i)) == True{} : Bool}) -> {P.With(T, Ar.Node{xs, ys}, i, v) == Ar.Node{Ar.Put(T, xs, U32.shr(U32.shl(H)), Lo(H, i), v, Lo.in(H, i)), ys} : Ar.Tree<T>}:
  %Equal.sym(U32, P.Size(T, xs), H, sx) : {Ar.Put(T, Ar.Node{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), v, P.First(U32.shl(_), P.Wrap(U32.shl(_), i))) == Ar.Node{Ar.Put(T, xs, U32.shr(U32.shl(H)), Lo(H, i), v, Lo.in(H, i)), ys} : Ar.Tree<T>}
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), True{}, hf) : {Ar.Put(T, Ar.Node{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), v, _) == Ar.Node{Ar.Put(T, xs, U32.shr(U32.shl(H)), Lo(H, i), v, Lo.in(H, i)), ys} : Ar.Tree<T>}
  {==}

def hi_with(-T: Data, +xs: Ar.Tree<T>, +ys: Ar.Tree<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32, +v: T,
  hf: {P.First(U32.shl(H), P.Wrap(U32.shl(H), i)) == False{} : Bool}) -> {P.With(T, Ar.Node{xs, ys}, i, v) == Ar.Node{xs, Ar.Put(T, ys, U32.shr(U32.shl(H)), Hi(H, i), v, Hi.in(H, i))} : Ar.Tree<T>}:
  %Equal.sym(U32, P.Size(T, xs), H, sx) : {Ar.Put(T, Ar.Node{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), v, P.First(U32.shl(_), P.Wrap(U32.shl(_), i))) == Ar.Node{xs, Ar.Put(T, ys, U32.shr(U32.shl(H)), Hi(H, i), v, Hi.in(H, i))} : Ar.Tree<T>}
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), False{}, hf) : {Ar.Put(T, Ar.Node{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), v, _) == Ar.Node{xs, Ar.Put(T, ys, U32.shr(U32.shl(H)), Hi(H, i), v, Hi.in(H, i))} : Ar.Tree<T>}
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
      %Equal.sym(Ar.Tree<S.Weak>, a, Ar.Node{xs, ys}, e) : St.Weaks<N, ds, w, g, m, P.With(S.Weak, _, E.Weak.slot(t), v)>
      +n = U32.shr(U32.shl(1048576))
      St.Weaks{Ar.Put(S.Weak, xs, n, Lo(1048576, E.Weak.slot(t)), v, Lo.in(1048576, E.Weak.slot(t))), ys,
        lo_with(S.Weak, xs, ys, 1048576, sx, E.Weak.slot(t), v, weak_near(t)),
        Equal.trans(U32, P.Size(S.Weak, Ar.Put(S.Weak, xs, n, Lo(1048576, E.Weak.slot(t)), v, Lo.in(1048576, E.Weak.slot(t)))), P.Size(S.Weak, xs), 1048576,
          P.put_size(S.Weak, xs, n, Lo(1048576, E.Weak.slot(t)), v, Lo.in(1048576, E.Weak.slot(t))), sx),
        sy, Ar.put_all(S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, xs, near, n, Lo(1048576, E.Weak.slot(t)), v, Lo.in(1048576, E.Weak.slot(t)), pv), far}

# the fact v at the place of the fact of t
def weaks_keep(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, +a: Ar.Tree<S.Weak>, p: St.Weaks<N, ds, w, g, m, a>, +t: U32, +v: S.Weak, pv: St.FactW<N, ds, w, v>) -> St.Weaks<N, ds, w, g, m, P.With(S.Weak, a, E.Weak.far(t), v)>:
  match p:
    case St.Weaks{+xs, +ys, e, +sx, +sy, near, far}:
      %Equal.sym(Ar.Tree<S.Weak>, a, Ar.Node{xs, ys}, e) : St.Weaks<N, ds, w, g, m, P.With(S.Weak, _, E.Weak.far(t), v)>
      +n = U32.shr(U32.shl(1048576))
      St.Weaks{xs, Ar.Put(S.Weak, ys, n, Hi(1048576, E.Weak.far(t)), v, Hi.in(1048576, E.Weak.far(t))),
        hi_with(S.Weak, xs, ys, 1048576, sx, E.Weak.far(t), v, weak_far(t)), sx,
        Equal.trans(U32, P.Size(S.Weak, Ar.Put(S.Weak, ys, n, Hi(1048576, E.Weak.far(t)), v, Hi.in(1048576, E.Weak.far(t)))), P.Size(S.Weak, ys), 1048576,
          P.put_size(S.Weak, ys, n, Hi(1048576, E.Weak.far(t)), v, Hi.in(1048576, E.Weak.far(t))), sy),
        near, Ar.put_all(S.Weak, h => St.FactW<N, ds, w, h>, ys, far, n, Hi(1048576, E.Weak.far(t)), v, Hi.in(1048576, E.Weak.far(t)), pv)}

# The table of comparisons
# ------------------------

def facts_world(-ds: List<&2, Bk.Def>, -x: St.World, -x2: St.World, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}, f: St.Facts<ds, x>) -> St.Facts<ds, x2>:
  match f:
    case St.Facts.off{e}:
      St.Facts.off{(%Equal.sym(Bool, St.World.open(x2), St.World.open(x), eo) : {Bool.or(_, U32.is_zero(St.World.era(x2))) == True{} : Bool}; %Equal.sym(U32, St.World.era(x2), St.World.era(x), ee) : {Bool.or(St.World.open(x), U32.is_zero(_)) == True{} : Bool}; e)}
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
      St.Sames{Ar.Put(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i)), ys,
        Equal.trans(Ar.Tree<S.Same>, St.World.same(x2), P.With(S.Same, St.World.same(x), i, v), Ar.Node{Ar.Put(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i)), ys}, es,
          (%Equal.sym(Ar.Tree<S.Same>, St.World.same(x), Ar.Node{xs, ys}, e) : {P.With(S.Same, _, i, v) == Ar.Node{Ar.Put(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i)), ys} : Ar.Tree<S.Same>};
           lo_with(S.Same, xs, ys, 524288, sx, i, v, same_near(S.Hash.of(9, a, b, 0))))),
        Equal.trans(U32, P.Size(S.Same, Ar.Put(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i))), P.Size(S.Same, xs), 524288, P.put_size(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i)), sx),
        sy, Ar.put_all(S.Same, h => St.SameOk<N, ds, w, g, m, h>, xs, near, n, Lo(524288, i), v, Lo.in(524288, i), pv), far, facts_world(ds, x, x2, eo, ee, fo)}

# the fact v of the kind k for a and b, in the world x2
def sames_keep(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, +x: St.World, p: St.Sames<N, ds, w, g, m, x>, +k: U32, +a: U32, +b: U32, +v: S.Same, pv: St.FactS<N, ds, w, v>,
  -x2: St.World, es: {St.World.same(x2) == P.With(S.Same, St.World.same(x), E.Fact.slot(k, a, b), v) : Ar.Tree<S.Same>}, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}
) -> St.Sames<N, ds, w, g, m, x2>:
  match p:
    case St.Sames{+xs, +ys, e, +sx, +sy, near, far, fo}:
      +i = E.Fact.slot(k, a, b)
      +n = U32.shr(U32.shl(524288))
      St.Sames{xs, Ar.Put(S.Same, ys, n, Hi(524288, i), v, Hi.in(524288, i)),
        Equal.trans(Ar.Tree<S.Same>, St.World.same(x2), P.With(S.Same, St.World.same(x), i, v), Ar.Node{xs, Ar.Put(S.Same, ys, n, Hi(524288, i), v, Hi.in(524288, i))}, es,
          (%Equal.sym(Ar.Tree<S.Same>, St.World.same(x), Ar.Node{xs, ys}, e) : {P.With(S.Same, _, i, v) == Ar.Node{xs, Ar.Put(S.Same, ys, n, Hi(524288, i), v, Hi.in(524288, i))} : Ar.Tree<S.Same>};
           hi_with(S.Same, xs, ys, 524288, sx, i, v, same_far(S.Hash.of(U32.add(9, k), a, b, 0))))),
        sx, Equal.trans(U32, P.Size(S.Same, Ar.Put(S.Same, ys, n, Hi(524288, i), v, Hi.in(524288, i))), P.Size(S.Same, ys), 524288, P.put_size(S.Same, ys, n, Hi(524288, i), v, Hi.in(524288, i)), sy),
        near, Ar.put_all(S.Same, h => St.FactS<N, ds, w, h>, ys, far, n, Hi(524288, i), v, Hi.in(524288, i), pv), facts_world(ds, x, x2, eo, ee, fo)}

# A product with a factor 0
# -------------------------

def shl_put_zero(n: Nat) -> {Word.shl.put(n, False{}, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), shl_put_zero(p))

def shl_zero(n: Nat) -> {Word.shl(n, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), shl_put_zero(p))

def add_zero(n: Nat, a: Word(n)) -> {Word.adc(n, a, Word.zero(n), False{}, False{}) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, +at}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, Word.adc(p, at, Word.zero(p), False{}, False{}), at, add_zero(p, at))
    case 1n+p WCon{False{}, +at}:
      Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, Word.adc(p, at, Word.zero(p), False{}, False{}), at, add_zero(p, at))

def mul_go_zero(+n: Nat, m: Nat, a: Word(m), +acc: Word(n)) -> {Word.mul.go(n, m, a, Word.zero(n), acc) == acc : Word(n)}:
  match m a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, +at}:
      %Equal.sym(Word(n), Word.shl(n, Word.zero(n)), Word.zero(n), shl_zero(n)) : {Word.mul.go(n, p, at, _, acc) == acc : Word(n)}
      mul_go_zero(n, p, at, acc)
    case 1n+p WCon{True{}, +at}:
      %Equal.sym(Word(n), Word.shl(n, Word.zero(n)), Word.zero(n), shl_zero(n)) : {Word.mul.go(n, p, at, _, Word.add(n, acc, Word.zero(n))) == acc : Word(n)}
      %Equal.sym(Word(n), Word.adc(n, acc, Word.zero(n), False{}, False{}), acc, add_zero(n, acc)) : {Word.mul.go(n, p, at, Word.zero(n), _) == acc : Word(n)}
      mul_go_zero(n, p, at, acc)

def mul_nz_r(+a: U32, +b: U32, h: {U32.is_zero(U32.mul(a, b)) == False{} : Bool}) -> {U32.is_zero(b) == False{} : Bool}:
  By.bool.of(U32.is_zero(b), z => {z == False{} : Bool}, ez => (+eb = Q.eq.of(b, 0, ez); %{\{U32: +x => Equal.cong(Word(32n), U32, w => U32{w}, Word.mul.go(32n, 32n, x, Word.zero(32n), Word.zero(32n)), Word.zero(32n), mul_go_zero(32n, 32n, x, Word.zero(32n))); \{}} : @a2: U32 -> {U32.mul(a2, 0) == 0 : U32}}(a) : {U32.is_zero(_) == False{} : Bool}; %eb : {U32.is_zero(U32.mul(a, _)) == False{} : Bool}; h), ez => {==})

def mul_nz_l(+a: U32, +b: U32, h: {U32.is_zero(U32.mul(a, b)) == False{} : Bool}) -> {U32.is_zero(a) == False{} : Bool}:
  By.bool.of(U32.is_zero(a), z => {z == False{} : Bool}, ez => (+ea = Q.eq.of(a, 0, ez); %{\{U32: _ => {==}; \{}} : @b2: U32 -> {U32.mul(0, b2) == 0 : U32}}(b) : {U32.is_zero(_) == False{} : Bool}; %ea : {U32.is_zero(U32.mul(_, b)) == False{} : Bool}; h), ez => {==})

def pick_zero(b: Bool) -> {Bool.pick(U32, b, 0, 0) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a stamp of the kind k that is not 0 is that of a check in the book with heads
def sealed_eq(-ds: List<&2, Bk.Def>, -x: St.World, +open: Bool, +era: U32, +k: U32, eo: {St.World.open(x) == open : Bool}, ee: {St.World.era(x) == era : U32}, f: St.Facts<ds, x>,
  nz: {U32.is_zero(Bool.pick(U32, Bool.or(open, U32.is_zero(era)), 0, U32.add(U32.shln(era, 2n), k))) == False{} : Bool}) -> {Se.Sealed(ds) == ds : List<&2, Bk.Def>}:
  match f:
    case St.Facts.on{e}:
      e
    case St.Facts.off{e}:
      +e2 : {Bool.or(open, U32.is_zero(era)) == True{} : Bool} = (%eo : {Bool.or(_, U32.is_zero(era)) == True{} : Bool}; %ee : {Bool.or(St.World.open(x), U32.is_zero(_)) == True{} : Bool}; e)
      Kt.ff({Se.Sealed(ds) == ds : List<&2, Bk.Def>}, Equal.sym(Bool, True{}, False{}, (%e2 : {U32.is_zero(Bool.pick(U32, _, 0, U32.add(U32.shln(era, 2n), k))) == False{} : Bool}; nz)))
