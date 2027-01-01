import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/word.bend as W
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./sealed.bend as Se
import ./ctx.bend as Ctx
import ../../../Shared/proofs/nums.bend as Nu

# Facts of all defs
# =================
#
# The upper half of the table of weak heads and of the table of comparisons (eval.bend, Facts): the place of a
# fact is in the upper half, the place of an entry of one check in the lower one.

# Bits
# ----

def bool_and_or(y: Bool, c: Bool, m: Bool) -> {Bool.and(Bool.or(y, c), m) == Bool.or(Bool.and(y, m), Bool.and(c, m)) : Bool}:
  match y c m:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def and_assoc(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.and(n, Word.and(n, a, b), c) == Word.and(n, a, Word.and(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +at} WCon{+y, +bt} WCon{+z, +ct}:
      W.con2.eq(p, Bool.and(Bool.and(x, y), z), Bool.and(x, Bool.and(y, z)), Word.and(p, Word.and(p, at, bt), ct), Word.and(p, at, Word.and(p, bt, ct)),
        Bo.and.assoc(x, y, z), and_assoc(p, at, bt, ct))

def and_or(n: Nat, y: Word(n), c: Word(n), m: Word(n)) -> {Word.and(n, Word.or(n, y, c), m) == Word.or(n, Word.and(n, y, m), Word.and(n, c, m)) : Word(n)}:
  match n y c m:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +yt} WCon{+b, +ct} WCon{+d, +mt}:
      W.con2.eq(p, Bool.and(Bool.or(a, b), d), Bool.or(Bool.and(a, d), Bool.and(b, d)), Word.and(p, Word.or(p, yt, ct), mt), Word.or(p, Word.and(p, yt, mt), Word.and(p, ct, mt)),
        bool_and_or(a, b, d), and_or(p, yt, ct, mt))

def fin_ngt(a: Bool, b: Bool, t: Cmp, hb: Bo.False(Cmp.is_gt(Bool.cmp(a, b))), ht: Bo.False(Cmp.is_gt(t))) -> Bo.False(Cmp.is_gt(Word.cmp.fin(a, b, t))):
  match t:
    case LT{}:
      {==}
    case EQ{}:
      hb
    case GT{}:
      ht

def fin_nlt(a: Bool, b: Bool, t: Cmp, hb: Bo.False(Cmp.is_lt(Bool.cmp(a, b))), ht: Bo.False(Cmp.is_lt(t))) -> Bo.False(Cmp.is_lt(Word.cmp.fin(a, b, t))):
  match t:
    case LT{}:
      ht
    case EQ{}:
      hb
    case GT{}:
      {==}

def bit_and_le(a: Bool, b: Bool) -> Bo.False(Cmp.is_gt(Bool.cmp(Bool.and(a, b), b))):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def bit_or_ge(a: Bool, b: Bool) -> Bo.False(Cmp.is_lt(Bool.cmp(Bool.or(a, b), b))):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# a with fewer bits is not above
def and_le(n: Nat, y: Word(n), m: Word(n)) -> Bo.False(Cmp.is_gt(Word.cmp(n, Word.and(n, y, m), m))):
  match n y m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +yt} WCon{+b, +mt}:
      fin_ngt(Bool.and(a, b), b, Word.cmp(p, Word.and(p, yt, mt), mt), bit_and_le(a, b), and_le(p, yt, mt))

# with more bits it is not below
def or_ge(n: Nat, y: Word(n), c: Word(n)) -> Bo.False(Cmp.is_lt(Word.cmp(n, Word.or(n, y, c), c))):
  match n y c:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +yt} WCon{+b, +ct}:
      fin_nlt(Bool.or(a, b), b, Word.cmp(p, Word.or(p, yt, ct), ct), bit_or_ge(a, b), or_ge(p, yt, ct))

def u_and_assoc(a: U32, b: U32, c: U32) -> {U32.and(U32.and(a, b), c) == U32.and(a, U32.and(b, c)) : U32}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.and(Nu.n32(), Word.and(Nu.n32(), x, y), z), Word.and(Nu.n32(), x, Word.and(Nu.n32(), y, z)), and_assoc(Nu.n32(), x, y, z))

def u_and_or(y: U32, c: U32, m: U32) -> {U32.and(U32.or(y, c), m) == U32.or(U32.and(y, m), U32.and(c, m)) : U32}:
  match y c m:
    case U32{+a} U32{+b} U32{+d}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.and(Nu.n32(), Word.or(Nu.n32(), a, b), d), Word.or(Nu.n32(), Word.and(Nu.n32(), a, d), Word.and(Nu.n32(), b, d)), and_or(Nu.n32(), a, b, d))

def le_of(c: Cmp, h: Bo.False(Cmp.is_gt(c))) -> Bo.True(Cmp.is_le(c)):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Equal.sym(Bool, True{}, False{}, h)

def u_and_le(y: U32, m: U32) -> Bo.True(U32.is_le(U32.and(y, m), m)):
  match y m:
    case U32{+a} U32{+b}:
      le_of(Word.cmp(Nu.n32(), Word.and(Nu.n32(), a, b), b), and_le(Nu.n32(), a, b))

def u_or_ge(y: U32, c: U32) -> Bo.False(U32.is_lt(U32.or(y, c), c)):
  match y c:
    case U32{+a} U32{+b}:
      or_ge(Nu.n32(), a, b)

# The places
# ----------

# the first place of a term in the table of weak heads is in the lower half, its fact in the upper one
def weak_near(+t: U32) -> Bo.True(U32.is_lt(U32.and(U32.and(t, 1048575), 2097151), 1048576)):
  %Equal.sym(U32, U32.and(U32.and(t, 1048575), 2097151), U32.and(t, U32.and(1048575, 2097151)), u_and_assoc(t, 1048575, 2097151)) : Bo.True(U32.is_lt(_, 1048576))
  Q.le.lt.trans(U32.and(t, 1048575), 1048575, 1048576, u_and_le(t, 1048575), {==})

def weak_far(+t: U32) -> Bo.False(U32.is_lt(U32.and(U32.or(U32.and(t, 1048575), 1048576), 2097151), 1048576)):
  %Equal.sym(U32, U32.and(U32.or(U32.and(t, 1048575), 1048576), 2097151), U32.or(U32.and(U32.and(t, 1048575), 2097151), U32.and(1048576, 2097151)), u_and_or(U32.and(t, 1048575), 1048576, 2097151)) : Bo.False(U32.is_lt(_, 1048576))
  u_or_ge(U32.and(U32.and(t, 1048575), 2097151), 1048576)

def same_far(+h: U32) -> Bo.False(U32.is_lt(U32.and(U32.or(U32.and(h, 524286), 524288), 1048575), 524288)):
  %Equal.sym(U32, U32.and(U32.or(U32.and(h, 524286), 524288), 1048575), U32.or(U32.and(U32.and(h, 524286), 1048575), U32.and(524288, 1048575)), u_and_or(U32.and(h, 524286), 524288, 1048575)) : Bo.False(U32.is_lt(_, 524288))
  u_or_ge(U32.and(U32.and(h, 524286), 1048575), 524288)

def shrn16(+lo: Word(Nu.n16()), +hi: Word(Nu.n16())) -> {U32.shrn(U32{W.cat(Nu.n16(), Nu.n16(), lo, hi)}, Nu.n16()) == U32{W.cat(Nu.n16(), Nu.n16(), hi, Word.zero(Nu.n16()))} : U32}:
  %Equal.sym(U32, U32.shrn(U32{W.cat(Nu.n16(), Nu.n16(), lo, hi)}, Nu.n16()), U32{Sd.Word.shr_by(Nu.n32(), Nu.n16(), W.cat(Nu.n16(), Nu.n16(), lo, hi))}, B.u_shrn_by(Nu.n16(), W.cat(Nu.n16(), Nu.n16(), lo, hi))) : {_ == U32{W.cat(Nu.n16(), Nu.n16(), hi, Word.zero(Nu.n16()))} : U32}
  %Equal.sym(Word(Nu.n32()), Sd.Word.shr_by(Nu.n32(), Nu.n16(), W.cat(Nu.n16(), Nu.n16(), lo, hi)), B.rpad(Nu.n16(), Nu.n16(), hi), B.shr_by_cat(Nu.n16(), Nu.n16(), lo, hi)) : {U32{_} == U32{W.cat(Nu.n16(), Nu.n16(), hi, Word.zero(Nu.n16()))} : U32}
  B.u32_eq(B.rpad(Nu.n16(), Nu.n16(), hi), W.cat(Nu.n16(), Nu.n16(), hi, Word.zero(Nu.n16())), B.rpad_is_cat(Nu.n16(), Nu.n16(), B.rpad(Nu.n16(), Nu.n16(), hi), W.cat(Nu.n16(), Nu.n16(), hi, Word.zero(Nu.n16())), hi, {==}, {==}))

def same_near(h: U32) -> Bo.True(U32.is_lt(U32.and(U32.shrn(h, Nu.n16()), 1048575), 524288)):
  match h:
    case U32{+w}:
      +lo: Word(Nu.n16()) = Sd.Word.low(Nu.n16(), Nu.n16(), w)
      +hi: Word(Nu.n16()) = Sd.Word.high(Nu.n16(), Nu.n16(), w)
      +m16: Word(Nu.n16()) = W.cat(4n, 12n, W.ones(4n), Word.zero(12n))
      +c16: Word(Nu.n16()) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(12n)}}}}
      %W.cat.eta(Nu.n16(), Nu.n16(), w) : Bo.True(U32.is_lt(U32.and(U32.shrn(U32{_}, Nu.n16()), 1048575), 524288))
      %Equal.sym(U32, U32.shrn(U32{W.cat(Nu.n16(), Nu.n16(), lo, hi)}, Nu.n16()), U32{W.cat(Nu.n16(), Nu.n16(), hi, Word.zero(Nu.n16()))}, shrn16(lo, hi)) : Bo.True(U32.is_lt(U32.and(_, 1048575), 524288))
      %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), W.cat(Nu.n16(), Nu.n16(), hi, Word.zero(Nu.n16())), W.cat(Nu.n16(), Nu.n16(), W.ones(Nu.n16()), m16)), W.cat(Nu.n16(), Nu.n16(), hi, Word.zero(Nu.n16())),
        B.u_and_cat(Nu.n16(), Nu.n16(), hi, W.ones(Nu.n16()), Word.zero(Nu.n16()), m16, hi, Word.zero(Nu.n16()), W.and.ones(Nu.n16(), hi), {==})) : Bo.True(U32.is_lt(U32{_}, 524288))
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n16(), Nu.n16(), hi, Word.zero(Nu.n16())), W.cat(Nu.n16(), Nu.n16(), Word.zero(Nu.n16()), c16)),
        W.seq(Word.cmp(Nu.n16(), Word.zero(Nu.n16()), c16), Word.cmp(Nu.n16(), hi, Word.zero(Nu.n16()))),
        W.cmp.cat(Nu.n16(), Nu.n16(), hi, Word.zero(Nu.n16()), Word.zero(Nu.n16()), c16)) : Bo.True(Cmp.is_lt(_))
      {==}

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

def lo_at(-T: Data, -P: T -> Data, +xs: Lf.Leaf<T>, +ys: Lf.Leaf<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32,
  hf: Bo.True(P.First(U32.shl(H), P.Wrap(U32.shl(H), i))), p: Ar.All<T, P, xs>) -> P(P.At(T, Lf.Leaf.two{xs, ys}, i)):
  %Equal.sym(U32, P.Size(T, xs), H, sx) : P(Ar.Look(T, Lf.Leaf.two{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), P.First(U32.shl(_), P.Wrap(U32.shl(_), i))))
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), True{}, hf) : P(Ar.Look(T, Lf.Leaf.two{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), _))
  Ar.look_all(T, P, xs, p, U32.shr(U32.shl(H)), Lo(H, i), Lo.in(H, i))

def hi_at(-T: Data, -P: T -> Data, +xs: Lf.Leaf<T>, +ys: Lf.Leaf<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32,
  hf: Bo.False(P.First(U32.shl(H), P.Wrap(U32.shl(H), i))), p: Ar.All<T, P, ys>) -> P(P.At(T, Lf.Leaf.two{xs, ys}, i)):
  %Equal.sym(U32, P.Size(T, xs), H, sx) : P(Ar.Look(T, Lf.Leaf.two{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), P.First(U32.shl(_), P.Wrap(U32.shl(_), i))))
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), False{}, hf) : P(Ar.Look(T, Lf.Leaf.two{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), _))
  Ar.look_all(T, P, ys, p, U32.shr(U32.shl(H)), Hi(H, i), Hi.in(H, i))

def lo_with(-T: Data, +xs: Lf.Leaf<T>, +ys: Lf.Leaf<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32, +v: T,
  hf: Bo.True(P.First(U32.shl(H), P.Wrap(U32.shl(H), i)))) -> {P.With(T, Lf.Leaf.two{xs, ys}, i, v) == Lf.Leaf.two{Ar.Put(T, xs, U32.shr(U32.shl(H)), Lo(H, i), v, Lo.in(H, i)), ys} : Lf.Leaf<T>}:
  %Equal.sym(U32, P.Size(T, xs), H, sx) : {Ar.Put(T, Lf.Leaf.two{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), v, P.First(U32.shl(_), P.Wrap(U32.shl(_), i))) == Lf.Leaf.two{Ar.Put(T, xs, U32.shr(U32.shl(H)), Lo(H, i), v, Lo.in(H, i)), ys} : Lf.Leaf<T>}
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), True{}, hf) : {Ar.Put(T, Lf.Leaf.two{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), v, _) == Lf.Leaf.two{Ar.Put(T, xs, U32.shr(U32.shl(H)), Lo(H, i), v, Lo.in(H, i)), ys} : Lf.Leaf<T>}
  {==}

def hi_with(-T: Data, +xs: Lf.Leaf<T>, +ys: Lf.Leaf<T>, +H: U32, sx: {P.Size(T, xs) == H : U32}, +i: U32, +v: T,
  hf: Bo.False(P.First(U32.shl(H), P.Wrap(U32.shl(H), i)))) -> {P.With(T, Lf.Leaf.two{xs, ys}, i, v) == Lf.Leaf.two{xs, Ar.Put(T, ys, U32.shr(U32.shl(H)), Hi(H, i), v, Hi.in(H, i))} : Lf.Leaf<T>}:
  %Equal.sym(U32, P.Size(T, xs), H, sx) : {Ar.Put(T, Lf.Leaf.two{xs, ys}, U32.shl(_), P.Wrap(U32.shl(_), i), v, P.First(U32.shl(_), P.Wrap(U32.shl(_), i))) == Lf.Leaf.two{xs, Ar.Put(T, ys, U32.shr(U32.shl(H)), Hi(H, i), v, Hi.in(H, i))} : Lf.Leaf<T>}
  %Equal.sym(Bool, P.First(U32.shl(H), P.Wrap(U32.shl(H), i)), False{}, hf) : {Ar.Put(T, Lf.Leaf.two{xs, ys}, U32.shl(H), P.Wrap(U32.shl(H), i), v, _) == Lf.Leaf.two{xs, Ar.Put(T, ys, U32.shr(U32.shl(H)), Hi(H, i), v, Hi.in(H, i))} : Lf.Leaf<T>}
  {==}

# The table of weak heads
# -----------------------

def weaks_near(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -g: U32, -m: St.M, +a: Lf.Leaf<S.Weak>, p: St.Weaks<N, ds, w, g, m, a>, +t: U32) -> St.WeakOk<N, ds, w, g, m, P.At(S.Weak, a, E.Weak.slot(t))>:
  match p:
    case St.Weaks{+xs, +ys, e, sx, sy, near, far}:
      %Equal.sym(Lf.Leaf<S.Weak>, a, Lf.Leaf.two{xs, ys}, e) : St.WeakOk<N, ds, w, g, m, P.At(S.Weak, _, E.Weak.slot(t))>
      lo_at(S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, xs, ys, 1048576, sx, E.Weak.slot(t), weak_near(t), near)

def weaks_far(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -g: U32, -m: St.M, +a: Lf.Leaf<S.Weak>, p: St.Weaks<N, ds, w, g, m, a>, +t: U32) -> St.FactW<N, ds, w, P.At(S.Weak, a, E.Weak.far(t))>:
  match p:
    case St.Weaks{+xs, +ys, e, sx, sy, near, far}:
      %Equal.sym(Lf.Leaf<S.Weak>, a, Lf.Leaf.two{xs, ys}, e) : St.FactW<N, ds, w, P.At(S.Weak, _, E.Weak.far(t))>
      hi_at(S.Weak, h => St.FactW<N, ds, w, h>, xs, ys, 1048576, sx, E.Weak.far(t), weak_far(t), far)

# the entry v of this check at the place of t
def weaks_put(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -g: U32, -m: St.M, +a: Lf.Leaf<S.Weak>, p: St.Weaks<N, ds, w, g, m, a>, +t: U32, +v: S.Weak, pv: St.WeakOk<N, ds, w, g, m, v>) -> St.Weaks<N, ds, w, g, m, P.With(S.Weak, a, E.Weak.slot(t), v)>:
  match p:
    case St.Weaks{+xs, +ys, e, +sx, +sy, near, far}:
      %Equal.sym(Lf.Leaf<S.Weak>, a, Lf.Leaf.two{xs, ys}, e) : St.Weaks<N, ds, w, g, m, P.With(S.Weak, _, E.Weak.slot(t), v)>
      +n = U32.shr(U32.shl(1048576))
      St.Weaks{Ar.Put(S.Weak, xs, n, Lo(1048576, E.Weak.slot(t)), v, Lo.in(1048576, E.Weak.slot(t))), ys,
        lo_with(S.Weak, xs, ys, 1048576, sx, E.Weak.slot(t), v, weak_near(t)),
        Equal.trans(U32, P.Size(S.Weak, Ar.Put(S.Weak, xs, n, Lo(1048576, E.Weak.slot(t)), v, Lo.in(1048576, E.Weak.slot(t)))), P.Size(S.Weak, xs), 1048576,
          P.put_size(S.Weak, xs, n, Lo(1048576, E.Weak.slot(t)), v, Lo.in(1048576, E.Weak.slot(t))), sx),
        sy, Ar.put_all(S.Weak, h => St.WeakOk<N, ds, w, g, m, h>, xs, near, n, Lo(1048576, E.Weak.slot(t)), v, Lo.in(1048576, E.Weak.slot(t)), pv), far}

# the fact v at the place of the fact of t
def weaks_keep(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -g: U32, -m: St.M, +a: Lf.Leaf<S.Weak>, p: St.Weaks<N, ds, w, g, m, a>, +t: U32, +v: S.Weak, pv: St.FactW<N, ds, w, v>) -> St.Weaks<N, ds, w, g, m, P.With(S.Weak, a, E.Weak.far(t), v)>:
  match p:
    case St.Weaks{+xs, +ys, e, +sx, +sy, near, far}:
      %Equal.sym(Lf.Leaf<S.Weak>, a, Lf.Leaf.two{xs, ys}, e) : St.Weaks<N, ds, w, g, m, P.With(S.Weak, _, E.Weak.far(t), v)>
      +n = U32.shr(U32.shl(1048576))
      St.Weaks{xs, Ar.Put(S.Weak, ys, n, Hi(1048576, E.Weak.far(t)), v, Hi.in(1048576, E.Weak.far(t))),
        hi_with(S.Weak, xs, ys, 1048576, sx, E.Weak.far(t), v, weak_far(t)), sx,
        Equal.trans(U32, P.Size(S.Weak, Ar.Put(S.Weak, ys, n, Hi(1048576, E.Weak.far(t)), v, Hi.in(1048576, E.Weak.far(t)))), P.Size(S.Weak, ys), 1048576,
          P.put_size(S.Weak, ys, n, Hi(1048576, E.Weak.far(t)), v, Hi.in(1048576, E.Weak.far(t))), sy),
        near, Ar.put_all(S.Weak, h => St.FactW<N, ds, w, h>, ys, far, n, Hi(1048576, E.Weak.far(t)), v, Hi.in(1048576, E.Weak.far(t)), pv)}

# The table of comparisons
# ------------------------

def facts_world(-ds: Ctx.Defs(), -x: St.World, -x2: St.World, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}, f: St.Facts<ds, x>) -> St.Facts<ds, x2>:
  match f:
    case St.Facts.off{e}:
      St.Facts.off{(%Equal.sym(Bool, St.World.open(x2), St.World.open(x), eo) : Bo.True(Bool.or(_, U32.is_zero(St.World.era(x2)))); %Equal.sym(U32, St.World.era(x2), St.World.era(x), ee) : Bo.True(Bool.or(St.World.open(x), U32.is_zero(_))); e)}
    case St.Facts.on{e}:
      St.Facts.on{e}

def sames_near(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -g: U32, -m: St.M, +x: St.World, p: St.Sames<N, ds, w, g, m, x>, +a: U32, +b: U32) -> St.SameOk<N, ds, w, g, m, P.At(S.Same, St.World.same(x), Cv.Same.slot(a, b))>:
  match p:
    case St.Sames{+xs, +ys, e, sx, sy, near, far, fo}:
      %Equal.sym(Lf.Leaf<S.Same>, St.World.same(x), Lf.Leaf.two{xs, ys}, e) : St.SameOk<N, ds, w, g, m, P.At(S.Same, _, Cv.Same.slot(a, b))>
      lo_at(S.Same, h => St.SameOk<N, ds, w, g, m, h>, xs, ys, 524288, sx, Cv.Same.slot(a, b), same_near(S.Hash.of(9, a, b, 0)), near)

def sames_far(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -g: U32, -m: St.M, +x: St.World, p: St.Sames<N, ds, w, g, m, x>, +k: U32, +a: U32, +b: U32) -> St.FactS<N, ds, w, P.At(S.Same, St.World.same(x), E.Fact.slot(k, a, b))>:
  match p:
    case St.Sames{+xs, +ys, e, sx, sy, near, far, fo}:
      %Equal.sym(Lf.Leaf<S.Same>, St.World.same(x), Lf.Leaf.two{xs, ys}, e) : St.FactS<N, ds, w, P.At(S.Same, _, E.Fact.slot(k, a, b))>
      hi_at(S.Same, h => St.FactS<N, ds, w, h>, xs, ys, 524288, sx, E.Fact.slot(k, a, b), same_far(S.Hash.of(U32.add(9, k), a, b, 0)), far)

def sames_fo(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -g: U32, -m: St.M, -x: St.World, p: St.Sames<N, ds, w, g, m, x>) -> St.Facts<ds, x>:
  match p:
    case St.Sames{xs, ys, e, sx, sy, near, far, fo}:
      fo

# the entry v of this check for a and b, in the world x2
def sames_put(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -g: U32, -m: St.M, +x: St.World, p: St.Sames<N, ds, w, g, m, x>, +a: U32, +b: U32, +v: S.Same, pv: St.SameOk<N, ds, w, g, m, v>,
  -x2: St.World, es: {St.World.same(x2) == P.With(S.Same, St.World.same(x), Cv.Same.slot(a, b), v) : Lf.Leaf<S.Same>}, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}
) -> St.Sames<N, ds, w, g, m, x2>:
  match p:
    case St.Sames{+xs, +ys, e, +sx, +sy, near, far, fo}:
      +i = Cv.Same.slot(a, b)
      +n = U32.shr(U32.shl(524288))
      St.Sames{Ar.Put(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i)), ys,
        Equal.trans(Lf.Leaf<S.Same>, St.World.same(x2), P.With(S.Same, St.World.same(x), i, v), Lf.Leaf.two{Ar.Put(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i)), ys}, es,
          (%Equal.sym(Lf.Leaf<S.Same>, St.World.same(x), Lf.Leaf.two{xs, ys}, e) : {P.With(S.Same, _, i, v) == Lf.Leaf.two{Ar.Put(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i)), ys} : Lf.Leaf<S.Same>};
           lo_with(S.Same, xs, ys, 524288, sx, i, v, same_near(S.Hash.of(9, a, b, 0))))),
        Equal.trans(U32, P.Size(S.Same, Ar.Put(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i))), P.Size(S.Same, xs), 524288, P.put_size(S.Same, xs, n, Lo(524288, i), v, Lo.in(524288, i)), sx),
        sy, Ar.put_all(S.Same, h => St.SameOk<N, ds, w, g, m, h>, xs, near, n, Lo(524288, i), v, Lo.in(524288, i), pv), far, facts_world(ds, x, x2, eo, ee, fo)}

# the fact v of the kind k for a and b, in the world x2
def sames_keep(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -g: U32, -m: St.M, +x: St.World, p: St.Sames<N, ds, w, g, m, x>, +k: U32, +a: U32, +b: U32, +v: S.Same, pv: St.FactS<N, ds, w, v>,
  -x2: St.World, es: {St.World.same(x2) == P.With(S.Same, St.World.same(x), E.Fact.slot(k, a, b), v) : Lf.Leaf<S.Same>}, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}
) -> St.Sames<N, ds, w, g, m, x2>:
  match p:
    case St.Sames{+xs, +ys, e, +sx, +sy, near, far, fo}:
      +i = E.Fact.slot(k, a, b)
      +n = U32.shr(U32.shl(524288))
      St.Sames{xs, Ar.Put(S.Same, ys, n, Hi(524288, i), v, Hi.in(524288, i)),
        Equal.trans(Lf.Leaf<S.Same>, St.World.same(x2), P.With(S.Same, St.World.same(x), i, v), Lf.Leaf.two{xs, Ar.Put(S.Same, ys, n, Hi(524288, i), v, Hi.in(524288, i))}, es,
          (%Equal.sym(Lf.Leaf<S.Same>, St.World.same(x), Lf.Leaf.two{xs, ys}, e) : {P.With(S.Same, _, i, v) == Lf.Leaf.two{xs, Ar.Put(S.Same, ys, n, Hi(524288, i), v, Hi.in(524288, i))} : Lf.Leaf<S.Same>};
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

def mul_go_zero(+n: Nat, m: Nat, a: Word(m), +acc: Word(n)) -> {Word.mul.go(n, m, a, Word.zero(n), acc) == acc : Word(n)}:
  match m a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, +at}:
      %Equal.sym(Word(n), Word.shl(n, Word.zero(n)), Word.zero(n), shl_zero(n)) : {Word.mul.go(n, p, at, _, acc) == acc : Word(n)}
      mul_go_zero(n, p, at, acc)
    case 1n+p WCon{True{}, +at}:
      %Equal.sym(Word(n), Word.shl(n, Word.zero(n)), Word.zero(n), shl_zero(n)) : {Word.mul.go(n, p, at, _, Word.add(n, acc, Word.zero(n))) == acc : Word(n)}
      %Equal.sym(Word(n), Word.adc(n, acc, Word.zero(n), False{}, False{}), acc, W.adc.zero(n, acc)) : {Word.mul.go(n, p, at, Word.zero(n), _) == acc : Word(n)}
      mul_go_zero(n, p, at, acc)

def mul_zero(a: U32) -> {U32.mul(a, 0) == 0 : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.mul.go(Nu.n32(), Nu.n32(), x, Word.zero(Nu.n32()), Word.zero(Nu.n32())), Word.zero(Nu.n32()), mul_go_zero(Nu.n32(), Nu.n32(), x, Word.zero(Nu.n32())))

def mul_zero_l(b: U32) -> {U32.mul(0, b) == 0 : U32}:
  match b:
    case U32{y}:
      {==}

# a product that is not 0 has no factor 0
def mul_nz_r.go(+a: U32, +b: U32, z: Bool, ez: {U32.is_zero(b) == z : Bool}, h: Bo.False(U32.is_zero(U32.mul(a, b)))) -> Bo.False(z):
  match z:
    case False{}:
      {==}
    case True{}:
      +eb = Q.eq.of(b, 0, ez)
      %mul_zero(a) : Bo.False(U32.is_zero(_))
      %eb : Bo.False(U32.is_zero(U32.mul(a, _)))
      h

def mul_nz_r(+a: U32, +b: U32, h: Bo.False(U32.is_zero(U32.mul(a, b)))) -> Bo.False(U32.is_zero(b)):
  mul_nz_r.go(a, b, U32.is_zero(b), {==}, h)

def mul_nz_l.go(+a: U32, +b: U32, z: Bool, ez: {U32.is_zero(a) == z : Bool}, h: Bo.False(U32.is_zero(U32.mul(a, b)))) -> Bo.False(z):
  match z:
    case False{}:
      {==}
    case True{}:
      +ea = Q.eq.of(a, 0, ez)
      %mul_zero_l(b) : Bo.False(U32.is_zero(_))
      %ea : Bo.False(U32.is_zero(U32.mul(_, b)))
      h

def mul_nz_l(+a: U32, +b: U32, h: Bo.False(U32.is_zero(U32.mul(a, b)))) -> Bo.False(U32.is_zero(a)):
  mul_nz_l.go(a, b, U32.is_zero(a), {==}, h)

def pick_zero(b: Bool) -> {Bool.pick(U32, b, 0, 0) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a stamp of the kind k that is not 0 is that of a check in the book with heads
def sealed_eq(-ds: Ctx.Defs(), -x: St.World, +open: Bool, +era: U32, +k: U32, eo: {St.World.open(x) == open : Bool}, ee: {St.World.era(x) == era : U32}, f: St.Facts<ds, x>,
  nz: Bo.False(U32.is_zero(Bool.pick(U32, Bool.or(open, U32.is_zero(era)), 0, U32.add(U32.shln(era, 2n), k))))) -> {Se.Sealed(ds) == ds : Ctx.Defs()}:
  match f:
    case St.Facts.on{e}:
      e
    case St.Facts.off{e}:
      +e2 : Bo.True(Bool.or(open, U32.is_zero(era))) = (%eo : Bo.True(Bool.or(_, U32.is_zero(era))); %ee : Bo.True(Bool.or(St.World.open(x), U32.is_zero(_))); e)
      Kt.ff({Se.Sealed(ds) == ds : Ctx.Defs()}, Equal.sym(Bool, True{}, False{}, (%e2 : Bo.False(U32.is_zero(Bool.pick(U32, _, 0, U32.add(U32.shln(era, 2n), k)))); nz)))
