import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_rows.bend as R
import ./store_chain.bend as Ch

import ./store_fill.bend as Fi

import ./store_grow.bend as Gr

import ./store_mk.bend as Mk
import ./store_is.bend as Si
import ./rows_bits.bend as Rb
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/half.bend as Ha
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/arith.bend as A1

# A number that is made
# =====================
#
# What S.Mk gives, by the rows of the store alone: it knows nothing of terms.

# t is the number of the row m, a, b, c; or no step is left
type Gave<-w: Mg.Rows, -m2: St.M, -t: U32, -m: U32, -k: U32, -l: U32, -a: U32, -b: U32, -c: U32> is Data:
  Gave.dead{et: {t == S.RFL() : U32}, el: K.Yes(U32.is_zero(St.M.left(m2)))}
  Gave.yes{
    nz: K.No(U32.is_zero(t)), in: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, km: {S.Ref.kind(t) == k : U32}, lm: {S.Ref.loose(t) == U32.min(l, 3) : U32},
    nw: K.Yes(St.New.ok(t, a, b, c))}

# w has the row, or w2 has it as its one row more
type Grew<-k: Bool, -M: Nat, -w: Mg.Rows, -w2: Mg.Rows, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Grew.same{e: {w2 == w : Mg.Rows}}
  Grew.more{
    i: U32, e: {w2 == Con{Mg.Ent{i, m, a, b, c}, w} : Mg.Rows}, ep: {i == St.Place(M, Mg.Ref.is_new(i), w) : U32},
    nk: K.Yes(Bool.or(k, Bool.not(Mg.Ref.is_new(i))))}

type Raw<-c: St.Ctx, -w: Mg.Rows, -m0: St.M, -r: S.St & U32, -m: U32, -k: U32, -l: U32, -a: U32, -b: U32, -c3: U32> is Data:
  Raw{
    -w2: Mg.Rows, m2: St.M, t: U32, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m0, w2, m2>, ol: St.Older(c, t),
    g: Gave<w2, m2, t, m, k, l, a, b, c3>, gr: Grew<St.Ctx.checks(c), St.Mark(m0), w, w2, m, a, b, c3>}

def or3_word(n: Nat, x: Word(n), y: Word(n), z: Word(n)) -> {Word.or(n, Word.or(n, Word.or(n, x, Word.zero(n)), y), z) == Word.or(n, Word.or(n, x, z), y) : Word(n)}:
  match n:
    case 0n:
      match x y z:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n+p:
      match x y z:
        case WCon{+a, +s} WCon{+b, +t} WCon{+c, +u}:
          -t2 = Word.or(p, Word.or(p, Word.or(p, s, Word.zero(p)), t), u)
          -t1 = Bool.or(Bool.or(a, c), b)
          %Equal.sym(Bool, Bool.or(Bool.or(Bool.or(a, False{}), b), c), t1, {\{True: _ => _ => {==}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @c2: Bool -> {Bool.or(Bool.or(Bool.or(a2, False{}), b2), c2) == Bool.or(Bool.or(a2, c2), b2) : Bool}}(a, b, c)) : {WCon{_, t2} == WCon{t1, Word.or(p, Word.or(p, s, u), t)} : Word(1n+p)}
          %or3_word(p, s, t, u) : {WCon{t1, t2} == WCon{t1, _} : Word(1n+p)}
          {==}

def or3(x: U32, y: U32, z: U32) -> {U32.or(U32.or(U32.or(x, 0), y), z) == U32.or(U32.or(x, z), y) : U32}:
  match x y z:
    case U32{+a} U32{+b} U32{+c}:
      %or3_word(32n, a, b, c) : {U32{Word.or(32n, Word.or(32n, Word.or(32n, a, Word.zero(32n)), b), c)} == U32{_} : U32}
      {==}

# the number that S.Mk gives a new term is the one of S.Ref.of
def ref_or(k: U32, i: U32, l: U32, new: U32) -> {U32.or(S.Ref.of(k, 0, l, new), i) == S.Ref.of(k, i, l, new) : U32}:
  or3(U32.shln(k, 24n), U32.or(U32.shln(U32.min(l, 3), 29n), new), i)

# The term is there
# -----------------

def raw_some(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: K.No(U32.is_zero(left)), +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: K.Yes(St.Parts.ok(St.Ctx.checks(c), m, a, b, c3)),
  +i: U32, q: Ch.Got<St.Ctx.checks(c), w, i, m, a, b, c3>, ez: K.No(U32.is_zero(i))
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, (S.St{Ar.arr(S.Row, rows), U32.sub(left, 1), S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, St.wo(v)}}, i), m, k, l, a, b, c3>:
  match q:
    case Ch.Got.none{e}:
      K.ff(Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, (S.St{Ar.arr(S.Row, rows), U32.sub(left, 1), S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, St.wo(v)}}, i), m, k, l, a, b, c3>, (%ez : {_ == True{} : Bool}; e))
    case Ch.Got.some{nz2, in, km, lm, nw, ol}:
      +t1 = Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)
      Raw{
        w, St.M{rows, heads, mask, weak, n, g, new, U32.sub(left, 1), v}, i, {==}, Gr.fewer(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, U32.sub(left, 1), Mk.pred_le(left, nz), t1),
        St.Later{Mg.Ext.same{{==}}, St.kept(U32.is_zero(left), U32.is_zero(U32.sub(left, 1)), t1), {==}, {==}, {==}}, ol,
        Gave.yes{
          nz2, in, (%km : {_ == k : U32}; ek),
          (%el : {S.Ref.loose(i) == U32.min(_, 3) : U32}; lm), nw}, Grew.same{{==}}}

# A new term
# ----------

def or_not(b: Bool) -> K.Yes(Bool.or(b, Bool.not(b))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pz_of(x: Bool, +q: Nat, h: K.No(U32.is_zero(U.U(q)))) -> K.Yes(Bool.or(x, Bool.not(Nat.is_eq(q, 0n)))):
  %Equal.sym(Bool, Bool.not(Nat.is_eq(q, 0n)), True{}, By.nat(q, q2 => @h2: K.No(U32.is_zero(U.U(q2))) -> K.Yes(Bool.not(Nat.is_eq(q2, 0n))), h2 => K.ft(K.Yes(Bool.not(Nat.is_eq(0n, 0n))), h2), _ => h2 => {==})(h)) : K.Yes(Bool.or(x, _))
  K.or.t(x)

# the number of the new row, and that it is not 0
type NewGot<-c: St.Ctx, -w: Mg.Rows, -n: U32, -new: U32, -k: U32, -l: U32, -m: U32, -a: U32, -b: U32, -c3: U32> is Data:
  NewGot{
    g: Ch.Got<St.Ctx.checks(c), Con{Mg.Ent{U32.or(n, new), m, a, b, c3}, w}, S.Ref.of(k, n, l, new), m, a, b, c3>,
    nz: K.No(U32.is_zero(S.Ref.of(k, n, l, new)))}

def grown_raw(
  -c: St.Ctx, -w: Mg.Rows, +m0: St.M, -w2: Mg.Rows, +m1: St.M, -r: S.St & U32, +t: U32, la: St.Later<w, m0, w2, m1>, q: Gr.Grown<c, w2, m1, r, t>,
  -m: U32, -k: U32, -l: U32, -a: U32, -b: U32, -c3: U32, ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, h: Ch.Got<St.Ctx.checks(c), w2, t, m, a, b, c3>, ez: K.No(U32.is_zero(t)), gr: Grew<St.Ctx.checks(c), St.Mark(m0), w, w2, m, a, b, c3>
) -> Raw<c, w, m0, r, m, k, l, a, b, c3>:
  match q h:
    case _ Ch.Got.none{e}:
      K.ff(Raw<c, w, m0, r, m, k, l, a, b, c3>, (%ez : {_ == True{} : Bool}; e))
    case Gr.Grown{+m2, e, ok, la2} Ch.Got.some{nz2, in, km, lm, nw, ol}:
      Raw{
        w2, m2, t, e, ok, Si.trans(w, m0, w2, m1, w2, m2, la, la2), ol,
        Gave.yes{
          nz2, in, (%km : {_ == k : U32}; ek),
          (%el : {S.Ref.loose(t) == U32.min(_, 3) : U32}; lm), nw}, gr}

def heads_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Ar.All<S.Head, h => St.HeadOk<St.Ctx.checks(c), w, St.M.g(m), h>, St.M.heads(m)>:
  match ok:
    case St.Ok{_, _, _, _, _, _, _, _, hs, _, _, _, _, _, _}:
      hs

def raw_near(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: K.No(U32.is_zero(left)), +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: K.Yes(St.Parts.ok(St.Ctx.checks(c), m, a, b, c3)), +hash: U32
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.near(Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), St.wo(v), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  +t7 = St.World.mark(v)
  -t6 = S.Ref.of(k, 0, l, new)
  +t5 = Mg.Ref.is_new(U32.or(n, new))
  -t4 = Ar.arr(S.Row, rows)
  -t3 = Ar.arr(S.Weak, weak)
  -t2 = Ar.arr(S.Head, heads)
  -t1 = St.Ctx.checks(c)
  +h = U32.and(hash, mask)
  +first = S.Head.ref(P.At(S.Head, heads, h), g)
  -t9 = S.Chain.from(t4, first, m, a, b, c3)
  +nf = Ch.head_num(t1, w, g, P.At(S.Head, heads, h), P.at_all(S.Head, z => St.HeadOk<t1, w, g, z>, heads, h, heads_ok(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok)))
  %Equal.sym(Array<S.Head> & S.Head, Array.get(S.Head, t2, h), (t2, P.At(S.Head, heads, h)), P.get_is(S.Head, heads, h))
    : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.new(S.Mk.look.at(_, t4, g, m, a, b, c3), mask, t3, n, g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, t6), m, k, l, a, b, c3>
  {\{Ch.HitOk: +i => e => g2 => (%Equal.sym(S.Hit, t9, S.Hit{t4, i}, e) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.new(S.Mk.look.hit(_, t2, first), mask, t3, n, g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, t6), m, k, l, a, b, c3>; By.bool.of(U32.is_zero(i), none => Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.new(S.Mk.look.if(none, t4, t2, i, first), mask, t3, n, g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, t6), m, k, l, a, b, c3>, ez => (+nx = Mk.next_ok(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3); {\{NewGot: +gt => nz3 => (+t = S.Ref.of(k, n, l, new); +full = Bool.and(U32.is_eq(mask, S.Mask.small()), U32.is_eq(U32.and(n, 8191), 8191)); +y = {S.Row{m, a, b, c3, first} : S.Row}; -t8 = Ar.arr(S.Row, P.With(S.Row, rows, n, y)); +x3 = {S.Head{g, t} : S.Head}; +t10 = P.With(S.Head, heads, h, x3); +o = U32.or(n, new); -t11 = Mg.Ref.is_new(o); +w2 = {Con{Mg.Ent{o, m, a, b, c3}, w} : Mg.Rows}; +nn = {\{Mk.Next: _ => _ => _ => _ => nn2 => _ => _ => _ => _ => _ => _ => _ => _ => _ => nn2; \{}} : @nx3: Mk.Next<t1, U32.to_nat(t7), w, n, new, left, St.Ctx.d(c), m, a, b, c3> -> {t5 == t1 : Bool}}(nx); +ok22 = Mk.row_ok(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, h, first, nf, m, a, b, c3, op, t, Fi.got_num(t1, w2, t, m, a, b, c3, gt), nx); %Equal.sym(U32, U32.or(t6, n), t, ref_or(k, n, l, new)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(full, Array.set(S.Row, t4, n, y), Array.set(S.Head, t2, h, S.Head{g, _}), mask, t3, U32.inc(n), g, new, U32.sub(left, 1), St.wo(v), _), m, k, l, a, b, c3>; %Equal.sym(Array<S.Row>, Array.set(S.Row, t4, n, y), t8, P.set_is(S.Row, rows, n, y)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(full, _, Array.set(S.Head, t2, h, x3), mask, t3, U32.inc(n), g, new, U32.sub(left, 1), St.wo(v), t), m, k, l, a, b, c3>; %Equal.sym(Array<S.Head>, Array.set(S.Head, t2, h, x3), Ar.arr(S.Head, t10), P.set_is(S.Head, heads, h, x3)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(full, t8, _, mask, t3, U32.inc(n), g, new, U32.sub(left, 1), St.wo(v), t), m, k, l, a, b, c3>; grown_raw(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, w2, St.M{P.With(S.Row, rows, n, S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(n), g, new, U32.sub(left, 1), v}, S.Finder.grow(full, t8, Ar.arr(S.Head, t10), mask, t3, U32.inc(n), g, new, U32.sub(left, 1), St.wo(v), t), t, St.Later{Mg.Ext.more{Mg.Ent{o, m, a, b, c3}, w, Mg.Ext.same{{==}}, {==}}, St.kept(U32.is_zero(left), U32.is_zero(U32.sub(left, 1)), Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)), {==}, {==}, {==}}, Gr.grow_ok(c, w2, P.With(S.Row, rows, n, y), t10, mask, weak, U32.inc(n), g, new, U32.sub(left, 1), v, t, ok22, full, Mk.full_small(U32.is_eq(mask, S.Mask.small()), U32.is_eq(U32.and(n, 8191), 8191)), hc => (%Equal.sym(Bool, t11, True{}, (%hc : {t11 == _ : Bool}; nn)) : K.Yes(Nat.is_lt(0n, Bool.pick(Nat, _, 1n+St.Nc(w), St.Nc(w)))); {==})), m, k, l, a, b, c3, ek, el, gt, nz3, Grew.more{o, {==}, {\{Mk.Next: ei => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => ei; \{}} : @nx22: Mk.Next<t1, U32.to_nat(t7), w, n, new, left, St.Ctx.d(c), m, a, b, c3> -> {U32.or(n, new) == St.Place(U32.to_nat(t7), t5, w) : U32}}(nx), {\{Mk.Knows: x22 => e3 => (%Equal.sym(Bool, t11, t1, nn) : K.Yes(Bool.or(t1, Bool.not(_))); %e3 : K.Yes(Bool.or(_, Bool.not(_))); or_not(x22)); \{}} : @kn22: Mk.Knows<t1> -> K.Yes(Bool.or(t1, Bool.not(t11)))}(Mk.knows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok))})); \{}} : @ng2: NewGot<c, w, n, new, k, l, m, a, b, c3> -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.new(S.Found.miss{t4, t2, first}, mask, t3, n, g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, t6), m, k, l, a, b, c3>}({\{St.Ok: _ => _ => +d => \{St.Room: +hd => eh => _ => _ => _ => _ => _ => _ => +nw => _ => _ => _ => _ => \{Mk.Knows: +x2 => +e2 => \{Mk.Next: _ => +ea => +nz2 => +ep => _ => _ => _ => hp => _ => _ => _ => _ => _ => _ => (+hp2 : K.Yes(Nat.is_lt(St.PlaceN(U32.to_nat(t7), t5, w), P.Pow(d))) = (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : K.Yes(Nat.is_lt(St.PlaceN(U32.to_nat(t7), t5, w), P.Pow(_))); hp); NewGot{ (+q3 = St.PlaceN(U32.to_nat(t7), t5, w); +ew = Equal.trans(U32, B.New(x2), B.New(t1), new, (%e2 : {B.New(x2) == B.New(_) : U32}; {==}), Equal.sym(U32, new, B.New(t1), nw)); +zq : K.No(U32.is_zero(U.U(q3))) = (%ea : K.No(U32.is_zero(_)); nz2); %ew : Ch.Got<t1, Con{Mg.Ent{U32.or(n, _), m, a, b, c3}, w}, S.Ref.of(k, n, l, _), m, a, b, c3>; %Equal.sym(U32, n, U.U(q3), ep) : Ch.Got<t1, Con{Mg.Ent{U32.or(_, B.New(x2)), m, a, b, c3}, w}, S.Ref.of(k, _, l, B.New(x2)), m, a, b, c3>; Fi.ref_new(t1, Con{Mg.Ent{U32.or(U.U(q3), B.New(x2)), m, a, b, c3}, w}, d, hd, k, q3, hp2, l, x2, m, a, b, c3, sk, pz_of(x2, q3, zq), Mg.In.here{w, {==}}, ek, el, K.and.l(Bool.or(x2, Bool.not(Mg.is_new.of2(a, b, c3))), Bool.or(Bool.not(U32.is_eq(U32.shrn(m, 27n), 24)), S.Ref.is_closed(b)), (%Equal.sym(Bool, x2, t1, e2) : K.Yes(St.Parts.ok(_, m, a, b, c3)); op)), (%e2 : K.Yes(Bool.or(_, Bool.not(x2))); or_not(x2)))), (+q2 = St.PlaceN(U32.to_nat(t7), t5, w); +ew2 = Equal.trans(U32, B.New(x2), B.New(t1), new, (%e2 : {B.New(x2) == B.New(_) : U32}; {==}), Equal.sym(U32, new, B.New(t1), nw)); +zq2 : K.No(U32.is_zero(U.U(q2))) = (%ea : K.No(U32.is_zero(_)); nz2); %ew2 : K.No(U32.is_zero(S.Ref.of(k, n, l, _))); %Equal.sym(U32, n, U.U(q2), ep) : K.No(U32.is_zero(S.Ref.of(k, _, l, B.New(x2)))); Fi.ref_nz(d, hd, k, q2, hp2, l, x2, sk, pz_of(x2, q2, zq2)))}); \{}}; \{}}; \{}}; \{}} : @ok2: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}> -> @kn2: Mk.Knows<t1> -> @nx2: Mk.Next<t1, U32.to_nat(t7), w, n, new, left, St.Ctx.d(c), m, a, b, c3> -> NewGot<c, w, n, new, k, l, m, a, b, c3>}(ok, Mk.knows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok), nx))), ez => raw_some(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, i, g2, ez))); \{}} : @q4: Ch.HitOk<t1, w, rows, t9, m, a, b, c3> -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.new(S.Mk.look.hit(t9, t2, first), mask, t3, n, g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, t6), m, k, l, a, b, c3>}(Ch.from_ok(t1, w, rows, St.Mark(St.M{rows, heads, mask, weak, n, g, new, left, v}), St.ok_rows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok), first, m, a, b, c3, nf))

# The arena
# ---------

# a term that may go to the arena: a def is checked, and no part of it has bit 31
type FarOk<-c: St.Ctx, -z: U32, -new: U32> is Data:
  FarOk{hc: K.Yes(St.Ctx.checks(c)), en: {new == 2147483648 : U32}, po: K.No(Mg.Ref.is_new(z))}

type Far2<-x: Bool, -b: Bool> is Data:
  Far2{ex: K.Yes(x), eb: K.No(b)}

type Far3<-x: Bool, -z: U32, -new: U32> is Data:
  Far3{ex: K.Yes(x), en: {new == 2147483648 : U32}, po: K.No(Mg.Ref.is_new(z))}

def far_r(+x: Bool, -z: U32, -new: U32, +nw: {new == Bool.pick(U32, x, 2147483648, 0) : U32}, hf: K.Yes(U32.is_gt(new, U32.and(z, 2147483648))), r: B.Bits<z>) -> Far3<x, z, new>:
  match r:
    case B.Bits{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, +b24, +b25, +b26, +b27, +b28, +b29, +b30, +b31, +e}:
      +t1 = B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)
      %Equal.sym(U32, z, t1, e) : Far3<x, _, new>
      +h0 : K.Yes(U32.is_gt(new, U32.and(t1, 2147483648))) = (%e : K.Yes(U32.is_gt(new, U32.and(_, 2147483648))); hf)
      +h1 : K.Yes(U32.is_gt(Bool.pick(U32, x, 2147483648, 0), B.w.of4(b31))) = (%nw : K.Yes(U32.is_gt(_, B.w.of4(b31))); %B.new_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : K.Yes(U32.is_gt(new, _)); h0)
      {\{Far2: +ex => eb => Far3{ex, (%ex : {new == Bool.pick(U32, _, 2147483648, 0) : U32}; nw), (%eb : {Mg.Ref.is_new(t1) == _ : Bool}; B.is_top(t1))}; \{}} : @f2: Far2<x, b31> -> Far3<x, t1, new>}({\{True: \{False: h2 => Far2{{==}, {==}}; \{True: h2 => K.ff(Far2<True{}, True{}>, h2); \{}}}; \{False: \{True: h2 => K.ff(Far2<False{}, True{}>, h2); \{False: h2 => K.ff(Far2<False{}, False{}>, h2); \{}}}; \{}}} : @x2: Bool -> @b32: Bool -> @h2: K.Yes(U32.is_gt(Bool.pick(U32, x2, 2147483648, 0), B.w.of4(b32))) -> Far2<x2, b32>}(x, b31, h1))

def nw_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> {St.M.new(m) == Bool.pick(U32, St.Ctx.checks(c), 2147483648, 0) : U32}:
  match ok:
    case St.Ok{_, _, _, _, _, _, _, _, _, _, nw, _, _, _, _}:
      nw

def sames_world(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, -x: St.World, -x2: St.World,
  es: {St.World.same(x2) == St.World.same(x) : Ar.Tree<S.Same>}, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}, p: St.Sames<N, ds, w, g, m, x>
) -> St.Sames<N, ds, w, g, m, x2>:
  match p:
    case St.Sames{+xs, +ys, e, sx, sy, near, far, fo}:
      St.Sames{xs, ys, (%e : {St.World.same(x2) == _ : Ar.Tree<S.Same>}; es), sx, sy, near, far, {\{St.Facts.off: e2 => St.Facts.off{(%Equal.sym(Bool, St.World.open(x2), St.World.open(x), eo) : K.Yes(Bool.or(_, U32.is_zero(St.World.era(x2)))); %Equal.sym(U32, St.World.era(x2), St.World.era(x), ee) : K.Yes(Bool.or(St.World.open(x), U32.is_zero(_))); e2)}; \{St.Facts.on: w3078 => St.Facts.on{w3078}; \{}}} : @f2: St.Facts<ds, x> -> St.Facts<ds, x2>}(fo)}

# the state after a term goes to the arena: its row at the place top, and the book has it at the head of the chain h
type ArenaOut<-c: St.Ctx, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -left: U32, -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -top: U32, -era: U32, -open: Bool, -h: U32, -t: U32, -m: U32, -a: U32, -b: U32, -c3: U32, -first: U32> is Data:
  ArenaOut{
    ok: St.Ok<c, Con{Mg.Ent{top, m, a, b, c3}, w}, St.M{P.With(S.Row, rows, top, S.Row{m, a, b, c3, first}), heads, mask, weak, n, g, 2147483648, U32.sub(left, 1),
      St.World{P.With(S.Head, book, h, S.Head{1, t}), bm, defs, same, seen, log, logged, turn, mark, U32.inc(top), era, open}}>,
    gt: Ch.Got<St.Ctx.checks(c), Con{Mg.Ent{top, m, a, b, c3}, w}, t, m, a, b, c3>,
    nz: K.No(U32.is_zero(t)), ep: {top == St.Place(U32.to_nat(mark), Mg.Ref.is_new(top), w) : U32}, nt: K.No(Mg.Ref.is_new(top))}

def arena_ok(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +top: U32, +era: U32, +open: Bool,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}>,
  +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32, ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: K.Yes(St.Parts.ok(St.Ctx.checks(c), m, a, b, c3)),
  fo: FarOk<c, U32.or(a, U32.or(b, c3)), new>, lt: K.Yes(U32.is_lt(top, mark)), +nz: K.No(U32.is_zero(left)), +h: U32
) -> ArenaOut<c, w, rows, heads, mask, weak, n, g, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, h, S.Ref.of(k, top, l, 0), m, a, b, c3, S.Head.ref(P.At(S.Head, book, h), 1)>:
  match ok fo:
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _} FarOk{hc, _, _}:
      K.ff(ArenaOut<c, w, rows, heads, mask, weak, n, g, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, h, S.Ref.of(k, top, l, 0), m, a, b, c3, S.Head.ref(P.At(S.Head, book, h), 1)>,
        (%e : {_ == True{} : Bool}; hc))
    case St.Ok{no, +x0, +d, St.Room{+hd, +eh}, +fr, +rk, +en, +ro, +hs, +ws, _, +gb, +mk, St.Based.check{+e, _, +et, +tm, +b0, +ob, +dn, +fd, +fn, +ln, +de}, St.WorldOk{+hb, +dn2, +fd2, +fn2, +ln2, +de2, +sa, +so}} FarOk{+hc, _, +po}:
      -t1 = St.Ctx.checks(c)
      +M0 = U32.to_nat(mark)
      +q : Nat = 1n+St.Nb(w)
      +t6: Mg.Ent = Mg.Ent{U.U(q), m, a, b, c3}
      -t2 = Mg.Ref.is_new(U.U(q))
      +roT : K.Yes(Nat.is_le(Nat.add(Nat.add(St.Nc(w), M0), U32.to_nat(left)), P.Pow(d))) = (%hc : K.Yes(Nat.is_le(Nat.add(St.Next(_, M0, w), U32.to_nat(left)), P.Pow(d))); ro)
      +hc2 = Mk.room_lt(Nat.add(St.Nc(w), M0), left, P.Pow(d), nz, roT)
      +hq = K.le_lt(q, M0, P.Pow(d), tm, K.le_lt(M0, Nat.add(St.Nc(w), M0), P.Pow(d), L.le.up(St.Nc(w), M0), hc2))
      +fq = P.fits_below(q, P.Pow(d), hq, Kp.pow_fits(d, hd))
      +sh = B.shape24(U.U(q), Kp.place_fits(d, hd, q, hq), B.bits(U.U(q)))
      +etq : {top == U.U(q) : U32} = et
      +ltq : K.Yes(Nat.is_lt(q, M0)) = (%U321.to.from(q, fq) : K.Yes(Nat.is_lt(_, M0)); {\{U32: x2 => \{U32: y2 => h2 => (%Q.cmp.to(32n, x2, y2) : K.Yes(Cmp.is_lt(_)); h2); \{}}; \{}} : @a2: U32 -> @b2: U32 -> @h2: K.Yes(U32.is_lt(a2, b2)) -> K.Yes(St.Lt(a2, b2))}(U.U(q), mark, (%etq : K.Yes(U32.is_lt(_, mark)); lt)))
      %Equal.sym(U32, top, U.U(q), etq) : ArenaOut<c, w, rows, heads, mask, weak, n, g, left, book, bm, defs, same, seen, log, logged, turn, mark, _, era, open, h, S.Ref.of(k, _, l, 0), m, a, b, c3, S.Head.ref(P.At(S.Head, book, h), 1)>
      +nt0 = Rb.new_b(U.U(q), sh)
      +at0 = Rb.at_b(U.U(q), sh)
      +tA = S.Ref.of(k, U.U(q), l, 0)
      +e1 = {t6 : Mg.Ent}
      +w2 = {Con{t6, w} : Mg.Rows}
      +first = S.Head.ref(P.At(S.Head, book, h), 1)
      -t4 = Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c3, first))))
      +y = {S.Row{m, a, b, c3, first} : S.Row}
      +t5 = P.with_full(S.Row, d, rows, U.U(q), y, fr)
      +t3 = P.With(S.Row, rows, U.U(q), y)
      +x = {Mg.Ext.more{e1, w, Mg.Ext.same{{==}}, {==}} : Mg.Ext<w, Con{t6, w}>}
      +hf = Kp.pow_fits(d, hd)
      +nf = Ch.head_num(t1, w, 1, P.At(S.Head, book, h), P.at_all(S.Head, z => St.HeadOk<t1, w, 1, z>, book, h, hb))
      +fo2 = P.at_all(S.Head, z => K.No(Mg.Ref.is_new(S.Head.ref(z, 1))), book, h, ob)
      +gt = Fi.ref_new(t1, w2, d, hd, k, q, hq, l, False{}, m, a, b, c3, sk, {==},
        (%Equal.sym(U32, U32.or(U.U(q), 0), U.U(q), Ha.u32.or.zero(U.U(q))) : Mg.In<w2, Mg.Ent{_, m, a, b, c3}>; Mg.In.here{w, {==}}), ek, el,
        (%Equal.sym(Bool, Mg.is_new.of2(a, b, c3), False{}, po) : K.Yes(Bool.or(False{}, Bool.not(_))); {==}),
        (%Equal.sym(Bool, t1, True{}, hc) : K.Yes(Bool.or(_, Bool.not(False{}))); {==}))
      +v1 = {St.World{book, bm, defs, same, seen, log, logged, turn, mark, U.U(q), era, open} : St.World}
      +v2 = {St.World{P.With(S.Head, book, h, S.Head{1, tA}), bm, defs, same, seen, log, logged, turn, mark, U32.inc(U.U(q)), era, open} : St.World}
      +m1 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}} : St.M}
      +m2 = {St.M{t3, heads, mask, weak, n, g, 2147483648, U32.sub(left, 1), v2} : St.M}
      +dd = Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)
      +rkw = St.rows_ok(t1, M0, w, rows, rk)
      ArenaOut{
        St.Ok{
          no, Mg.Ext.more{e1, w, x0, {==}}, d, St.Room{hd, eh}, t5,
          St.Rows.Held{w2, {==}, St.Row.Ok{U.U(q), m, a, b, c3, first, {==},
            (%Equal.sym(Bool, t2, False{}, nt0) : {U.U(q) == St.Place(M0, _, w) : U32}; {==}),
            (%Equal.sym(Bool, t2, False{}, nt0) : {S.Ref.at(U.U(q)) == U.U(St.PlaceN(M0, _, w)) : U32}; at0),
            (%Equal.sym(U32, S.Ref.at(U.U(q)), U.U(q), at0) : K.No(U32.is_zero(_)); U321.succ.zero(St.Nb(w), fq)),
            (%Equal.sym(Bool, t2, False{}, nt0) : {P.At(S.Row, t3, U.U(St.PlaceN(M0, _, w))) == y : S.Row}; P.with_same(S.Row, rows, U.U(q), y)),
            op,
            (%Equal.sym(Bool, t2, False{}, nt0) : K.Yes(Bool.or(_, Bool.not(t4)));
             %Equal.sym(Bool, t4, False{}, Mk.old4(a, b, c3, first, po, fo2)) : K.Yes(Bool.or(False{}, Bool.not(_))); {==}),
            Kp.num_up(t1, w, w2, x, first, nf),
            Kp.rows_up(t1, M0, w, w, w2, x, t3,
              R.write_ok(t1, M0, w, w, rows, d, fr, hf, K.lt.pred(St.Nb(w), P.Pow(d), hq), K.lt.weak(Nat.add(St.Nc(w), M0), P.Pow(d), hc2), q, hq, y, rkw,
                R.Write.new{A1.lt.next(St.Nb(w)), (%Equal.sym(Bool, Nat.is_lt(q, M0), True{}, ltq) : K.Yes(Bool.or(_, Nat.is_le(Nat.add(St.Nc(w), M0), q))); {==})}))}},
          (%Equal.sym(Bool, t1, True{}, hc) : {n == U.U(St.Next(_, M0, w2)) : U32};
           %Equal.sym(Bool, t2, False{}, nt0) : {n == U.U(Nat.add(Bool.pick(Nat, _, 1n+St.Nc(w), St.Nc(w)), M0)) : U32};
           %hc : {n == U.U(St.Next(_, M0, w)) : U32}; en),
          (%Equal.sym(Bool, t1, True{}, hc) : K.Yes(Nat.is_le(Nat.add(St.Next(_, M0, w2), U32.to_nat(U32.sub(left, 1))), P.Pow(d)));
           %Equal.sym(Bool, t2, False{}, nt0) : K.Yes(Nat.is_le(Nat.add(Nat.add(Bool.pick(Nat, _, 1n+St.Nc(w), St.Nc(w)), M0), U32.to_nat(U32.sub(left, 1))), P.Pow(d)));
           Gr.ro_less(Nat.add(St.Nc(w), M0), U32.to_nat(left), U32.to_nat(U32.sub(left, 1)), P.Pow(d), roT, Mk.pred_le(left, nz))),
          Kp.heads_up(t1, w, w2, x, g, g, Kp.Stamp.same{{==}}, heads, hs),
          Kp.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, g, g, Kp.Stamp.same{{==}}, m1, m2, dd, weak, ws),
          (%Equal.sym(Bool, t1, True{}, hc) : {2147483648 == Bool.pick(U32, _, 2147483648, 0) : U32}; {==}),
          Gr.small_same(m1, m2, {==}, {==}, gb), mk,
          St.Based.check{e, (%eh : P.Full(S.Row, _, t3); t5),
            (%Equal.sym(Bool, t2, False{}, nt0) : {U32.inc(U.U(q)) == U.U(1n+Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w))) : U32}; {==}),
            (%Equal.sym(Bool, t2, False{}, nt0) : K.Yes(Nat.is_le(1n+Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w)), M0)); K.lt.le(q, M0, ltq)),
            b0, P.with_all(S.Head, z => K.No(Mg.Ref.is_new(S.Head.ref(z, 1))), book, h, S.Head{1, tA}, ob, {\{B.RefIs: _ => _ => _ => en2 => en2; \{}} : @r2: B.RefIs<tA, k, U.U(q), U32.min(l, 3), False{}> -> K.No(Mg.Ref.is_new(tA))}(B.ref_raw(k, U.U(q), U32.min(l, 3), False{}, sk, sh, Fi.min_shape(l)))),
            dn, fd, fn, ln, de},
          St.WorldOk{
            P.with_all(S.Head, z => St.HeadOk<t1, w2, 1, z>, book, h, S.Head{1, tA}, Kp.heads_up(t1, w, w2, x, 1, 1, Kp.Stamp.same{{==}}, book, hb), St.HeadOk.now{tA, {==}, Fi.got_num(t1, w2, tA, m, a, b, c3, gt)}),
            dn2, fd2, fn2, ln2, Kp.defs_up(St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, defs, P.Pow(dn2), de2),
            sames_world(St.Ctx.N(c), St.Ctx.ds(c), w2, g, m2, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, v2, {==}, {==}, {==},
              Kp.sames_up(St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, g, g, Kp.Stamp.same{{==}}, m1, m2, dd, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, sa)),
            so}},
        gt, Fi.ref_nz(d, hd, k, q, hq, l, False{}, sk, {==}), (%Equal.sym(Bool, t2, False{}, nt0) : {U.U(q) == St.Place(M0, _, w) : U32}; {==}), nt0}

def got_gave(-k: Bool, -w2: Mg.Rows, -m2: St.M, -t: U32, -m: U32, -kk: U32, -l: U32, -a: U32, -b: U32, -c3: U32, ek: {U32.shrn(m, 27n) == kk : U32}, el: {S.Mask.loose(m) == l : U32}, h: Ch.Got<k, w2, t, m, a, b, c3>, ez: K.No(U32.is_zero(t))) -> Gave<w2, m2, t, m, kk, l, a, b, c3>:
  match h:
    case Ch.Got.none{e}:
      K.ff(Gave<w2, m2, t, m, kk, l, a, b, c3>, (%ez : {_ == True{} : Bool}; e))
    case Ch.Got.some{nz2, in, km, lm, nw, _}:
      Gave.yes{nz2, in, (%km : {_ == kk : U32}; ek), (%el : {S.Ref.loose(t) == U32.min(_, 3) : U32}; lm), nw}

def near_new(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: K.No(U32.is_zero(left)), +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: K.Yes(St.Parts.ok(St.Ctx.checks(c), m, a, b, c3)), +hash: U32, en: {new == 2147483648 : U32}
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.near(Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, 2147483648, U32.sub(left, 1), St.wo(v), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  %en : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.near(Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, _, U32.sub(left, 1), St.wo(v), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
  raw_near(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash)

# the next row of the arena is not 0
def top_nz(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, hc: K.Yes(St.Ctx.checks(c)), +nz: K.No(U32.is_zero(St.M.left(m)))) -> K.No(U32.is_zero(St.World.top(St.M.w(m)))):
  match ok:
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      K.ff(K.No(U32.is_zero(St.World.top(St.M.w(m)))), (%e : {_ == True{} : Bool}; hc))
    case St.Ok{_, _, +d, St.Room{+hd, _}, _, St.Rows.Held{+u, +eu, _}, _, ro, _, _, _, _, _, St.Based.check{_, _, et, tm, _, _, _, _, _, _, _}, _}:
      -t1 = U32.to_nat(St.M.left(m))
      +M0 = St.Mark(m)
      +roT : K.Yes(Nat.is_le(Nat.add(Nat.add(St.Nc(u), M0), t1), P.Pow(d))) = (%hc : K.Yes(Nat.is_le(Nat.add(St.Next(_, M0, u), t1), P.Pow(d))); %Equal.sym(Mg.Rows, u, w, eu) : K.Yes(Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), M0, _), t1), P.Pow(d))); ro)
      +tmu : K.Yes(Nat.is_le(1n+St.Nb(u), M0)) = (%Equal.sym(Mg.Rows, u, w, eu) : K.Yes(Nat.is_le(1n+St.Nb(_), M0)); tm)
      +hq = K.le_lt(1n+St.Nb(u), M0, P.Pow(d), tmu, K.le_lt(M0, Nat.add(St.Nc(u), M0), P.Pow(d), L.le.up(St.Nc(u), M0), Mk.room_lt(Nat.add(St.Nc(u), M0), St.M.left(m), P.Pow(d), nz, roT)))
      %Equal.sym(U32, St.World.top(St.M.w(m)), U.U(1n+St.Nb(u)), (%Equal.sym(Mg.Rows, u, w, eu) : {St.World.top(St.M.w(m)) == U.U(1n+St.Nb(_)) : U32}; et)) : K.No(U32.is_zero(_))
      U321.succ.zero(St.Nb(u), P.fits_below(1n+St.Nb(u), P.Pow(d), hq, Kp.pow_fits(d, hd)))

def book_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Ar.All<S.Head, h => St.HeadOk<St.Ctx.checks(c), w, 1, h>, St.World.book(St.M.w(m))>:
  match ok:
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, _, St.WorldOk{hb, _, _, _, _, _, _, _}}:
      hb

def raw_far(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: K.No(U32.is_zero(left)), +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: K.Yes(St.Parts.ok(St.Ctx.checks(c), m, a, b, c3)), +hash: U32, +hf: K.Yes(U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c3)), 2147483648)))
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.far(St.wo(v), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match v:
    case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}:
      -t5 = St.Ctx.checks(c)
      -t4 = Ar.arr(S.Weak, weak)
      -t3 = Ar.arr(S.Head, heads)
      -t2 = Ar.arr(S.Row, rows)
      +t1 = S.Ref.of(k, 0, l, new)
      +h = U32.and(hash, bm)
      +first = S.Head.ref(P.At(S.Head, book, h), 1)
      -t14 = S.Chain.from(t2, first, m, a, b, c3)
      +nf = Ch.head_num(t5, w, 1, P.At(S.Head, book, h), P.at_all(S.Head, z => St.HeadOk<t5, w, 1, z>, book, h, book_ok(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok)))
      %Equal.sym(Array<S.Head> & S.Head, Array.get(S.Head, Ar.arr(S.Head, book), h), (Ar.arr(S.Head, book), P.At(S.Head, book, h)), P.get_is(S.Head, book, h))
        : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.booked(S.Mk.book_head(S.World.head.at(_, bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open), t2, m, a, b, c3), t3, mask, t4, n, g, new, U32.sub(left, 1), hash, m, a, b, c3, t1), m, k, l, a, b, c3>
      {\{Ch.HitOk: +i => e => g2 => (%Equal.sym(S.Hit, t14, S.Hit{t2, i}, e) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.booked(S.Mk.book.hit(_, St.wo(v)), t3, mask, t4, n, g, new, U32.sub(left, 1), hash, m, a, b, c3, t1), m, k, l, a, b, c3>; By.bool.of(U32.is_zero(i), none => Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.booked(S.Mk.book.if(none, St.wo(v), t2, i), t3, mask, t4, n, g, new, U32.sub(left, 1), hash, m, a, b, c3, t1), m, k, l, a, b, c3>, ez => {\{St.World: +book2 => +bm2 => +defs2 => +same2 => +seen2 => +log2 => +logged2 => +turn2 => +mark2 => +top => +era => +open2 => +ok3 => (-t11 = Ar.arr(U32, log2); (-t10 = Ar.arr(U32, seen2); (-t9 = U32.or(U32.and(S.Ref.of(k, 0, l, 2147483648), 2147483647), top); (-t8 = Ar.arr(S.Def, defs2); (-t7 = Ar.arr(S.Same, same2); (-t6 = Ar.arr(S.Head, book2); \{FarOk: +hc => +en3 => po3 => By.bool.of(U32.is_lt(top, mark2), z4 => Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}}, S.Arena.at((S.World{t6, bm2, t8, t7, t10, t11, logged2, turn2, mark2, top, era, open2}, Bool.pick(U32, z4, top, 0)), t2, t3, mask, t4, n, g, U32.sub(left, 1), hash, m, a, b, c3, t1), m, k, l, a, b, c3>, ez2 => (%Equal.sym(Bool, U32.is_zero(top), False{}, top_nz(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}}, ok3, hc, nz)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}}, S.Arena.if(Bool.or(_, S.Ref.is(t1, S.K.FLT())), top, S.World{t6, bm2, t8, t7, t10, t11, logged2, turn2, mark2, top, era, open2}, t2, t3, mask, t4, n, g, U32.sub(left, 1), hash, m, a, b, c3, t1), m, k, l, a, b, c3>; By.bool(S.Ref.is(t1, S.K.FLT()), z2 => Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}}, S.Arena.if(z2, top, S.World{t6, bm2, t8, t7, t10, t11, logged2, turn2, mark2, top, era, open2}, t2, t3, mask, t4, n, g, U32.sub(left, 1), hash, m, a, b, c3, t1), m, k, l, a, b, c3>, near_new(c, w, rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}, ok3, nz, m, a, b, c3, k, l, ek, el, sk, op, hash, en3), {\{FarOk: +hc2 => +en2 => po2 => (+h2 = U32.and(hash, bm2); +tA = S.Ref.of(k, top, l, 0); +t13 = P.With(S.Head, book2, h2, S.Head{1, tA}); +t0 = U32.or(U32.and(t1, 2147483647), top); +eT : {t0 == tA : U32} = Equal.trans(U32, t0, t9, tA, Equal.cong(U32, U32, z3 => U32.or(U32.and(S.Ref.of(k, 0, l, z3), 2147483647), top), new, 2147483648, en2), (%ref_or(k, top, l, 0) : {t9 == _ : U32}; %Rb.mask_raw(k, U32.min(l, 3), sk, Fi.min_shape(l)) : {t9 == U32.or(_, top) : U32}; {==})); +first2 = S.Head.ref(P.At(S.Head, book2, h2), 1); +t12 = P.With(S.Row, rows, top, S.Row{m, a, b, c3, first2}); +y = {S.Row{m, a, b, c3, first2} : S.Row}; +hx = {S.Head{1, tA} : S.Head}; -t15 = Ar.arr(S.Head, P.With(S.Head, book2, h2, hx)); %Equal.sym(U32, t0, tA, eT) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}}, S.Arena.made(S.World.put(S.World{t6, bm2, t8, t7, t10, t11, logged2, turn2, mark2, top, era, open2}, hash, _), t2, t3, mask, t4, n, g, U32.sub(left, 1), top, m, a, b, c3, _), m, k, l, a, b, c3>; %Equal.sym(Array<S.Head> & S.Head, Array.get(S.Head, t6, h2), (t6, P.At(S.Head, book2, h2)), P.get_is(S.Head, book2, h2)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}}, S.Arena.made(S.World.put.at(_, bm2, t8, t7, t10, t11, logged2, turn2, mark2, top, era, open2, h2, tA), t2, t3, mask, t4, n, g, U32.sub(left, 1), top, m, a, b, c3, tA), m, k, l, a, b, c3>; %Equal.sym(Array<S.Head>, Array.set(S.Head, t6, h2, hx), t15, P.set_is(S.Head, book2, h2, hx)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}}, (S.St{Array.set(S.Row, t2, top, y), U32.sub(left, 1), S.Stay{t3, mask, t4, n, g, 2147483648, S.World{_, bm2, t8, t7, t10, t11, logged2, turn2, mark2, U32.inc(top), era, open2}}}, tA), m, k, l, a, b, c3>; %Equal.sym(Array<S.Row>, Array.set(S.Row, t2, top, y), Ar.arr(S.Row, P.With(S.Row, rows, top, y)), P.set_is(S.Row, rows, top, y)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}}, (S.St{_, U32.sub(left, 1), S.Stay{t3, mask, t4, n, g, 2147483648, S.World{t15, bm2, t8, t7, t10, t11, logged2, turn2, mark2, U32.inc(top), era, open2}}}, tA), m, k, l, a, b, c3>; {\{ArenaOut: ok2 => gt => nz2 => ep => _ => Raw{ Con{Mg.Ent{top, m, a, b, c3}, w}, St.M{t12, heads, mask, weak, n, g, 2147483648, U32.sub(left, 1), St.World{t13, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, U32.inc(top), era, open2}}, tA, {==}, ok2, St.Later{Mg.Ext.more{Mg.Ent{top, m, a, b, c3}, w, Mg.Ext.same{{==}}, {==}}, St.kept(U32.is_zero(left), U32.is_zero(U32.sub(left, 1)), Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)), {==}, {==}, {==}}, (%Equal.sym(Bool, t5, True{}, hc2) : K.Yes(Bool.or(_, Bool.not(Mg.Ref.is_new(tA)))); {==}), got_gave(t5, Con{Mg.Ent{top, m, a, b, c3}, w}, St.M{t12, heads, mask, weak, n, g, 2147483648, U32.sub(left, 1), St.World{t13, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, U32.inc(top), era, open2}}, tA, m, k, l, a, b, c3, ek, el, gt, nz2), Grew.more{top, {==}, ep, (%Equal.sym(Bool, t5, True{}, hc2) : K.Yes(Bool.or(_, Bool.not(Mg.Ref.is_new(top)))); {==})}}; \{}} : @ao2: ArenaOut<c, w, rows, heads, mask, weak, n, g, left, book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2, h2, tA, m, a, b, c3, first2> -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}}, (St.st(St.M{t12, heads, mask, weak, n, g, 2147483648, U32.sub(left, 1), St.World{t13, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, U32.inc(top), era, open2}}), tA), m, k, l, a, b, c3>}(arena_ok(c, w, rows, heads, mask, weak, n, g, new, left, book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2, ok3, m, a, b, c3, k, l, ek, el, sk, op, FarOk{hc2, en2, po2}, ez2, nz, h2))); \{}} : @+fo2: FarOk<c, U32.or(a, U32.or(b, c3)), new> -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}}, S.Arena.made(S.World.put(S.World{t6, bm2, t8, t7, t10, t11, logged2, turn2, mark2, top, era, open2}, hash, U32.or(U32.and(t1, 2147483647), top)), t2, t3, mask, t4, n, g, U32.sub(left, 1), top, m, a, b, c3, U32.or(U32.and(t1, 2147483647), top)), m, k, l, a, b, c3>}(FarOk{hc, en3, po3}))), ez2 => near_new(c, w, rows, heads, mask, weak, n, g, new, left, St.World{book2, bm2, defs2, same2, seen2, log2, logged2, turn2, mark2, top, era, open2}, ok3, nz, m, a, b, c3, k, l, ek, el, sk, op, hash, en3)); \{}})))))); \{}} : @+v2: St.World -> @+ok3: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v2}> -> @+fo3: FarOk<c, U32.or(a, U32.or(b, c3)), new> -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v2}, S.Arena.at(S.World.top(St.wo(v2)), t2, t3, mask, t4, n, g, U32.sub(left, 1), hash, m, a, b, c3, t1), m, k, l, a, b, c3>}(v, ok, {\{Mk.Knows: +x2 => +e2 => {\{Far3: ex => en => po => FarOk{Equal.trans(Bool, t5, x2, True{}, Equal.sym(Bool, x2, t5, e2), ex), en, po}; \{}} : @f2: Far3<x2, U32.or(a, U32.or(b, c3)), new> -> FarOk<c, U32.or(a, U32.or(b, c3)), new>}(far_r(x2, U32.or(a, U32.or(b, c3)), new, (%Equal.sym(Bool, x2, t5, e2) : {new == Bool.pick(U32, _, 2147483648, 0) : U32}; nw_ok(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok)), hf, B.bits(U32.or(a, U32.or(b, c3))))); \{}} : @kn2: Mk.Knows<t5> -> FarOk<c, U32.or(a, U32.or(b, c3)), new>}(Mk.knows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok))), ez => raw_some(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, i, g2, ez))); \{}} : @q2: Ch.HitOk<t5, w, rows, t14, m, a, b, c3> -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.booked(S.Mk.book.hit(t14, St.wo(v)), t3, mask, t4, n, g, new, U32.sub(left, 1), hash, m, a, b, c3, t1), m, k, l, a, b, c3>}(Ch.from_ok(t5, w, rows, St.Mark(St.M{rows, heads, mask, weak, n, g, new, left, v}), St.ok_rows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok), first, m, a, b, c3, nf))

def parts_ok(-c: St.Ctx, -m: U32, -k: U32, ek: {U32.shrn(m, 27n) == k : U32}, -a: U32, -b: U32, -c3: U32,
  hn: K.Yes(Bool.or(St.Ctx.checks(c), Bool.not(Mg.is_new.of2(a, b, c3)))), hk: K.Yes(Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)))
) -> K.Yes(St.Parts.ok(St.Ctx.checks(c), m, a, b, c3)):
  -t1 = Bool.or(St.Ctx.checks(c), Bool.not(Mg.is_new.of2(a, b, c3)))
  %Equal.sym(U32, U32.shrn(m, 27n), k, ek) : K.Yes(Bool.and(t1, Bool.or(Bool.not(U32.is_eq(_, 24)), S.Ref.is_closed(b))))
  %Equal.sym(Bool, t1, True{}, hn) : K.Yes(Bool.and(_, Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b))))
  hk

# the number that S.Mk gives
def raw(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +q: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  hq: {S.Mask.keep(q) == q : U32}, fk: K.Yes(B.Fits(5n, k)), fl: K.Yes(B.Fits(24n, l)),
  +hn: K.Yes(Bool.or(St.Ctx.checks(c), Bool.not(Mg.is_new.of2(a, b, c3)))), +hk: K.Yes(Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)))
) -> Raw<c, w, m, S.Mk(St.st(m), k, q, a, b, c3, l), B.Mask.of(q, l, k), k, l, a, b, c3>:
  +t2 = S.Hash.of(U32.or(k, U32.shln(q, 5n)), a, b, c3)
  +t1 = B.Mask.of(q, l, k)
  {\{St.M: +rows => +heads => +mask => +weak => +n => +g => +new => +left => +v => (-t3 = S.Mk(St.st(St.M{rows, heads, mask, weak, n, g, new, left, v}), k, q, a, b, c3, l); \{Gr.Live: +w1 => e => +ok2 => (%e : Raw<c, _, St.M{rows, heads, mask, weak, n, g, new, left, v}, t3, t1, k, l, a, b, c3>; +sk = B.shape5(k, fk, B.bits(k)); {\{B.MaskIs: +ek => +el => _ => _ => {\{True: nz2 => _ => ef2 => (+dd = K.or.t(Bool.not(U32.is_zero(left))); Raw{ w1, St.M{rows, heads, mask, weak, n, g, new, 0, v}, S.RFL(), {==}, Gr.fewer(c, w1, rows, heads, mask, weak, n, g, new, left, v, ok2, 0, K.le.of_zero(U32.to_nat(left)), dd), St.Later{Mg.Ext.same{{==}}, St.Kept.none{{==}}, {==}, {==}, {==}}, {\{Mk.Knows: x => e2 => (%e2 : K.Yes(Bool.or(_, Bool.not(Mg.Ref.is_new(S.RFL())))); K.or.t(x)); \{}} : @kn2: Mk.Knows<St.Ctx.checks(c)> -> St.Older(c, S.RFL())}(Mk.knows(c, w1, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok2)), Gave.dead{{==}, {==}}, Grew.same{{==}}}); \{False: +nz2 => \{True: ef2 => raw_far(c, w1, rows, heads, mask, weak, n, g, new, left, v, ok2, nz2, t1, a, b, c3, k, l, ek, el, sk, parts_ok(c, t1, k, ek, a, b, c3, hn, hk), t2, ef2); \{False: ef2 => raw_near(c, w1, rows, heads, mask, weak, n, g, new, left, v, ok2, nz2, t1, a, b, c3, k, l, ek, el, sk, parts_ok(c, t1, k, ek, a, b, c3, hn, hk), t2); \{}}}; \{}}} : @z2: Bool -> @+nz2: {U32.is_zero(left) == z2 : Bool} -> @far2: Bool -> @ef2: {U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c3)), 2147483648)) == far2 : Bool} -> Raw<c, w1, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.go(Bool.pick(Nat, z2, 0n, Bool.pick(Nat, far2, 1n, 2n)), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), St.wo(v), t2, t1, a, b, c3, S.Ref.of(k, 0, l, new)), t1, k, l, a, b, c3>}(U32.is_zero(left), {==}, U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c3)), 2147483648)), {==}); \{}} : @mi2: B.MaskIs<t1, q, l, k> -> Raw<c, w1, St.M{rows, heads, mask, weak, n, g, new, left, v}, t3, t1, k, l, a, b, c3>}(B.mask_is(q, l, k, hq, B.shape24(l, fl, B.bits(l)), sk))); \{}}); \{}} : @m2: St.M -> @u2: Gr.Live<c, w, m2> -> Raw<c, w, m2, S.Mk(St.st(m2), k, q, a, b, c3, l), t1, k, l, a, b, c3>}(m, Gr.live(c, w, m, ok))
