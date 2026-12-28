import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/host.bend as Ho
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
import ./rows_base.bend as Rs

# A number that is made
# =====================
#
# What S.Mk gives, by the rows of the store alone: it knows nothing of terms.

# t is the number of the row m, a, b, c; or no step is left
type Gave<-w: Mg.Rows, -m2: St.M, -t: U32, -m: U32, -k: U32, -l: U32, -a: U32, -b: U32, -c: U32> is Data:
  Gave.dead{et: {t == S.RFL() : U32}, el: {U32.is_zero(St.M.left(m2)) == True{} : Bool}}
  Gave.yes{
    nz: {U32.is_zero(t) == False{} : Bool}, in: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, km: {S.Ref.kind(t) == k : U32}, lm: {S.Ref.loose(t) == U32.min(l, 3) : U32},
    nw: {St.New.ok(t, a, b, c) == True{} : Bool}}

# w has the row, or w2 has it as its one row more
type Grew<-k: Bool, -M: Nat, -w: Mg.Rows, -w2: Mg.Rows, -m: U32, -a: U32, -b: U32, -c: U32> is Data:
  Grew.same{e: {w2 == w : Mg.Rows}}
  Grew.more{
    i: U32, e: {w2 == Con{Mg.Ent{i, m, a, b, c}, w} : Mg.Rows}, ep: {i == St.Place(M, Mg.Ref.is_new(i), w) : U32},
    nk: {Bool.or(k, Bool.not(Mg.Ref.is_new(i))) == True{} : Bool}}

type Raw<-c: St.Ctx, -w: Mg.Rows, -m0: St.M, -r: S.St & U32, -m: U32, -k: U32, -l: U32, -a: U32, -b: U32, -c3: U32> is Data:
  Raw{
    -w2: Mg.Rows, m2: St.M, t: U32, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m0, w2, m2>, ol: St.Older(c, t),
    g: Gave<w2, m2, t, m, k, l, a, b, c3>, gr: Grew<St.Ctx.checks(c), St.Mark(m0), w, w2, m, a, b, c3>}

# The number of a new term
# ------------------------

def or3_bit(a: Bool, b: Bool, c: Bool) -> {Bool.or(Bool.or(Bool.or(a, False{}), b), c) == Bool.or(Bool.or(a, c), b) : Bool}:
  match a b c:
    case True{} _ _:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def or3_word(n: Nat, x: Word(n), y: Word(n), z: Word(n)) -> {Word.or(n, Word.or(n, Word.or(n, x, Word.zero(n)), y), z) == Word.or(n, Word.or(n, x, z), y) : Word(n)}:
  match n:
    case 0n:
      match x y z:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n+p:
      match x y z:
        case WCon{+a, +s} WCon{+b, +t} WCon{+c, +u}:
          %Equal.sym(Bool, Bool.or(Bool.or(Bool.or(a, False{}), b), c), Bool.or(Bool.or(a, c), b), or3_bit(a, b, c)) : {WCon{_, Word.or(p, Word.or(p, Word.or(p, s, Word.zero(p)), t), u)} == WCon{Bool.or(Bool.or(a, c), b), Word.or(p, Word.or(p, s, u), t)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), r => WCon{Bool.or(Bool.or(a, c), b), r}, Word.or(p, Word.or(p, Word.or(p, s, Word.zero(p)), t), u), Word.or(p, Word.or(p, s, u), t), or3_word(p, s, t, u))

def or3(x: U32, y: U32, z: U32) -> {U32.or(U32.or(U32.or(x, 0), y), z) == U32.or(U32.or(x, z), y) : U32}:
  match x y z:
    case U32{+a} U32{+b} U32{+c}:
      Equal.cong(Word(32n), U32, r => U32{r}, Word.or(32n, Word.or(32n, Word.or(32n, a, Word.zero(32n)), b), c), Word.or(32n, Word.or(32n, a, c), b), or3_word(32n, a, b, c))

# the number that S.Mk gives a new term is the one of S.Ref.of
def ref_or(k: U32, i: U32, l: U32, new: U32) -> {U32.or(S.Ref.of(k, 0, l, new), i) == S.Ref.of(k, i, l, new) : U32}:
  or3(U32.shln(k, 24n), U32.or(U32.shln(U32.min(l, 3), 29n), new), i)

# The term is there
# -----------------

def raw_some(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool},
  +i: U32, q: Ch.Got<St.Ctx.checks(c), w, i, m, a, b, c3>, ez: {U32.is_zero(i) == False{} : Bool}
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, (S.St{Ar.arr(S.Row, rows), U32.sub(left, 1), S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, St.wo(v)}}, i), m, k, l, a, b, c3>:
  match q:
    case Ch.Got.none{e}:
      Ar.no(Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, (S.St{Ar.arr(S.Row, rows), U32.sub(left, 1), S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, St.wo(v)}}, i), m, k, l, a, b, c3>, Equal.trans(Bool, False{}, U32.is_zero(i), True{}, Equal.sym(Bool, U32.is_zero(i), False{}, ez), e))
    case Ch.Got.some{nz2, in, km, lm, nw, ol}:
      Raw{
        w, St.M{rows, heads, mask, weak, n, g, new, U32.sub(left, 1), v}, i, {==}, Gr.fewer(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, U32.sub(left, 1), Mk.pred_le(left, nz), Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)),
        St.Later{Mg.Ext.same{{==}}, St.kept(U32.is_zero(left), U32.is_zero(U32.sub(left, 1)), Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)), {==}, {==}, {==}}, ol,
        Gave.yes{
          nz2, in, Equal.trans(U32, S.Ref.kind(i), U32.shrn(m, 27n), k, Equal.sym(U32, U32.shrn(m, 27n), S.Ref.kind(i), km), ek),
          (%el : {S.Ref.loose(i) == U32.min(_, 3) : U32}; lm), nw}, Grew.same{{==}}}

# A new term
# ----------

def or_not(b: Bool) -> {Bool.or(b, Bool.not(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the place of a row that is not 0
def q_nz(+q: Nat, h: {U32.is_zero(U.U(q)) == False{} : Bool}) -> {Bool.not(Nat.is_eq(q, 0n)) == True{} : Bool}:
  match q:
    case 0n:
      K.ft({Bool.not(Nat.is_eq(0n, 0n)) == True{} : Bool}, h)
    case 1n+_:
      {==}

def pz_of(x: Bool, +q: Nat, h: {U32.is_zero(U.U(q)) == False{} : Bool}) -> {Bool.or(x, Bool.not(Nat.is_eq(q, 0n))) == True{} : Bool}:
  %Equal.sym(Bool, Bool.not(Nat.is_eq(q, 0n)), True{}, q_nz(q, h)) : {Bool.or(x, _) == True{} : Bool}
  Mk.or_true(x)

def new_kn(
  -c: St.Ctx, +w: Mg.Rows, +n: U32, +new: U32, +v: St.World, +x: Bool, +e: {x == St.Ctx.checks(c) : Bool}, nw: {new == Bool.pick(U32, St.Ctx.checks(c), 2147483648, 0) : U32}, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool},
  +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32, ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool},
  -left: U32, +ea: {S.Ref.at(U32.or(n, new)) == U.U(St.PlaceN(U32.to_nat(St.World.mark(v)), Mg.Ref.is_new(U32.or(n, new)), w)) : U32}, +nz2: {U32.is_zero(S.Ref.at(U32.or(n, new))) == False{} : Bool},
  +ep: {n == U.U(St.PlaceN(U32.to_nat(St.World.mark(v)), Mg.Ref.is_new(U32.or(n, new)), w)) : U32}, +hp: {Nat.is_lt(St.PlaceN(U32.to_nat(St.World.mark(v)), Mg.Ref.is_new(U32.or(n, new)), w), P.Pow(d)) == True{} : Bool}
) -> Ch.Got<St.Ctx.checks(c), Con{Mg.Ent{U32.or(n, new), m, a, b, c3}, w}, S.Ref.of(k, n, l, new), m, a, b, c3>:
  +q = St.PlaceN(U32.to_nat(St.World.mark(v)), Mg.Ref.is_new(U32.or(n, new)), w)
  +ew = Equal.trans(U32, B.New(x), B.New(St.Ctx.checks(c)), new, Equal.cong(Bool, U32, z => B.New(z), x, St.Ctx.checks(c), e), Equal.sym(U32, new, B.New(St.Ctx.checks(c)), nw))
  +zq : {U32.is_zero(U.U(q)) == False{} : Bool} = (%ea : {U32.is_zero(_) == False{} : Bool}; nz2)
  %ew : Ch.Got<St.Ctx.checks(c), Con{Mg.Ent{U32.or(n, _), m, a, b, c3}, w}, S.Ref.of(k, n, l, _), m, a, b, c3>
  %Equal.sym(U32, n, U.U(q), ep) : Ch.Got<St.Ctx.checks(c), Con{Mg.Ent{U32.or(_, B.New(x)), m, a, b, c3}, w}, S.Ref.of(k, _, l, B.New(x)), m, a, b, c3>
  Fi.ref_new(St.Ctx.checks(c), Con{Mg.Ent{U32.or(U.U(q), B.New(x)), m, a, b, c3}, w}, d, hd, k, q, hp, l, x, m, a, b, c3, sk, pz_of(x, q, zq),
    Mg.In.here{w, {==}}, ek, el,
    Mk.and_l(Bool.or(x, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))), Bool.or(Bool.not(U32.is_eq(U32.shrn(m, 27n), 24)), S.Ref.is_closed(b)),
      (%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {St.Parts.ok(_, m, a, b, c3) == True{} : Bool}; op)),
    (%e : {Bool.or(_, Bool.not(x)) == True{} : Bool}; or_not(x)))

def nz_kn(
  -c: St.Ctx, +w: Mg.Rows, +n: U32, +new: U32, +v: St.World, +x: Bool, +e: {x == St.Ctx.checks(c) : Bool}, nw: {new == Bool.pick(U32, St.Ctx.checks(c), 2147483648, 0) : U32}, +d: Nat, +hd: {Nat.is_le(d, 24n) == True{} : Bool},
  +k: U32, +l: U32, +sk: B.Shape5<k>,
  +ea: {S.Ref.at(U32.or(n, new)) == U.U(St.PlaceN(U32.to_nat(St.World.mark(v)), Mg.Ref.is_new(U32.or(n, new)), w)) : U32}, +nz2: {U32.is_zero(S.Ref.at(U32.or(n, new))) == False{} : Bool},
  +ep: {n == U.U(St.PlaceN(U32.to_nat(St.World.mark(v)), Mg.Ref.is_new(U32.or(n, new)), w)) : U32}, +hp: {Nat.is_lt(St.PlaceN(U32.to_nat(St.World.mark(v)), Mg.Ref.is_new(U32.or(n, new)), w), P.Pow(d)) == True{} : Bool}
) -> {U32.is_zero(S.Ref.of(k, n, l, new)) == False{} : Bool}:
  +q = St.PlaceN(U32.to_nat(St.World.mark(v)), Mg.Ref.is_new(U32.or(n, new)), w)
  +ew = Equal.trans(U32, B.New(x), B.New(St.Ctx.checks(c)), new, Equal.cong(Bool, U32, z => B.New(z), x, St.Ctx.checks(c), e), Equal.sym(U32, new, B.New(St.Ctx.checks(c)), nw))
  +zq : {U32.is_zero(U.U(q)) == False{} : Bool} = (%ea : {U32.is_zero(_) == False{} : Bool}; nz2)
  %ew : {U32.is_zero(S.Ref.of(k, n, l, _)) == False{} : Bool}
  %Equal.sym(U32, n, U.U(q), ep) : {U32.is_zero(S.Ref.of(k, _, l, B.New(x))) == False{} : Bool}
  Fi.ref_nz(d, hd, k, q, hp, l, x, sk, pz_of(x, q, zq))

# the number of the new row, and that it is not 0
type NewGot<-c: St.Ctx, -w: Mg.Rows, -n: U32, -new: U32, -k: U32, -l: U32, -m: U32, -a: U32, -b: U32, -c3: U32> is Data:
  NewGot{
    g: Ch.Got<St.Ctx.checks(c), Con{Mg.Ent{U32.or(n, new), m, a, b, c3}, w}, S.Ref.of(k, n, l, new), m, a, b, c3>,
    nz: {U32.is_zero(S.Ref.of(k, n, l, new)) == False{} : Bool}}

def new_got(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, kn: Mk.Knows<St.Ctx.checks(c)>, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool},
  nx: Mk.Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w, n, new, left, St.Ctx.d(c), m, a, b, c3>
) -> NewGot<c, w, n, new, k, l, m, a, b, c3>:
  match ok kn nx:
    case St.Ok{no, x0, +d, St.Room{+hd, +eh}, fr, rk, en, ro, hs, ws, +nw, gb, mk, ml, wk} Mk.Knows{+x, +e} Mk.Next{ei, +ea, +nz2, +ep, nn, hb, hc, +hp, wb, wc, en2, ro2, md, nb}:
      +hp2 : {Nat.is_lt(St.PlaceN(U32.to_nat(St.World.mark(v)), Mg.Ref.is_new(U32.or(n, new)), w), P.Pow(d)) == True{} : Bool} = (%Equal.sym(Nat, d, St.Ctx.d(c), eh) : {Nat.is_lt(St.PlaceN(U32.to_nat(St.World.mark(v)), Mg.Ref.is_new(U32.or(n, new)), w), P.Pow(_)) == True{} : Bool}; hp)
      NewGot{
        new_kn(c, w, n, new, v, x, e, nw, d, hd, m, a, b, c3, k, l, ek, el, sk, op, left, ea, nz2, ep, hp2),
        nz_kn(c, w, n, new, v, x, e, nw, d, hd, k, l, sk, ea, nz2, ep, hp2)}

def ei_of(-k: Bool, -M: Nat, -w: Mg.Rows, -n: U32, -new: U32, -left: U32, -d: Nat, -m: U32, -a: U32, -b: U32, -c: U32, nx: Mk.Next<k, M, w, n, new, left, d, m, a, b, c>) -> {U32.or(n, new) == St.Place(M, Mg.Ref.is_new(U32.or(n, new)), w) : U32}:
  match nx:
    case Mk.Next{ei, ea, nz, ep, nn, hb, hc, hp, wb, wc, en, ro, md, nb}:
      ei

def nk_of(-k: Bool, kn: Mk.Knows<k>, -o: U32, nn: {Mg.Ref.is_new(o) == k : Bool}) -> {Bool.or(k, Bool.not(Mg.Ref.is_new(o))) == True{} : Bool}:
  match kn:
    case Mk.Knows{+x, e}:
      %Equal.sym(Bool, Mg.Ref.is_new(o), k, nn) : {Bool.or(k, Bool.not(_)) == True{} : Bool}
      %e : {Bool.or(_, Bool.not(_)) == True{} : Bool}
      or_not(x)

def nn_of(-k: Bool, -M: Nat, -w: Mg.Rows, -n: U32, -new: U32, -left: U32, -d: Nat, -m: U32, -a: U32, -b: U32, -c: U32, nx: Mk.Next<k, M, w, n, new, left, d, m, a, b, c>) -> {Mg.Ref.is_new(U32.or(n, new)) == k : Bool}:
  match nx:
    case Mk.Next{ei, ea, nz, ep, nn, hb, hc, hp, wb, wc, en, ro, md, nb}:
      nn

# a row of a check is one of them more
def nc_pos(+o: U32, -m: U32, -a: U32, -b: U32, -c3: U32, +w: Mg.Rows, -k: Bool, nn: {Mg.Ref.is_new(o) == k : Bool}, hc: {k == True{} : Bool}) -> {Nat.is_lt(0n, St.Nc(Con{Mg.Ent{o, m, a, b, c3}, w})) == True{} : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(o), True{}, Equal.trans(Bool, Mg.Ref.is_new(o), k, True{}, nn, hc)) : {Nat.is_lt(0n, Bool.pick(Nat, _, 1n+St.Nc(w), St.Nc(w))) == True{} : Bool}
  {==}

def grown_raw(
  -c: St.Ctx, -w: Mg.Rows, +m0: St.M, -w2: Mg.Rows, +m1: St.M, -r: S.St & U32, +t: U32, la: St.Later<w, m0, w2, m1>, q: Gr.Grown<c, w2, m1, r, t>,
  -m: U32, -k: U32, -l: U32, -a: U32, -b: U32, -c3: U32, ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, h: Ch.Got<St.Ctx.checks(c), w2, t, m, a, b, c3>, ez: {U32.is_zero(t) == False{} : Bool}, gr: Grew<St.Ctx.checks(c), St.Mark(m0), w, w2, m, a, b, c3>
) -> Raw<c, w, m0, r, m, k, l, a, b, c3>:
  match q h:
    case _ Ch.Got.none{e}:
      Ar.no(Raw<c, w, m0, r, m, k, l, a, b, c3>, Equal.trans(Bool, False{}, U32.is_zero(t), True{}, Equal.sym(Bool, U32.is_zero(t), False{}, ez), e))
    case Gr.Grown{+m2, e, ok, la2} Ch.Got.some{nz2, in, km, lm, nw, ol}:
      Raw{
        w2, m2, t, e, ok, Si.trans(w, m0, w2, m1, w2, m2, la, la2), ol,
        Gave.yes{
          nz2, in, Equal.trans(U32, S.Ref.kind(t), U32.shrn(m, 27n), k, Equal.sym(U32, U32.shrn(m, 27n), S.Ref.kind(t), km), ek),
          (%el : {S.Ref.loose(t) == U32.min(_, 3) : U32}; lm), nw}, gr}

def older_rfl(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>) -> St.Older(c, S.RFL()):
  match kn:
    case Mk.Knows{x, e}:
      %e : {Bool.or(_, Bool.not(Mg.Ref.is_new(S.RFL()))) == True{} : Bool}
      Mk.or_true(x)

def raw_row(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool},
  +h: U32, +first: U32, +nf: St.Num<St.Ctx.checks(c), w, first>, +nx: Mk.Next<St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w, n, new, left, St.Ctx.d(c), m, a, b, c3>, ng: NewGot<c, w, n, new, k, l, m, a, b, c3>
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.new(S.Found.miss{Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), first}, mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match ng:
    case NewGot{+gt, +nz3}:
      +t = S.Ref.of(k, n, l, new)
      +full = Bool.and(U32.is_eq(mask, S.Mask.small()), U32.is_eq(U32.and(n, 8191), 8191))
      +y = {S.Row{m, a, b, c3, first} : S.Row}
      +x = {S.Head{g, t} : S.Head}
      +o = U32.or(n, new)
      +w2 = {Con{Mg.Ent{o, m, a, b, c3}, w} : Mg.Rows}
      +nn = nn_of(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w, n, new, left, St.Ctx.d(c), m, a, b, c3, nx)
      +ok2 = Mk.row_ok(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, h, first, nf, m, a, b, c3, op, t, Fi.got_num(St.Ctx.checks(c), w2, t, m, a, b, c3, gt), nx)
      %Equal.sym(U32, U32.or(S.Ref.of(k, 0, l, new), n), t, ref_or(k, n, l, new)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(full, Array.set(S.Row, Ar.arr(S.Row, rows), n, y), Array.set(S.Head, Ar.arr(S.Head, heads), h, S.Head{g, _}), mask, Ar.arr(S.Weak, weak), U32.inc(n), g, new, U32.sub(left, 1), St.wo(v), _), m, k, l, a, b, c3>
      %Equal.sym(Array<S.Row>, Array.set(S.Row, Ar.arr(S.Row, rows), n, y), Ar.arr(S.Row, P.With(S.Row, rows, n, y)), P.set_is(S.Row, rows, n, y)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(full, _, Array.set(S.Head, Ar.arr(S.Head, heads), h, x), mask, Ar.arr(S.Weak, weak), U32.inc(n), g, new, U32.sub(left, 1), St.wo(v), t), m, k, l, a, b, c3>
      %Equal.sym(Array<S.Head>, Array.set(S.Head, Ar.arr(S.Head, heads), h, x), Ar.arr(S.Head, P.With(S.Head, heads, h, x)), P.set_is(S.Head, heads, h, x)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Finder.grow(full, Ar.arr(S.Row, P.With(S.Row, rows, n, y)), _, mask, Ar.arr(S.Weak, weak), U32.inc(n), g, new, U32.sub(left, 1), St.wo(v), t), m, k, l, a, b, c3>
      grown_raw(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, w2, St.M{P.With(S.Row, rows, n, S.Row{m, a, b, c3, first}), P.With(S.Head, heads, h, S.Head{g, t}), mask, weak, U32.inc(n), g, new, U32.sub(left, 1), v}, S.Finder.grow(full, Ar.arr(S.Row, P.With(S.Row, rows, n, y)), Ar.arr(S.Head, P.With(S.Head, heads, h, x)), mask, Ar.arr(S.Weak, weak), U32.inc(n), g, new, U32.sub(left, 1), St.wo(v), t), t,
        St.Later{Mg.Ext.more{Mg.Ent{o, m, a, b, c3}, w, Mg.Ext.same{{==}}, {==}}, St.kept(U32.is_zero(left), U32.is_zero(U32.sub(left, 1)), Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)), {==}, {==}, {==}},
        Gr.grow_ok(c, w2, P.With(S.Row, rows, n, y), P.With(S.Head, heads, h, x), mask, weak, U32.inc(n), g, new, U32.sub(left, 1), v, t, ok2, full, Mk.full_small(U32.is_eq(mask, S.Mask.small()), U32.is_eq(U32.and(n, 8191), 8191)),
          hc => nc_pos(o, m, a, b, c3, w, St.Ctx.checks(c), nn, hc)),
        m, k, l, a, b, c3, ek, el, gt, nz3, Grew.more{o, {==}, ei_of(St.Ctx.checks(c), U32.to_nat(St.World.mark(v)), w, n, new, left, St.Ctx.d(c), m, a, b, c3, nx), nk_of(St.Ctx.checks(c), Mk.knows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok), o, nn)})

def raw_pick(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, none: Bool, +i: U32, ez: {U32.is_zero(i) == none : Bool}, q: Ch.Got<St.Ctx.checks(c), w, i, m, a, b, c3>,
  +h: U32, +first: U32, nf: St.Num<St.Ctx.checks(c), w, first>
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.new(S.Mk.look.if(none, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), i, first), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match none:
    case False{}:
      raw_some(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, i, q, ez)
    case True{}:
      +nx = Mk.next_ok(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3)
      raw_row(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, h, first, nf, nx,
        new_got(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, Mk.knows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok), m, a, b, c3, k, l, ek, el, sk, op, nx))

def raw_found(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, -x: S.Hit, q: Ch.HitOk<St.Ctx.checks(c), w, rows, x, m, a, b, c3>,
  +h: U32, +first: U32, nf: St.Num<St.Ctx.checks(c), w, first>
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.new(S.Mk.look.hit(x, Ar.arr(S.Head, heads), first), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match q:
    case Ch.HitOk{+i, e, g2}:
      %Equal.sym(S.Hit, x, S.Hit{Ar.arr(S.Row, rows), i}, e) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.new(S.Mk.look.hit(_, Ar.arr(S.Head, heads), first), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
      raw_pick(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, U32.is_zero(i), i, {==}, g2, h, first, nf)

def heads_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Ar.All<S.Head, h => St.HeadOk<St.Ctx.checks(c), w, St.M.g(m), h>, St.M.heads(m)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      hs

def raw_near(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.near(Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), St.wo(v), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  +h = U32.and(hash, mask)
  +first = S.Head.ref(P.At(S.Head, heads, h), g)
  +nf = Ch.head_num(St.Ctx.checks(c), w, g, P.At(S.Head, heads, h), P.at_all(S.Head, z => St.HeadOk<St.Ctx.checks(c), w, g, z>, heads, h, heads_ok(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok)))
  %Equal.sym(Array<S.Head> & S.Head, Array.get(S.Head, Ar.arr(S.Head, heads), h), (Ar.arr(S.Head, heads), P.At(S.Head, heads, h)), P.get_is(S.Head, heads, h))
    : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.new(S.Mk.look.at(_, Ar.arr(S.Row, rows), g, m, a, b, c3), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), St.wo(v), h, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
  raw_found(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, S.Chain.from(Ar.arr(S.Row, rows), first, m, a, b, c3), Ch.from_ok(St.Ctx.checks(c), w, rows, St.Mark(St.M{rows, heads, mask, weak, n, g, new, left, v}), St.ok_rows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok), first, m, a, b, c3, nf), h, first, nf)

# The arena
# ---------

# a term that may go to the arena: a def is checked, and no part of it has bit 31
type FarOk<-c: St.Ctx, -z: U32, -new: U32> is Data:
  FarOk{hc: {St.Ctx.checks(c) == True{} : Bool}, en: {new == 2147483648 : U32}, po: {Mg.Ref.is_new(z) == False{} : Bool}}

type Far2<-x: Bool, -b: Bool> is Data:
  Far2{ex: {x == True{} : Bool}, eb: {b == False{} : Bool}}

def far_bits(x: Bool, b: Bool, h: {U32.is_gt(Bool.pick(U32, x, 2147483648, 0), B.W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b)) == True{} : Bool}) -> Far2<x, b>:
  match x b:
    case True{} False{}:
      Far2{{==}, {==}}
    case True{} True{}:
      K.ff(Far2<True{}, True{}>, h)
    case False{} True{}:
      K.ff(Far2<False{}, True{}>, h)
    case False{} False{}:
      K.ff(Far2<False{}, False{}>, h)

type Far3<-x: Bool, -z: U32, -new: U32> is Data:
  Far3{ex: {x == True{} : Bool}, en: {new == 2147483648 : U32}, po: {Mg.Ref.is_new(z) == False{} : Bool}}

def far_two(x: Bool, -z: U32, -new: U32, -b: Bool, nw: {new == Bool.pick(U32, x, 2147483648, 0) : U32}, nb: {Mg.Ref.is_new(z) == b : Bool}, f: Far2<x, b>) -> Far3<x, z, new>:
  match f:
    case Far2{+ex, eb}:
      Far3{ex, (%ex : {new == Bool.pick(U32, _, 2147483648, 0) : U32}; nw), Equal.trans(Bool, Mg.Ref.is_new(z), b, False{}, nb, eb)}

def far_r(+x: Bool, -z: U32, -new: U32, +nw: {new == Bool.pick(U32, x, 2147483648, 0) : U32}, hf: {U32.is_gt(new, U32.and(z, 2147483648)) == True{} : Bool}, r: B.Bits<z>) -> Far3<x, z, new>:
  match r:
    case B.Bits{+b0, +b1, +b2, +b3, +b4, +b5, +b6, +b7, +b8, +b9, +b10, +b11, +b12, +b13, +b14, +b15, +b16, +b17, +b18, +b19, +b20, +b21, +b22, +b23, +b24, +b25, +b26, +b27, +b28, +b29, +b30, +b31, +e}:
      %Equal.sym(U32, z, B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), e) : Far3<x, _, new>
      +h0 : {U32.is_gt(new, U32.and(B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), 2147483648)) == True{} : Bool} = (%e : {U32.is_gt(new, U32.and(_, 2147483648)) == True{} : Bool}; hf)
      +h1 : {U32.is_gt(Bool.pick(U32, x, 2147483648, 0), B.W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b31)) == True{} : Bool} = (%nw : {U32.is_gt(_, B.W(False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, b31)) == True{} : Bool}; %B.new_w(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31) : {U32.is_gt(new, _) == True{} : Bool}; h0)
      far_two(x, B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31), new, b31, nw, B.is_top(B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31)), far_bits(x, b31, h1))

def far_conv(-c: St.Ctx, -x: Bool, e: {x == St.Ctx.checks(c) : Bool}, -z: U32, -new: U32, f: Far3<x, z, new>) -> FarOk<c, z, new>:
  match f:
    case Far3{ex, en, po}:
      FarOk{Equal.trans(Bool, St.Ctx.checks(c), x, True{}, Equal.sym(Bool, x, St.Ctx.checks(c), e), ex), en, po}

def far_ok(-c: St.Ctx, kn: Mk.Knows<St.Ctx.checks(c)>, +z: U32, -new: U32, nw: {new == Bool.pick(U32, St.Ctx.checks(c), 2147483648, 0) : U32}, hf: {U32.is_gt(new, U32.and(z, 2147483648)) == True{} : Bool}) -> FarOk<c, z, new>:
  match kn:
    case Mk.Knows{+x, +e}:
      far_conv(c, x, e, z, new, far_r(x, z, new, (%Equal.sym(Bool, x, St.Ctx.checks(c), e) : {new == Bool.pick(U32, _, 2147483648, 0) : U32}; nw), hf, B.bits(z)))

def nw_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> {St.M.new(m) == Bool.pick(U32, St.Ctx.checks(c), 2147483648, 0) : U32}:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      nw

def lt_nat(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {St.Lt(a, b) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Q.cmp.to(32n, x, y) : {Cmp.is_lt(_) == True{} : Bool}
      h

def ref_if(b: Bool, -r: U32, h: {Mg.Ref.is_new(r) == False{} : Bool}) -> {Mg.Ref.is_new(Bool.pick(U32, b, r, 0)) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

# the chain of the book goes on to a term of the book or of its arena
def head_old(x: S.Head, h: {Mg.Ref.is_new(St.Head.r(x)) == False{} : Bool}) -> {Mg.Ref.is_new(S.Head.ref(x, 1)) == False{} : Bool}:
  match x:
    case S.Head{+g2, +r}:
      ref_if(U32.is_eq(1, g2), r, h)

def refis_old(-t: U32, -k: U32, -i: U32, -l: U32, r: B.RefIs<t, k, i, l, False{}>) -> {Mg.Ref.is_new(t) == False{} : Bool}:
  match r:
    case B.RefIs{ek, ea, el, en}:
      en

def facts_world(-ds: List<&2, Bk.Def>, -x: St.World, -x2: St.World, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}, f: St.Facts<ds, x>) -> St.Facts<ds, x2>:
  match f:
    case St.Facts.off{e}:
      St.Facts.off{(%Equal.sym(Bool, St.World.open(x2), St.World.open(x), eo) : {Bool.or(_, U32.is_zero(St.World.era(x2))) == True{} : Bool}; %Equal.sym(U32, St.World.era(x2), St.World.era(x), ee) : {Bool.or(St.World.open(x), U32.is_zero(_)) == True{} : Bool}; e)}
    case St.Facts.on{e}:
      St.Facts.on{e}

def sames_world(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, -x: St.World, -x2: St.World,
  es: {St.World.same(x2) == St.World.same(x) : Ar.Tree<S.Same>}, eo: {St.World.open(x2) == St.World.open(x) : Bool}, ee: {St.World.era(x2) == St.World.era(x) : U32}, p: St.Sames<N, ds, w, g, m, x>
) -> St.Sames<N, ds, w, g, m, x2>:
  match p:
    case St.Sames{+xs, +ys, e, sx, sy, near, far, fo}:
      St.Sames{xs, ys, Equal.trans(Ar.Tree<S.Same>, St.World.same(x2), St.World.same(x), Ar.Node{xs, ys}, es, e), sx, sy, near, far, facts_world(ds, x, x2, eo, ee, fo)}

# the state after a term goes to the arena: its row at the place top, and the book has it at the head of the chain h
type ArenaOut<-c: St.Ctx, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -heads: Ar.Tree<S.Head>, -mask: U32, -weak: Ar.Tree<S.Weak>, -n: U32, -g: U32, -left: U32, -book: Ar.Tree<S.Head>, -bm: U32, -defs: Ar.Tree<S.Def>, -same: Ar.Tree<S.Same>, -seen: Ar.Tree<U32>, -log: Ar.Tree<U32>, -logged: U32, -turn: U32, -mark: U32, -top: U32, -era: U32, -open: Bool, -h: U32, -t: U32, -m: U32, -a: U32, -b: U32, -c3: U32, -first: U32> is Data:
  ArenaOut{
    ok: St.Ok<c, Con{Mg.Ent{top, m, a, b, c3}, w}, St.M{P.With(S.Row, rows, top, S.Row{m, a, b, c3, first}), heads, mask, weak, n, g, 2147483648, U32.sub(left, 1),
      St.World{P.With(S.Head, book, h, S.Head{1, t}), bm, defs, same, seen, log, logged, turn, mark, U32.inc(top), era, open}}>,
    gt: Ch.Got<St.Ctx.checks(c), Con{Mg.Ent{top, m, a, b, c3}, w}, t, m, a, b, c3>,
    nz: {U32.is_zero(t) == False{} : Bool}, ep: {top == St.Place(U32.to_nat(mark), Mg.Ref.is_new(top), w) : U32}, nt: {Mg.Ref.is_new(top) == False{} : Bool}}

def arena_ok(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +top: U32, +era: U32, +open: Bool,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}>,
  +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32, ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool},
  fo: FarOk<c, U32.or(a, U32.or(b, c3)), new>, lt: {U32.is_lt(top, mark) == True{} : Bool}, +nz: {U32.is_zero(left) == False{} : Bool}, +h: U32
) -> ArenaOut<c, w, rows, heads, mask, weak, n, g, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, h, S.Ref.of(k, top, l, 0), m, a, b, c3, S.Head.ref(P.At(S.Head, book, h), 1)>:
  match ok fo:
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _} FarOk{hc, _, _}:
      Ar.no(ArenaOut<c, w, rows, heads, mask, weak, n, g, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, h, S.Ref.of(k, top, l, 0), m, a, b, c3, S.Head.ref(P.At(S.Head, book, h), 1)>,
        Equal.trans(Bool, False{}, St.Ctx.checks(c), True{}, Equal.sym(Bool, St.Ctx.checks(c), False{}, e), hc))
    case St.Ok{no, +x0, +d, St.Room{+hd, +eh}, +fr, +rk, +en, +ro, +hs, +ws, nw, +gb, +mk, St.Based.check{+e, fr3, +et, +tm, +b0, +ob, +dn, +fd, +fn, +ln, +de}, St.WorldOk{+hb, +dn2, +fd2, +fn2, +ln2, +de2, +sa, +so}} FarOk{+hc, en0, +po}:
      +M0 = U32.to_nat(mark)
      +q : Nat = 1n+St.Nb(w)
      +roT : {Nat.is_le(Nat.add(Nat.add(St.Nc(w), M0), U32.to_nat(left)), P.Pow(d)) == True{} : Bool} = (%hc : {Nat.is_le(Nat.add(St.Next(_, M0, w), U32.to_nat(left)), P.Pow(d)) == True{} : Bool}; ro)
      +hc2 = Mk.room_lt(Nat.add(St.Nc(w), M0), left, P.Pow(d), nz, roT)
      +hq = Fi.le_lt(q, M0, P.Pow(d), tm, Fi.le_lt(M0, Nat.add(St.Nc(w), M0), P.Pow(d), R.le_add(St.Nc(w), M0), hc2))
      +fq = P.fits_below(q, P.Pow(d), hq, Kp.pow_fits(d, hd))
      +sh = B.shape24(U.U(q), Kp.place_fits(d, hd, q, hq), B.bits(U.U(q)))
      +etq : {top == U.U(q) : U32} = et
      +ltq : {Nat.is_lt(q, M0) == True{} : Bool} = (%Ix.to.from(q, fq) : {Nat.is_lt(_, M0) == True{} : Bool}; lt_nat(U.U(q), mark, (%etq : {U32.is_lt(_, mark) == True{} : Bool}; lt)))
      %Equal.sym(U32, top, U.U(q), etq) : ArenaOut<c, w, rows, heads, mask, weak, n, g, left, book, bm, defs, same, seen, log, logged, turn, mark, _, era, open, h, S.Ref.of(k, _, l, 0), m, a, b, c3, S.Head.ref(P.At(S.Head, book, h), 1)>
      +nt0 = Rb.new_b(U.U(q), sh)
      +at0 = Rb.at_b(U.U(q), sh)
      +tA = S.Ref.of(k, U.U(q), l, 0)
      +e1 = {Mg.Ent{U.U(q), m, a, b, c3} : Mg.Ent}
      +w2 = {Con{Mg.Ent{U.U(q), m, a, b, c3}, w} : Mg.Rows}
      +first = S.Head.ref(P.At(S.Head, book, h), 1)
      +y = {S.Row{m, a, b, c3, first} : S.Row}
      +x = {Mg.Ext.more{e1, w, Mg.Ext.same{{==}}, {==}} : Mg.Ext<w, Con{Mg.Ent{U.U(q), m, a, b, c3}, w}>}
      +hf = Kp.pow_fits(d, hd)
      +nf = Ch.head_num(St.Ctx.checks(c), w, 1, P.At(S.Head, book, h), P.at_all(S.Head, z => St.HeadOk<St.Ctx.checks(c), w, 1, z>, book, h, hb))
      +fo2 = P.at_all(S.Head, z => {Mg.Ref.is_new(S.Head.ref(z, 1)) == False{} : Bool}, book, h, ob)
      +gt = Fi.ref_new(St.Ctx.checks(c), w2, d, hd, k, q, hq, l, False{}, m, a, b, c3, sk, {==},
        (%Equal.sym(U32, U32.or(U.U(q), 0), U.U(q), Rb.or_zero(U.U(q))) : Mg.In<w2, Mg.Ent{_, m, a, b, c3}>; Mg.In.here{w, {==}}), ek, el,
        (%Equal.sym(Bool, Mg.Ref.is_new(U32.or(a, U32.or(b, c3))), False{}, po) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}; {==}),
        (%Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {Bool.or(_, Bool.not(False{})) == True{} : Bool}; {==}))
      +v1 = {St.World{book, bm, defs, same, seen, log, logged, turn, mark, U.U(q), era, open} : St.World}
      +v2 = {St.World{P.With(S.Head, book, h, S.Head{1, tA}), bm, defs, same, seen, log, logged, turn, mark, U32.inc(U.U(q)), era, open} : St.World}
      +m1 = {St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}} : St.M}
      +m2 = {St.M{P.With(S.Row, rows, U.U(q), y), heads, mask, weak, n, g, 2147483648, U32.sub(left, 1), v2} : St.M}
      +dd = Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)
      +rkw = St.rows_ok(St.Ctx.checks(c), M0, w, rows, rk)
      ArenaOut{
        St.Ok{
          no, Mg.Ext.more{e1, w, x0, {==}}, d, St.Room{hd, eh}, P.with_full(S.Row, d, rows, U.U(q), y, fr),
          St.Rows.Held{w2, {==}, St.Row.Ok{U.U(q), m, a, b, c3, first, {==},
            (%Equal.sym(Bool, Mg.Ref.is_new(U.U(q)), False{}, nt0) : {U.U(q) == St.Place(M0, _, w) : U32}; {==}),
            (%Equal.sym(Bool, Mg.Ref.is_new(U.U(q)), False{}, nt0) : {S.Ref.at(U.U(q)) == U.U(St.PlaceN(M0, _, w)) : U32}; at0),
            (%Equal.sym(U32, S.Ref.at(U.U(q)), U.U(q), at0) : {U32.is_zero(_) == False{} : Bool}; Ix.succ.zero(St.Nb(w), fq)),
            (%Equal.sym(Bool, Mg.Ref.is_new(U.U(q)), False{}, nt0) : {P.At(S.Row, P.With(S.Row, rows, U.U(q), y), U.U(St.PlaceN(M0, _, w))) == y : S.Row}; P.with_same(S.Row, rows, U.U(q), y)),
            op,
            (%Equal.sym(Bool, Mg.Ref.is_new(U.U(q)), False{}, nt0) : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c3, first)))))) == True{} : Bool};
             %Equal.sym(Bool, Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c3, first)))), False{}, Mk.old4(a, b, c3, first, po, fo2)) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}; {==}),
            Kp.num_up(St.Ctx.checks(c), w, w2, x, first, nf),
            Kp.rows_up(St.Ctx.checks(c), M0, w, w, w2, x, P.With(S.Row, rows, U.U(q), y),
              R.write_ok(St.Ctx.checks(c), M0, w, w, rows, d, fr, hf, K.lt.pred(St.Nb(w), P.Pow(d), hq), K.lt.weak(Nat.add(St.Nc(w), M0), P.Pow(d), hc2), q, hq, y, rkw,
                R.Write.new{R.lt_self(St.Nb(w)), (%Equal.sym(Bool, Nat.is_lt(q, M0), True{}, ltq) : {Bool.or(_, Nat.is_le(Nat.add(St.Nc(w), M0), q)) == True{} : Bool}; {==})}))}},
          (%Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {n == U.U(St.Next(_, M0, w2)) : U32};
           %Equal.sym(Bool, Mg.Ref.is_new(U.U(q)), False{}, nt0) : {n == U.U(Nat.add(Bool.pick(Nat, _, 1n+St.Nc(w), St.Nc(w)), M0)) : U32};
           %hc : {n == U.U(St.Next(_, M0, w)) : U32}; en),
          (%Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {Nat.is_le(Nat.add(St.Next(_, M0, w2), U32.to_nat(U32.sub(left, 1))), P.Pow(d)) == True{} : Bool};
           %Equal.sym(Bool, Mg.Ref.is_new(U.U(q)), False{}, nt0) : {Nat.is_le(Nat.add(Nat.add(Bool.pick(Nat, _, 1n+St.Nc(w), St.Nc(w)), M0), U32.to_nat(U32.sub(left, 1))), P.Pow(d)) == True{} : Bool};
           Gr.ro_less(Nat.add(St.Nc(w), M0), U32.to_nat(left), U32.to_nat(U32.sub(left, 1)), P.Pow(d), roT, Mk.pred_le(left, nz))),
          Kp.heads_up(St.Ctx.checks(c), w, w2, x, g, g, Kp.Stamp.same{{==}}, heads, hs),
          Kp.weaks_up(St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, g, g, Kp.Stamp.same{{==}}, m1, m2, dd, weak, ws),
          (%Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {2147483648 == Bool.pick(U32, _, 2147483648, 0) : U32}; {==}),
          Gr.small_same(m1, m2, {==}, {==}, gb), mk,
          St.Based.check{e, (%eh : P.Full(S.Row, _, P.With(S.Row, rows, U.U(q), y)); P.with_full(S.Row, d, rows, U.U(q), y, fr)),
            (%Equal.sym(Bool, Mg.Ref.is_new(U.U(q)), False{}, nt0) : {U32.inc(U.U(q)) == U.U(1n+Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w))) : U32}; {==}),
            (%Equal.sym(Bool, Mg.Ref.is_new(U.U(q)), False{}, nt0) : {Nat.is_le(1n+Bool.pick(Nat, _, St.Nb(w), 1n+St.Nb(w)), M0) == True{} : Bool}; K.lt.le(q, M0, ltq)),
            b0, P.with_all(S.Head, z => {Mg.Ref.is_new(S.Head.ref(z, 1)) == False{} : Bool}, book, h, S.Head{1, tA}, ob, refis_old(tA, k, U.U(q), U32.min(l, 3), B.ref_raw(k, U.U(q), U32.min(l, 3), False{}, sk, sh, Fi.min_shape(l)))),
            dn, fd, fn, ln, de},
          St.WorldOk{
            P.with_all(S.Head, z => St.HeadOk<St.Ctx.checks(c), w2, 1, z>, book, h, S.Head{1, tA}, Kp.heads_up(St.Ctx.checks(c), w, w2, x, 1, 1, Kp.Stamp.same{{==}}, book, hb), St.HeadOk.now{tA, {==}, Fi.got_num(St.Ctx.checks(c), w2, tA, m, a, b, c3, gt)}),
            dn2, fd2, fn2, ln2, Kp.defs_up(St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, defs, P.Pow(dn2), de2),
            sames_world(St.Ctx.N(c), St.Ctx.ds(c), w2, g, m2, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, v2, {==}, {==}, {==},
              Kp.sames_up(St.Ctx.N(c), St.Ctx.ds(c), w, w2, x, g, g, Kp.Stamp.same{{==}}, m1, m2, dd, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, sa)),
            so}},
        gt, Fi.ref_nz(d, hd, k, q, hq, l, False{}, sk, {==}), (%Equal.sym(Bool, Mg.Ref.is_new(U.U(q)), False{}, nt0) : {U.U(q) == St.Place(M0, _, w) : U32}; {==}), nt0}

def got_gave(-k: Bool, -w2: Mg.Rows, -m2: St.M, -t: U32, -m: U32, -kk: U32, -l: U32, -a: U32, -b: U32, -c3: U32, ek: {U32.shrn(m, 27n) == kk : U32}, el: {S.Mask.loose(m) == l : U32}, h: Ch.Got<k, w2, t, m, a, b, c3>, ez: {U32.is_zero(t) == False{} : Bool}) -> Gave<w2, m2, t, m, kk, l, a, b, c3>:
  match h:
    case Ch.Got.none{e}:
      Ar.no(Gave<w2, m2, t, m, kk, l, a, b, c3>, Equal.trans(Bool, False{}, U32.is_zero(t), True{}, Equal.sym(Bool, U32.is_zero(t), False{}, ez), e))
    case Ch.Got.some{nz2, in, km, lm, nw, ol}:
      Gave.yes{nz2, in, Equal.trans(U32, S.Ref.kind(t), U32.shrn(m, 27n), kk, Equal.sym(U32, U32.shrn(m, 27n), S.Ref.kind(t), km), ek), (%el : {S.Ref.loose(t) == U32.min(_, 3) : U32}; lm), nw}

def arena_raw(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, -new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +top: U32, +era: U32, +open: Bool,
  +h: U32, +t: U32, +m: U32, +a: U32, +b: U32, +c3: U32, +first: U32, -k: U32, -l: U32, ek: {U32.shrn(m, 27n) == k : U32}, el: {S.Mask.loose(m) == l : U32}, +nz: {U32.is_zero(left) == False{} : Bool},
  +hc: {St.Ctx.checks(c) == True{} : Bool},
  ao: ArenaOut<c, w, rows, heads, mask, weak, n, g, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, h, t, m, a, b, c3, first>
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, (St.st(St.M{P.With(S.Row, rows, top, S.Row{m, a, b, c3, first}), heads, mask, weak, n, g, 2147483648, U32.sub(left, 1), St.World{P.With(S.Head, book, h, S.Head{1, t}), bm, defs, same, seen, log, logged, turn, mark, U32.inc(top), era, open}}), t), m, k, l, a, b, c3>:
  match ao:
    case ArenaOut{ok2, +gt, nz2, ep, nt}:
      Raw{
        Con{Mg.Ent{top, m, a, b, c3}, w}, St.M{P.With(S.Row, rows, top, S.Row{m, a, b, c3, first}), heads, mask, weak, n, g, 2147483648, U32.sub(left, 1), St.World{P.With(S.Head, book, h, S.Head{1, t}), bm, defs, same, seen, log, logged, turn, mark, U32.inc(top), era, open}}, t, {==}, ok2,
        St.Later{Mg.Ext.more{Mg.Ent{top, m, a, b, c3}, w, Mg.Ext.same{{==}}, {==}},
          St.kept(U32.is_zero(left), U32.is_zero(U32.sub(left, 1)), Mk.dead_nz(left, U32.is_zero(U32.sub(left, 1)), nz)), {==}, {==}, {==}},
        (%Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {Bool.or(_, Bool.not(Mg.Ref.is_new(t))) == True{} : Bool}; {==}),
        got_gave(St.Ctx.checks(c), Con{Mg.Ent{top, m, a, b, c3}, w}, St.M{P.With(S.Row, rows, top, S.Row{m, a, b, c3, first}), heads, mask, weak, n, g, 2147483648, U32.sub(left, 1), St.World{P.With(S.Head, book, h, S.Head{1, t}), bm, defs, same, seen, log, logged, turn, mark, U32.inc(top), era, open}}, t, m, k, l, a, b, c3, ek, el, gt, nz2),
        Grew.more{top, {==}, ep, (%Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {Bool.or(_, Bool.not(Mg.Ref.is_new(top))) == True{} : Bool}; {==})}}

def arena_made(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +top: U32, +era: U32, +open: Bool,
  ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}>,
  +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32, +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool},
  +fo: FarOk<c, U32.or(a, U32.or(b, c3)), new>, lt: {U32.is_lt(top, mark) == True{} : Bool}, +nz: {U32.is_zero(left) == False{} : Bool}, +hash: U32
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}},
  S.Arena.made(S.World.put(S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, top, era, open}, hash, U32.or(U32.and(S.Ref.of(k, 0, l, new), 2147483647), top)),
    Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, U32.sub(left, 1), top, m, a, b, c3, U32.or(U32.and(S.Ref.of(k, 0, l, new), 2147483647), top)), m, k, l, a, b, c3>:
  match fo:
    case FarOk{+hc, +en, +po}:
      +h = U32.and(hash, bm)
      +tA = S.Ref.of(k, top, l, 0)
      +t0 = U32.or(U32.and(S.Ref.of(k, 0, l, new), 2147483647), top)
      +eT : {t0 == tA : U32} = Equal.trans(U32, t0, U32.or(U32.and(S.Ref.of(k, 0, l, 2147483648), 2147483647), top), tA,
        Equal.cong(U32, U32, z => U32.or(U32.and(S.Ref.of(k, 0, l, z), 2147483647), top), new, 2147483648, en),
        Equal.trans(U32, U32.or(U32.and(S.Ref.of(k, 0, l, 2147483648), 2147483647), top), U32.or(S.Ref.of(k, 0, l, 0), top), tA,
          Equal.cong(U32, U32, z => U32.or(z, top), U32.and(S.Ref.of(k, 0, l, 2147483648), 2147483647), S.Ref.of(k, 0, l, 0), Rb.mask_raw(k, U32.min(l, 3), sk, Fi.min_shape(l))),
          ref_or(k, top, l, 0)))
      +first = S.Head.ref(P.At(S.Head, book, h), 1)
      +y = {S.Row{m, a, b, c3, first} : S.Row}
      +hx = {S.Head{1, tA} : S.Head}
      %Equal.sym(U32, t0, tA, eT) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}},
        S.Arena.made(S.World.put(S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, top, era, open}, hash, _),
          Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, U32.sub(left, 1), top, m, a, b, c3, _), m, k, l, a, b, c3>
      %Equal.sym(Array<S.Head> & S.Head, Array.get(S.Head, Ar.arr(S.Head, book), h), (Ar.arr(S.Head, book), P.At(S.Head, book, h)), P.get_is(S.Head, book, h)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}},
        S.Arena.made(S.World.put.at(_, bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, top, era, open, h, tA),
          Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, U32.sub(left, 1), top, m, a, b, c3, tA), m, k, l, a, b, c3>
      %Equal.sym(Array<S.Head>, Array.set(S.Head, Ar.arr(S.Head, book), h, hx), Ar.arr(S.Head, P.With(S.Head, book, h, hx)), P.set_is(S.Head, book, h, hx)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}},
        (S.St{Array.set(S.Row, Ar.arr(S.Row, rows), top, y), U32.sub(left, 1), S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, 2147483648, S.World{_, bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, U32.inc(top), era, open}}}, tA), m, k, l, a, b, c3>
      %Equal.sym(Array<S.Row>, Array.set(S.Row, Ar.arr(S.Row, rows), top, y), Ar.arr(S.Row, P.With(S.Row, rows, top, y)), P.set_is(S.Row, rows, top, y)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}},
        (S.St{_, U32.sub(left, 1), S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, 2147483648, S.World{Ar.arr(S.Head, P.With(S.Head, book, h, hx)), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, U32.inc(top), era, open}}}, tA), m, k, l, a, b, c3>
      arena_raw(c, w, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, h, tA, m, a, b, c3, first, k, l, ek, el, nz, hc,
        arena_ok(c, w, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, ok, m, a, b, c3, k, l, ek, el, sk, op, FarOk{hc, en, po}, lt, nz, h))

def near_new(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32, en: {new == 2147483648 : U32}
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.near(Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, 2147483648, U32.sub(left, 1), St.wo(v), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  %en : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.near(Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, _, U32.sub(left, 1), St.wo(v), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
  raw_near(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash)

def arena_flt(
  z2: Bool, -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +top: U32, +era: U32, +open: Bool,
  +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}>,
  +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32, +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool},
  +fo: FarOk<c, U32.or(a, U32.or(b, c3)), new>, +en: {new == 2147483648 : U32}, lt: {U32.is_lt(top, mark) == True{} : Bool}, +nz: {U32.is_zero(left) == False{} : Bool}, +hash: U32
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}},
  S.Arena.if(z2, top, S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, top, era, open},
    Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match z2:
    case True{}:
      near_new(c, w, rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash, en)
    case False{}:
      arena_made(c, w, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, ok, m, a, b, c3, k, l, ek, el, sk, op, fo, lt, nz, hash)

# the next row of the arena is not 0
def top_nz(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, hc: {St.Ctx.checks(c) == True{} : Bool}, +nz: {U32.is_zero(St.M.left(m)) == False{} : Bool}) -> {U32.is_zero(St.World.top(St.M.w(m))) == False{} : Bool}:
  match ok:
    case St.Ok{_, _, _, _, _, _, _, _, _, _, _, _, _, St.Based.read{e, _, _, _, _, _, _, _, _, _}, _}:
      Ar.no({U32.is_zero(St.World.top(St.M.w(m))) == False{} : Bool}, Equal.trans(Bool, False{}, St.Ctx.checks(c), True{}, Equal.sym(Bool, St.Ctx.checks(c), False{}, e), hc))
    case St.Ok{no, x0, +d, St.Room{+hd, eh}, fr, St.Rows.Held{+u, +eu, rk}, en, ro, hs, ws, nw, gb, mk, St.Based.check{e, fr3, et, tm, b0, ob, dn, fd, fn, ln, de}, wk}:
      +M0 = St.Mark(m)
      +roT : {Nat.is_le(Nat.add(Nat.add(St.Nc(u), M0), U32.to_nat(St.M.left(m))), P.Pow(d)) == True{} : Bool} = (%hc : {Nat.is_le(Nat.add(St.Next(_, M0, u), U32.to_nat(St.M.left(m))), P.Pow(d)) == True{} : Bool}; %Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(Nat.add(St.Next(St.Ctx.checks(c), M0, _), U32.to_nat(St.M.left(m))), P.Pow(d)) == True{} : Bool}; ro)
      +tmu : {Nat.is_le(1n+St.Nb(u), M0) == True{} : Bool} = (%Equal.sym(Mg.Rows, u, w, eu) : {Nat.is_le(1n+St.Nb(_), M0) == True{} : Bool}; tm)
      +hq = Fi.le_lt(1n+St.Nb(u), M0, P.Pow(d), tmu, Fi.le_lt(M0, Nat.add(St.Nc(u), M0), P.Pow(d), R.le_add(St.Nc(u), M0), Mk.room_lt(Nat.add(St.Nc(u), M0), St.M.left(m), P.Pow(d), nz, roT)))
      %Equal.sym(U32, St.World.top(St.M.w(m)), U.U(1n+St.Nb(u)), (%Equal.sym(Mg.Rows, u, w, eu) : {St.World.top(St.M.w(m)) == U.U(1n+St.Nb(_)) : U32}; et)) : {U32.is_zero(_) == False{} : Bool}
      Ix.succ.zero(St.Nb(u), P.fits_below(1n+St.Nb(u), P.Pow(d), hq, Kp.pow_fits(d, hd)))

def arena_lt(
  z: Bool, -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32,
  +book: Ar.Tree<S.Head>, +bm: U32, +defs: Ar.Tree<S.Def>, +same: Ar.Tree<S.Same>, +seen: Ar.Tree<U32>, +log: Ar.Tree<U32>, +logged: U32, +turn: U32, +mark: U32, +top: U32, +era: U32, +open: Bool,
  +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}>,
  +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32, +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool},
  +fo: FarOk<c, U32.or(a, U32.or(b, c3)), new>, +hc: {St.Ctx.checks(c) == True{} : Bool}, +en: {new == 2147483648 : U32}, ez: {U32.is_lt(top, mark) == z : Bool}, +nz: {U32.is_zero(left) == False{} : Bool}, +hash: U32
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}},
  S.Arena.at((S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, top, era, open}, Bool.pick(U32, z, top, 0)),
    Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match z:
    case False{}:
      near_new(c, w, rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash, en)
    case True{}:
      %Equal.sym(Bool, U32.is_zero(top), False{}, top_nz(c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}, ok, hc, nz)) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}},
        S.Arena.if(Bool.or(_, S.Ref.is(S.Ref.of(k, 0, l, new), S.K.FLT())), top, S.World{Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, top, era, open},
          Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
      arena_flt(S.Ref.is(S.Ref.of(k, 0, l, new), S.K.FLT()), c, w, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, ok, m, a, b, c3, k, l, ek, el, sk, op, fo, en, ez, nz, hash)

# a term whose parts are of the book or of its arena, and that the book has not: it goes to the arena, if there is room
def raw_arena(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32, fo: FarOk<c, U32.or(a, U32.or(b, c3)), new>
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Arena.at(S.World.top(St.wo(v)), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match v fo:
    case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +top, +era, +open} FarOk{+hc, +en, +po}:
      arena_lt(U32.is_lt(top, mark), c, w, rows, heads, mask, weak, n, g, new, left, book, bm, defs, same, seen, log, logged, turn, mark, top, era, open, ok, m, a, b, c3, k, l, ek, el, sk, op, FarOk{hc, en, po}, hc, en, {==}, nz, hash)

# The term in the book
# --------------------

def raw_booked(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32, +hf: {U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c3)), 2147483648)) == True{} : Bool}, none: Bool, +i: U32, ez: {U32.is_zero(i) == none : Bool}, q: Ch.Got<St.Ctx.checks(c), w, i, m, a, b, c3>
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.booked(S.Mk.book.if(none, St.wo(v), Ar.arr(S.Row, rows), i), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match none:
    case False{}:
      raw_some(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, i, q, ez)
    case True{}:
      raw_arena(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash,
        far_ok(c, Mk.knows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok), U32.or(a, U32.or(b, c3)), new, nw_ok(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok), hf))

def raw_hit(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32, +hf: {U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c3)), 2147483648)) == True{} : Bool}, -x: S.Hit, q: Ch.HitOk<St.Ctx.checks(c), w, rows, x, m, a, b, c3>
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.booked(S.Mk.book.hit(x, St.wo(v)), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match q:
    case Ch.HitOk{+i, e, g2}:
      %Equal.sym(S.Hit, x, S.Hit{Ar.arr(S.Row, rows), i}, e) : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.booked(S.Mk.book.hit(_, St.wo(v)), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
      raw_booked(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash, hf, U32.is_zero(i), i, {==}, g2)

def book_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> Ar.All<S.Head, h => St.HeadOk<St.Ctx.checks(c), w, 1, h>, St.World.book(St.M.w(m))>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, St.WorldOk{hb, dn, fd, fn, ln, de, sa, so}}:
      hb

def raw_far(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +nz: {U32.is_zero(left) == False{} : Bool}, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32, +hf: {U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c3)), 2147483648)) == True{} : Bool}
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.far(St.wo(v), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match v:
    case St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +wtop, +wera, +open}:
      +h = U32.and(hash, bm)
      +first = S.Head.ref(P.At(S.Head, book, h), 1)
      +nf = Ch.head_num(St.Ctx.checks(c), w, 1, P.At(S.Head, book, h), P.at_all(S.Head, z => St.HeadOk<St.Ctx.checks(c), w, 1, z>, book, h, book_ok(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok)))
      %Equal.sym(Array<S.Head> & S.Head, Array.get(S.Head, Ar.arr(S.Head, book), h), (Ar.arr(S.Head, book), P.At(S.Head, book, h)), P.get_is(S.Head, book, h))
        : Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.booked(S.Mk.book_head(S.World.head.at(_, bm, Ar.arr(S.Def, defs), Ar.arr(S.Same, same), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, wtop, wera, open), Ar.arr(S.Row, rows), m, a, b, c3), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>
      raw_hit(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash, hf, S.Chain.from(Ar.arr(S.Row, rows), first, m, a, b, c3), Ch.from_ok(St.Ctx.checks(c), w, rows, St.Mark(St.M{rows, heads, mask, weak, n, g, new, left, v}), St.ok_rows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok), first, m, a, b, c3, nf))

# All ways
# --------

def raw_dead(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, -m: U32, -a: U32, -b: U32, -c3: U32, -k: U32, -l: U32
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, (S.St{Ar.arr(S.Row, rows), 0, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, St.wo(v)}}, S.RFL()), m, k, l, a, b, c3>:
  +dd = Mk.or_true(Bool.not(U32.is_zero(left)))
  Raw{
    w, St.M{rows, heads, mask, weak, n, g, new, 0, v}, S.RFL(), {==}, Gr.fewer(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, 0, K.le.of_zero(U32.to_nat(left)), dd),
    St.Later{Mg.Ext.same{{==}}, St.Kept.none{{==}}, {==}, {==}, {==}}, older_rfl(c, Mk.knows(c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, ok)), Gave.dead{{==}, {==}}, Grew.same{{==}}}

def raw_go(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, z: Bool, +nz: {U32.is_zero(left) == z : Bool}, far: Bool, +m: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  +ek: {U32.shrn(m, 27n) == k : U32}, +el: {S.Mask.loose(m) == l : U32}, +sk: B.Shape5<k>, +op: {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}, +hash: U32, ef: {U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c3)), 2147483648)) == far : Bool}
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk.go(Bool.pick(Nat, z, 0n, Bool.pick(Nat, far, 1n, 2n)), Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, U32.sub(left, 1), St.wo(v), hash, m, a, b, c3, S.Ref.of(k, 0, l, new)), m, k, l, a, b, c3>:
  match z far:
    case True{} _:
      raw_dead(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, m, a, b, c3, k, l)
    case False{} True{}:
      raw_far(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash, ef)
    case False{} False{}:
      raw_near(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, nz, m, a, b, c3, k, l, ek, el, sk, op, hash)

def parts_ok(-c: St.Ctx, -m: U32, -k: U32, ek: {U32.shrn(m, 27n) == k : U32}, -a: U32, -b: U32, -c3: U32,
  hn: {Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))) == True{} : Bool}, hk: {Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)) == True{} : Bool}
) -> {St.Parts.ok(St.Ctx.checks(c), m, a, b, c3) == True{} : Bool}:
  %Equal.sym(U32, U32.shrn(m, 27n), k, ek) : {Bool.and(Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))), Bool.or(Bool.not(U32.is_eq(_, 24)), S.Ref.is_closed(b))) == True{} : Bool}
  %Equal.sym(Bool, Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))), True{}, hn) : {Bool.and(_, Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b))) == True{} : Bool}
  hk

def raw_mask(
  -c: St.Ctx, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +heads: Ar.Tree<S.Head>, +mask: U32, +weak: Ar.Tree<S.Weak>, +n: U32, +g: U32, +new: U32, +left: U32, +v: St.World, +ok: St.Ok<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}>, +q: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32, +sk: B.Shape5<k>, mi: B.MaskIs<B.Mask.of(q, l, k), q, l, k>,
  hn: {Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))) == True{} : Bool}, hk: {Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)) == True{} : Bool}
) -> Raw<c, w, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk(St.st(St.M{rows, heads, mask, weak, n, g, new, left, v}), k, q, a, b, c3, l), B.Mask.of(q, l, k), k, l, a, b, c3>:
  match mi:
    case B.MaskIs{+ek, el, eq, en}:
      raw_go(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, U32.is_zero(left), {==}, U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c3)), 2147483648)), B.Mask.of(q, l, k), a, b, c3, k, l, ek, el, sk,
        parts_ok(c, B.Mask.of(q, l, k), k, ek, a, b, c3, hn, hk), S.Hash.of(U32.or(k, U32.shln(q, 5n)), a, b, c3), {==})

def raw_live(
  -c: St.Ctx, -w: Mg.Rows, m: St.M, u: Gr.Live<c, w, m>, +q: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  hq: {S.Mask.keep(q) == q : U32}, fk: {B.Fits(5n, k) == True{} : Bool}, fl: {B.Fits(24n, l) == True{} : Bool},
  hn: {Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))) == True{} : Bool}, hk: {Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)) == True{} : Bool}
) -> Raw<c, w, m, S.Mk(St.st(m), k, q, a, b, c3, l), B.Mask.of(q, l, k), k, l, a, b, c3>:
  match m u:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +v} Gr.Live{+w1, e, +ok}:
      %e : Raw<c, _, St.M{rows, heads, mask, weak, n, g, new, left, v}, S.Mk(St.st(St.M{rows, heads, mask, weak, n, g, new, left, v}), k, q, a, b, c3, l), B.Mask.of(q, l, k), k, l, a, b, c3>
      +sk = B.shape5(k, fk, B.bits(k))
      raw_mask(c, w1, rows, heads, mask, weak, n, g, new, left, v, ok, q, a, b, c3, k, l, sk, B.mask_is(q, l, k, hq, B.shape24(l, fl, B.bits(l)), sk), hn, hk)

# the number that S.Mk gives
def raw(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +q: U32, +a: U32, +b: U32, +c3: U32, +k: U32, +l: U32,
  hq: {S.Mask.keep(q) == q : U32}, fk: {B.Fits(5n, k) == True{} : Bool}, fl: {B.Fits(24n, l) == True{} : Bool},
  hn: {Bool.or(St.Ctx.checks(c), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, c3))))) == True{} : Bool}, hk: {Bool.or(Bool.not(U32.is_eq(k, 24)), S.Ref.is_closed(b)) == True{} : Bool}
) -> Raw<c, w, m, S.Mk(St.st(m), k, q, a, b, c3, l), B.Mask.of(q, l, k), k, l, a, b, c3>:
  raw_live(c, w, m, Gr.live(c, w, m, ok), q, a, b, c3, k, l, hq, fk, fl, hn, hk)
