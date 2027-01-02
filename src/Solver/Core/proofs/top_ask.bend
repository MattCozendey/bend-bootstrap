import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov

# A question
# ==========
#
# What the core answers for the defs, one after the other, in each state that a question may find.

# Any store
# ---------

# the core has these flags, and any store
type Any<-whole: Bool, -bad: Bool, -c: C.Core> is Data:
  Any{
    m: St.M, n: Da.NM, st: List<&2, U32>, order: Ar.Tree<U32>, count: U32, us: Ar.Tree<U32>, room: U32, known: Kn.Known, steps: U32, most: U32, reads: U32,
    e: {c == C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads} : C.Core}}

type MarkOf<-r: C.Mark> is Data:
  MarkOf{m: St.M, us: Ar.Tree<U32>, b: U32, e: {r == C.Mark{St.st(m), Ar.arr(U32, us), b} : C.Mark}}

def mark_of(r: C.Mark) -> MarkOf<r>:
  match r:
    case C.Mark{s, us, b}:
      {\{Da.StOf: m => e => \{Da.TreeOf: t => f => (%Equal.sym(S.St, s, St.st(m), e) : MarkOf<C.Mark{_, us, b}>; %Equal.sym(Array<U32>, us, Ar.arr(U32, t), f) : MarkOf<C.Mark{St.st(m), _, b}>; MarkOf{m, t, b, {==}}); \{}}; \{}} : @x2: Da.StOf<s> -> @y2: Da.TreeOf<U32, us> -> MarkOf<C.Mark{s, us, b}>}(Da.st_of(s), Da.tree_of(U32, us))

# when the book is not whole, no byte is a 1
type AnyOne<-whole: Bool, -bad: Bool, -t: C.Tell> is Data:
  AnyOne{b: U32, -c: C.Core, e: {t == C.Tell{b, c} : C.Tell}, k: Any<whole, bad, c>, q: {Bool.or(whole, Bool.not(I.Is1(b))) == True{} : Bool}}

def any_one(+whole: Bool, +bad: Bool, -c: C.Core, k: Any<whole, bad, c>, +i: U32) -> AnyOne<whole, bad, C.Core.one(c, i)>:
  match k:
    case Any{+m, +n, st, +order, +count, +us, +room, +known, +steps, +most, +reads, e}:
      +j = U32.sub(U32.sub(count, 1), i)
      +mk = St.World.mark(St.M.w(m))
      +all = C.Core.limit(room, mk)
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}, e) : AnyOne<whole, bad, C.Core.one(_, i)>
      %Equal.sym(S.St & U32, C.St.mark(St.st(m)), (St.st(m), mk), Co.mark_eq(m)) : AnyOne<whole, bad, C.Core.one.mark(_, Da.na(n), Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, whole, steps, most, reads, j)>
      %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, order), j), (Ar.arr(U32, order), P.At(U32, order, j)), P.get_is(U32, order, j)) :
        AnyOne<whole, bad, C.Core.one.at(_, St.st(m), Da.na(n), count, bad, Ar.arr(U32, us), room, known, whole, steps, most, reads, j, mk)>
      {\{MarkOf: +m3 => +us2 => +b => e2 => (%Equal.sym(C.Mark, C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all), C.Mark{St.st(m3), Ar.arr(U32, us2), b}, e2) : AnyOne<whole, bad, C.Core.marked(_, Da.na(n), Ar.arr(U32, order), count, bad, room, known, whole, steps, most, reads, all)>; %Equal.sym(C.Used, C.St.used(St.st(m3)), C.Used{St.st(m3), St.M.n(m3), St.M.left(m3), Co.World.logged(St.M.w(m3))}, Co.used_eq(m3)) : AnyOne<whole, bad, C.Core.tell(_, b, Da.na(n), Ar.arr(U32, order), count, bad, Ar.arr(U32, us2), room, known, whole, steps, most, reads, all)>; +s2 = U32.add(steps, U32.sub(all, St.M.left(m3))); +m2 = U32.max(most, St.M.n(m3)); +r2 = U32.add(reads, Co.World.logged(St.M.w(m3))); AnyOne{Bool.pick(U32, Bool.or(U32.is_zero(St.M.left(m3)), Bool.not(whole)), 63, b), C.Core{R.Reader{St.st(m3), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us2), room, known, whole, s2, m2, r2}, {==}, Any{m3, n, Nil{}, order, count, us2, room, known, s2, m2, r2, {==}}, {\{True: _ => {==}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @whole2: Bool -> @z2: Bool -> {Bool.or(whole2, Bool.not(I.Is1(Bool.pick(U32, Bool.or(z2, Bool.not(whole2)), 63, b)))) == True{} : Bool}}(whole, U32.is_zero(St.M.left(m3)))}); \{}} : @h2: MarkOf<C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all)> -> AnyOne<whole, bad, C.Core.marked(C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all), Da.na(n), Ar.arr(U32, order), count, bad, room, known, whole, steps, most, reads, all)>}(mark_of(C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all)))

# The answers
# -----------

def Ds(-bs: List<&2, Word(8n)>, -x: St.Ctx) -> Data:
  {Bk.Book.read(bs) == Some{St.Ctx.ds(x)} : Maybe<List<&2, Bk.Def>>}

# the byte b for the def at the index i, in the book of the bytes bs
type ByteOk<-bs: List<&2, Word(8n)>, -b: Word(8n), -i: U32> is Data:
  ByteOk.no{e: {U32.is_eq(Sd.Byte.to_u32(b), 49) == False{} : Bool}}
  ByteOk.none{e: {Bk.Book.read(bs) == None{} : Maybe<List<&2, Bk.Def>>}}
  ByteOk.yes{x: St.Ctx, er: Ds(bs, x), nb: {N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x))) == True{} : Bool}, t: Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>}

# the bytes l are for the defs from the index i + p on
def Bytes(-bs: List<&2, Word(8n)>, l: List<&2, Word(8n)>, +i: U32, +p: Nat) -> Data:
  match l:
    case Nil{}:
      Unit
    case Con{b, t}:
      Ar.Both<ByteOk<bs, b, U32.add(i, U.U(p))>, Bytes(bs, t, i, 1n+p)>

# what a question finds: a book that is not whole, bytes that are no book, or a book
type Asking<-bs: List<&2, Word(8n)>, -c: C.Core> is Data:
  Asking.dull{k: Any<False{}, True{}, c>}
  Asking.idle{bad: Bool, k: Any<True{}, bad, c>, e: {Bk.Book.read(bs) == None{} : Maybe<List<&2, Bk.Def>>}}
  Asking.good{x: St.Ctx, er: Ds(bs, x), k: Co.Checking<x, c>}

type Asked<-bs: List<&2, Word(8n)>, -t: C.Tell, -i: U32> is Data:
  Asked{b: U32, -c: C.Core, e: {t == C.Tell{b, c} : C.Tell}, k: Asking<bs, c>, q: ByteOk<bs, Sd.Byte.from_u32(b), i>}

def ask_one(-bs: List<&2, Word(8n)>, -c: C.Core, k: Asking<bs, c>, +i: U32) -> Asked<bs, C.Core.one(c, i), i>:
  match k:
    case Asking.dull{k}:
      {\{AnyOne: +b => c2 => e2 => k2 => q => Asked{b, c2, e2, Asking.dull{k2}, ByteOk.no{K.not.t(I.Is1(b), q)}}; \{}} : @h2: AnyOne<False{}, True{}, C.Core.one(c, i)> -> Asked<bs, C.Core.one(c, i), i>}(any_one(False{}, True{}, c, k, i))
    case Asking.idle{+bad, k, +e}:
      {\{AnyOne: +b2 => c3 => e3 => k3 => _ => Asked{b2, c3, e3, Asking.idle{bad, k3, e}, ByteOk.none{e}}; \{}} : @h3: AnyOne<True{}, bad, C.Core.one(c, i)> -> Asked<bs, C.Core.one(c, i), i>}(any_one(True{}, bad, c, k, i))
    case Asking.good{+x, +er, +k}:
      {\{Co.One: +b3 => c4 => e4 => k5 => q3 => Asked{b3, c4, e4, Asking.good{x, er, k5}, {\{St.If.no: e22 => ByteOk.no{e22}; \{St.If.yes: t2 => ByteOk.yes{x, er, {\{Co.Checking: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => nb => _ => nb; \{}} : @k4: Co.Checking<x, c> -> {N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x))) == True{} : Bool}}(k), t2}; \{}}} : @q2: St.If<I.Is1(b3), Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>> -> ByteOk<bs, Sd.Byte.from_u32(b3), i>}(q3)}; \{}} : @h4: Co.One<x, C.Core.one(c, i), Co.Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)> -> Asked<bs, C.Core.one(c, i), i>}(Co.one(x, c, k, i))

type Answers<-bs: List<&2, Word(8n)>, -r: C.Reply, -i: U32> is Data:
  Answers{l: List<&2, Word(8n)>, -c: C.Core, e: {r == C.Reply{l, c} : C.Reply}, k: Asking<bs, c>, q: Bytes(bs, l, i, 0n)}

def ask_all(n: Nat, -bs: List<&2, Word(8n)>, +i: U32, +l: List<&2, Word(8n)>, -c: C.Core, k: Asking<bs, c>, q: Bytes(bs, l, i, n)) -> Answers<bs, C.Core.check(n, i, C.Reply{l, c}), i>:
  match n:
    case 0n:
      Answers{l, c, {==}, k, q}
    case 1n++p:
      {\{Asked: +b2 => c3 => e => k3 => o => (%Equal.sym(C.Tell, C.Core.one(c, U32.add(i, U.U(p))), C.Tell{b2, c3}, e) : Answers<bs, C.Core.check(p, i, C.Reply.put(_, l)), i>; ask_all(p, bs, i, Con{Sd.Byte.from_u32(b2), l}, c3, k3, Ar.Both{o, q})); \{}} : @a2: Asked<bs, C.Core.one(c, U32.add(i, U.U(p))), U32.add(i, U.U(p))> -> Answers<bs, C.Core.check(p, i, C.Reply.put(C.Core.one(c, U32.add(i, U.U(p))), l)), i>}(ask_one(bs, c, k, U32.add(i, U.U(p))))

# The byte of a def
# -----------------

def bytes_at(-bs: List<&2, Word(8n)>, l: List<&2, Word(8n)>, j: Nat, +i: U32, +p: Nat, -b: Word(8n), h: {La.Bytes.at(l, j) == Some{b} : Maybe<&2, Word(8n)>}, q: Bytes(bs, l, i, p)) -> ByteOk<bs, b, U32.add(i, U.U(Nat.add(j, p)))>:
  match l j:
    case Nil{} j:
      K.none.some(Word(8n), ByteOk<bs, b, U32.add(i, U.U(Nat.add(j, p)))>, b, h)
    case Con{+x, _} 0n:
      Ar.Both{o, _} = q
      %K.some.inj(Word(8n), x, b, h) : ByteOk<bs, _, U32.add(i, U.U(p))>
      o
    case Con{_, t} 1n++j:
      Ar.Both{_, q} = q
      %K.add.succ(j, p) : ByteOk<bs, b, U32.add(i, U.U(_))>
      bytes_at(bs, t, j, i, 1n+p, b, h, q)

type Shape<-c: C.Core> is Data:
  Shape{-r: R.Reader, -us: Array<U32>, -room: U32, -known: Kn.Known, -whole: Bool, -steps: U32, -most: U32, -reads: U32, e: {c == C.Core{r, us, room, known, whole, steps, most, reads} : C.Core}}

def any_shape(-w: Bool, -bad: Bool, -c: C.Core, k: Any<w, bad, c>) -> Shape<c>:
  match k:
    case Any{m, n, st, order, count, us, room, known, steps, most, reads, e}:
      Shape{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, w, steps, most, reads, e}

def shape(-bs: List<&2, Word(8n)>, -c: C.Core, k: Asking<bs, c>) -> Shape<c>:
  match k:
    case Asking.dull{k}:
      any_shape(False{}, True{}, c, k)
    case Asking.idle{bad, k, _}:
      any_shape(True{}, bad, c, k)
    case Asking.good{_, _, Co.Checking{_, m, us, order, n, count, bad, room, known, steps, most, reads, e, _, _, _, _, _, _, _, _, _}}:
      Shape{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads, e}

def end_bytes(-l: List<&2, Word(8n)>, -c: C.Core, -j: Nat, h: Shape<c>) -> {La.Bytes.at(La.Reply.bytes(C.Reply.stats(l, c)), Nat.add(12n, j)) == La.Bytes.at(l, j) : Maybe<&2, Word(8n)>}:
  match h:
    case Shape{r, us, room, known, whole, steps, most, reads, e}:
      %Equal.sym(C.Core, c, C.Core{r, us, room, known, whole, steps, most, reads}, e) : {La.Bytes.at(La.Reply.bytes(C.Reply.stats(l, _)), Nat.add(12n, j)) == La.Bytes.at(l, j) : Maybe<&2, Word(8n)>}
      {==}

# the byte at the place 12 + j of the reply to a question is the one of the def at the index from + j
def reply_at(-bs: List<&2, Word(8n)>, -r: C.Reply, +i: U32, +j: Nat, -b: Word(8n), a: Answers<bs, r, i>, h: {La.Bytes.at(La.Reply.bytes(C.Reply.end(r)), Nat.add(12n, j)) == Some{b} : Maybe<&2, Word(8n)>}) -> ByteOk<bs, b, U32.add(i, U.U(j))>:
  match a:
    case Answers{+l, c, +e, k, q}:
      %K.add.zero(j) : ByteOk<bs, b, U32.add(i, U.U(_))>
      bytes_at(bs, l, j, i, 0n, b,
        (%end_bytes(l, c, j, shape(bs, c, k)) : {_ == Some{b} : Maybe<&2, Word(8n)>};
         %e : {La.Bytes.at(La.Reply.bytes(C.Reply.end(_)), Nat.add(12n, j)) == Some{b} : Maybe<&2, Word(8n)>}; h), q)

def reply_core(-bs: List<&2, Word(8n)>, -r: C.Reply, -i: U32, a: Answers<bs, r, i>) -> Asking<bs, La.Reply.core(C.Reply.end(r))>:
  match a:
    case Answers{l, c, e, +k, _}:
      %Equal.sym(C.Reply, r, C.Reply{l, c}, e) : Asking<bs, La.Reply.core(C.Reply.end(_))>
      %Equal.sym(C.Core, La.Reply.core(C.Reply.stats(l, c)), c, {\{Shape: r2 => us => room => known => whole => steps => most => reads => e2 => (%Equal.sym(C.Core, c, C.Core{r2, us, room, known, whole, steps, most, reads}, e2) : {La.Reply.core(C.Reply.stats(l, _)) == _ : C.Core}; {==}); \{}} : @h2: Shape<c> -> {La.Reply.core(C.Reply.stats(l, c)) == c : C.Core}}(shape(bs, c, k))) : Asking<bs, _>
      k

# A new era of facts
# ------------------

def M.era(one: Bool, m: St.M) -> St.M:
  match one m:
    case True{} St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}:
      St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}}
    case False{} m:
      m

def era_core(one: Bool, m: St.M, -n: R.Names, -st: List<&2, U32>, -order: Array<U32>, -count: U32, -bad: Bool, -us: Array<U32>, -room: U32, -known: Kn.Known, -whole: Bool, -steps: U32, -most: U32, -reads: U32) ->
  {C.Core.era(one, C.Core{R.Reader{St.st(m), n, st, order, count, bad}, us, room, known, whole, steps, most, reads}) == C.Core{R.Reader{St.st(M.era(one, m)), n, st, order, count, bad}, us, room, known, whole, steps, most, reads} : C.Core}:
  match one m:
    case True{} St.M{_, _, _, _, _, _, _, _, St.World{_, _, _, _, _, _, _, _, _, _, _, _}}:
      {==}
    case False{} St.M{_, _, _, _, _, _, _, _, St.World{_, _, _, _, _, _, _, _, _, _, _, _}}:
      {==}

def any_era(-whole: Bool, -bad: Bool, +one: Bool, -c: C.Core, k: Any<whole, bad, c>) -> Any<whole, bad, C.Core.era(one, c)>:
  match k:
    case Any{+m, +n, +st, +order, +count, +us, +room, +known, +steps, +most, +reads, e}:
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}, e) : Any<whole, bad, C.Core.era(one, _)>
      %Equal.sym(C.Core, C.Core.era(one, C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}), C.Core{R.Reader{St.st(M.era(one, m)), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}, era_core(one, m, Da.na(n), st, Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, whole, steps, most, reads)) : Any<whole, bad, _>
      Any{M.era(one, m), n, st, order, count, us, room, known, steps, most, reads, {==}}

