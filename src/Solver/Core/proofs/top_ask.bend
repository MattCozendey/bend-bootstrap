import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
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

def mark_go(-s: S.St, -us: Array<U32>, b: U32, x: Da.StOf<s>, y: Da.TreeOf<U32, us>) -> MarkOf<C.Mark{s, us, b}>:
  match x y:
    case Da.StOf{m, e} Da.TreeOf{t, f}:
      %Equal.sym(S.St, s, St.st(m), e) : MarkOf<C.Mark{_, us, b}>
      %Equal.sym(Array<U32>, us, Ar.arr(U32, t), f) : MarkOf<C.Mark{St.st(m), _, b}>
      MarkOf{m, t, b, {==}}

def mark_of(r: C.Mark) -> MarkOf<r>:
  match r:
    case C.Mark{s, us, b}:
      mark_go(s, us, b, Da.st_of(s), Da.tree_of(U32, us))

# when the book is not whole, no byte is a 1
type AnyOne<-whole: Bool, -bad: Bool, -t: C.Tell> is Data:
  AnyOne{b: U32, -c: C.Core, e: {t == C.Tell{b, c} : C.Tell}, k: Any<whole, bad, c>, q: {Bool.or(whole, Bool.not(I.Is1(b))) == True{} : Bool}}

def any_byte(whole: Bool, z: Bool, +b: U32) -> {Bool.or(whole, Bool.not(I.Is1(Bool.pick(U32, Bool.or(z, Bool.not(whole)), 63, b)))) == True{} : Bool}:
  match whole z:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def any_marked(+whole: Bool, +bad: Bool, -r: C.Mark, h: MarkOf<r>, +n: Da.NM, +order: Ar.Tree<U32>, +count: U32, +room: U32, +known: Kn.Known, +steps: U32, +most: U32, +reads: U32, +all: U32) ->
  AnyOne<whole, bad, C.Core.marked(r, Da.na(n), Ar.arr(U32, order), count, bad, room, known, whole, steps, most, reads, all)>:
  match h:
    case MarkOf{+m, +us, +b, e}:
      %Equal.sym(C.Mark, r, C.Mark{St.st(m), Ar.arr(U32, us), b}, e) : AnyOne<whole, bad, C.Core.marked(_, Da.na(n), Ar.arr(U32, order), count, bad, room, known, whole, steps, most, reads, all)>
      %Equal.sym(C.Used, C.St.used(St.st(m)), C.Used{St.st(m), St.M.n(m), St.M.left(m), Co.World.logged(St.M.w(m))}, Co.used_eq(m)) :
        AnyOne<whole, bad, C.Core.tell(_, b, Da.na(n), Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, whole, steps, most, reads, all)>
      +s2 = U32.add(steps, U32.sub(all, St.M.left(m)))
      +m2 = U32.max(most, St.M.n(m))
      +r2 = U32.add(reads, Co.World.logged(St.M.w(m)))
      AnyOne{Bool.pick(U32, Bool.or(U32.is_zero(St.M.left(m)), Bool.not(whole)), 63, b),
        C.Core{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, s2, m2, r2}, {==},
        Any{m, n, Nil{}, order, count, us, room, known, s2, m2, r2, {==}}, any_byte(whole, U32.is_zero(St.M.left(m)), b)}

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
      any_marked(whole, bad, C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all),
        mark_of(C.Def.check(C.Def.of(St.st(m), P.At(U32, order, j)), Ar.arr(U32, us), U32.sub(R.DEFS(), j), all)), n, order, count, room, known, steps, most, reads, all)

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

def dull_one(-bs: List<&2, Word(8n)>, -t: C.Tell, -i: U32, h: AnyOne<False{}, True{}, t>) -> Asked<bs, t, i>:
  match h:
    case AnyOne{+b, c, e, k, q}:
      Asked{b, c, e, Asking.dull{k}, ByteOk.no{K.not.t(I.Is1(b), q)}}

def idle_one(-bs: List<&2, Word(8n)>, +bad: Bool, -t: C.Tell, -i: U32, h: AnyOne<True{}, bad, t>, +n: {Bk.Book.read(bs) == None{} : Maybe<List<&2, Bk.Def>>}) -> Asked<bs, t, i>:
  match h:
    case AnyOne{+b, c, e, k, q}:
      Asked{b, c, e, Asking.idle{bad, k, n}, ByteOk.none{n}}

def good_byte(-bs: List<&2, Word(8n)>, +x: St.Ctx, +b: U32, -i: U32, er: Ds(bs, x), nb: {N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x))) == True{} : Bool},
  q: St.If<I.Is1(b), Co.Ran<x, Co.Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>>) -> ByteOk<bs, Sd.Byte.from_u32(b), i>:
  match q:
    case St.If.no{e}:
      ByteOk.no{e}
    case St.If.yes{t}:
      ByteOk.yes{x, er, nb, t}

def fits_of(-x: St.Ctx, -c: C.Core, k: Co.Checking<x, c>) -> {N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x))) == True{} : Bool}:
  match k:
    case Co.Checking{w, m, us, order, n, count, bad, room, known, steps, most, reads, e, fx, o, ok, eo, sd, fu, ec, nb, er}:
      nb

def good_one(-bs: List<&2, Word(8n)>, +x: St.Ctx, -t: C.Tell, -i: U32, +er: Ds(bs, x), nb: {N.fits(32n, List.length(&2, Bk.Def, St.Ctx.ds(x))) == True{} : Bool},
  h: Co.One<x, t, Co.Self(U.U(List.length(&2, Bk.Def, St.Ctx.ds(x))), i)>) -> Asked<bs, t, i>:
  match h:
    case Co.One{+b, c, e, k, q}:
      Asked{b, c, e, Asking.good{x, er, k}, good_byte(bs, x, b, i, er, nb, q)}

def ask_one(-bs: List<&2, Word(8n)>, -c: C.Core, k: Asking<bs, c>, +i: U32) -> Asked<bs, C.Core.one(c, i), i>:
  match k:
    case Asking.dull{k}:
      dull_one(bs, C.Core.one(c, i), i, any_one(False{}, True{}, c, k, i))
    case Asking.idle{+bad, k, e}:
      idle_one(bs, bad, C.Core.one(c, i), i, any_one(True{}, bad, c, k, i), e)
    case Asking.good{+x, er, +k}:
      good_one(bs, x, C.Core.one(c, i), i, er, fits_of(x, c, k), Co.one(x, c, k, i))

type Answers<-bs: List<&2, Word(8n)>, -r: C.Reply, -i: U32> is Data:
  Answers{l: List<&2, Word(8n)>, -c: C.Core, e: {r == C.Reply{l, c} : C.Reply}, k: Asking<bs, c>, q: Bytes(bs, l, i, 0n)}

def put_one(-bs: List<&2, Word(8n)>, +i: U32, +p: Nat, -t: C.Tell, +l: List<&2, Word(8n)>, a: Asked<bs, t, U32.add(i, U.U(p))>, q: Bytes(bs, l, i, 1n+p),
  f: @b: U32 -> @-c: C.Core -> Asking<bs, c> -> Bytes(bs, Con{Sd.Byte.from_u32(b), l}, i, p) -> Answers<bs, C.Core.check(p, i, C.Reply{Con{Sd.Byte.from_u32(b), l}, c}), i>) ->
  Answers<bs, C.Core.check(p, i, C.Reply.put(t, l)), i>:
  match a:
    case Asked{+b, c, e, k, o}:
      %Equal.sym(C.Tell, t, C.Tell{b, c}, e) : Answers<bs, C.Core.check(p, i, C.Reply.put(_, l)), i>
      f(b, c, k, Ar.Both{o, q})

def ask_all(n: Nat, -bs: List<&2, Word(8n)>, +i: U32, +l: List<&2, Word(8n)>, -c: C.Core, k: Asking<bs, c>, q: Bytes(bs, l, i, n)) -> Answers<bs, C.Core.check(n, i, C.Reply{l, c}), i>:
  match n:
    case 0n:
      Answers{l, c, {==}, k, q}
    case 1n++p:
      put_one(bs, i, p, C.Core.one(c, U32.add(i, U.U(p))), l, ask_one(bs, c, k, U32.add(i, U.U(p))), q,
        b => c2 => k2 => q2 => ask_all(p, bs, i, Con{Sd.Byte.from_u32(b), l}, c2, k2, q2))

# The byte of a def
# -----------------

def bytes_at(-bs: List<&2, Word(8n)>, l: List<&2, Word(8n)>, j: Nat, +i: U32, +p: Nat, -b: Word(8n), h: {La.Bytes.at(l, j) == Some{b} : Maybe<&2, Word(8n)>}, q: Bytes(bs, l, i, p)) -> ByteOk<bs, b, U32.add(i, U.U(Nat.add(j, p)))>:
  match l j:
    case Nil{} j:
      K.none.some(Word(8n), ByteOk<bs, b, U32.add(i, U.U(Nat.add(j, p)))>, b, h)
    case Con{+x, t} 0n:
      Ar.Both{o, _} = q
      %K.some.inj(Word(8n), x, b, h) : ByteOk<bs, _, U32.add(i, U.U(p))>
      o
    case Con{x, t} 1n++j:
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
    case Asking.good{+x, _, Co.Checking{w, m, us, order, n, count, bad, room, known, steps, most, reads, e, _, _, _, _, _, _, _, _, _}}:
      Shape{R.Reader{St.st(m), Da.na(n), Nil{}, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, True{}, steps, most, reads, e}

def end_core(-l: List<&2, Word(8n)>, -c: C.Core, h: Shape<c>) -> {La.Reply.core(C.Reply.stats(l, c)) == c : C.Core}:
  match h:
    case Shape{r, us, room, known, whole, steps, most, reads, e}:
      %Equal.sym(C.Core, c, C.Core{r, us, room, known, whole, steps, most, reads}, e) : {La.Reply.core(C.Reply.stats(l, _)) == _ : C.Core}
      {==}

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
      %Equal.sym(C.Core, La.Reply.core(C.Reply.stats(l, c)), c, end_core(l, c, shape(bs, c, k))) : Asking<bs, _>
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
    case True{} St.M{rows, heads, mask, weak, n2, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}:
      {==}
    case False{} St.M{rows, heads, mask, weak, n2, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}}:
      {==}

def any_era(-whole: Bool, -bad: Bool, +one: Bool, -c: C.Core, k: Any<whole, bad, c>) -> Any<whole, bad, C.Core.era(one, c)>:
  match k:
    case Any{+m, +n, +st, +order, +count, +us, +room, +known, +steps, +most, +reads, e}:
      %Equal.sym(C.Core, c, C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}, e) : Any<whole, bad, C.Core.era(one, _)>
      %Equal.sym(C.Core, C.Core.era(one, C.Core{R.Reader{St.st(m), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}), C.Core{R.Reader{St.st(M.era(one, m)), Da.na(n), st, Ar.arr(U32, order), count, bad}, Ar.arr(U32, us), room, known, whole, steps, most, reads}, era_core(one, m, Da.na(n), st, Ar.arr(U32, order), count, bad, Ar.arr(U32, us), room, known, whole, steps, most, reads)) : Any<whole, bad, _>
      Any{M.era(one, m), n, st, order, count, us, room, known, steps, most, reads, {==}}

