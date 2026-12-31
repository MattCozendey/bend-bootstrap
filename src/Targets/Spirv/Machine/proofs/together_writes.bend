import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/proofs/alone.bend as Al
import ./together.bend as T

# What a step does to the buffers
# ===============================
#
# A step of a lane reads a word, or writes one, or does neither. Without the marks, two writes of two words have no order.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The map
# -------

def twice.go(-V: Data, d: Nat, k: Word(d), +x: V, +y: V, t: Tr.Tree<V>) -> {Tr.Tree.set.go(V, d, k, x, Tr.Tree.set.go(V, d, k, y, t)) == Tr.Tree.set.go(V, d, k, x, t) : Tr.Tree<V>}:
  match d k t:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +r} Tr.Tree.node{+a, +b}:
      Al.node.lo(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, r, y, a)), Tr.Tree.set.go(V, p, r, x, a), b, twice.go(V, p, r, x, y, a))
    case 1n++p WCon{True{}, +r} Tr.Tree.node{+a, +b}:
      Al.node.hi(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, r, y, b)), Tr.Tree.set.go(V, p, r, x, b), a, twice.go(V, p, r, x, y, b))
    case 1n++p WCon{False{}, +r} Tr.Tree.none{}:
      Al.node.lo(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, r, y, Tr.Tree.none{})), Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{}), Tr.Tree.none{}, twice.go(V, p, r, x, y, Tr.Tree.none{}))
    case 1n++p WCon{True{}, +r} Tr.Tree.none{}:
      Al.node.hi(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, r, y, Tr.Tree.none{})), Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{}), Tr.Tree.none{}, twice.go(V, p, r, x, y, Tr.Tree.none{}))
    case 1n++p WCon{False{}, +r} Tr.Tree.leaf{_}:
      Al.node.lo(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, r, y, Tr.Tree.none{})), Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{}), Tr.Tree.none{}, twice.go(V, p, r, x, y, Tr.Tree.none{}))
    case 1n++p WCon{True{}, +r} Tr.Tree.leaf{_}:
      Al.node.hi(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, r, y, Tr.Tree.none{})), Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{}), Tr.Tree.none{}, twice.go(V, p, r, x, y, Tr.Tree.none{}))

def swap.go(-V: Data, d: Nat, j: Word(d), k: Word(d), +x: V, +y: V, t: Tr.Tree<V>, h: {Cmp.is_eq(Word.cmp(d, j, k)) == False{} : Bool}) ->
  {Tr.Tree.set.go(V, d, j, x, Tr.Tree.set.go(V, d, k, y, t)) == Tr.Tree.set.go(V, d, k, y, Tr.Tree.set.go(V, d, j, x, t)) : Tr.Tree<V>}:
  match d j k t:
    case 0n WNil{} WNil{} _:
      Tp.clash({Tr.Tree.leaf{x} == Tr.Tree.leaf{y} : Tr.Tree<V>}, h)
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Tr.Tree.node{+a, +b}:
      Al.node.hi(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, s, y, b)), Tr.Tree.set.go(V, p, s, y, Tr.Tree.set.go(V, p, r, x, b)), a,
        swap.go(V, p, r, s, x, y, b, Tp.cmp.rest(True{}, Word.cmp(p, r, s), h)))
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Tr.Tree.node{+a, +b}:
      Al.node.lo(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, s, y, a)), Tr.Tree.set.go(V, p, s, y, Tr.Tree.set.go(V, p, r, x, a)), b,
        swap.go(V, p, r, s, x, y, a, Tp.cmp.rest(False{}, Word.cmp(p, r, s), h)))
    case 1n++p WCon{True{}, _} WCon{False{}, _} Tr.Tree.node{_, _}:
      {==}
    case 1n++p WCon{False{}, _} WCon{True{}, _} Tr.Tree.node{_, _}:
      {==}
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Tr.Tree.none{}:
      Al.node.hi(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, s, y, Tr.Tree.none{})), Tr.Tree.set.go(V, p, s, y, Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{})), Tr.Tree.none{},
        swap.go(V, p, r, s, x, y, Tr.Tree.none{}, Tp.cmp.rest(True{}, Word.cmp(p, r, s), h)))
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Tr.Tree.none{}:
      Al.node.lo(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, s, y, Tr.Tree.none{})), Tr.Tree.set.go(V, p, s, y, Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{})), Tr.Tree.none{},
        swap.go(V, p, r, s, x, y, Tr.Tree.none{}, Tp.cmp.rest(False{}, Word.cmp(p, r, s), h)))
    case 1n++p WCon{True{}, _} WCon{False{}, _} Tr.Tree.none{}:
      {==}
    case 1n++p WCon{False{}, _} WCon{True{}, _} Tr.Tree.none{}:
      {==}
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Tr.Tree.leaf{_}:
      Al.node.hi(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, s, y, Tr.Tree.none{})), Tr.Tree.set.go(V, p, s, y, Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{})), Tr.Tree.none{},
        swap.go(V, p, r, s, x, y, Tr.Tree.none{}, Tp.cmp.rest(True{}, Word.cmp(p, r, s), h)))
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Tr.Tree.leaf{_}:
      Al.node.lo(V, Tr.Tree.set.go(V, p, r, x, Tr.Tree.set.go(V, p, s, y, Tr.Tree.none{})), Tr.Tree.set.go(V, p, s, y, Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{})), Tr.Tree.none{},
        swap.go(V, p, r, s, x, y, Tr.Tree.none{}, Tp.cmp.rest(False{}, Word.cmp(p, r, s), h)))
    case 1n++p WCon{True{}, _} WCon{False{}, _} Tr.Tree.leaf{_}:
      {==}
    case 1n++p WCon{False{}, _} WCon{True{}, _} Tr.Tree.leaf{_}:
      {==}

def twice(-V: Data, k: U32, +x: V, +y: V, t: Tr.Tree<V>) -> {Tr.Tree.set(V, Tr.Tree.set(V, t, k, y), k, x) == Tr.Tree.set(V, t, k, x) : Tr.Tree<V>}:
  match k:
    case U32{w}:
      twice.go(V, 32n, w, x, y, t)

def swap(-V: Data, j: U32, k: U32, +x: V, +y: V, t: Tr.Tree<V>, h: {U32.is_eq(j, k) == False{} : Bool}) ->
  {Tr.Tree.set(V, Tr.Tree.set(V, t, k, y), j, x) == Tr.Tree.set(V, Tr.Tree.set(V, t, j, x), k, y) : Tr.Tree<V>}:
  match j k:
    case U32{a} U32{b}:
      swap.go(V, 32n, a, b, x, y, t, h)

# Buffers
# -------

def at.new(bs: Mm.Buffers, +b: U32, +d: Mm.Buffer) -> {Mm.Buffers.at(Mm.Buffers.with(bs, b, d), b) == Some{d} : Maybe<&2, Mm.Buffer>}:
  match bs:
    case Mm.Buffers{+t}:
      Tp.set(Mm.Buffer, b, d, t)

def at.other(bs: Mm.Buffers, +b: U32, +c: U32, +d: Mm.Buffer, h: {U32.is_eq(c, b) == False{} : Bool}) -> {Mm.Buffers.at(Mm.Buffers.with(bs, b, d), c) == Mm.Buffers.at(bs, c) : Maybe<&2, Mm.Buffer>}:
  match bs:
    case Mm.Buffers{+t}:
      Tp.other(Mm.Buffer, c, b, d, t, h)

def with.twice(bs: Mm.Buffers, +b: U32, +d: Mm.Buffer, +e: Mm.Buffer) -> {Mm.Buffers.with(Mm.Buffers.with(bs, b, d), b, e) == Mm.Buffers.with(bs, b, e) : Mm.Buffers}:
  match bs:
    case Mm.Buffers{+t}:
      Equal.cong(Tr.Tree<Mm.Buffer>, Mm.Buffers, x => Mm.Buffers{x}, Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, t, b, d), b, e), Tr.Tree.set(Mm.Buffer, t, b, e), twice(Mm.Buffer, b, e, d, t))

def with.swap(bs: Mm.Buffers, +b: U32, +c: U32, +d: Mm.Buffer, +e: Mm.Buffer, h: {U32.is_eq(c, b) == False{} : Bool}) ->
  {Mm.Buffers.with(Mm.Buffers.with(bs, b, d), c, e) == Mm.Buffers.with(Mm.Buffers.with(bs, c, e), b, d) : Mm.Buffers}:
  match bs:
    case Mm.Buffers{+t}:
      Equal.cong(Tr.Tree<Mm.Buffer>, Mm.Buffers, x => Mm.Buffers{x}, Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, t, b, d), c, e), Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, t, c, e), b, d),
        swap(Mm.Buffer, c, b, e, d, t, h))

def word.swap(d: Mm.Buffer, +i: U32, +j: U32, +x: Word(32n), +y: Word(32n), h: {U32.is_eq(j, i) == False{} : Bool}) ->
  {Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), j, y) == Mm.Buffer.with_word(Mm.Buffer.with_word(d, j, y), i, x) : Mm.Buffer}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Tr.Tree<Word(32n)>, Mm.Buffer, z => Mm.Buffer{n, z, cs}, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), ws, i, x), j, y), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), ws, j, y), i, x),
        swap(Word(32n), j, i, y, x, ws, h))

# What a step does
# ----------------

# in a dispatch: neither, or a read, or a write of the word i of the buffer b
type Ev is Data:
  Ev.none{}
  Ev.read{b: U32, i: U32}
  Ev.write{b: U32, i: U32, x: Word(32n)}

def Put.at(q: Maybe<&2, Mm.Buffer>, m: Mm.Buffers, b: U32, i: U32, x: Word(32n)) -> Mm.Buffers:
  match q:
    case None{}:
      m
    case Some{d}:
      Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, x))

def Put(+m: Mm.Buffers, +b: U32, i: U32, x: Word(32n)) -> Mm.Buffers:
  Put.at(Mm.Buffers.at(m, b), m, b, i, x)

# what it does to the buffers without marks
def Do(e: Ev, +m: Mm.Buffers) -> Mm.Buffers:
  match e:
    case Ev.none{}:
      m
    case Ev.read{_, _}:
      m
    case Ev.write{b, i, x}:
      Put(m, b, i, x)

def Dos(es: List<&2, Ev>, +m: Mm.Buffers) -> Mm.Buffers:
  match es:
    case Nil{}:
      m
    case Con{e, rest}:
      Dos(rest, Do(e, m))

def Read.at(q: Maybe<&2, Mm.Buffer>, bs: Mm.Buffers, b: U32, i: U32, me: Mm.Self) -> Mm.Buffers:
  match q:
    case None{}:
      bs
    case Some{d}:
      Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, me))

def Write.at(q: Maybe<&2, Mm.Buffer>, bs: Mm.Buffers, b: U32, i: U32, x: Word(32n), me: Mm.Self) -> Mm.Buffers:
  match q:
    case None{}:
      bs
    case Some{d}:
      Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, x, me))

# and with them, by the lane me
def Act(e: Ev, me: Mm.Self, +bs: Mm.Buffers) -> Mm.Buffers:
  match e:
    case Ev.none{}:
      bs
    case Ev.read{+b, i}:
      Read.at(Mm.Buffers.at(bs, b), bs, b, i, me)
    case Ev.write{+b, i, x}:
      Write.at(Mm.Buffers.at(bs, b), bs, b, i, x, me)

# Two writes
# ----------

def put.some(+m: Mm.Buffers, +b: U32, +i: U32, +x: Word(32n), +d: Mm.Buffer, e: {Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}) -> {Put(m, b, i, x) == Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, x)) : Mm.Buffers}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mm.Buffers, q => Put.at(q, m, b, i, x), Mm.Buffers.at(m, b), Some{d}, e)

def put.none(+m: Mm.Buffers, +b: U32, +i: U32, +x: Word(32n), e: {Mm.Buffers.at(m, b) == None{} : Maybe<&2, Mm.Buffer>}) -> {Put(m, b, i, x) == m : Mm.Buffers}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mm.Buffers, q => Put.at(q, m, b, i, x), Mm.Buffers.at(m, b), None{}, e)

# one after the other in one buffer
def puts.one(+m: Mm.Buffers, +b: U32, +i: U32, +j: U32, +x: Word(32n), +y: Word(32n), +d: Mm.Buffer, e: {Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}) ->
  {Put(Put(m, b, i, x), b, j, y) == Mm.Buffers.with(m, b, Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), j, y)) : Mm.Buffers}:
  %Equal.sym(Mm.Buffers, Put(m, b, i, x), Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, x)), put.some(m, b, i, x, d, e)) :
    {Put(_, b, j, y) == Mm.Buffers.with(m, b, Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), j, y)) : Mm.Buffers}
  Equal.trans(Mm.Buffers, Put(Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, x)), b, j, y),
    Mm.Buffers.with(Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, x)), b, Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), j, y)),
    Mm.Buffers.with(m, b, Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), j, y)),
    put.some(Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, i, x)), b, j, y, Mm.Buffer.with_word(d, i, x), at.new(m, b, Mm.Buffer.with_word(d, i, x))),
    with.twice(m, b, Mm.Buffer.with_word(d, i, x), Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), j, y)))

def puts.none(+m: Mm.Buffers, +b: U32, +i: U32, +j: U32, +x: Word(32n), +y: Word(32n), +e: {Mm.Buffers.at(m, b) == None{} : Maybe<&2, Mm.Buffer>}) -> {Put(Put(m, b, i, x), b, j, y) == m : Mm.Buffers}:
  %Equal.sym(Mm.Buffers, Put(m, b, i, x), m, put.none(m, b, i, x, e)) : {Put(_, b, j, y) == m : Mm.Buffers}
  put.none(m, b, j, y, e)

def swap.one(q: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +i: U32, +j: U32, +x: Word(32n), +y: Word(32n), +e: {Mm.Buffers.at(m, b) == q : Maybe<&2, Mm.Buffer>},
  +h: {U32.is_eq(j, i) == False{} : Bool}) -> {Put(Put(m, b, i, x), b, j, y) == Put(Put(m, b, j, y), b, i, x) : Mm.Buffers}:
  match q:
    case None{}:
      Equal.trans(Mm.Buffers, Put(Put(m, b, i, x), b, j, y), m, Put(Put(m, b, j, y), b, i, x), puts.none(m, b, i, j, x, y, e),
        Equal.sym(Mm.Buffers, Put(Put(m, b, j, y), b, i, x), m, puts.none(m, b, j, i, y, x, e)))
    case Some{+d}:
      K.trans3(Mm.Buffers, Put(Put(m, b, i, x), b, j, y), Mm.Buffers.with(m, b, Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), j, y)),
        Mm.Buffers.with(m, b, Mm.Buffer.with_word(Mm.Buffer.with_word(d, j, y), i, x)), Put(Put(m, b, j, y), b, i, x), puts.one(m, b, i, j, x, y, d, e),
        Equal.cong(Mm.Buffer, Mm.Buffers, z => Mm.Buffers.with(m, b, z), Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, x), j, y), Mm.Buffer.with_word(Mm.Buffer.with_word(d, j, y), i, x), word.swap(d, i, j, x, y, h)),
        Equal.sym(Mm.Buffers, Put(Put(m, b, j, y), b, i, x), Mm.Buffers.with(m, b, Mm.Buffer.with_word(Mm.Buffer.with_word(d, j, y), i, x)), puts.one(m, b, j, i, y, x, d, e)))

# a write to the buffer b leaves the others
def put.at(q: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +c: U32, +i: U32, +x: Word(32n), +h: {U32.is_eq(c, b) == False{} : Bool}) ->
  {Mm.Buffers.at(Put.at(q, m, b, i, x), c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}:
  match q:
    case None{}:
      {==}
    case Some{+d}:
      at.other(m, b, c, Mm.Buffer.with_word(d, i, x), h)

def swap.two.go(q: Maybe<&2, Mm.Buffer>, r: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +c: U32, +i: U32, +j: U32, +x: Word(32n), +y: Word(32n), +h: {U32.is_eq(c, b) == False{} : Bool}) ->
  {Put.at(r, Put.at(q, m, b, i, x), c, j, y) == Put.at(q, Put.at(r, m, c, j, y), b, i, x) : Mm.Buffers}:
  match q r:
    case None{} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case Some{_} None{}:
      {==}
    case Some{+d} Some{+e}:
      with.swap(m, b, c, Mm.Buffer.with_word(d, i, x), Mm.Buffer.with_word(e, j, y), h)

def not.same(b: Bool, +i: U32, +j: U32, e: {U32.is_eq(i, j) == b : Bool}, h: {U32.is_eq(j, i) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, U32.is_eq(j, i), False{}, Equal.sym(Bool, U32.is_eq(j, i), True{}, (%U.u32.eq(i, j, e) : Yes(U32.is_eq(_, i)); Al.u32.same(i))), h)

def not.sym(+i: U32, +j: U32, h: {U32.is_eq(j, i) == False{} : Bool}) -> {U32.is_eq(i, j) == False{} : Bool}:
  not.same(U32.is_eq(i, j), i, j, {==}, h)

def swap.two(+m: Mm.Buffers, +b: U32, +c: U32, +i: U32, +j: U32, +x: Word(32n), +y: Word(32n), +h: {U32.is_eq(c, b) == False{} : Bool}) ->
  {Put(Put(m, b, i, x), c, j, y) == Put(Put(m, c, j, y), b, i, x) : Mm.Buffers}:
  K.trans3(Mm.Buffers, Put(Put(m, b, i, x), c, j, y), Put.at(Mm.Buffers.at(m, c), Put(m, b, i, x), c, j, y), Put.at(Mm.Buffers.at(m, b), Put(m, c, j, y), b, i, x), Put(Put(m, c, j, y), b, i, x),
    Equal.cong(Maybe<&2, Mm.Buffer>, Mm.Buffers, q => Put.at(q, Put(m, b, i, x), c, j, y), Mm.Buffers.at(Put(m, b, i, x), c), Mm.Buffers.at(m, c), put.at(Mm.Buffers.at(m, b), m, b, c, i, x, h)),
    swap.two.go(Mm.Buffers.at(m, b), Mm.Buffers.at(m, c), m, b, c, i, j, x, y, h),
    Equal.cong(Maybe<&2, Mm.Buffer>, Mm.Buffers, q => Put.at(q, Put(m, c, j, y), b, i, x), Mm.Buffers.at(m, b), Mm.Buffers.at(Put(m, c, j, y), b),
      Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Put(m, c, j, y), b), Mm.Buffers.at(m, b), put.at(Mm.Buffers.at(m, c), m, c, b, j, y, not.sym(b, c, h)))))

# Words that are apart
# --------------------

def swap.if(same: Bool, +m: Mm.Buffers, +b: U32, +c: U32, +i: U32, +j: U32, +x: Word(32n), +y: Word(32n), +e: {U32.is_eq(b, c) == same : Bool},
  h: Yes(Bool.not(same) || Bool.not(U32.is_eq(i, j)) || False{})) -> {Put(Put(m, b, i, x), c, j, y) == Put(Put(m, c, j, y), b, i, x) : Mm.Buffers}:
  match same:
    case False{}:
      swap.two(m, b, c, i, j, x, y, not.sym(c, b, e))
    case True{}:
      %U.u32.eq(b, c, e) : {Put(Put(m, b, i, x), _, j, y) == Put(Put(m, _, j, y), b, i, x) : Mm.Buffers}
      swap.one(Mm.Buffers.at(m, b), m, b, i, j, x, y, {==}, not.sym(j, i, K.not.t(U32.is_eq(i, j), (%K.or.f(Bool.not(U32.is_eq(i, j))) : Yes(_); h))))

def Ev.touch(e: Ev) -> Maybe<&2, T.Touch>:
  match e:
    case Ev.none{}:
      None{}
    case Ev.read{b, i}:
      Some{T.Touch{False{}, b, i}}
    case Ev.write{b, i, _}:
      Some{T.Touch{True{}, b, i}}

def Are.apart(x: Maybe<&2, T.Touch>, y: Maybe<&2, T.Touch>) -> Data:
  match x y:
    case Some{a} Some{b}:
      Yes(T.Touch.is_apart(a, b))
    case _ _:
      Unit

# LAW: what two lanes that are apart do has no order
def do.swap(e: Ev, g: Ev, +m: Mm.Buffers, h: Are.apart(Ev.touch(e), Ev.touch(g))) -> {Do(g, Do(e, m)) == Do(e, Do(g, m)) : Mm.Buffers}:
  match e g:
    case Ev.none{} Ev.none{}:
      {==}
    case Ev.none{} Ev.read{_, _}:
      {==}
    case Ev.none{} Ev.write{_, _, _}:
      {==}
    case Ev.read{_, _} Ev.none{}:
      {==}
    case Ev.read{_, _} Ev.read{_, _}:
      {==}
    case Ev.read{_, _} Ev.write{_, _, _}:
      {==}
    case Ev.write{_, _, _} Ev.none{}:
      {==}
    case Ev.write{_, _, _} Ev.read{_, _}:
      {==}
    case Ev.write{+b, +i, +x} Ev.write{+c, +j, +y}:
      swap.if(U32.is_eq(b, c), m, b, c, i, j, x, y, {==}, h)

# Marks
# -----

def settled.read(q: Maybe<&2, Mm.Buffer>, +bs: Mm.Buffers, +b: U32, +i: U32, +me: Mm.Self, e: {Mm.Buffers.at(bs, b) == q : Maybe<&2, Mm.Buffer>}) ->
  {Mm.Buffers.settle(Read.at(q, bs, b, i, me)) == Mm.Buffers.settle(bs) : Mm.Buffers}:
  match q:
    case None{}:
      {==}
    case Some{+d}:
      K.trans3(Mm.Buffers, Mm.Buffers.settle(Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, me))), Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.settle(Al.Buffer.read_by(d, i, me))),
        Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.settle(d)), Mm.Buffers.settle(bs), Al.settle.with(bs, b, Al.Buffer.read_by(d, i, me)),
        Equal.cong(Mm.Buffer, Mm.Buffers, z => Mm.Buffers.with(Mm.Buffers.settle(bs), b, z), Mm.Buffer.settle(Al.Buffer.read_by(d, i, me)), Mm.Buffer.settle(d), Al.settle.load(d, i, me)),
        Al.with.same(Mm.Buffers.settle(bs), b, Mm.Buffer.settle(d), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(bs), b), Al.Settled(Mm.Buffers.at(bs, b)), Some{Mm.Buffer.settle(d)},
          Al.settle.at(bs, b), Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, Mm.Buffer>, z => Al.Settled(z), Mm.Buffers.at(bs, b), Some{d}, e))))

def settled.write.go(q: Maybe<&2, Mm.Buffer>, +bs: Mm.Buffers, +b: U32, +i: U32, +x: Word(32n), +me: Mm.Self) ->
  {Mm.Buffers.settle(Write.at(q, bs, b, i, x, me)) == Put.at(Al.Settled(q), Mm.Buffers.settle(bs), b, i, x) : Mm.Buffers}:
  match q:
    case None{}:
      {==}
    case Some{+d}:
      Equal.trans(Mm.Buffers, Mm.Buffers.settle(Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, x, me))), Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.settle(Al.Buffer.written_by(d, i, x, me))),
        Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.with_word(Mm.Buffer.settle(d), i, x)), Al.settle.with(bs, b, Al.Buffer.written_by(d, i, x, me)),
        Equal.cong(Mm.Buffer, Mm.Buffers, z => Mm.Buffers.with(Mm.Buffers.settle(bs), b, z), Mm.Buffer.settle(Al.Buffer.written_by(d, i, x, me)), Mm.Buffer.with_word(Mm.Buffer.settle(d), i, x), Al.settle.store(d, i, x, me)))

# LAW: without the marks, a step does what it does to the buffers without marks
def settled(e: Ev, +me: Mm.Self, +bs: Mm.Buffers) -> {Mm.Buffers.settle(Act(e, me, bs)) == Do(e, Mm.Buffers.settle(bs)) : Mm.Buffers}:
  match e:
    case Ev.none{}:
      {==}
    case Ev.read{+b, +i}:
      settled.read(Mm.Buffers.at(bs, b), bs, b, i, me, {==})
    case Ev.write{+b, +i, +x}:
      Equal.trans(Mm.Buffers, Mm.Buffers.settle(Write.at(Mm.Buffers.at(bs, b), bs, b, i, x, me)), Put.at(Al.Settled(Mm.Buffers.at(bs, b)), Mm.Buffers.settle(bs), b, i, x), Put(Mm.Buffers.settle(bs), b, i, x),
        settled.write.go(Mm.Buffers.at(bs, b), bs, b, i, x, me),
        Equal.cong(Maybe<&2, Mm.Buffer>, Mm.Buffers, q => Put.at(q, Mm.Buffers.settle(bs), b, i, x), Al.Settled(Mm.Buffers.at(bs, b)), Mm.Buffers.at(Mm.Buffers.settle(bs), b),
          Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(bs), b), Al.Settled(Mm.Buffers.at(bs, b)), Al.settle.at(bs, b))))
