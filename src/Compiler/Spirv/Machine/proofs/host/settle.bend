import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Spirv/impl.bend as Sv
import ../../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../../../Spirv/shared/lane.bend as Ln
import ../../../../../Spirv/shared/proofs/alone.bend as Al
import ../../../../../Shared/proofs/split.bend as By
import ../../../Link/proofs/terms.bend as Te

# The host looks at no mark
# =========================
#
# What it does on the buffers with no marks is what it does on the buffers, but for the marks.

def Still(m: Maybe<&2, Mm.Buffers>) -> Maybe<&2, Mm.Buffers>:
  Maybe.map(&2, Mm.Buffers, Mm.Buffers, b => Mm.Buffers.settle(b), m)

def twice.tree(t: Tr.Tree<Mm.Buffer>) -> {Mm.Buffers.settle.go(Mm.Buffers.settle.go(t)) == Mm.Buffers.settle.go(t) : Tr.Tree<Mm.Buffer>}:
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.leaf{+b}:
      Equal.cong(Mm.Buffer, Tr.Tree<Mm.Buffer>, x => Tr.Tree.leaf{x}, Mm.Buffer.settle(Mm.Buffer.settle(b)), Mm.Buffer.settle(b), {\{Mm.Buffer: _ => _ => _ => {==}; \{}} : @b2: Mm.Buffer -> {Mm.Buffer.settle(Mm.Buffer.settle(b2)) == Mm.Buffer.settle(b2) : Mm.Buffer}}(b))
    case Tr.Tree.node{+a, +b}:
      +c = Mm.Buffers.settle.go(a)
      +d = Mm.Buffers.settle.go(b)
      -t1 = Mm.Buffers.settle.go(d)
      %Al.node.hi(Mm.Buffer, t1, d, c, twice.tree(b)) : {Tr.Tree.node{Mm.Buffers.settle.go(c), t1} == _ : Tr.Tree<Mm.Buffer>}
      Al.node.lo(Mm.Buffer, Mm.Buffers.settle.go(c), c, t1, twice.tree(a))

def twice(bs: Mm.Buffers) -> {Mm.Buffers.settle(Mm.Buffers.settle(bs)) == Mm.Buffers.settle(bs) : Mm.Buffers}:
  match bs:
    case Mm.Buffers{+t}:
      %twice.tree(t) : {Mm.Buffers{Mm.Buffers.settle.go(Mm.Buffers.settle.go(t))} == Mm.Buffers{_} : Mm.Buffers}
      {==}

# LAW
def control(+bs: Mm.Buffers, +n: U32) -> {Sv.Spirv.control(Mm.Buffers.settle(bs), n) == Sv.Spirv.control(bs, n) : U32}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(bs), 0), Al.Settled(Mm.Buffers.at(bs, 0)), Al.settle.at(bs, 0)) :
    {Maybe.default(&2, U32, Maybe.map(&2, Mm.Buffer, U32, b => U32{Mm.Buffer.word(b, n)}, _), 0) == Sv.Spirv.control(bs, n) : U32}
  By.maybe(Mm.Buffer, Mm.Buffers.at(bs, 0), m => {Maybe.default(&2, U32, Maybe.map(&2, Mm.Buffer, U32, b2 => U32{Mm.Buffer.word(b2, n)}, Al.Settled(m)), 0) == Maybe.default(&2, U32, Maybe.map(&2, Mm.Buffer, U32, b2 => U32{Mm.Buffer.word(b2, n)}, m), 0) : U32}, {==}, +b2 => (%Al.word.settle(b2, n) : {U32{Mm.Buffer.word(Mm.Buffer.settle(b2), n)} == U32{_} : U32}; {==}))

# LAW
def with_control(+bs: Mm.Buffers, +n: U32, +x: U32) -> {Sv.Spirv.with_control(Mm.Buffers.settle(bs), n, x) == Mm.Buffers.settle(Sv.Spirv.with_control(bs, n, x)) : Mm.Buffers}:
  -t1 = Mm.Buffers.settle(bs)
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t1, 0), Al.Settled(Mm.Buffers.at(bs, 0)), Al.settle.at(bs, 0)) :
    {Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(t1, 0, Sv.Spirv.with_word(b, n, x)), _), t1)
      == Mm.Buffers.settle(Sv.Spirv.with_control(bs, n, x)) : Mm.Buffers}
  By.maybe(Mm.Buffer, Mm.Buffers.at(bs, 0), m => {Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b2 => Mm.Buffers.with(t1, 0, Sv.Spirv.with_word(b2, n, x)), Al.Settled(m)), t1) == Mm.Buffers.settle(Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b2 => Mm.Buffers.with(bs, 0, Sv.Spirv.with_word(b2, n, x)), m), bs)) : Mm.Buffers}, {==}, +b2 => (+t2 = Sv.Spirv.with_word(b2, n, x); -t3 = Mm.Buffers.settle(Mm.Buffers.with(bs, 0, t2)); (%{\{U32: w => Al.settle.word(b2, n, w); \{}} : @x2: U32 -> {Mm.Buffer.settle(Sv.Spirv.with_word(b2, n, x2)) == Sv.Spirv.with_word(Mm.Buffer.settle(b2), n, x2) : Mm.Buffer}}(x) : {Mm.Buffers.with(t1, 0, _) == t3 : Mm.Buffers}; Equal.sym(Mm.Buffers, t3, Mm.Buffers.with(t1, 0, Mm.Buffer.settle(t2)), Al.settle.with(bs, 0, t2)))))

def bytes.of(k: Nat, +at: U32, +n: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>) ->
  {Sv.Spirv.bytes(k, at, Mm.Buffer{n, ws, Tr.Tree.none{}}) == Sv.Spirv.bytes(k, at, Mm.Buffer{n, ws, cs}) : List<&2, Word(8n)>}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      +w = Mm.Buffer.word(Mm.Buffer{n, ws, cs}, at)
      +l = Sd.Word.low(16n, 16n, w)
      +h = Sd.Word.high(16n, 16n, w)
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, r => Con{Sd.Word.low(8n, 8n, l), Con{Sd.Word.high(8n, 8n, l), Con{Sd.Word.low(8n, 8n, h), Con{Sd.Word.high(8n, 8n, h), r}}}},
        Sv.Spirv.bytes(p, U32.inc(at), Mm.Buffer{n, ws, Tr.Tree.none{}}), Sv.Spirv.bytes(p, U32.inc(at), Mm.Buffer{n, ws, cs}), bytes.of(p, U32.inc(at), n, ws, cs))

# LAW
def said(+bs: Mm.Buffers, +a: U32, +n: U32) -> {Sv.Spirv.said(Mm.Buffers.settle(bs), a, n) == Sv.Spirv.said(bs, a, n) : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(bs), 1), Al.Settled(Mm.Buffers.at(bs, 1)), Al.settle.at(bs, 1)) :
    {Maybe.bind(&2, Mm.Buffer, List<&2, Word(8n)>, _, b => Sv.Spirv.read(b, a, n)) == Sv.Spirv.said(bs, a, n) : Maybe<&2, List<&2, Word(8n)>>}
  By.maybe(Mm.Buffer, Mm.Buffers.at(bs, 1), m => {Maybe.bind(&2, Mm.Buffer, List<&2, Word(8n)>, Al.Settled(m), b2 => Sv.Spirv.read(b2, a, n)) == Maybe.bind(&2, Mm.Buffer, List<&2, Word(8n)>, m, b2 => Sv.Spirv.read(b2, a, n)) : Maybe<&2, List<&2, Word(8n)>>}, {==}, b2 => {\{Mm.Buffer: +s => +ws => +cs => (+k = U32.to_nat(Ln.U32.div4(U32.add(n, 3))); Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, x => Bool.pick(Maybe<&2, List<&2, Word(8n)>>, Sv.Spirv.has(Mm.Buffer{s, ws, cs}, a, n), Some{List.take(&2, Word(8n), x, U32.to_nat(n))}, None{}), Sv.Spirv.bytes(k, Ln.U32.div4(a), Mm.Buffer{s, ws, Tr.Tree.none{}}), Sv.Spirv.bytes(k, Ln.U32.div4(a), Mm.Buffer{s, ws, cs}), bytes.of(k, Ln.U32.div4(a), s, ws, cs))); \{}} : @b3: Mm.Buffer -> {Sv.Spirv.read(Mm.Buffer.settle(b3), a, n) == Sv.Spirv.read(b3, a, n) : Maybe<&2, List<&2, Word(8n)>>}}(b2))

# The input
# ---------

def write(xs: List<&2, Word(8n)>, +at: U32, b: Mm.Buffer) -> {Sv.Spirv.write(xs, at, Mm.Buffer.settle(b)) == Mm.Buffer.settle(Sv.Spirv.write(xs, at, b)) : Mm.Buffer}:
  match xs b:
    case Nil{} Mm.Buffer{_, _, _}:
      {==}
    case Con{_, Nil{}} Mm.Buffer{_, _, _}:
      {==}
    case Con{_, Con{_, Nil{}}} Mm.Buffer{_, _, _}:
      {==}
    case Con{_, Con{_, Con{_, Nil{}}}} Mm.Buffer{_, _, _}:
      {==}
    case Con{+x, Con{+y, Con{+z, Con{+t, +rest}}}} Mm.Buffer{+n, +ws, +cs}:
      write(rest, U32.inc(at), Mm.Buffer.with_word(b, at, Te.cat.cat2(x, y, z, t)))

def Put(+cs: Mm.Buffers, +a: U32, +m: U32, +xs: List<&2, Word(8n)>, b: Maybe<&2, Mm.Buffer>) -> Maybe<&2, Mm.Buffers>:
  Maybe.bind(&2, Mm.Buffer, Mm.Buffers, b, +b => Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(b, a, m), Some{Mm.Buffers.with(cs, 1, Sv.Spirv.write(xs, Ln.U32.div4(a), b))}, None{}))

def put.pick(p: Bool, +cs: Mm.Buffers, +b: Mm.Buffer) -> {Bool.pick(Maybe<&2, Mm.Buffers>, p, Some{Mm.Buffers.with(Mm.Buffers.settle(cs), 1, Mm.Buffer.settle(b))}, None{})
  == Still(Bool.pick(Maybe<&2, Mm.Buffers>, p, Some{Mm.Buffers.with(cs, 1, b)}, None{})) : Maybe<&2, Mm.Buffers>}:
  match p:
    case True{}:
      -t1 = Mm.Buffers.with(Mm.Buffers.settle(cs), 1, Mm.Buffer.settle(b))
      %Equal.sym(Mm.Buffers, Mm.Buffers.settle(Mm.Buffers.with(cs, 1, b)), t1, Al.settle.with(cs, 1, b)) : {Some{t1} == Some{_} : Maybe<&2, Mm.Buffers>}
      {==}
    case False{}:
      {==}

def Grow(+bs: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, b: Maybe<&2, Mm.Buffer>) -> Maybe<&2, Mm.Buffers>:
  Maybe.map(&2, Mm.Buffer, Mm.Buffers, +b => Sv.Spirv.with_pages(bs, a, b, Sv.Spirv.grown(x, Sv.Spirv.pages(b), n, most)), b)
