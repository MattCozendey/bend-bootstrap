import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Spirv/impl.bend as Sv
import ../../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../../../Spirv/shared/lane.bend as Ln
import ../../../../../Spirv/shared/proofs/alone.bend as Al
import ../../../../../Shared/proofs/split.bend as By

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
      Equal.trans(Tr.Tree<Mm.Buffer>, Tr.Tree.node{Mm.Buffers.settle.go(c), Mm.Buffers.settle.go(d)}, Tr.Tree.node{c, Mm.Buffers.settle.go(d)}, Tr.Tree.node{c, d},
        Al.node.lo(Mm.Buffer, Mm.Buffers.settle.go(c), c, Mm.Buffers.settle.go(d), twice.tree(a)), Al.node.hi(Mm.Buffer, Mm.Buffers.settle.go(d), d, c, twice.tree(b)))

def twice(bs: Mm.Buffers) -> {Mm.Buffers.settle(Mm.Buffers.settle(bs)) == Mm.Buffers.settle(bs) : Mm.Buffers}:
  match bs:
    case Mm.Buffers{+t}:
      Equal.cong(Tr.Tree<Mm.Buffer>, Mm.Buffers, x => Mm.Buffers{x}, Mm.Buffers.settle.go(Mm.Buffers.settle.go(t)), Mm.Buffers.settle.go(t), twice.tree(t))

# LAW
def control(+bs: Mm.Buffers, +n: U32) -> {Sv.Spirv.control(Mm.Buffers.settle(bs), n) == Sv.Spirv.control(bs, n) : U32}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(bs), 0), Al.Settled(Mm.Buffers.at(bs, 0)), Al.settle.at(bs, 0)) :
    {Maybe.default(&2, U32, Maybe.map(&2, Mm.Buffer, U32, b => U32{Mm.Buffer.word(b, n)}, _), 0) == Sv.Spirv.control(bs, n) : U32}
  By.maybe(Mm.Buffer, Mm.Buffers.at(bs, 0), m => {Maybe.default(&2, U32, Maybe.map(&2, Mm.Buffer, U32, b2 => U32{Mm.Buffer.word(b2, n)}, Al.Settled(m)), 0) == Maybe.default(&2, U32, Maybe.map(&2, Mm.Buffer, U32, b2 => U32{Mm.Buffer.word(b2, n)}, m), 0) : U32}, {==}, +b2 => Equal.cong(Word(32n), U32, x => U32{x}, Mm.Buffer.word(Mm.Buffer.settle(b2), n), Mm.Buffer.word(b2, n), Al.word.settle(b2, n)))

# LAW
def with_control(+bs: Mm.Buffers, +n: U32, +x: U32) -> {Sv.Spirv.with_control(Mm.Buffers.settle(bs), n, x) == Mm.Buffers.settle(Sv.Spirv.with_control(bs, n, x)) : Mm.Buffers}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(bs), 0), Al.Settled(Mm.Buffers.at(bs, 0)), Al.settle.at(bs, 0)) :
    {Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(Mm.Buffers.settle(bs), 0, Sv.Spirv.with_word(b, n, x)), _), Mm.Buffers.settle(bs))
      == Mm.Buffers.settle(Sv.Spirv.with_control(bs, n, x)) : Mm.Buffers}
  By.maybe(Mm.Buffer, Mm.Buffers.at(bs, 0), m => {Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b2 => Mm.Buffers.with(Mm.Buffers.settle(bs), 0, Sv.Spirv.with_word(b2, n, x)), Al.Settled(m)), Mm.Buffers.settle(bs)) == Mm.Buffers.settle(Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b2 => Mm.Buffers.with(bs, 0, Sv.Spirv.with_word(b2, n, x)), m), bs)) : Mm.Buffers}, {==}, +b2 => (%{\{U32: w => Al.settle.word(b2, n, w); \{}} : @x2: U32 -> {Mm.Buffer.settle(Sv.Spirv.with_word(b2, n, x2)) == Sv.Spirv.with_word(Mm.Buffer.settle(b2), n, x2) : Mm.Buffer}}(x) : {Mm.Buffers.with(Mm.Buffers.settle(bs), 0, _) == Mm.Buffers.settle(Mm.Buffers.with(bs, 0, Sv.Spirv.with_word(b2, n, x))) : Mm.Buffers}; Equal.sym(Mm.Buffers, Mm.Buffers.settle(Mm.Buffers.with(bs, 0, Sv.Spirv.with_word(b2, n, x))), Mm.Buffers.with(Mm.Buffers.settle(bs), 0, Mm.Buffer.settle(Sv.Spirv.with_word(b2, n, x))), Al.settle.with(bs, 0, Sv.Spirv.with_word(b2, n, x)))))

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
  By.maybe(Mm.Buffer, Mm.Buffers.at(bs, 1), m => {Maybe.bind(&2, Mm.Buffer, List<&2, Word(8n)>, Al.Settled(m), b2 => Sv.Spirv.read(b2, a, n)) == Maybe.bind(&2, Mm.Buffer, List<&2, Word(8n)>, m, b2 => Sv.Spirv.read(b2, a, n)) : Maybe<&2, List<&2, Word(8n)>>}, {==}, +b2 => {\{Mm.Buffer: +s => +ws => +cs => (+k = U32.to_nat(Ln.U32.div4(U32.add(n, 3))); Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, x => Bool.pick(Maybe<&2, List<&2, Word(8n)>>, Sv.Spirv.has(Mm.Buffer{s, ws, cs}, a, n), Some{List.take(&2, Word(8n), x, U32.to_nat(n))}, None{}), Sv.Spirv.bytes(k, Ln.U32.div4(a), Mm.Buffer{s, ws, Tr.Tree.none{}}), Sv.Spirv.bytes(k, Ln.U32.div4(a), Mm.Buffer{s, ws, cs}), bytes.of(k, Ln.U32.div4(a), s, ws, cs))); \{}} : @b3: Mm.Buffer -> {Sv.Spirv.read(Mm.Buffer.settle(b3), a, n) == Sv.Spirv.read(b3, a, n) : Maybe<&2, List<&2, Word(8n)>>}}(b2))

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
      write(rest, U32.inc(at), Mm.Buffer.with_word(b, at, Sd.Word.cat(8n, 24n, x, Sd.Word.cat(8n, 16n, y, Sd.Word.cat(8n, 8n, z, t)))))

def Put(+cs: Mm.Buffers, +a: U32, +m: U32, +xs: List<&2, Word(8n)>, b: Maybe<&2, Mm.Buffer>) -> Maybe<&2, Mm.Buffers>:
  Maybe.bind(&2, Mm.Buffer, Mm.Buffers, b, +b => Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(b, a, m), Some{Mm.Buffers.with(cs, 1, Sv.Spirv.write(xs, Ln.U32.div4(a), b))}, None{}))

def put.pick(p: Bool, +cs: Mm.Buffers, +b: Mm.Buffer) -> {Bool.pick(Maybe<&2, Mm.Buffers>, p, Some{Mm.Buffers.with(Mm.Buffers.settle(cs), 1, Mm.Buffer.settle(b))}, None{})
  == Still(Bool.pick(Maybe<&2, Mm.Buffers>, p, Some{Mm.Buffers.with(cs, 1, b)}, None{})) : Maybe<&2, Mm.Buffers>}:
  match p:
    case True{}:
      Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffers>, x => Some{x}, Mm.Buffers.with(Mm.Buffers.settle(cs), 1, Mm.Buffer.settle(b)), Mm.Buffers.settle(Mm.Buffers.with(cs, 1, b)),
        Equal.sym(Mm.Buffers, Mm.Buffers.settle(Mm.Buffers.with(cs, 1, b)), Mm.Buffers.with(Mm.Buffers.settle(cs), 1, Mm.Buffer.settle(b)), Al.settle.with(cs, 1, b)))
    case False{}:
      {==}

# LAW
def put(+bs: Mm.Buffers, +a: U32, +n: U32, +xs: List<&2, Word(8n)>) -> {Sv.Spirv.put(Mm.Buffers.settle(bs), a, n, xs) == Still(Sv.Spirv.put(bs, a, n, xs)) : Maybe<&2, Mm.Buffers>}:
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  +m = U32.and(U32.add(k, 3), 4294967292)
  +cs = Sv.Spirv.with_control(bs, 4, k)
  %Equal.sym(Mm.Buffers, Sv.Spirv.with_control(Mm.Buffers.settle(bs), 4, k), Mm.Buffers.settle(cs), with_control(bs, 4, k)) :
    {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(n, k), Some{_}, Put(_, a, m, xs, Mm.Buffers.at(_, 1))) == Still(Sv.Spirv.put(bs, a, n, xs)) : Maybe<&2, Mm.Buffers>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(cs), 1), Al.Settled(Mm.Buffers.at(cs, 1)), Al.settle.at(cs, 1)) :
    {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(n, k), Some{Mm.Buffers.settle(cs)}, Put(Mm.Buffers.settle(cs), a, m, xs, _)) == Still(Sv.Spirv.put(bs, a, n, xs)) : Maybe<&2, Mm.Buffers>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Put(Mm.Buffers.settle(cs), a, m, xs, Al.Settled(Mm.Buffers.at(cs, 1))), Still(Put(cs, a, m, xs, Mm.Buffers.at(cs, 1))), By.maybe(Mm.Buffer, Mm.Buffers.at(cs, 1), b => {Put(Mm.Buffers.settle(cs), a, m, xs, Al.Settled(b)) == Still(Put(cs, a, m, xs, b)) : Maybe<&2, Mm.Buffers>}, {==}, +d => (+at = Ln.U32.div4(a); %Equal.sym(Bool, Sv.Spirv.has(Mm.Buffer.settle(d), a, m), Sv.Spirv.has(d, a, m), Equal.cong(U32, Bool, s => Bool.and(Bool.and(Ln.U32.fits(a, 3), Bool.not(U32.is_lt(s, Ln.U32.div4(a)))), Bool.not(U32.is_lt(U32.mul(U32.sub(s, Ln.U32.div4(a)), 4), m))), Mm.Buffer.size(Mm.Buffer.settle(d)), Mm.Buffer.size(d), Al.size.settle(d))) : {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{Mm.Buffers.with(Mm.Buffers.settle(cs), 1, Sv.Spirv.write(xs, at, Mm.Buffer.settle(d)))}, None{}) == Still(Put(cs, a, m, xs, Some{d})) : Maybe<&2, Mm.Buffers>}; %Equal.sym(Mm.Buffer, Sv.Spirv.write(xs, at, Mm.Buffer.settle(d)), Mm.Buffer.settle(Sv.Spirv.write(xs, at, d)), write(xs, at, d)) : {Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(d, a, m), Some{Mm.Buffers.with(Mm.Buffers.settle(cs), 1, _)}, None{}) == Still(Put(cs, a, m, xs, Some{d})) : Maybe<&2, Mm.Buffers>}; put.pick(Sv.Spirv.has(d, a, m), cs, Sv.Spirv.write(xs, at, d))))) :
    {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(n, k), Some{Mm.Buffers.settle(cs)}, _) == Still(Sv.Spirv.put(bs, a, n, xs)) : Maybe<&2, Mm.Buffers>}
  By.bool(U32.is_lt(n, k), p => {Bool.pick(Maybe<&2, Mm.Buffers>, p, Some{Mm.Buffers.settle(cs)}, Still(Put(cs, a, m, xs, Mm.Buffers.at(cs, 1)))) == Still(Bool.pick(Maybe<&2, Mm.Buffers>, p, Some{cs}, Put(cs, a, m, xs, Mm.Buffers.at(cs, 1)))) : Maybe<&2, Mm.Buffers>}, {==}, {==})

def Grow(+bs: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, b: Maybe<&2, Mm.Buffer>) -> Maybe<&2, Mm.Buffers>:
  Maybe.map(&2, Mm.Buffer, Mm.Buffers, +b => Sv.Spirv.with_pages(bs, a, b, Sv.Spirv.grown(x, Sv.Spirv.pages(b), n, most)), b)

# LAW
def grow(+bs: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32) -> {Sv.Spirv.grow(Mm.Buffers.settle(bs), a, n, x, most) == Still(Sv.Spirv.grow(bs, a, n, x, most)) : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.settle(bs), a), Al.Settled(Mm.Buffers.at(bs, a)), Al.settle.at(bs, a)) :
    {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(a, 3), Grow(Mm.Buffers.settle(bs), a, n, x, most, _), None{}) == Still(Sv.Spirv.grow(bs, a, n, x, most)) : Maybe<&2, Mm.Buffers>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Grow(Mm.Buffers.settle(bs), a, n, x, most, Al.Settled(Mm.Buffers.at(bs, a))), Still(Grow(bs, a, n, x, most, Mm.Buffers.at(bs, a))), {\{None: {==}; \{Some: \{Mm.Buffer: +s => +ws => +cs => (+b : Mm.Buffer = Mm.Buffer{s, ws, cs}; +k = Sv.Spirv.grown(x, Sv.Spirv.pages(b), n, most); Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffers>, y => Some{y}, Sv.Spirv.with_pages(Mm.Buffers.settle(bs), a, Mm.Buffer.settle(b), k), Mm.Buffers.settle(Sv.Spirv.with_pages(bs, a, b, k)), {\{Mm.Buffer: _ => +ws2 => +cs2 => (+d : Mm.Buffer = Mm.Buffer{U32.mul(k, 16384), ws2, cs2}; %Al.settle.with(bs, a, d) : {Sv.Spirv.with_control(_, 4, k) == Mm.Buffers.settle(Sv.Spirv.with_control(Mm.Buffers.with(bs, a, d), 4, k)) : Mm.Buffers}; with_control(Mm.Buffers.with(bs, a, d), 4, k)); \{}} : @b2: Mm.Buffer -> {Sv.Spirv.with_pages(Mm.Buffers.settle(bs), a, Mm.Buffer.settle(b2), k) == Mm.Buffers.settle(Sv.Spirv.with_pages(bs, a, b2, k)) : Mm.Buffers}}(b))); \{}}; \{}}} : @m2: Maybe<&2, Mm.Buffer> -> {Grow(Mm.Buffers.settle(bs), a, n, x, most, Al.Settled(m2)) == Still(Grow(bs, a, n, x, most, m2)) : Maybe<&2, Mm.Buffers>}}(Mm.Buffers.at(bs, a))) :
    {Bool.pick(Maybe<&2, Mm.Buffers>, U32.is_lt(a, 3), _, None{}) == Still(Sv.Spirv.grow(bs, a, n, x, most)) : Maybe<&2, Mm.Buffers>}
  By.bool(U32.is_lt(a, 3), p => {Bool.pick(Maybe<&2, Mm.Buffers>, p, Still(Grow(bs, a, n, x, most, Mm.Buffers.at(bs, a))), None{}) == Still(Bool.pick(Maybe<&2, Mm.Buffers>, p, Grow(bs, a, n, x, most, Mm.Buffers.at(bs, a)), None{})) : Maybe<&2, Mm.Buffers>}, {==}, {==})
