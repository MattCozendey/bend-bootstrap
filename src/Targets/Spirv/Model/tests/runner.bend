import Base
import ../../../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/tree.bend as Tr
import ../shared/memory.bend as Mm
import ../shared/dispatch.bend as Ds
import ../shared/decode.bend as De
import ../shared/valid.bend as Va

# The runner of single dispatches
# ===============================
#
# The input, in words of 32 bits, the lowest byte first: the groups in x, y and z; which order the lanes take (0: one after the
# other; else a seed of an order); 1 when floats are exact even if the module does not ask for that, 2 to
# validate the module alone, else 0; how many words the name of the entry point has, and these; how many buffers there are, and of
# each its binding, how many words it has, and these; then the module.
#
# The output, in words too: 0 when the dispatch ended, 1 when the model does not cover it, 2 when the module does not decode, 3
# when it did not end, 4 when it is not valid; after 0, the words of each buffer, in the order of the input.

def Words.of(bs: List<&2, Word(8n)>) -> List<&2, U32>:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Con{U32{Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, d)))}, Words.of(rest)}
    case _:
      Nil{}

def Word.bytes(+w: Word(32n), rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  +h = Sd.Word.high(16n, 16n, w)
  +l = Sd.Word.low(16n, 16n, w)
  Con{Sd.Word.low(8n, 8n, l), Con{Sd.Word.high(8n, 8n, l), Con{Sd.Word.low(8n, 8n, h), Con{Sd.Word.high(8n, 8n, h), rest}}}}

def U32.bytes(n: U32, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case U32{w}:
      Word.bytes(w, rest)

# the words that a list starts with, and those after them
type Cut is Data:
  Cut{xs: List<&2, U32>, rest: List<&2, U32>}

def Cut.at(ws: List<&2, U32>, +n: U32) -> Cut:
  +xs = ws
  Cut{List.take(&2, U32, xs, U32.to_nat(n)), List.drop(&2, U32, xs, U32.to_nat(n))}

def Words.tree(ws: List<&2, U32>, +n: U32, t: Tr.Tree<Word(32n)>) -> Tr.Tree<Word(32n)>:
  match ws:
    case Nil{}:
      t
    case Con{U32{w}, rest}:
      Words.tree(rest, U32.inc(n), Tr.Tree.set(Word(32n), t, n, w))

# the buffers, their bindings and how many words each has, and the words after them
type Setup is Data:
  Setup{t: Tr.Tree<Mm.Buffer>, sizes: List<&2, U32>, rest: List<&2, U32>}

def Setup.with(s: Setup, +b: U32, +n: U32, xs: List<&2, U32>) -> Setup:
  match s:
    case Setup{t, ns, rest}:
      Setup{Tr.Tree.set(Mm.Buffer, t, b, Mm.Buffer{n, Words.tree(xs, 0, Tr.Tree.none{}), Tr.Tree.none{}}), Con{b, Con{n, ns}}, rest}

def Setup.cut(c: Cut, k: List<&2, U32> -> Setup, b: U32, n: U32) -> Setup:
  match c:
    case Cut{xs, rest}:
      Setup.with(k(rest), b, n, xs)

def Setup.read(k: Nat, ws: List<&2, U32>) -> Setup:
  match k ws:
    case 1n+p Con{b, Con{+n, rest}}:
      Setup.cut(Cut.at(rest, n), r => Setup.read(p, r), b, n)
    case _ ws:
      Setup{Tr.Tree.none{}, Nil{}, ws}

# numbers from a seed, for the order of the lanes
def Order.of(k: Nat, +seed: U32) -> List<&2, Nat>:
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      +next = U32.add(U32.mul(seed, 1664525), 1013904223)
      Con{U32.to_nat(U32.mod(U32.div(next, 65536), 4096)), Order.of(p, next)}

def Order.new(+seed: U32) -> List<&2, Nat>:
  Bool.pick(List<&2, Nat>, U32.is_eq(seed, 0), Nil{}, Order.of(U32.to_nat(100000), seed))

def Buffer.words(k: Nat, +n: U32, +b: Mm.Buffer, more: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k:
    case 0n:
      more
    case 1n+p:
      Word.bytes(Mm.Buffer.word(b, n), Buffer.words(p, U32.inc(n), b, more))

def Buffer.show(b: Maybe<&2, Mm.Buffer>, n: U32, more: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match b:
    case Some{c}:
      Buffer.words(U32.to_nat(n), 0, c, more)
    case None{}:
      more

def Buffers.show(sizes: List<&2, U32>, +bs: Mm.Buffers) -> List<&2, Word(8n)>:
  match sizes:
    case Con{b, Con{n, rest}}:
      Buffer.show(Mm.Buffers.at(bs, b), n, Buffers.show(rest, bs))
    case _:
      Nil{}

def Ran.show(r: Ds.Ran, sizes: List<&2, U32>) -> List<&2, Word(8n)>:
  match r:
    case Ds.Ran{Ds.Run.unsupported{}, _, _}:
      U32.bytes(1, Nil{})
    case Ds.Ran{Ds.Run.on{Nil{}, bs}, _, _}:
      U32.bytes(0, Buffers.show(sizes, bs))
    case _:
      U32.bytes(3, Nil{})

def Module.with_exact(m: Sx.Module, x: U32) -> Sx.Module:
  match m:
    case Sx.Module{n, f, s, e, cs, gs, fs}:
      Sx.Module{n, f, s, e || U32.is_eq(x, 1), cs, gs, fs}

def Setup.run(s: Setup, groups: Sx.Three, seed: U32, x: U32, name: List<&2, U32>) -> List<&2, Word(8n)>:
  match s:
    case Setup{t, sizes, ws}:
      Maybe.default(&2, List<&2, Word(8n)>, Maybe.map(&2, Sx.Module, List<&2, Word(8n)>,
        +m => Ran.show(Ds.Run.go(U32.to_nat(100000000), Ds.Run.new(m, Ds.Code.of(m), groups, U32.to_nat(100000000), Mm.Buffers{t}), Ds.Code.of(m),
          Order.new(seed)), sizes), Maybe.map(&2, Sx.Module, Sx.Module, m => Module.with_exact(m, x), De.Module.decode(ws, name))), U32.bytes(2, Nil{}))

def Setup.validate(s: Setup, name: List<&2, U32>) -> List<&2, Word(8n)>:
  match s:
    case Setup{_, _, ws}:
      U32.bytes(Bool.pick(U32, Va.Module.is_valid(ws, name), 0, 4), Nil{})

def Setup.pick(only: Bool, s: Setup, groups: Sx.Three, seed: U32, x: U32, name: List<&2, U32>) -> List<&2, Word(8n)>:
  match only:
    case True{}:
      Setup.validate(s, name)
    case False{}:
      Setup.run(s, groups, seed, x, name)

def Setup.count(ws: List<&2, U32>, groups: Sx.Three, seed: U32, +x: U32, name: List<&2, U32>) -> List<&2, Word(8n)>:
  match ws:
    case Con{k, rest}:
      Setup.pick(U32.is_eq(x, 2), Setup.read(U32.to_nat(k), rest), groups, seed, x, name)
    case Nil{}:
      Nil{}

def Setup.named(c: Cut, groups: Sx.Three, seed: U32, x: U32) -> List<&2, Word(8n)>:
  match c:
    case Cut{name, rest}:
      Setup.count(rest, groups, seed, x, name)

def Setup.of(ws: List<&2, U32>) -> List<&2, Word(8n)>:
  match ws:
    case Con{x, Con{y, Con{z, Con{seed, Con{e, Con{n, rest}}}}}}:
      Setup.named(Cut.at(rest, n), Sx.Three{x, y, z}, seed, e)
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Setup.of(Words.of(i))
