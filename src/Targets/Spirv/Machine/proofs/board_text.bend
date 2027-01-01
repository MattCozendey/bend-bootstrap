import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./assign.bend as A

# What the lanes read of the board, and what they do with it
# ==========================================================
#
# Each statement is of one lane, l, with its number as a word, on the buffers of the whole dispatch. Two lanes read the same words, so
# they have the same xs, and ./assign.bend says the rest.

# the word i behind the machine of the slice of the lane l
def Slot(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat) -> Maybe<&2, U32>:
  Me.Read(bs, 0, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))))

def Slot.is(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32) -> Data:
  {Slot(bs, two, l, i) == Some{x} : Maybe<&2, U32>}

# the word w of a board in the bank b
def Place(b: Bool, +w: Nat) -> Nat:
  match b:
    case False{}:
      Nat.add(109n, w)
    case True{}:
      Nat.add(114n, w)

# a board of another epoch than e does not count
def Counted(+w: U32, +e: U32) -> U32:
  Bool.pick(U32, U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)), w, 0)

# xs is what n lanes from the number l on show in the bank b
def Shown(xs: List<&2, U32>, +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      K.P2(Sigma<&2, &2, U32, w => K.P2(Slot.is(bs, two, l, Place(b, 0n), w), {x == Counted(w, e) : U32})>, Shown(rest, 1n+l, bs, two, b, e))

def Vars.has(+vs: List<&2, U32>, +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

def Numbers.has(ks: List<&2, U32>, +i: U32) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, rest}:
      Bool.or(U32.is_eq(k, i), Numbers.has(rest, i))

# ws are vs, but for the variables ks
def Vars.but(+ks: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>) -> Type:
  @+i: U32 -> {Numbers.has(ks, i) == False{} : Bool} -> {Me.At(U32, ws, i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}

# the n variables from i on are there
def Vars.there(n: Nat, +i: U32, +vs: List<&2, U32>) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(Maybe.is_some(&2, U32, Me.At(U32, vs, i, 0)), Vars.there(p, U32.inc(i), vs))

# the lane l knows where it is, and reads the bank b in the epoch e
def Knows(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32) -> Data:
  K.P2(A.Yes(Vars.there(U32.to_nat(G.Vars()), 0, vs)), K.P2(Vars.has(vs, G.Me(), Gr.U(l)), K.P2(Vars.has(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))), K.P2(Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))),
    K.P2(Vars.has(vs, Ma.Two(), Gr.U(two)), K.P2(Vars.has(vs, G.Bank(), Me.Bit(b)), Slot.is(bs, two, l, 47n, e)))))))

# Reading
# -------

# the bit k of each of the first n words, as bits of one word
def Column(n: Nat, +k: Nat, xs: List<&2, U32>) -> Word(n):
  match n xs:
    case 0n _:
      WNil{}
    case 1n+p Nil{}:
      WCon{False{}, Column(p, k, Nil{})}
    case 1n+p Con{x, rest}:
      WCon{A.Bit(k, x), Column(p, k, rest)}

def After(n: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match n xs:
    case 0n ys:
      ys
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{_, rest}:
      After(p, rest)

# the variables l and h have the bits k of the first 32 lanes and of the next ones
def Columns.has(+vs: List<&2, U32>, +l: U32, +h: U32, +k: Nat, +xs: List<&2, U32>) -> Data:
  K.P2(Vars.has(vs, l, U32{Column(32n, k, xs)}), Vars.has(vs, h, U32{Column(32n, k, After(32n, xs))}))

# the lane has read the board
def Board.read(+vs: List<&2, U32>, +xs: List<&2, U32>) -> Data:
  K.P2(Vars.has(vs, G.J(), Gr.U(List.length(&2, U32, xs))), K.P2(Columns.has(vs, G.FL(), G.FH(), 0n, xs), K.P2(Columns.has(vs, G.OL(), G.OH(), 2n, xs), K.P2(Columns.has(vs, G.PL(), G.PH(), 3n, xs), Columns.has(vs, G.QL(), G.QH(), 4n, xs)))))

# the pages that all lanes used, as the first lane adds them up, and whether one of them has a full piece
def Pages(xs: List<&2, U32>, t: U32) -> U32:
  match xs:
    case Nil{}:
      t
    case Con{x, rest}:
      Pages(rest, U32.add(t, U32.and(U32.shrn(x, 5n), 2047)))

def Full(xs: List<&2, U32>, u: U32) -> U32:
  match xs:
    case Nil{}:
      u
    case Con{x, rest}:
      Full(rest, U32.or(u, U32.and(U32.shrn(x, 1n), 1)))

# in how many passes: 8 lanes in each
def Passes(n: Nat) -> Nat:
  match n:
    case 8n+(1n+p):
      1n+Passes(1n+p)
    case _:
      1n

def Read.vars() -> List<&2, U32>:
  [G.T(), G.T2(), G.U0(), G.CH(), G.Stage(), G.FL(), G.FH(), G.OL(), G.OH(), G.PL(), G.PH(), G.QL(), G.QH(), G.Eight(0), G.Eight(1), G.Eight(2), G.Eight(3)]

def Cleared(+vs: List<&2, U32>) -> Data:
  K.P2(K.P2(Vars.has(vs, G.T2(), 0), K.P2(Vars.has(vs, G.U0(), 0), Vars.has(vs, G.Stage(), 1))), K.P2(Vars.has(vs, G.FL(), 0), K.P2(Vars.has(vs, G.FH(), 0), K.P2(Vars.has(vs, G.OL(), 0), K.P2(Vars.has(vs, G.OH(), 0), K.P2(Vars.has(vs, G.PL(), 0),
    K.P2(Vars.has(vs, G.PH(), 0), K.P2(Vars.has(vs, G.QL(), 0), K.P2(Vars.has(vs, G.QH(), 0), Vars.has(vs, Ma.Run(), 1))))))))))

# the lanes that count are those of this dispatch, w, that were in the last one too, which had u
def Begins() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+e: U32 -> @+w: Nat -> @+u: Nat ->
    A.Yes(Nat.is_le(w, 64n)) -> A.Yes(Nat.is_le(u, 64n)) -> Knows(vs, bs, two, l, b, e) -> Vars.has(vs, G.Vars(), Gr.U(w)) -> Vars.has(vs, Ma.Run(), 1) -> Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)) ->
      Sigma<List<&2, U32>, ws => {Me.Code.run(G.Group.slice(G.Board.begin()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & Cleared(ws) &
        Vars.has(ws, G.J(), Gr.U(Nat.min(u, w))) & Vars.but(Con{G.J(), Read.vars()}, vs, ws)>

# after some passes of the loop the lane has read the board, no word of a buffer is another one, and it decides next
def Reads() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+e: U32 -> @+xs: List<&2, U32> -> @+q: Nat ->
    A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)) -> Knows(vs, bs, two, l, b, e) -> Cleared(vs) -> Vars.has(vs, G.J(), Gr.U(List.length(&2, U32, xs))) -> Shown(xs, 0n, bs, two, b, e) ->
      Sigma<List<&2, U32>, ws => Board.read(ws, xs) & Vars.has(ws, G.Stage(), 9) & Vars.has(ws, G.T2(), Pages(xs, 0)) & Vars.has(ws, G.U0(), Full(xs, 0)) & Vars.but(Read.vars(), vs, ws) &
        {Lo.Loop.run(Nat.add(Passes(List.length(&2, U32, xs)), q), Ma.V(Ma.Run()), G.Group.slice(G.Group.pass()), Gr.U(l), vs, bs) ==
          Lo.Loop.run(q, Ma.V(Ma.Run()), G.Group.slice(G.Group.pass()), Gr.U(l), ws, bs) : Maybe<&2, Me.St>}>

# Giving
# ------

def Hold.go(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32) -> Maybe<&2, Mm.Buffers>:
  Me.Write(bs, 0, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), x)

# the phases of n entries from the number f on are 1 now
def Marked(n: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat) -> Maybe<&2, Mm.Buffers>:
  match n:
    case 0n:
      Some{bs}
    case 1n+p:
      Maybe.bind(&2, Mm.Buffers, Mm.Buffers, Hold.go(bs, two, l, Nat.add(65n, Nat.double(f)), 1), cs => Marked(p, 1n+f, cs, two, l))

def Give.vars() -> List<&2, U32>:
  [G.T2(), G.KL(), G.KH(), G.Fc()]

# the lane l marks as many of its entries as it gives, from the first one on that is not offered yet. f: how many are offered
def Marks() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+e: U32 -> @+xs: List<&2, U32> -> @+f: Nat -> @+cs: Mm.Buffers ->
    A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)) -> A.Yes(Nat.is_lt(l, List.length(&2, U32, xs))) -> A.Yes(Nat.is_le(A.Open(Gr.Nth(l, xs)), 4n)) -> A.Yes(Nat.is_le(f, 8n)) ->
      Knows(vs, bs, two, l, b, e) -> Board.read(vs, xs) -> Vars.has(vs, G.Fc(), Gr.U(f)) -> Shown(xs, 0n, bs, two, b, e) -> {Marked(A.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>} ->
        Sigma<List<&2, U32>, ws => {Me.Code.run(G.Group.slice(G.Given()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, A.Gives(xs, l)))) &
          Vars.but(Give.vars(), vs, ws)>

# Taking
# ------

def Find.vars() -> List<&2, U32>:
  [G.T2(), G.J(), G.GL(), G.GH(), G.CL(), G.KL()]

# a free lane with an offer for it finds which one it is
def Finds() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+e: U32 -> @+xs: List<&2, U32> ->
    A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)) -> Knows(vs, bs, two, l, b, e) -> Board.read(vs, xs) ->
      Vars.has(vs, G.T2(), Gr.U(A.Frees(A.First(l, xs)))) -> A.Yes(A.Free(Gr.Nth(l, xs))) -> A.Yes(Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs))) ->
        Sigma<List<&2, U32>, ws => Sigma<Nat, j => Sigma<Nat, k => A.Takes(xs, l, j, k) & A.Yes(Nat.is_lt(j, List.length(&2, U32, xs))) &
          {Me.Code.run(G.Bits.find(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, bs}} : Maybe<&2, Me.St>} & Vars.has(ws, G.J(), Gr.U(j)) & Vars.has(ws, G.T2(), Gr.U(k)) & Vars.but(Find.vars(), vs, ws)>>>

# the three questions before that: is the lane free, how many free ones are before it, and how many offers there are
def Asks() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+e: U32 -> @+xs: List<&2, U32> ->
    A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)) -> A.Yes(Nat.is_lt(l, 64n)) -> Knows(vs, bs, two, l, b, e) -> Board.read(vs, xs) ->
      {Me.Exp.eval(G.Bits.mine(G.V(G.FL()), G.V(G.FH())), Gr.U(l), vs, bs) == Some{Me.Bit(A.Free(Gr.Nth(l, xs)))} : Maybe<&2, U32>} &
        {Me.Exp.eval(G.Bits.before(G.V(G.FL()), G.V(G.FH())), Gr.U(l), vs, bs) == Some{Gr.U(A.Frees(A.First(l, xs)))} : Maybe<&2, U32>} &
          {Me.Exp.eval(G.Offers.all(), Gr.U(l), vs, bs) == Some{Gr.U(A.Opens(xs))} : Maybe<&2, U32>}
