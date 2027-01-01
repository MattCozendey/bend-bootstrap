import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./group.bend as Sl
import ./assign.bend as A
import ./board_text.bend as Bt

# The banks of two dispatches, with any number of lanes in each
# =============================================================
#
# These are Banks.fine and Epoch.fine of ../../Build/proofs/lanes_state.bend, said of the words of control. b: the bank that the next dispatch reads.
# A lane knows it by the parity of the dispatches that it was in, word 48 of its slice, and by that of the ones that it was away from, which the
# first lane counts for all lanes from 2^c to 2^(c + 1) - 1 together in its word 90 + c.

# an expression on the slice of a lane
def X(e: Sh.Exp) -> Sh.Exp:
  Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e)

# the number of the highest bit of l
def Class(+l: Nat) -> Nat:
  U32.log2(Gr.U(l))

def Bank.of(+bs: Mm.Buffers, +two: Nat, +b: Bool, +l: Nat) -> Data:
  Sigma<&2, &2, U32, x => Sigma<&2, &2, U32, y => K.P2(Bt.Slot.is(bs, two, l, 48n, x), K.P2(Bt.Slot.is(bs, two, 0n, Nat.add(90n, Class(l)), y), {U32.xor(x, y) == Me.Bit(b) : U32}))>>

# the lanes from 1 to k
def Banks.of(k: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+(+p):
      K.P2(Bank.of(bs, two, b, 1n+p), Banks.of(p, bs, two, b))

def Banks.fine(+bs: Mm.Buffers, +two: Nat, +b: Bool) -> Data:
  K.P2(Bt.Slot.is(bs, two, 0n, 48n, Me.Bit(b)), Banks.of(63n, bs, two, b))

def Epoch.fine(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32) -> Data:
  K.P2(Bt.Slot.is(bs, two, 0n, 47n, e), Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e))

# A dispatch
# ----------

# the word i of the slice of the lane l: with the other parity when q, else as it was
def Turned(q: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat) -> Data:
  match q:
    case True{}:
      {Bt.Slot(cs, two, l, i) == Maybe.map(&2, U32, U32, x => U32.xor(x, 1), Bt.Slot(bs, two, l, i)) : Maybe<&2, U32>}
    case False{}:
      {Bt.Slot(cs, two, l, i) == Bt.Slot(bs, two, l, i) : Maybe<&2, U32>}

# 2^c
def Pow(c: Nat) -> Nat:
  match c:
    case 0n:
      1n
    case 1n+p:
      Nat.double(Pow(p))

# the k lanes from 0 on: those of the dispatch, which has w, turn their parity
def Lanes.turned(k: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+(+p):
      K.P2(Turned(Nat.is_lt(p, w), bs, cs, two, p, 48n), Lanes.turned(p, bs, cs, two, w))

# the first k classes: the first lane turns the parity of each one whose lanes are all away
def Classes.turned(k: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+(+p):
      K.P2(Turned(Nat.is_le(w, Pow(p)), bs, cs, two, 0n, Nat.add(90n, p)), Classes.turned(p, bs, cs, two, w))

# what a dispatch of w lanes does to these words, from bs to cs. e: the epoch that the first lane has at its end
def Dispatched(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, +b: Bool, +e: U32) -> Data:
  K.P2(Lanes.turned(64n, bs, cs, two, w), K.P2(Classes.turned(6n, bs, cs, two, w), Epoch.fine(cs, two, Bool.not(b), e)))

# Banks.fine is kept, also when more lanes come or fewer: a dispatch has 2^c lanes. The epoch comes with the bank
def Banks.kept() -> Type:
  @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+two: Nat -> @+c: Nat -> @+b: Bool -> @+e: U32 -> A.Yes(Nat.is_le(c, 6n)) -> Banks.fine(bs, two, b) -> Dispatched(bs, cs, two, Pow(c), b, e) -> Banks.fine(cs, two, Bool.not(b))

# What a lane reads at its start
# ------------------------------

# the highest bit of l, and 0 for the lane 0
def Highest(l: Nat) -> U32:
  match l:
    case 0n:
      0
    case 1n+(+p):
      Gr.U(Pow(Class(1n+p)))

# where Group.wide says that the clock is
def Clock() -> Sh.Exp:
  Ma.Add(Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Ma.Add(G.K(151), Ma.Shl(Sh.Exp.at{3, G.K(4)}, 5)))

# the lane l has its highest bit in the variable of ../peers.bend, and only its clock changes, which nothing reads again
def Peers() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+w: U32 -> @+x: U32 -> A.Yes(Nat.is_lt(l, 64n)) -> A.Yes(Bt.Vars.there(U32.to_nat(G.Vars()), 0, vs)) -> Bt.Vars.has(vs, G.Vars(), w) -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>} -> Bt.Slot.is(bs, two, l, 23n, x) ->
    Sigma<List<&2, U32>, ws => Sigma<U32, y => Bt.Vars.has(ws, Pr.Peer.parent_bit(), Highest(l)) & Bt.Vars.but([Pr.Peer.parent_bit(), Pr.Peer.children(), Pr.Peer.clock()], vs, ws) &
      (@+cs: Mm.Buffers -> {Bt.Hold.go(bs, two, l, 23n, y) == Some{cs} : Maybe<&2, Mm.Buffers>} -> {Me.Code.run(Pr.Peer.begin(G.Width(), Clock(), Ma.End()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>})>>

# a lane but the first one finds the bank b, when its own parity is in Bank
def Finds.bank() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+x: U32 -> A.Yes(Nat.is_lt(0n, l)) -> A.Yes(Nat.is_lt(l, 64n)) -> Banks.fine(bs, two, b) -> A.Yes(Bt.Vars.there(U32.to_nat(G.Vars()), 0, vs)) ->
    Bt.Vars.has(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))) -> Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) -> Bt.Vars.has(vs, Pr.Peer.parent_bit(), Highest(l)) -> Bt.Slot.is(bs, two, l, 48n, x) -> Bt.Vars.has(vs, G.Bank(), x) ->
      {Me.Exp.eval(X(Ma.Xor(G.V(G.Bank()), G.First(Ma.Add(G.K(G.At.away()), Sh.Exp.ones{Ma.Sub(G.V(Pr.Peer.parent_bit()), G.K(1))})))), Gr.U(l), vs, bs) == Some{Me.Bit(b)} : Maybe<&2, U32>}

def Holds(ps: List<&2, Nat>, +x: U32, m: Maybe<&2, Mm.Buffers>, +two: Nat, +l: Nat) -> Maybe<&2, Mm.Buffers>:
  match ps:
    case Nil{}:
      m
    case Con{+i, rest}:
      Holds(rest, x, Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, bs => Bt.Hold.go(bs, two, l, i, x)), two, l)

# a lane that hears of a new epoch keeps nothing of its work: no half copied cell, no word to say again, no used pages, and nothing to do
def Heard(same: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32) -> Maybe<&2, Mm.Buffers>:
  match same:
    case True{}:
      Some{bs}
    case False{}:
      Holds([96n, 97n, 87n, 104n, 80n, 81n, 84n, 17n], 0, Bt.Hold.go(bs, two, l, 47n, e), two, l)

# with the epoch e in that bank it knows e after Epoch.see, and touches no word when it knew it before
def Hears() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+e: U32 -> @+f: U32 -> @+cs: Mm.Buffers -> A.Yes(Bt.Vars.there(U32.to_nat(G.Vars()), 0, vs)) -> Epoch.fine(bs, two, b, e) -> Bt.Slot.is(bs, two, l, 47n, f) ->
    Bt.Vars.has(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))) -> Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) -> Bt.Vars.has(vs, G.Bank(), Me.Bit(b)) -> {Heard(U32.is_eq(e, f), bs, two, l, e) == Some{cs} : Maybe<&2, Mm.Buffers>} ->
      Sigma<List<&2, U32>, ws => {Me.Code.run(G.Group.slice(G.Epoch.see()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & Bt.Vars.but([G.T(), G.Ent(), G.Fc(), G.Ripe(), G.Aged(), G.Spec(), G.Late.var(), G.Join(), G.Ready()], vs, ws)>

# What a lane writes at its end
# -----------------------------

# its own parity, the last word but one that it writes
def Turns() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+x: U32 -> @+cs: Mm.Buffers -> A.Yes(Bt.Vars.there(U32.to_nat(G.Vars()), 0, vs)) -> Bt.Vars.has(vs, G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(two)))) -> Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) ->
    Bt.Slot.is(bs, two, l, 48n, x) -> {Bt.Hold.go(bs, two, l, 48n, U32.xor(x, 1)) == Some{cs} : Maybe<&2, Mm.Buffers>} ->
      {Me.Code.run(G.Group.slice(G.Hold(G.K(G.At.parity()), Ma.Xor(G.M(G.K(G.At.parity())), G.K(1)), Ma.End())), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}

def Away() -> Sh.Code:
  G.Each(~(c => G.When(Ma.Ge(G.K(U32.shln(1, U32.to_nat(c))), G.Width()), G.Hold(G.K(U32.add(G.At.away(), c)), Ma.Xor(G.M(G.K(U32.add(G.At.away(), c))), G.K(1)), Ma.End()))), G.Bits(), 0)

def Count.one(q: Bool, +bs: Mm.Buffers, +two: Nat, +i: Nat) -> Maybe<&2, Mm.Buffers>:
  match q:
    case True{}:
      Maybe.bind(&2, U32, Mm.Buffers, Bt.Slot(bs, two, 0n, i), x => Bt.Hold.go(bs, two, 0n, i, U32.xor(x, 1)))
    case False{}:
      Some{bs}

# the k classes from c on
def Counted(k: Nat, +c: Nat, +bs: Mm.Buffers, +two: Nat, +w: Nat) -> Maybe<&2, Mm.Buffers>:
  match k:
    case 0n:
      Some{bs}
    case 1n+p:
      Maybe.bind(&2, Mm.Buffers, Mm.Buffers, Count.one(Nat.is_le(w, Pow(c)), bs, two, Nat.add(90n, c)), ds => Counted(p, 1n+c, ds, two, w))

# and the first lane those of the classes that are away, one after the other
def Counts() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+w: Nat -> @+cs: Mm.Buffers -> A.Yes(Nat.is_le(w, 64n)) -> A.Yes(Bt.Vars.there(U32.to_nat(G.Vars()), 0, vs)) -> Bt.Vars.has(vs, G.Vars(), Gr.U(w)) -> Bt.Vars.has(vs, G.Base(), 0) -> Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) ->
    {Counted(6n, 0n, bs, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>} -> {Me.Code.run(G.Group.slice(Away()), 0, 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}

# the epoch goes to the bank that the next dispatch reads
def Says() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+two: Nat -> @+b: Bool -> @+e: U32 -> @+cs: Mm.Buffers -> A.Yes(Bt.Vars.there(U32.to_nat(G.Vars()), 0, vs)) -> Bt.Vars.has(vs, G.Base(), 0) -> Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))) -> Bt.Vars.has(vs, G.T(), Me.Bit(Bool.not(b))) ->
    Bt.Slot.is(bs, two, 0n, 47n, e) -> {Bt.Hold.go(bs, two, 0n, Nat.add(50n, A.One(Bool.not(b))), e) == Some{cs} : Maybe<&2, Mm.Buffers>} ->
      {Me.Code.run(G.Group.slice(G.Hold(Ma.Add(G.K(G.At.epochs()), G.V(G.T())), G.M(G.K(G.At.epoch())), Ma.End())), 0, 0, 0, vs, bs) == Some{Me.St{vs, cs}} : Maybe<&2, Me.St>}
