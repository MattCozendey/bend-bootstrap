# The words that a lane keeps from one dispatch to the next
# =========================================================
#
# A dispatch ends with Group.end, and the next one begins with Group.start, some passes over the board, and Group.decide (../group.bend). Here are the
# words of control that go through all of this, for a lane in the middle of its work: the registers of the machine and of the collector, the locals of
# its frame, and the words of a scan. What is known at each place is a text that the solver computes with (./known.bend). A word that a lane has to keep
# for another reason is one more line in Kept.
#
# Three kinds of lanes are in the middle of work: the first lane at its own place, the first lane at the work of an offer, and a helper.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as Gr
import ../peers.bend as Pr
import ./known.bend as Kn
import ./known_law.bend as Kl
import ./known_leads.bend as Le
import ./run.bend as R

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Num(ds: Us()) -> Kn.Fact:
  Kn.Fact.one{Nil{}, ds}

def Sym(k: U32) -> Kn.Fact:
  Kn.Fact.one{[k], [0]}

def None() -> Kn.Fact:
  Kn.Fact.none{}

# The symbols
# -----------
#
#  1 where the slice starts, in control   2 the first local of the frame   3 Pc   4 Fp   5 Alt   6 Sp   7 Acc
#  8 to 10 the words 20, 22 and 24   11 the first local   12 to 15 the words of the scan
#  16 the number of the lane   17 its slice in all slices   18 how many frames   19 32 times that   20 where the counts are   21 the count of this lane
#  22 0 less 17   23 and 24 the lanes that are free   25 the bit of the lane in them   26 the lanes from this one on   27 the parked place
#  28 the turns of a dispatch   29 the epoch

def At(d: U32, f: Kn.Fact) -> Kn.Cell:
  Kn.Cell{Nil{}, d, f}

def Rel(d: U32, f: Kn.Fact) -> Kn.Cell:
  Kn.Cell{[1], d, f}

def Local(d: U32, f: Kn.Fact) -> Kn.Cell:
  Kn.Cell{[2], d, f}

# a word of the slice of the first lane, as a helper reads it
def First(d: U32, f: Kn.Fact) -> Kn.Cell:
  Kn.Cell{[1, 22], d, f}

type Who is Data:
  Who.first{}
  Who.aside{}
  Who.helper{}

def Up.to.nine() -> Kn.Fact:
  Num([0, 1, 2, 3, 4, 5, 6, 7, 8, 9])

# the words of a lane that is in the middle of work, but for the registers of the machine
def Kept() -> List<&2, Kn.Cell>:
  [At(20, Sym(8)), At(22, Sym(9)), At(24, Sym(10)), Local(0, Sym(11)), Local(1, None()), Local(4, None()), Local(5, None()), Rel(96, Sym(12)), Rel(97, Sym(13)), Rel(98, Sym(14)), Rel(99, Sym(15))]

# what says which work it is
def Work(w: Who) -> List<&2, Kn.Cell>:
  match w:
    case Who.first{}:
      [Rel(119, Num([0])), Rel(123, Num([0, 1, 2]))]
    case Who.aside{}:
      [Rel(119, Sym(27)), Rel(123, Num([0, 1, 2])), Rel(17, Num([1]))]
    case Who.helper{}:
      [Rel(17, Num([1])), Rel(47, Sym(29))]

def Saved() -> List<&2, Kn.Cell>:
  [At(6, Sym(3)), At(7, Sym(4)), At(8, Sym(5)), At(9, Sym(6)), At(10, Sym(7))]

def Joined(xs: List<&2, Kn.Cell>, ys: List<&2, Kn.Cell>) -> List<&2, Kn.Cell>:
  List.append(&2, Kn.Cell, xs, ys)

def Joined.vars(xs: List<&2, Kn.Var>, ys: List<&2, Kn.Var>) -> List<&2, Kn.Var>:
  List.append(&2, Kn.Var, xs, ys)

# The premises that do not change
# -------------------------------

def Fars.own() -> List<&2, Kn.Far>:
  [Kn.Far{Nil{}, 64, [1], 128}, Kn.Far{Nil{}, 64, [2], 8}, Kn.Far{[1], 128, Nil{}, 64}, Kn.Far{[1], 128, [2], 8}]

# the first 64 words of control, the slice, the first words of the frame, and what a helper sees of the first lane are apart
def Fars(w: Who) -> List<&2, Kn.Far>:
  match w:
    case Who.helper{}:
      List.append(&2, Kn.Far, [Kn.Far{[21], 1, Nil{}, 64}, Kn.Far{[21], 1, [1], 128}, Kn.Far{[21], 1, [2], 8}, Kn.Far{[1], 128, [1, 22], 128}, Kn.Far{Nil{}, 64, [1, 22], 128}], Fars.own())
    case _:
      Fars.own()

# the numbers of the operations: Kn.Bin.no. 32 times the frames, and where the slice starts
def Rules.slice() -> List<&2, Kn.Rule>:
  [Kn.Rule{8, [18], 0, Nil{}, 5, [19], 0}, Kn.Rule{0, Nil{}, 128, [19], 0, [1], 0}]

# where a helper has its count
def Rules.count() -> List<&2, Kn.Rule>:
  [Kn.Rule{2, Nil{}, 64, [19], 256, [20], 0}, Kn.Rule{1, [20, 16], 0, [17], 0, [21], 0}]

# b: the bank that a helper reads; c: which word of the lanes that are away is its own
def Rules.bank(+b: U32, +c: U32) -> List<&2, Kn.Rule>:
  [Kn.Rule{1, Nil{}, U32.add(90, c), [17], 0, [22], U32.add(90, c)}, Kn.Rule{1, Nil{}, U32.add(50, b), [17], 0, [22], U32.add(50, b)}]

# the lane is not among those that are free. low: whether it is one of the first 32
def Rules.busy(+low: Bool) -> List<&2, Kn.Rule>:
  [Kn.Rule{12, [16], 0, Nil{}, 32, Nil{}, Me.Bit(low)}, Kn.Rule{5, [16], 0, Nil{}, 31, [25], 0}, Kn.Rule{9, [Bool.pick(U32, low, 23, 24)], 0, [25], 0, [26], 0}, Kn.Rule{5, [26], 0, Nil{}, 1, Nil{}, 0}, Kn.Rule{6, [16], 0, Nil{}, 0, [16], 0}]

# the first lane is lane 0, so its bit is the first one of the lanes that are free
def Rules.busy.aside() -> List<&2, Kn.Rule>:
  [Kn.Rule{9, [23], 0, Nil{}, 0, [26], 0}, Kn.Rule{5, [26], 0, Nil{}, 1, Nil{}, 0}, Kn.Rule{6, Nil{}, 0, [27], 0, [27], 0}]

def Side.of(nz: Us(), rs: List<&2, Kn.Rule>) -> Kn.Side:
  Kn.Side{nz, rs, [At(4, Sym(18))]}

def Side.end(w: Who) -> Kn.Side:
  match w:
    case Who.helper{}:
      Side.of([16], List.append(&2, Kn.Rule, Rules.slice(), Rules.count()))
    case _:
      Side.of(Nil{}, Rules.slice())

def Side.start(w: Who, +b: U32, +c: U32) -> Kn.Side:
  match w:
    case Who.helper{}:
      Side.of([4, 16], List.append(&2, Kn.Rule, Rules.slice(), Rules.bank(b, c)))
    case _:
      Side.of([4], Rules.slice())

def Side.pass(w: Who, +low: Bool) -> Kn.Side:
  match w:
    case Who.first{}:
      Side.of([4], Nil{})
    case Who.aside{}:
      Side.of([4, 27], Rules.busy.aside())
    case Who.helper{}:
      Side.of([4, 16], Rules.busy(low))

def Who.me(w: Who) -> Kn.Fact:
  match w:
    case Who.helper{}:
      Sym(16)
    case _:
      Num([0])

def Who.base(w: Who) -> Kn.Fact:
  match w:
    case Who.helper{}:
      Sym(17)
    case _:
      Num([0])

def Who.place(w: Who) -> Kn.Fact:
  match w:
    case Who.aside{}:
      Sym(27)
    case _:
      Num([0])

# What is known at each place
# ---------------------------

def Machine() -> List<&2, Kn.Var>:
  [Kn.Var{Ma.Pc(), Sym(3)}, Kn.Var{Ma.Fp(), Sym(4)}, Kn.Var{Ma.Alt(), Sym(5)}, Kn.Var{Ma.Sp(), Sym(6)}, Kn.Var{Ma.Acc(), Sym(7)}, Kn.Var{Gr.Rel(), Sym(1)}, Kn.Var{Gr.On(), Num([1])}]

# the word 0 of the slice says why a lane stops. 6: a wrong jump. A lane at the work of an offer has failed then, and drops it
def Stop(w: Who) -> List<&2, Kn.Cell>:
  match w:
    case Who.first{}:
      Nil{}
    case _:
      [At(0, Num([0, 1, 2, 3, 4, 5]))]

# the last turn of the dispatch was
def Env.last(+w: Who) -> Kn.Env:
  Kn.Env{Joined.vars(Machine(), [Kn.Var{Ma.Two(), Sym(18)}, Kn.Var{Gr.Fail(), Num([0])}, Kn.Var{Gr.Bank(), Num([0, 1])}, Kn.Var{Gr.Me(), Who.me(w)}, Kn.Var{Gr.Base(), Who.base(w)}, Kn.Var{Gr.Fc(), Num([0, 1, 2, 3, 4, 5, 6, 7, 8])},
    Kn.Var{Gr.J(), None()}, Kn.Var{Gr.T(), None()}, Kn.Var{Gr.T2(), None()}, Kn.Var{Gr.U0(), None()}]),
    Joined(Stop(w), Joined([At(6, None()), At(7, None()), At(8, None()), At(9, None()), At(10, None()), Rel(44, None()), Rel(48, Num([0, 1]))], Joined(Work(w), Kept())))}

# the dispatch is over
def Cells.over(+w: Who) -> List<&2, Kn.Cell>:
  Joined([Rel(44, Up.to.nine()), Rel(48, Num([0, 1]))], Joined(Saved(), Joined(Work(w), Kept())))

# the next one begins. All variables are 0 but those that Group.shader sets. p: the bank of a helper by itself; b: the bank that it reads
def Cells.new(w: Who, +b: U32, +p: U32, +c: U32) -> List<&2, Kn.Cell>:
  match w:
    case Who.helper{}:
      Joined([First(U32.add(90, c), Num([U32.xor(b, p)])), First(U32.add(50, b), Sym(29)), Rel(44, Up.to.nine()), Rel(48, Num([p]))], Joined(Saved(), Joined(Work(Who.helper{}), Kept())))
    case +v:
      Cells.over(v)

def Env.new(+w: Who, +b: U32, +p: U32, +c: U32) -> Kn.Env:
  Kn.Env{[Kn.Var{Ma.Pc(), None()}, Kn.Var{Ma.Fp(), None()}, Kn.Var{Ma.Alt(), None()}, Kn.Var{Ma.Sp(), None()}, Kn.Var{Ma.Acc(), None()}, Kn.Var{Gr.Rel(), None()}, Kn.Var{Gr.On(), Num([1])}, Kn.Var{Ma.Two(), None()}, Kn.Var{Ma.Left(), None()}, Kn.Var{Ma.Run(), None()}, Kn.Var{Ma.U(), None()},
    Kn.Var{Gr.Goes(), Num([0])}, Kn.Var{Gr.Again(), Num([0])}, Kn.Var{Gr.Fail(), Num([0])}, Kn.Var{Gr.Stage(), None()}, Kn.Var{Gr.Aside(), Num([0])}, Kn.Var{Gr.Me(), Who.me(w)}, Kn.Var{Gr.Base(), Who.base(w)}, Kn.Var{Gr.Turns(), Sym(28)},
    Kn.Var{Gr.Mode(), None()}, Kn.Var{Gr.Bank(), None()}, Kn.Var{Gr.Ent(), None()}, Kn.Var{Gr.Fc(), None()}, Kn.Var{Gr.T(), None()}, Kn.Var{Gr.CH(), None()}, Kn.Var{Pr.Peer.parent_bit(), Num([U32.shln(1, U32.to_nat(c))])}],
    Cells.new(w, b, p, c)}

def Vars.loop(+w: Who) -> List<&2, Kn.Var>:
  Joined.vars(Machine(), [Kn.Var{Gr.Goes(), Num([0])}, Kn.Var{Gr.Again(), Num([0])}, Kn.Var{Gr.Fail(), Num([0])}, Kn.Var{Ma.Left(), Sym(28)}, Kn.Var{Ma.Run(), Num([0, 1])}, Kn.Var{Ma.Two(), None()}, Kn.Var{Gr.Aside(), Who.place(w)}, Kn.Var{Gr.Me(), Who.me(w)}, Kn.Var{Gr.Base(), Who.base(w)},
    Kn.Var{Gr.Mode(), None()}, Kn.Var{Gr.Bank(), None()}, Kn.Var{Gr.Ent(), None()}, Kn.Var{Gr.Fc(), Up.to.nine()}, Kn.Var{Gr.T(), None()}, Kn.Var{Gr.CH(), None()}])

def Cells.loop(+w: Who) -> List<&2, Kn.Cell>:
  Joined([Rel(44, Up.to.nine())], Joined(Saved(), Joined(Work(w), Kept())))

# the lane reads the board, or decides. stage: the numbers that Stage may have
def Env.loop(+w: Who, stage: Us()) -> Kn.Env:
  Kn.Env{Con{Kn.Var{Gr.Stage(), Num(stage)}, Vars.loop(w)}, Cells.loop(w)}

# it decides: the lanes that are free are known, as symbols
def Env.decide(+w: Who) -> Kn.Env:
  Kn.Env{Con{Kn.Var{Gr.Stage(), Num([9])}, Joined.vars([Kn.Var{Gr.FL(), Sym(23)}, Kn.Var{Gr.FH(), Sym(24)}], Vars.loop(w))}, Cells.loop(w)}

# the first turn is next. The first lane at the work of an offer may go back to its own place in place of it: then Stage is 11, and this work is no more
def Stages(w: Who) -> Us():
  match w:
    case Who.aside{}:
      [0, 11]
    case _:
      [0]

def Env.turn(+w: Who) -> Kn.Env:
  Kn.Env{Joined.vars(Machine(), [Kn.Var{Gr.Stage(), Num(Stages(w))}, Kn.Var{Gr.Goes(), Num([0])}, Kn.Var{Gr.Again(), Num([0])}, Kn.Var{Gr.Fail(), Num([0, 1])}, Kn.Var{Ma.Left(), Sym(28)}, Kn.Var{Ma.Run(), Num([0, 1])}]), Joined(Saved(), Kept())}

# The solver computes them
# ------------------------

def Ends(+w: Who) -> Data:
  Yes(Le.Code.leads(Gr.Group.end(), Env.last(w), Kn.Env{Nil{}, Cells.over(w)}, Fars(w), Side.end(w)))

def end.first() -> Ends(Who.first{}):
  {==}

def end.aside() -> Ends(Who.aside{}):
  {==}

def end.helper() -> Ends(Who.helper{}):
  {==}

def end(w: Who) -> Ends(w):
  match w:
    case Who.first{}:
      end.first()
    case Who.aside{}:
      end.aside()
    case Who.helper{}:
      end.helper()

def start.first() -> Yes(Le.Code.leads(Gr.Group.start(), Env.new(Who.first{}, 0, 0, 0), Env.loop(Who.first{}, [1, 9]), Fars(Who.first{}), Side.start(Who.first{}, 0, 0))):
  {==}

def start.aside() -> Yes(Le.Code.leads(Gr.Group.start(), Env.new(Who.aside{}, 0, 0, 0), Env.loop(Who.aside{}, [1, 9]), Fars(Who.aside{}), Side.start(Who.aside{}, 0, 0))):
  {==}

def Helper.starts(+b: U32, +p: U32, +c: U32) -> Bool:
  Le.Code.leads(Gr.Group.start(), Env.new(Who.helper{}, b, p, c), Env.loop(Who.helper{}, [1, 9]), Fars(Who.helper{}), Side.start(Who.helper{}, b, c))

def lt.no(d: Nat, h: Yes(Nat.is_lt(7n+d, 7n))) -> {False{} == True{} : Bool}:
  match d:
    case 0n:
      h
    case 1n+_:
      h

def start.helper(b: Bool, p: Bool, c: Nat, +h: Yes(Nat.is_lt(c, 7n))) -> Yes(Helper.starts(Me.Bit(b), Me.Bit(p), U32.from_nat(c))):
  match b p c:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n+(+d):
      K.ff(Yes(Helper.starts(Me.Bit(True{}), Me.Bit(True{}), U32.from_nat(7n+d))), lt.no(d, h))
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n+(+d):
      K.ff(Yes(Helper.starts(Me.Bit(True{}), Me.Bit(False{}), U32.from_nat(7n+d))), lt.no(d, h))
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n+(+d):
      K.ff(Yes(Helper.starts(Me.Bit(False{}), Me.Bit(True{}), U32.from_nat(7n+d))), lt.no(d, h))
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n+(+d):
      K.ff(Yes(Helper.starts(Me.Bit(False{}), Me.Bit(False{}), U32.from_nat(7n+d))), lt.no(d, h))

def passes(w: Who, low: Bool) -> Yes(Le.Code.leads(Gr.Group.pass(), Env.loop(w, [1, 2, 3, 4, 5, 6, 7, 8]), Env.loop(w, [1, 2, 3, 4, 5, 6, 7, 8, 9]), Fars(w), Side.pass(w, low))):
  match w low:
    case Who.first{} True{}:
      {==}
    case Who.first{} False{}:
      {==}
    case Who.aside{} True{}:
      {==}
    case Who.aside{} False{}:
      {==}
    case Who.helper{} True{}:
      {==}
    case Who.helper{} False{}:
      {==}

def decides(w: Who, low: Bool) -> Yes(Le.Code.leads(Gr.Group.pass(), Env.decide(w), Env.turn(w), Fars(w), Side.pass(w, low))):
  match w low:
    case Who.first{} True{}:
      {==}
    case Who.first{} False{}:
      {==}
    case Who.aside{} True{}:
      {==}
    case Who.aside{} False{}:
      {==}
    case Who.helper{} True{}:
      {==}
    case Who.helper{} False{}:
      {==}
