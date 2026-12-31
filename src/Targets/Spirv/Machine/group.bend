import Base
import ../Shader/impl.bend as Sh
import ../../shared/word.bend as Wo
import ./impl.bend as Ma
import ./peers.bend as Pr

# The machine with many lanes
# ===========================
#
# UNFINISHED: it has no proof.
#
# Each lane runs the machine of ./impl.bend on its own slice of control, and all share the cells. A
# lane that jumps under a frame F that is a fork may offer F to a free child of its tree
# (./peers.bend). The child enters F with a hole in place of the value that F waits for, up to the
# call beside: that call runs under a frame G, and its value is the child's result. The lane goes on
# by itself, and when it comes to that call, or is in it, it takes the result if there is one. It
# never waits: without a result it runs the call.
#
# The header of a frame has two flags in the bits of its high half that a kind leaves free: 1, it is
# a fork; 2, it is the G of the frame function that pushes it.
#
# A lane tracks the forks that it is under, from the outer one on: its entries. The first ones are offered; the
# others are only noted, until a collection of the lane has moved all that they need to its old space
# (Compiler/Runtime/lanes.bend). So it offers the largest call that it knows. Entries hold pointers to frames,
# which the collector keeps right: they are in the memory of the lane, before its nursery.
#
# A slice has the words of one machine, then these, from Rel on:
#   0    two banks of what the parent offers: its number, and F
#   8    two banks of what the lane says of it: the number, a status, and the result
#   16   the same for this lane: the number, the status, and the result
#   20   Many entries, Join, Busy, the clock of the links; 24 and 32: the last number and F for each child
#   44   how many entries are offered, and how many could be
#   64   the offered entries, of 2 words: the child, and the phase
#   46   whether a lane collects to offer or to give its result
#   104  counts, for measurements

def Me() -> U32:
  31

def Base() -> U32:
  32

def Rel() -> U32:
  33

# how many entries; the frame that the last one watches, and its phase
def Ent() -> U32:
  34

def Watch() -> U32:
  35

def Phase() -> U32:
  36

# the children, by their bits, that have no work; those with an entry; those with a result; those that gave up
def Avail() -> U32:
  37

def Busy() -> U32:
  38

# 1 more than Sp while the lane is in F, before the call beside
def Join() -> U32:
  39

def Fail() -> U32:
  40

# the frame that a jump goes on with
def KL() -> U32:
  41

def KH() -> U32:
  42

def KF() -> U32:
  43

def GL() -> U32:
  44

def GH() -> U32:
  45

def J() -> U32:
  46

def T() -> U32:
  47

def T2() -> U32:
  48

def Ready() -> U32:
  49

def Bad() -> U32:
  50

# whether the jump goes to G with the result of a child
def Taken() -> U32:
  51

# where the cells of a helper start
def Lo() -> U32:
  52

def Turns() -> U32:
  53

# how many entries are offered; for a while
def Fc() -> U32:
  54

def U0() -> U32:
  55

# whether a child has the result of a call that this lane runs now
def Late.var() -> U32:
  56

# how many entries are there since the dispatch began
def Aged() -> U32:
  57

# how many entries a collection has moved to the old space, so that they can be offered
def Ripe() -> U32:
  58

# whether the instruction is one of Jumps; then, whether it goes to a function of the program that is known, at KF
def Goes() -> U32:
  59

# whether the first lane has a memory of arrays. Then it shows no more cells: a sweep of the arrays looks only at the
# cells of this lane, and would not see a word of an array that another lane keeps
def Flat() -> U32:
  60

# the frame that the walk of Beside is at, the one where it ends, and whether it came there
def CL() -> U32:
  61

def CH() -> U32:
  62

def Stop() -> U32:
  63

def Came() -> U32:
  64

def Vars() -> U32:
  65

# the pages of the first lane, the pages of each other one, and the most lanes
def First.pages() -> U32:
  1700

# the words of the nursery of each lane, and how much its old space may grow before it moves
def Nursery() -> U32:
  262144

def Slack() -> U32:
  65536

# so many turns before the end of its dispatch, a lane gets ready to offer
def Soon.turns() -> U32:
  400

def Helper.pages() -> U32:
  64

def Lanes() -> U32:
  64

def Bits() -> Nat:
  6n

# the offered entries, with the one of the lane's own work; and all of them
def Entries() -> Nat:
  7n

def Entries.most() -> U32:
  24

def K(x: U32) -> Sh.Exp:
  Ma.K(x)

def V(i: U32) -> Sh.Exp:
  Ma.V(i)

def None32() -> Sh.Exp:
  K(4294967295)

def Not(e: Sh.Exp) -> Sh.Exp:
  Ma.Xor(e, None32())

def Pick(c: Sh.Exp, x: Sh.Exp, y: Sh.Exp) -> Sh.Exp:
  Ma.Pick(c, x, y)

def Bit(j: Sh.Exp) -> Sh.Exp:
  Ma.Shift(Sh.Bin.shl{}, K(1), j)

def Seq(a: Sh.Code, b: Sh.Code) -> Sh.Code:
  Sh.Code.if{K(1), a, Ma.End(), b}

def When(t: Sh.Exp, a: Sh.Code) -> Sh.Code:
  Sh.Code.if{t, a, Ma.End(), Ma.End()}

def Each(~f: U32 -> Sh.Code, n: Nat, +i: U32) -> Sh.Code:
  match n:
    case 0n:
      Ma.End()
    case 1n+p:
      Seq(f(i), Each(~f, p, U32.inc(i)))

# Words of the slice
# ------------------

def Pitch() -> Sh.Exp:
  Ma.Add(K(256), Ma.Shl(V(Ma.Two()), 5))

def M(i: Sh.Exp) -> Sh.Exp:
  Sh.Exp.at{0, Ma.Add(V(Rel()), i)}

def Hold(i: Sh.Exp, e: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Put(0, Ma.Add(V(Rel()), i), e, c)

def Count(+i: U32, n: Sh.Exp) -> Sh.Code:
  Hold(K(i), Ma.Add(M(K(i)), n), Ma.End())

# the word w of the offered entry i, and of the last one
def Entry(i: U32, w: U32) -> Sh.Exp:
  K(U32.add(64, U32.add(U32.shln(i, 1n), w)))

def Last(w: U32) -> Sh.Exp:
  Ma.Add(K(U32.add(62, w)), Ma.Shl(V(Ent()), 1))

# registers, by their words: hp, lim, from, to, top, full, end; and the two of the collector of a lane
def Reg(w: U32) -> Sh.Exp:
  Sh.Exp.at{0, K(w)}

def Reg.start() -> U32:
  40

def Reg.old() -> U32:
  42

# where the frame of the entry i is in the cells
def Root(i: Sh.Exp) -> Sh.Exp:
  Ma.Sub(Ma.Add(Ma.Shr(Reg(Reg.start()), 2), Ma.Shl(i, 1)), K(1918))

def Root.put(i: Sh.Exp, l: Sh.Exp, h: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Let(U0(), Root(i), Ma.Put(1, V(U0()), l, Ma.Put(1, Ma.Add(V(U0()), K(1)), h, c)))

# where the child J says something, in the bank that this dispatch reads
def Said() -> Sh.Exp:
  Ma.Add(Ma.Add(V(Rel()), Ma.Mul(Bit(V(J())), Pitch())), Ma.Add(K(8), Ma.Shl(Pr.Peer.read(Bit(V(J()))), 2)))

# Entries
# -------

# what the last entry is, after a change of them; the collector reads how many there are
def Top() -> Sh.Code:
  Ma.Put(1, Ma.Sub(Ma.Shr(Reg(Reg.start()), 2), K(1920)), V(Ent()), Ma.Let(Aged(), Pick(Ma.Lt(V(Ent()), V(Aged())), V(Ent()), V(Aged())), Ma.Let(Fc(), Pick(Ma.Lt(V(Ent()), V(Fc())), V(Ent()), V(Fc())), Ma.Let(Ripe(), Pick(Ma.Lt(V(Ent()), V(Ripe())), V(Ent()), V(Ripe())),
    Ma.Let(Watch(), None32(), Ma.Let(Phase(), K(0), When(V(Ent()), Ma.Let(Watch(), Sh.Exp.at{1, Root(Ma.Sub(V(Ent()), K(1)))},
      When(Ma.Eq(V(Ent()), V(Fc())), Ma.Let(Phase(), M(Last(1)), Ma.End()))))))))))

# the child J is free of its entry. When it has not ended, it gets a new number and no work
def Drop() -> Sh.Code:
  Ma.Let(Busy(), Ma.And(V(Busy()), Not(Bit(V(J())))), Sh.Code.if{Ma.And(V(Avail()), Bit(V(J()))), Ma.End(),
    Hold(Ma.Add(K(24), V(J())), Ma.Add(M(Ma.Add(K(24), V(J()))), K(1)), Hold(Ma.Add(K(32), Ma.Shl(V(J()), 1)), K(0), Ma.End())), Ma.End()})

def Pop() -> Sh.Code:
  Seq(When(V(Phase()), Ma.Let(J(), M(Last(0)), Drop())), Ma.Let(Ent(), Ma.Sub(V(Ent()), K(1)), Top()))

# drop the offered entries from the number n on, but not that of the lane's own work
def Drops(n: Sh.Exp) -> Sh.Code:
  Ma.Let(T2(), n, Each(~(i => When(Ma.And(Ma.Ge(K(i), V(T2())), Ma.And(Ma.Lt(K(i), V(Fc())), Ma.Ne(M(Entry(i, 1)), K(3)))), Ma.Let(J(), M(Entry(i, 0)), Drop()))), Entries(), 0))

# go to G, in GL and GH, with the result of the child J
def Deliver() -> Sh.Code:
  Ma.Let(T(), Said(), Ma.Let(T2(), Ma.Shl(V(Ma.Fp()), 1),
    Ma.Put(0, V(T2()), Sh.Exp.at{0, Ma.Add(V(T()), K(2))}, Ma.Put(0, Ma.Add(V(T2()), K(1)), Sh.Exp.at{0, Ma.Add(V(T()), K(3))},
      Ma.Put(0, Ma.Add(V(T2()), K(2)), V(GL()), Ma.Put(0, Ma.Add(V(T2()), K(3)), V(GH()),
        Ma.Let(Ma.Next(), Ma.Add(Sh.Exp.at{1, Ma.Shr(V(GL()), 2)}, K(1)), Ma.Let(Ma.Many.var(), K(0), Ma.Let(Taken(), K(1), Ma.End())))))))))

def GiveUp() -> Sh.Code:
  Ma.Let(Fail(), K(1), Ma.Let(Ma.Run(), K(0), Ma.End()))

# Turns
# -----

# the lane is in the program, and in no call of the runtime
def Safe() -> Sh.Exp:
  Ma.Eq(V(Ma.Sp()), K(1))

def IsFrame(h: Sh.Exp) -> Sh.Exp:
  Ma.Eq(Ma.Shr(h, 7), K(Wo.Kind.frame()))

# the flags of the frame l
def Flags(l: Sh.Exp) -> Sh.Exp:
  Sh.Exp.at{1, Ma.Add(Ma.Shr(l, 2), K(1))}

# Which calls are offered is free: this is the one place that says it
def Choice() -> Sh.Exp:
  K(1)

# note the fork KL
def Note() -> Sh.Code:
  When(Ma.And(Ma.And(Flags(V(KL())), K(1)), Ma.And(Ma.Ne(V(KL()), V(Watch())), Ma.And(Ma.Ne(V(Pr.Peer.children()), K(0)), Ma.And(Ma.Lt(V(Ent()), K(Entries.most())), Choice())))),
    Root.put(V(Ent()), V(KL()), V(KH()), Ma.Let(Ent(), Ma.Add(V(Ent()), K(1)), Top())))

# the children that can take a call
def Free() -> Sh.Exp:
  Ma.And(V(Avail()), Not(V(Busy())))

# give the first ripe entry to the child i. What it said of its last work does not count for this one
def Give(+i: U32) -> Sh.Code:
  Ma.Let(J(), K(i), When(Ma.And(Ma.Lt(V(Fc()), V(Ripe())), Ma.Ne(Ma.And(Free(), Bit(V(J()))), K(0))),
    Ma.Let(T(), Bit(V(J())), Ma.Let(Busy(), Ma.Join(V(Busy()), V(T())), Ma.Let(Avail(), Ma.And(V(Avail()), Not(V(T()))),
      Ma.Let(Ready(), Ma.And(V(Ready()), Not(V(T()))), Ma.Let(Bad(), Ma.And(V(Bad()), Not(V(T()))), Ma.Let(T2(), Root(V(Fc())),
        Hold(K(U32.add(24, i)), Ma.Add(M(K(U32.add(24, i))), K(1)), Hold(K(U32.add(32, U32.shln(i, 1n))), Sh.Exp.at{1, V(T2())}, Hold(K(U32.add(33, U32.shln(i, 1n))), Sh.Exp.at{1, Ma.Add(V(T2()), K(1))},
          Hold(Ma.Add(K(64), Ma.Shl(V(Fc()), 1)), V(J()), Hold(Ma.Add(K(65), Ma.Shl(V(Fc()), 1)), K(1), Ma.Let(Fc(), Ma.Add(V(Fc()), K(1)), Count(105, K(1))))))))))))))))

# the cells that are old now never move again: the old space starts at its end
def Freeze() -> Sh.Code:
  Ma.Let(T(), Reg(24), Ma.Put(0, K(Reg.old()), V(T()), Ma.Put(0, K(20), V(T()), Ma.Let(T(), Ma.Add(V(T()), K(U32.shln(Slack(), 3n))), Ma.Put(0, K(22), V(T()), Ma.Put(0, K(26), V(T()), Ma.End()))))))

# a step of the walk down from the top frame to the one below F: the last frame with the flag 2 that it sees is the G
# of F. A frame above the end was made by F or by the call beside, whose own frames are above G
def Below() -> Sh.Code:
  When(V(T()), Sh.Code.if{Ma.Eq(V(CL()), V(Stop())), Ma.Let(T(), K(0), Ma.Let(Came(), K(1), Ma.End())),
    Seq(When(Ma.And(Flags(V(CL())), K(2)), Ma.Let(GL(), V(CL()), Ma.Let(GH(), V(CH()), Ma.End()))),
      Ma.Let(T2(), Ma.Add(Ma.Shr(V(CL()), 2), K(2)), Ma.Let(CL(), Sh.Exp.at{1, V(T2())}, Ma.Let(CH(), Sh.Exp.at{1, Ma.Add(V(T2()), K(1))}, Ma.Let(T(), IsFrame(V(CH())), Ma.End()))))), Ma.End()})

# the call beside starts under KL. The owner takes the result, or runs the call; a helper runs it
def Beside() -> Sh.Code:
  Ma.Let(Join(), K(0), Ma.Let(GL(), K(0), Ma.Let(Came(), K(0), Ma.Let(CL(), V(KL()), Ma.Let(CH(), V(KH()), Ma.Let(T(), K(1),
    Ma.Let(Stop(), Sh.Exp.at{1, Ma.Add(Ma.Shr(Sh.Exp.at{1, Root(Ma.Sub(V(Ent()), K(1)))}, 2), K(2))}, Seq(Below(), Seq(Below(), Seq(Below(), Seq(Below(), Seq(Below(),
    Sh.Code.if{Ma.And(V(Came()), Ma.Ne(V(GL()), K(0))),
      Sh.Code.if{Ma.Eq(V(Phase()), K(3)), Root.put(Ma.Sub(V(Ent()), K(1)), V(GL()), V(GH()), Ma.Let(Watch(), V(GL()), Ma.End())),
        Ma.Let(J(), M(Last(0)), Sh.Code.if{Ma.And(V(Ready()), Bit(V(J()))), Seq(Pop(), Seq(Deliver(), Count(106, K(1)))),
          Sh.Code.if{Ma.And(V(Bad()), Bit(V(J()))), Pop(), Hold(Last(1), K(2), Root.put(Ma.Sub(V(Ent()), K(1)), V(GL()), V(GH()), Top())), Ma.End()}, Ma.End()}), Ma.End()},
      Sh.Code.if{Ma.Eq(V(Phase()), K(3)), GiveUp(), Pop(), Ma.End()}, Ma.End()}))))))))))))

# a jump that goes on with the frame KL
def Under() -> Sh.Code:
  Sh.Code.if{V(Join()), Beside(), Note(), Ma.End()}

# go on in the function at f, whose words are there, after a collection
def Collect(f: Sh.Exp, n: Sh.Exp) -> Sh.Code:
  Ma.Let(T2(), n, When(Ma.Lt(V(T2()), K(41)), Ma.Let(U0(), Ma.Shl(Ma.Add(V(Ma.Fp()), V(T2())), 1),
    Ma.Put(0, V(U0()), K(0), Ma.Put(0, Ma.Add(V(U0()), K(1)), K(0), Ma.Put(0, Ma.Add(V(U0()), K(2)), f, Ma.Put(0, Ma.Add(V(U0()), K(3)), K(1920),
      Ma.Let(Ma.Next(), Ma.Add(Sh.Exp.at{3, Ma.Add(Sh.Exp.at{3, K(1)}, Ma.Add(V(T2()), K(1)))}, K(1)), Seq(Count(111, K(1)), Seq(Hold(K(46), K(1), Ma.End()), Count(112, V(Ma.Left()))))))))))))

# a return to the frame KL. The result of a helper goes to its old space first
def Back() -> Sh.Code:
  Seq(When(V(Join()), Ma.Let(Join(), K(0), Sh.Code.if{Ma.Eq(V(Phase()), K(3)), GiveUp(), Pop(), Ma.End()})),
    When(Ma.Eq(V(KL()), V(Watch())),
      Sh.Code.if{Ma.Eq(V(Phase()), K(1)), Ma.Let(Join(), K(1), Ma.End()),
        Sh.Code.if{Ma.Lt(V(Phase()), K(3)), Pop(),
          Ma.Let(T(), Ma.Shl(V(Ma.Fp()), 1), Ma.Let(U0(), Ma.Shl(V(Ma.Alt()), 1), Ma.Put(0, V(T()), Sh.Exp.at{0, V(U0())}, Ma.Put(0, Ma.Add(V(T()), K(1)), Sh.Exp.at{0, Ma.Add(V(U0()), K(1))},
            Hold(Last(1), K(4), Ma.Let(Phase(), K(4), Ma.Let(Taken(), K(1), Collect(K(0), K(1))))))))), Ma.End()}, Ma.End()}))

# the first entry whose call this lane runs, though the child has its result: go on after it
def Late() -> Sh.Code:
  Ma.Let(Late.var(), K(0), Ma.Let(KF(), K(8), Seq(Each(~(i => When(Ma.And(Ma.Eq(V(KF()), K(8)), Ma.And(Ma.Lt(K(i), V(Fc())), Ma.And(Ma.Eq(M(Entry(i, 1)), K(2)), Ma.Ne(Ma.And(V(Ready()), Bit(M(Entry(i, 0)))), K(0))))), Ma.Let(KF(), K(i), Ma.End()))), Entries(), 0),
    When(Ma.Lt(V(KF()), K(8)), Seq(Drops(Ma.Add(V(KF()), K(1))), Ma.Let(Ent(), Ma.Add(V(KF()), K(1)), Ma.Let(Join(), K(0),
      Ma.Let(T2(), Root(V(KF())), Ma.Let(GL(), Sh.Exp.at{1, V(T2())}, Ma.Let(GH(), Sh.Exp.at{1, Ma.Add(V(T2()), K(1))},
        Seq(Top(), Seq(Pop(), Seq(Deliver(), Count(107, K(1)))))))))))))))

# whether to get ready to offer: the lane has no arrays, no entry is ripe, one is there since the dispatch began, so it is not a small
# one, a child is free, and the dispatch ends soon
def Soon() -> Sh.Exp:
  Ma.And(Ma.And(Ma.Eq(V(Fc()), V(Ripe())), Ma.Lt(V(Fc()), V(Aged()))), Ma.And(Ma.Ne(Free(), K(0)), Ma.And(Ma.Eq(V(Flat()), K(0)), Ma.Lt(V(Ma.Left()), K(Soon.turns())))))

# a lane has collected, and goes on, or gives its result
def Collected() -> Sh.Code:
  Seq(When(M(K(46)), Hold(K(46), K(0), Count(112, Ma.Sub(K(0), V(Ma.Left()))))), Sh.Code.if{Ma.Eq(V(Phase()), K(4)), Seq(Freeze(), Hold(K(18), Ma.Y(), Hold(K(19), Ma.YH(), Hold(K(17), K(2), Ma.Let(Taken(), K(1), Ma.Let(Ma.Run(), K(0), Count(108, K(1)))))))),
    Seq(When(Ma.And(Ma.And(Ma.Lt(V(Ripe()), V(Ent())), Ma.Eq(V(Flat()), K(0))), Ma.Ne(Free(), K(0))), Seq(Freeze(), Ma.Let(Ripe(), V(Ent()), Ma.End()))), Top()), Ma.End()})

# whether the hook has put something else in place of the instruction
def Changed() -> Sh.Exp:
  Ma.Join(V(Taken()), V(Fail()))

def Op.is(o: Ma.Op) -> Sh.Exp:
  Ma.Eq(V(Ma.Code()), K(Ma.Op.number(o)))

# what an instruction of the program says of the forks that the lane is under, before it goes on in another function
def Before() -> Sh.Code:
  +is_goto = Op.is(Ma.Op.goto_one{})
  +is_one = Ma.Eq(Ma.And(V(Ma.Code()), K(127)), K(Ma.Op.number(Ma.Op.jump_one{})))
  Ma.Let(KL(), Pick(is_one, Ma.X(), Ma.Y()), Ma.Let(KH(), Pick(is_one, Ma.XH(), Ma.YH()), Ma.Let(KF(), Pick(is_goto, Ma.X(), V(Ma.PD())),
    Ma.Let(Goes(), Ma.Join(is_goto, Ma.Shr(V(Ma.Code()), 7)),
      Sh.Code.if{Ma.And(is_goto, Ma.Eq(Ma.XH(), K(1920))), Ma.Let(Goes(), K(0), Collected()),
        Seq(When(IsFrame(V(KH())), Sh.Code.if{Ma.And(is_goto, Ma.Eq(Sh.Exp.at{1, Ma.Shr(V(KL()), 2)}, Ma.X())), Back(), Under(), Ma.End()}),
          When(Ma.And(V(Goes()), Ma.Lt(Changed(), V(Late.var()))), Late())), Ma.End()}))))

# the three operations that go on in another function with one value or two, when forks may have to do with them. This
# code is after the switch, so that it is there once
def Jumps() -> Sh.Code:
  Ma.Let(Taken(), K(0), Ma.Let(Goes(), K(0), Seq(When(Safe(), Before()),
    Seq(When(Ma.Eq(Changed(), K(0)), Seq(
      Sh.Code.if{Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}),
        Sh.Code.if{Ma.Eq(Ma.And(V(Ma.Code()), K(127)), K(Ma.Op.number(Ma.Op.jump_one{}))), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}, Ma.End()},
      When(Ma.And(V(Goes()), Soon()), Collect(V(KF()), Sh.Exp.at{3, V(KF())})))), Ma.Let(Goes(), K(0), Ma.End())))))

# a helper writes only cells of its own
def Mine(c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.And(Ma.Ne(V(Me()), K(0)), Ma.Ge(Ma.Sub(Ma.X(), V(Lo())), K(U32.shln(Helper.pages(), 16n)))), GiveUp(), c, Ma.End()}

def Alone(c: Sh.Code) -> Sh.Code:
  Sh.Code.if{V(Me()), GiveUp(), c, Ma.End()}

# the words of the arrays that a collection reads are 0 for a helper, which has no arrays
def Arrays(+c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.And(Ma.Ne(V(Me()), K(0)), Ma.Lt(Ma.X(), K(64))), Ma.Both(K(0), K(0)), Alone(c), Ma.End()}

# a helper gets no more pages than it has
def Asked(+c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.Eq(V(Ma.PD()), K(4)),
    Sh.Code.if{V(Me()), Ma.Put(0, K(4), K(0), Ma.Put(0, K(5), K(0), Ma.End())),
      Sh.Code.if{Ma.And(Ma.Eq(Ma.X(), K(1)), Ma.Ne(Reg(32), K(0))), Ma.Stop(K(8)), c, Ma.End()}, Ma.End()}, Alone(c), Ma.End()}

# the work of a helper that ends in another way than with its value has no result
def Return(+c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Safe(), Alone(c), c, Ma.End()}

# one of these three operations, which goes on with the frame l, h: at once when it has nothing to do with forks, as is
# most often so, else Jumps does it. also: when else this operation has to do with them
def Marked(o: Ma.Op, l: Sh.Exp, h: Sh.Exp, also: Sh.Exp) -> Sh.Code:
  Ma.Let(Goes(), Ma.Join(also, Ma.Join(V(Join()), Ma.Join(V(Late.var()), Soon()))),
    Seq(When(Ma.And(IsFrame(h), Ma.Eq(V(Goes()), K(0))), Ma.Let(Goes(), Ma.And(Flags(l), K(1)), Ma.End())),
      When(Ma.Eq(V(Goes()), K(0)), Ma.Op.code(o))))

def Group.op(o: Ma.Op) -> Sh.Code:
  match o:
    case Ma.Op.jump_one{}:
      Marked(Ma.Op.jump_one{}, Ma.X(), Ma.XH(), K(0))
    case Ma.Op.jump_two{}:
      Marked(Ma.Op.jump_two{}, Ma.Y(), Ma.YH(), K(0))
    case Ma.Op.goto_one{}:
      Marked(Ma.Op.goto_one{}, Ma.Y(), Ma.YH(), Ma.Join(Ma.Eq(Ma.XH(), K(1920)), Ma.Eq(Ma.Y(), V(Watch()))))
    case Ma.Op.store{}:
      Mine(Ma.Op.code(Ma.Op.store{}))
    case Ma.Op.put{}:
      Mine(Ma.Op.code(Ma.Op.put{}))
    case Ma.Op.flat_get{}:
      Arrays(Ma.Op.code(Ma.Op.flat_get{}))
    case Ma.Op.flat_set{}:
      Alone(Ma.Let(Flat(), K(1), Ma.Op.code(Ma.Op.flat_set{})))
    case Ma.Op.host{}:
      Asked(Ma.Op.code(Ma.Op.host{}))
    case Ma.Op.return{}:
      Return(Ma.Op.code(Ma.Op.return{}))
    case p:
      Ma.Op.code(p)

def Group.cases(os: List<&2, Ma.Op>) -> Sh.Code:
  match os:
    case Nil{}:
      Ma.End()
    case Con{o, rest}:
      Sh.Code.case{Group.op(o), Group.cases(rest)}

# Ma.Turn with these cases
def Group.turn() -> Sh.Code:
  +pc = V(Ma.Pc())
  +code = V(Ma.Code())
  Ma.Let(Ma.Code(), Sh.Exp.at{3, pc}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(pc, K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(pc, K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(pc, K(3))},
    Ma.Let(Ma.PE(), Ma.Shr(code, 12), Ma.Let(Ma.Next(), Ma.Add(pc, K(4)), Ma.Let(Ma.To(), V(Ma.Fp()), Ma.Let(Ma.Many.var(), K(0),
      Ma.Operand(Ma.Shr(code, 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(code, 10), Ma.PB(), Ma.YL(), Ma.YHi(),
        Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(code, K(255)),
          Sh.Code.switch{Ma.And(code, K(127)), Group.cases(Ma.Ops.all()),
            Seq(When(V(Goes()), Jumps()), Ma.Tested(Ma.Let(Ma.Pc(), V(Ma.Next()), Sh.Code.if{V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(V(Ma.Left()), K(1)), Ma.End()), Ma.Let(Ma.Run(), K(0), Ma.End()), Ma.End()})))})))))))))))))

# Dispatches
# ----------

# what the child i says
def Heard(+i: U32) -> Sh.Code:
  Ma.Let(J(), K(i), When(Ma.And(V(Pr.Peer.children()), Bit(V(J()))), Ma.Let(T(), Said(),
    When(Ma.Eq(Sh.Exp.at{0, V(T())}, M(K(U32.add(24, i)))), Ma.Let(T2(), Sh.Exp.at{0, Ma.Add(V(T()), K(1))},
      When(Ma.Ne(V(T2()), K(1)), Ma.Let(Avail(), Ma.Join(V(Avail()), Bit(V(J()))), Ma.Let(Ready(), Ma.Join(V(Ready()), Ma.Or0(Ma.Eq(V(T2()), K(2)), Bit(V(J())))),
        Ma.Let(Bad(), Ma.Join(V(Bad()), Ma.Or0(Ma.Eq(V(T2()), K(3)), Bit(V(J())))), Ma.End())))))))))

# a call that this lane runs has its result
def Lates() -> Sh.Code:
  Each(~(i => When(Ma.And(Ma.Lt(K(i), V(Fc())), Ma.And(Ma.Eq(M(Entry(i, 1)), K(2)), Ma.Ne(Ma.And(V(Ready()), Bit(M(Entry(i, 0)))), K(0)))), Ma.Let(Late.var(), K(1), Ma.End()))), Entries(), 0)

def Word.put(w: U32, e: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Put(0, K(w), e, c)

# the memory of a helper that starts: all that it showed stays
def Fresh() -> Sh.Code:
  Seq(When(Ma.Eq(Reg(Reg.start()), K(0)), Ma.Put(0, K(Reg.start()), Ma.Add(V(Lo()), K(8192)), Ma.Put(0, K(Reg.old()), Ma.Add(V(Lo()), K(U32.add(8192, U32.shln(Nursery(), 3n)))), Ma.End()))),
    Ma.Let(U0(), Reg(Reg.start()), Ma.Let(T2(), Reg(Reg.old()), Word.put(16, V(U0()), Word.put(18, Ma.Add(V(U0()), K(U32.shln(U32.sub(Nursery(), 64), 3n))),
      Word.put(20, V(T2()), Word.put(24, V(T2()), Ma.Let(T2(), Ma.Add(V(T2()), K(U32.shln(Slack(), 3n))), Word.put(22, V(T2()), Word.put(26, V(T2()),
        Word.put(28, Ma.Add(V(Lo()), K(U32.shln(Helper.pages(), 16n))), Ma.End())))))))))))

# enter the frame that the parent offers in the words from T on, with a hole
def Enter() -> Sh.Code:
  Ma.Let(GL(), Sh.Exp.at{0, Ma.Add(V(T()), K(1))}, Ma.Let(GH(), Sh.Exp.at{0, Ma.Add(V(T()), K(2))},
    Sh.Code.if{V(GL()),
      Seq(Fresh(), Hold(K(46), K(0), Hold(K(17), K(1), Ma.Let(Ent(), K(1), Ma.Let(Fc(), K(1), Ma.Let(Ripe(), K(1), Hold(K(64), K(31), Hold(K(65), K(3), Root.put(K(0), V(GL()), V(GH()), Ma.Let(Ma.Sp(), K(1), Ma.Let(Join(), K(1),
        Ma.Let(Ma.Fp(), Ma.Deep(K(1)), Ma.Let(Ma.Alt(), Ma.Add(V(Ma.Fp()), Ma.Shr(V(Ma.Two()), 1)),
          Ma.Let(T2(), Ma.Shl(V(Ma.Fp()), 1), Ma.Put(0, V(T2()), K(0), Ma.Put(0, Ma.Add(V(T2()), K(1)), K(Wo.High(Wo.Kind.opq(), 0)), Ma.Put(0, Ma.Add(V(T2()), K(2)), V(GL()), Ma.Put(0, Ma.Add(V(T2()), K(3)), V(GH()),
            Ma.Let(Ma.Pc(), Ma.Add(Sh.Exp.at{1, Ma.Shr(V(GL()), 2)}, K(1)), Ma.Let(Ma.Acc(), None32(), Count(109, K(1)))))))))))))))))))))),
      Hold(K(17), K(2), Ma.End()), Ma.End()}))

def Helper.start() -> Sh.Code:
  Ma.Let(Lo(), Ma.Shl(Ma.Add(K(First.pages()), Ma.Mul(Ma.Sub(V(Me()), K(1)), K(Helper.pages()))), 16),
    Ma.Let(T(), Ma.Add(V(Rel()), Ma.Shl(Pr.Peer.read(V(Pr.Peer.parent_bit())), 2)),
      Seq(When(Ma.Ne(Sh.Exp.at{0, V(T())}, M(K(16))), Ma.Let(KF(), V(T()), Seq(Drops(K(0)), Ma.Let(T(), V(KF()), Hold(K(16), Sh.Exp.at{0, V(T())}, Ma.Let(Ent(), K(0), Ma.Let(Fc(), K(0), Ma.Let(Ripe(), K(0), Ma.Let(Join(), K(0), Enter()))))))))),
        Ma.Let(Ma.Run(), Ma.Eq(M(K(17)), K(1)), Ma.End()))))

def Group.start() -> Sh.Code:
  Seq(Ma.Machine.resume(V(Turns())), Ma.Let(Rel(), Ma.Add(K(128), Ma.Shl(V(Ma.Two()), 5)), Seq(When(M(K(46)), Count(112, V(Turns()))), Ma.Let(Ent(), M(K(20)), Ma.Let(Join(), M(K(21)), Ma.Let(Busy(), M(K(22)), Ma.Let(Fc(), M(K(44)), Ma.Let(Ripe(), M(K(45)), Ma.Let(Aged(), V(Ent()),
    Seq(Each(~(i => Heard(i)), Bits(), 0), Seq(Sh.Code.if{V(Me()), Helper.start(), Ma.Let(Ma.Run(), Ma.Eq(Sh.Exp.at{0, K(0)}, K(0)), Ma.End()), Ma.End()},
      When(Ma.And(V(Ma.Run()), Ma.Ne(Reg(Reg.start()), K(0))), Seq(When(Ma.Eq(V(Me()), K(0)), Ma.Let(Flat(), Ma.Ne(Sh.Exp.at{2, K(0)}, K(0)), Ma.End())), Seq(Lates(), Top()))))))))))))))

# what this lane says to the child i
def Tell(+i: U32) -> Sh.Code:
  Ma.Let(J(), K(i), When(Ma.And(V(Pr.Peer.children()), Bit(V(J()))),
    Ma.Let(T(), Ma.Add(Ma.Add(V(Rel()), Ma.Mul(Bit(V(J())), Pitch())), Ma.Shl(Pr.Peer.write(Bit(V(J()))), 2)),
      Ma.Put(0, V(T()), M(K(U32.add(24, i))), Ma.Put(0, Ma.Add(V(T()), K(1)), M(K(U32.add(32, U32.shln(i, 1n)))), Ma.Put(0, Ma.Add(V(T()), K(2)), M(K(U32.add(33, U32.shln(i, 1n)))), Ma.End()))))))

def Group.end() -> Sh.Code:
  Seq(When(Ma.And(V(Fail()), Ma.Ne(V(Me()), K(0))), Seq(Drops(K(0)), Ma.Let(Ent(), K(0), Ma.Let(Fc(), K(0), Ma.Let(Ripe(), K(0), Ma.Let(Join(), K(0), Hold(K(17), K(3), Count(110, K(1))))))))),
    Seq(Each(~(i => Give(i)), Bits(), 0), Seq(Ma.Machine.save(), Hold(K(45), V(Ripe()), Hold(K(20), V(Ent()), Hold(K(21), V(Join()), Hold(K(22), V(Busy()), Hold(K(44), V(Fc()), Seq(Count(104, Ma.Sub(V(Turns()), V(Ma.Left()))), Seq(Each(~(i => Tell(i)), Bits(), 0),
      Ma.Let(T(), Ma.Add(V(Rel()), Ma.Add(K(8), Ma.Shl(Pr.Peer.write(V(Pr.Peer.parent_bit())), 2))),
        Ma.Put(0, V(T()), M(K(16)), Ma.Put(0, Ma.Add(V(T()), K(1)), M(K(17)), Ma.Put(0, Ma.Add(V(T()), K(2)), M(K(18)), Ma.Put(0, Ma.Add(V(T()), K(3)), M(K(19)), Ma.End())))))))))))))))

def Group.index(b: U32, i: Sh.Exp) -> Sh.Exp:
  match b:
    case 0:
      Ma.Add(V(Base()), i)
    case _:
      i

def Group.slice(c: Sh.Code) -> Sh.Code:
  Ma.Lane.code(~(b => i => Group.index(b, i)), c)

def Group.pitch() -> Sh.Exp:
  Ma.Add(K(256), Ma.Shl(Sh.Exp.at{3, K(4)}, 5))

def Width() -> Sh.Exp:
  V(Vars())

# only lanes with a slice in control take part
def Group.wide(d: Sh.Code) -> Sh.Code:
  +room = V(U32.inc(Vars()))
  Ma.Let(U32.inc(Vars()), Ma.Div(room, Group.pitch()), Ma.Let(Vars(), Ma.Pick(room, Ma.Pick(Ma.Lt(Width(), room), Width(), room), K(1)),
    When(Ma.Lt(Sh.Exp.lane{}, Width()), Pr.Peer.begin(Width(), Ma.Add(Ma.Mul(Sh.Exp.lane{}, Group.pitch()), Ma.Add(K(151), Ma.Shl(Sh.Exp.at{3, K(4)}, 5))), d))))

def Group.shader() -> Sh.Shader:
  Sh.Shader{Vars(),
    Group.wide(Ma.Let(Me(), Sh.Exp.lane{}, Ma.Let(Base(), Ma.Mul(Sh.Exp.lane{}, Group.pitch()), Ma.Let(Turns(), Sh.Exp.at{0, K(2)}, Group.slice(Group.start()))))),
    V(Ma.Run()), Group.slice(Group.turn()),
    When(Ma.Lt(Sh.Exp.lane{}, Width()), Group.slice(Group.end()))}

def Group.words() -> List<&2, U32>:
  Sh.Dispatch.words(Group.shader())
