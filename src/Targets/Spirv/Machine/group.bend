import Base
import ../Shader/impl.bend as Sh
import ../../shared/word.bend as Wo
import ./impl.bend as Ma
import ./peers.bend as Pr

# The machine with many lanes
# ===========================
#
# UNFINISHED: it has no collector and no proof.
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
# A slice has the words of one machine, then these, from Rel on:
#   0    two banks of what the parent offers: its number, and F
#   8    two banks of what the lane says of it: the number, a status, and the result
#   16   the same for this lane: the number, the status, and the result
#   20   Many entries, Join, Busy; 24 and 32: the last number and F for each child
#   48   the entries, of 8 words: the child, the phase, the frame that it watches, and Sp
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

def Vars() -> U32:
  54

# the pages of the first lane, the pages of each other one, and the most lanes
def First.pages() -> U32:
  1700

def Helper.pages() -> U32:
  64

def Lanes() -> U32:
  64

def Bits() -> Nat:
  6n

def Entries() -> Nat:
  7n

def K(x: U32) -> Sh.Exp:
  Ma.K(x)

def V(i: U32) -> Sh.Exp:
  Ma.V(i)

def None32() -> Sh.Exp:
  K(4294967295)

def Not(e: Sh.Exp) -> Sh.Exp:
  Ma.Xor(e, None32())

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

# the word w of the entry i, and of the last one
def Entry(i: U32, w: U32) -> Sh.Exp:
  K(U32.add(48, U32.add(U32.shln(i, 3n), w)))

def Last(w: U32) -> Sh.Exp:
  Ma.Add(K(U32.add(40, w)), Ma.Shl(V(Ent()), 3))

# where the child J says something, in the bank that this dispatch reads
def Said() -> Sh.Exp:
  Ma.Add(Ma.Add(V(Rel()), Ma.Mul(Bit(V(J())), Pitch())), Ma.Add(K(8), Ma.Shl(Pr.Peer.read(Bit(V(J()))), 2)))

# Entries
# -------

def Top() -> Sh.Code:
  Ma.Let(Watch(), None32(), Ma.Let(Phase(), K(0), When(V(Ent()), Ma.Let(Watch(), M(Last(2)), Ma.Let(Phase(), M(Last(1)), Ma.End())))))

# the child J is free of its entry. When it has not ended, it gets a new number and no work
def Drop() -> Sh.Code:
  Ma.Let(Busy(), Ma.And(V(Busy()), Not(Bit(V(J())))), Sh.Code.if{Ma.And(V(Avail()), Bit(V(J()))), Ma.End(),
    Hold(Ma.Add(K(24), V(J())), Ma.Add(M(Ma.Add(K(24), V(J()))), K(1)), Hold(Ma.Add(K(32), Ma.Shl(V(J()), 1)), K(0), Ma.End())), Ma.End()})

def Pop() -> Sh.Code:
  Ma.Let(J(), M(Last(0)), Seq(Drop(), Ma.Let(Ent(), Ma.Sub(V(Ent()), K(1)), Top())))

# drop the entries from the number n on, but not that of the lane's own work
def Drops(n: Sh.Exp) -> Sh.Code:
  Ma.Let(T2(), n, Each(~(i => When(Ma.And(Ma.Ge(K(i), V(T2())), Ma.And(Ma.Lt(K(i), V(Ent())), Ma.Ne(M(Entry(i, 1)), K(3)))), Ma.Let(J(), M(Entry(i, 0)), Drop()))), Entries(), 0))

# go to G, in GL and GH, at the depth Sp with the result of the child J
def Deliver() -> Sh.Code:
  Ma.Let(T(), Said(), Ma.Let(Ma.Fp(), Ma.Deep(V(Ma.Sp())), Ma.Let(Ma.Alt(), Ma.Add(V(Ma.Fp()), Ma.Shr(V(Ma.Two()), 1)), Ma.Let(T2(), Ma.Shl(V(Ma.Fp()), 1),
    Ma.Put(0, V(T2()), Sh.Exp.at{0, Ma.Add(V(T()), K(2))}, Ma.Put(0, Ma.Add(V(T2()), K(1)), Sh.Exp.at{0, Ma.Add(V(T()), K(3))},
      Ma.Put(0, Ma.Add(V(T2()), K(2)), V(GL()), Ma.Put(0, Ma.Add(V(T2()), K(3)), V(GH()),
        Ma.Let(Ma.Next(), Ma.Add(Sh.Exp.at{1, Ma.Shr(V(GL()), 2)}, K(1)), Ma.Let(Ma.Pc(), V(Ma.Next()), Ma.Let(Ma.Acc(), None32(), Ma.Let(Ma.Many.var(), K(0), Ma.End()))))))))))))

def GiveUp() -> Sh.Code:
  Ma.Let(Fail(), K(1), Ma.Let(Ma.Run(), K(0), Ma.End()))

# Turns
# -----

def IsFrame(h: Sh.Exp) -> Sh.Exp:
  Ma.Eq(Ma.Shr(h, 7), K(Wo.Kind.frame()))

# the flags of the frame l
def Flags(l: Sh.Exp) -> Sh.Exp:
  Sh.Exp.at{1, Ma.Add(Ma.Shr(l, 2), K(1))}

# Which calls are offered is free: this is the one place that says it
def Choice() -> Sh.Exp:
  K(1)

# offer the frame KL to the first free child
def Offer() -> Sh.Code:
  Ma.Let(T(), Ma.And(V(Avail()), Not(V(Busy()))), When(V(T()), When(Ma.And(Ma.And(Flags(V(KL())), K(1)), Ma.And(Ma.Ne(V(KL()), V(Watch())), Choice())),
    Ma.Let(T(), Pr.Peer.first(V(T())), Ma.Let(J(), Sh.Exp.ones{Ma.Sub(V(T()), K(1))}, Ma.Let(Busy(), Ma.Join(V(Busy()), V(T())), Ma.Let(Avail(), Ma.And(V(Avail()), Not(V(T()))),
      # what the child said of its last work does not count for this one
      Ma.Let(Ready(), Ma.And(V(Ready()), Not(V(T()))), Ma.Let(Bad(), Ma.And(V(Bad()), Not(V(T()))),
      Hold(Ma.Add(K(24), V(J())), Ma.Add(M(Ma.Add(K(24), V(J()))), K(1)), Hold(Ma.Add(K(32), Ma.Shl(V(J()), 1)), V(KL()), Hold(Ma.Add(K(33), Ma.Shl(V(J()), 1)), V(KH()),
        Ma.Let(Ent(), Ma.Add(V(Ent()), K(1)), Hold(Last(0), V(J()), Hold(Last(1), K(1), Hold(Last(2), V(KL()), Hold(Last(3), V(KH()), Hold(Last(4), V(Ma.Sp()),
          Ma.Let(Watch(), V(KL()), Ma.Let(Phase(), K(1), Count(105, K(1))))))))))))))))))))))

# the frame GL is not the G: look at the one below it
def Below() -> Sh.Code:
  When(Ma.And(V(T()), Ma.Eq(Ma.And(Flags(V(GL())), K(2)), K(0))),
    Ma.Let(T2(), Ma.Add(Ma.Shr(V(GL()), 2), K(2)), Ma.Let(GL(), Sh.Exp.at{1, V(T2())}, Ma.Let(GH(), Sh.Exp.at{1, Ma.Add(V(T2()), K(1))},
      Ma.Let(T(), IsFrame(V(GH())), Sh.Code.if{V(T()), Ma.End(), Ma.Let(GL(), K(0), Ma.End()), Ma.End()})))))

# the call beside starts under KL. The owner takes the result, or runs the call; a helper runs it
def Beside() -> Sh.Code:
  Ma.Let(Join(), K(0), Ma.Let(GL(), V(KL()), Ma.Let(GH(), V(KH()), Ma.Let(T(), K(1), Seq(Below(), Seq(Below(), Seq(Below(),
    Sh.Code.if{Ma.And(V(T()), Ma.Ne(Ma.And(Flags(V(GL())), K(2)), K(0))),
      Sh.Code.if{Ma.Eq(V(Phase()), K(3)), Hold(Last(2), V(GL()), Ma.Let(Watch(), V(GL()), Ma.End())),
        Ma.Let(J(), M(Last(0)), Sh.Code.if{Ma.And(V(Ready()), Bit(V(J()))), Seq(Pop(), Seq(Deliver(), Seq(Count(106, K(1)), Ma.Let(Taken(), K(1), Ma.End())))),
          Sh.Code.if{Ma.And(V(Bad()), Bit(V(J()))), Pop(), Hold(Last(1), K(2), Hold(Last(2), V(GL()), Hold(Last(3), V(GH()), Hold(Last(4), V(Ma.Sp()), Top())))), Ma.End()}, Ma.End()}), Ma.End()},
      Sh.Code.if{Ma.Eq(V(Phase()), K(3)), GiveUp(), Pop(), Ma.End()}, Ma.End()})))))))

def InF() -> Sh.Exp:
  Ma.Eq(V(Join()), Ma.Add(V(Ma.Sp()), K(1)))

# a jump that goes on with the frame KL
def Under() -> Sh.Code:
  Sh.Code.if{V(Join()), When(InF(), Beside()), Offer(), Ma.End()}

# a return to the frame KL
def Back() -> Sh.Code:
  Seq(When(InF(), Ma.Let(Join(), K(0), Sh.Code.if{Ma.Eq(V(Phase()), K(3)), GiveUp(), Pop(), Ma.End()})),
    When(Ma.Eq(V(KL()), V(Watch())),
      Sh.Code.if{Ma.Eq(V(Phase()), K(1)), Ma.Let(Join(), Ma.Add(V(Ma.Sp()), K(1)), Ma.End()),
        Sh.Code.if{Ma.Eq(V(Phase()), K(2)), Pop(),
          Ma.Let(T(), Ma.Shl(V(Ma.Alt()), 1), Hold(K(18), Sh.Exp.at{0, V(T())}, Hold(K(19), Sh.Exp.at{0, Ma.Add(V(T()), K(1))}, Hold(K(17), K(2), Ma.Let(Ma.Run(), K(0), Count(108, K(1))))))), Ma.End()}, Ma.End()}))

def Frame(l: Sh.Exp, h: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Let(Taken(), K(0), Ma.Let(KL(), l, Ma.Let(KH(), h, c)))

# whether the last word of a jump is the header that Rt.collect gets
def IsCollect() -> Sh.Exp:
  Ma.And(Ma.Eq(Ma.And(Ma.Shr(V(KH()), 7), K(63)), K(15)), Ma.Lt(V(KH()), K(536870912)))

def Then(c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.Join(V(Taken()), V(Fail())), Ma.End(), c, Ma.End()}

def JumpTo(l: Sh.Exp, h: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Seq(Frame(l, h, Sh.Code.if{IsFrame(V(KH())), Under(), When(IsCollect(), Sh.Code.if{V(Me()), GiveUp(), When(V(Ent()), Ma.Let(Fail(), K(1), Ma.Stop(K(9)))), Ma.End()}), Ma.End()}), Then(c))

def GotoOne(c: Sh.Code) -> Sh.Code:
  Seq(Frame(Ma.Y(), Ma.YH(), When(IsFrame(V(KH())), Sh.Code.if{Ma.Eq(Sh.Exp.at{1, Ma.Shr(V(KL()), 2)}, Ma.X()), Back(), Under(), Ma.End()})), Then(c))

# a helper writes only cells of its own, and uses no arrays
def Mine(c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.And(Ma.Ne(V(Me()), K(0)), Ma.Ge(Ma.Sub(Ma.X(), V(Lo())), K(U32.shln(Helper.pages(), 16n)))), GiveUp(), c, Ma.End()}

def Alone(c: Sh.Code) -> Sh.Code:
  Sh.Code.if{V(Me()), GiveUp(), c, Ma.End()}

def Group.op(o: Ma.Op) -> Sh.Code:
  match o:
    case Ma.Op.jump_one{}:
      JumpTo(Ma.X(), Ma.XH(), Ma.Op.code(Ma.Op.jump_one{}))
    case Ma.Op.jump_two{}:
      JumpTo(Ma.Y(), Ma.YH(), Ma.Op.code(Ma.Op.jump_two{}))
    case Ma.Op.goto_one{}:
      GotoOne(Ma.Op.code(Ma.Op.goto_one{}))
    case Ma.Op.store{}:
      Mine(Ma.Op.code(Ma.Op.store{}))
    case Ma.Op.put{}:
      Mine(Ma.Op.code(Ma.Op.put{}))
    case Ma.Op.flat_get{}:
      Alone(Ma.Op.code(Ma.Op.flat_get{}))
    case Ma.Op.flat_set{}:
      Alone(Ma.Op.code(Ma.Op.flat_set{}))
    case Ma.Op.host{}:
      # no page after those of the start: the helpers have the ones after it
      Alone(Sh.Code.if{Ma.And(Ma.Eq(V(Ma.PD()), K(4)), Ma.And(Ma.Eq(Ma.X(), K(1)), Ma.Ne(Sh.Exp.at{0, K(32)}, K(0)))), Ma.Stop(K(8)), Ma.Op.code(Ma.Op.host{}), Ma.End()})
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
            Ma.Tested(Ma.Let(Ma.Pc(), V(Ma.Next()), Sh.Code.if{V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(V(Ma.Left()), K(1)), Ma.End()), Ma.Let(Ma.Run(), K(0), Ma.End()), Ma.End()}))})))))))))))))

# Dispatches
# ----------

# what the child i says
def Heard(+i: U32) -> Sh.Code:
  Ma.Let(J(), K(i), When(Ma.And(V(Pr.Peer.children()), Bit(V(J()))), Ma.Let(T(), Said(),
    When(Ma.Eq(Sh.Exp.at{0, V(T())}, M(K(U32.add(24, i)))), Ma.Let(T2(), Sh.Exp.at{0, Ma.Add(V(T()), K(1))},
      When(Ma.Ne(V(T2()), K(1)), Ma.Let(Avail(), Ma.Join(V(Avail()), Bit(V(J()))), Ma.Let(Ready(), Ma.Join(V(Ready()), Ma.Or0(Ma.Eq(V(T2()), K(2)), Bit(V(J())))),
        Ma.Let(Bad(), Ma.Join(V(Bad()), Ma.Or0(Ma.Eq(V(T2()), K(3)), Bit(V(J())))), Ma.End())))))))))

# the first entry whose call beside this lane runs, though the child has its result: go on after it
def Late() -> Sh.Code:
  Ma.Let(KF(), K(8), Seq(Each(~(i => When(Ma.And(Ma.Eq(V(KF()), K(8)), Ma.And(Ma.Lt(K(i), V(Ent())), Ma.And(Ma.Eq(M(Entry(i, 1)), K(2)), Ma.Ne(Ma.And(V(Ready()), Bit(M(Entry(i, 0)))), K(0))))), Ma.Let(KF(), K(i), Ma.End()))), Entries(), 0),
    When(Ma.Lt(V(KF()), K(8)), Seq(Drops(Ma.Add(V(KF()), K(1))), Ma.Let(Ent(), Ma.Add(V(KF()), K(1)), Ma.Let(GL(), M(Last(2)), Ma.Let(GH(), M(Last(3)), Ma.Let(Ma.Sp(), M(Last(4)), Ma.Let(Join(), K(0),
      Seq(Pop(), Seq(Deliver(), Count(107, K(1)))))))))))))

# enter the frame that the parent offers in the words from T on, with a hole
def Enter() -> Sh.Code:
  Ma.Let(GL(), Sh.Exp.at{0, Ma.Add(V(T()), K(1))}, Ma.Let(GH(), Sh.Exp.at{0, Ma.Add(V(T()), K(2))},
    Sh.Code.if{V(GL()),
      Hold(K(17), K(1), Ma.Let(Ent(), K(1), Hold(K(48), K(31), Hold(K(49), K(3), Hold(K(50), None32(), Ma.Let(Ma.Sp(), K(1), Ma.Let(Join(), K(2), Ma.Let(Ma.Fp(), Ma.Deep(K(1)), Ma.Let(Ma.Alt(), Ma.Add(V(Ma.Fp()), Ma.Shr(V(Ma.Two()), 1)),
        Ma.Let(T2(), Ma.Shl(V(Ma.Fp()), 1), Ma.Put(0, V(T2()), None32(), Ma.Put(0, Ma.Add(V(T2()), K(1)), None32(), Ma.Put(0, Ma.Add(V(T2()), K(2)), V(GL()), Ma.Put(0, Ma.Add(V(T2()), K(3)), V(GH()),
          Ma.Let(Ma.Pc(), Ma.Add(Sh.Exp.at{1, Ma.Shr(V(GL()), 2)}, K(1)), Ma.Let(Ma.Acc(), None32(),
            Seq(Count(109, K(1)), When(Ma.Eq(Sh.Exp.at{0, K(16)}, K(0)), Ma.Put(0, K(16), V(Lo()), Ma.Put(0, K(18), Ma.Add(V(Lo()), K(U32.sub(U32.shln(Helper.pages(), 16n), 512))), Ma.End())))))))))))))))))))),
      Hold(K(17), K(2), Ma.End()), Ma.End()}))

def Helper.start() -> Sh.Code:
  Ma.Let(Lo(), Ma.Shl(Ma.Add(K(First.pages()), Ma.Mul(Ma.Sub(V(Me()), K(1)), K(Helper.pages()))), 16),
    Ma.Let(T(), Ma.Add(V(Rel()), Ma.Shl(Pr.Peer.read(V(Pr.Peer.parent_bit())), 2)),
      Seq(When(Ma.Ne(Sh.Exp.at{0, V(T())}, M(K(16))), Ma.Let(KF(), V(T()), Seq(Drops(K(0)), Ma.Let(T(), V(KF()), Hold(K(16), Sh.Exp.at{0, V(T())}, Ma.Let(Ent(), K(0), Ma.Let(Join(), K(0), Enter()))))))),
        Ma.Let(Ma.Run(), Ma.Eq(M(K(17)), K(1)), Ma.End()))))

def Group.start() -> Sh.Code:
  Seq(Ma.Machine.resume(V(Turns())), Ma.Let(Rel(), Ma.Add(K(128), Ma.Shl(V(Ma.Two()), 5)), Ma.Let(Ent(), M(K(20)), Ma.Let(Join(), M(K(21)), Ma.Let(Busy(), M(K(22)),
    Seq(Each(~(i => Heard(i)), Bits(), 0), Seq(Sh.Code.if{V(Me()), Helper.start(), Ma.Let(Ma.Run(), Ma.Eq(Sh.Exp.at{0, K(0)}, K(0)), Ma.End()), Ma.End()},
      When(V(Ma.Run()), Seq(Late(), Top())))))))))

# what this lane says to the child i
def Tell(+i: U32) -> Sh.Code:
  Ma.Let(J(), K(i), When(Ma.And(V(Pr.Peer.children()), Bit(V(J()))),
    Ma.Let(T(), Ma.Add(Ma.Add(V(Rel()), Ma.Mul(Bit(V(J())), Pitch())), Ma.Shl(Pr.Peer.write(Bit(V(J()))), 2)),
      Ma.Put(0, V(T()), M(K(U32.add(24, i))), Ma.Put(0, Ma.Add(V(T()), K(1)), M(K(U32.add(32, U32.shln(i, 1n)))), Ma.Put(0, Ma.Add(V(T()), K(2)), M(K(U32.add(33, U32.shln(i, 1n)))), Ma.End()))))))

def Group.end() -> Sh.Code:
  Seq(When(Ma.And(V(Fail()), Ma.Ne(V(Me()), K(0))), Seq(Drops(K(0)), Ma.Let(Ent(), K(0), Ma.Let(Join(), K(0), Hold(K(17), K(3), Count(110, K(1))))))),
    Seq(Ma.Machine.save(), Hold(K(20), V(Ent()), Hold(K(21), V(Join()), Hold(K(22), V(Busy()), Seq(Count(104, Ma.Sub(V(Turns()), V(Ma.Left()))), Seq(Each(~(i => Tell(i)), Bits(), 0),
      Ma.Let(T(), Ma.Add(V(Rel()), Ma.Add(K(8), Ma.Shl(Pr.Peer.write(V(Pr.Peer.parent_bit())), 2))),
        Ma.Put(0, V(T()), M(K(16)), Ma.Put(0, Ma.Add(V(T()), K(1)), M(K(17)), Ma.Put(0, Ma.Add(V(T()), K(2)), M(K(18)), Ma.Put(0, Ma.Add(V(T()), K(3)), M(K(19)), Ma.End()))))))))))))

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
    When(Ma.Lt(Sh.Exp.lane{}, Width()), Pr.Peer.begin(Width(), Ma.Add(Ma.Mul(Sh.Exp.lane{}, Group.pitch()), K(40)), d))))

def Group.shader() -> Sh.Shader:
  Sh.Shader{Vars(),
    Group.wide(Ma.Let(Me(), Sh.Exp.lane{}, Ma.Let(Base(), Ma.Mul(Sh.Exp.lane{}, Group.pitch()), Ma.Let(Turns(), Sh.Exp.at{0, K(2)}, Group.slice(Group.start()))))),
    V(Ma.Run()), Group.slice(Group.turn()),
    When(Ma.Lt(Sh.Exp.lane{}, Width()), Group.slice(Group.end()))}

def Group.words() -> List<&2, U32>:
  Sh.Dispatch.words(Group.shader())
