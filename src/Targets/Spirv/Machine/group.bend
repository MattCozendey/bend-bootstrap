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
# lane that jumps under a frame F that is a fork may offer F. A lane without work enters F with a hole in place of the value that F
# waits for, up to the call beside: that call runs under a frame G, and its value is the result of the offer.
#
# When the first lane comes to that call, it takes the result if there is one, else it parks its place in its shown cells, does the work of a free lane, and comes
# back when the result is there, or when it waited too long: then it runs the call itself. Each
# other lane leaves: frames never change, so any lane can go on with G. It says in the record of the offer where G is, and which
# offers it still had, and is free. The lane that has the result later goes on in its place. So no lane waits, and the first lane alone
# always comes to the end.
#
# The header of a frame has two flags in the bits of its high half that a kind leaves free: 1, it is
# a fork; 2, it is the G of the frame function that pushes it.
#
# A lane tracks the forks that it is under, from the outer one on: its entries. The first ones are offered; the
# others are only noted, until the lane shows its cells. So it offers the largest call that it knows. Entries hold
# pointers to frames, which the collector keeps right: they are in the memory of the lane, before its first nursery.
#
# Shown cells
# -----------
#
# A lane shows its cells where they are: it moves the start of its nursery behind them, and that of its old space to the
# end of that. A shown cell never moves and never changes until a stop, and no shown cell points to one that is not: a cell
# points only to older ones. Arrays are the exception, as they change in place. So a lane shows cells only while there is no array at all,
# and no word of an array is ever shown. When little of a nursery is left, the lane takes another one, and the old one stays.
#
# A record of an offer is in the shown cells of the lane that offers, 6 words that are no cell (in halves of a word):
#   0, 1     F
#   2, 3     two banks: whether there is a result (2), or never will be one (3)
#   4, 5     the result
#   6, 7     two banks: whether the lane that offered has left
#   8        where it then has these: how many entries; G; and for each entry its frame, its record and its phase
#   9, 10    two banks: whether nobody needs the result
#
# The board: each lane shows, in the bank that the next dispatch reads, whether it is free, and some offers. At the start of that dispatch the offers in
# the order of the lanes go to the free lanes in their order. Each lane finds its own place in it from the same words, so
# nobody writes a word that others write. This choice is free: only that each offer goes to one lane at most counts.
#
# A slice has the words of one machine, then these, from Rel on:
#   109  two banks of the board: free (1), a full piece (2), how many offers from the bit 2 on, at most 4, the used pages from 5 on, and
#        the epoch from 16 on; and the records of the offers
#   17   what the lane does: 0 nothing, 1 it runs, 4 it is about to leave
#   20   the entries, Join, Spec; 44: how many entries are offered, and how many could be
#   64   the offered entries, of 2 words: the record, and the phase
#   47   from State on, what a stop needs, below
#
# The pieces
# ----------
#
# The first lane has the memory that one lane has, and it starts as one lane does. When it is about to offer its first
# call, it asks the host for the memory, collects, puts a piece for each other lane behind the end of its old space, and goes on
# behind them all. So the memory still grows only at its end, and a host that refuses the pieces leaves one lane.
#
# The stop
# --------
#
# Only the first lane stops the others, at a jump: when there is much garbage, when a piece is full, when there are more
# lanes than pieces, and at the end of a turn, so that the next one starts in the state of one lane. It raises the
# number of the epoch and ends its part of the dispatch. In the next one, each lane sees the new epoch and forgets
# its work before it touches a cell. So the first lane can collect in that same dispatch, all behind the checkpoint, and
# nobody waits. The stop at the end of a turn collects from the start of the old space on.
#
# The checkpoint
# --------------
#
# A turn has one. It is made when the first pieces come: the call that the first lane was about to make has its words in the
# old space, where the collection put them. Nothing below the first piece moves from then on, until the collection of the last
# stop of the turn has its memory. It keeps the function, the word of the call, and the registers from, to, top and full. Up to then
# the first lane ran only blocks that push each frame where the source does, so this is a state of the program for one lane.
#
# When the host refuses memory to the first lane, it goes back to that state. All that the turn did since is thrown away: the cells
# behind the checkpoint, the entries and records, the parked place, the arrays, the work of the others, by a new epoch. What it had asked the host
# for has its answer already. The rest of the turn runs with one lane and without those blocks. So lanes never need memory that one lane does not
# need, and a refusal after that is the one that the program for one lane gets.
#
# The epoch goes to all lanes without a race: the first lane writes one of two banks, and the others read the other one. Which
# one it is, is the parity of the dispatches, which each lane counts by itself; for those that are not there, the
# first lane counts, for 2^k to 2^(k + 1) - 1 together. So the lanes of a dispatch are always a power of two.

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

# whether an entry is one whose call the first lane runs itself: then how many there are up to it, and it offers nothing
def Spec() -> U32:
  37

# for a while: the free lanes, and those with an offer, by their bits
def FL() -> U32:
  38

def FH() -> U32:
  40

# 1 more than Sp while the lane is in F, before the call beside
def Join() -> U32:
  39

def Fail() -> U32:
  71

def OL() -> U32:
  72

def OH() -> U32:
  73

# the second and the third bit of how many offers each lane has; the first one is in OL and OH
def PL() -> U32:
  74

def PH() -> U32:
  75

def QL() -> U32:
  76

def QH() -> U32:
  77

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

# whether a child has the result of a call that this lane runs now: 1; 2: the first lane has to look which forks are there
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

# whether control has a slice for each lane; without them there is one lane, which touches no word past those of one machine
def On() -> U32:
  65

# the bank of the epoch that this dispatch reads
def Bank() -> U32:
  66

# of the first lane: Mode.new and the others. Another lane has Mode.none
def Mode() -> U32:
  67

# why the first lane is to stop the others: 1 at a good time, 2 at once; 0 when not
def Wish() -> U32:
  68

# whether there are free lanes
def Allowed() -> U32:
  69

# the pages of a piece
def Piece() -> U32:
  70

# what a lane does in a pass of the loop before its first turn: from 1 to 8, it reads the board of 8 lanes; 9, it decides; 10 and 11, the
# first lane parks its frames, or takes them back; 12, it walks down the stack. 0: turns
def Stage() -> U32:
  78

# the bits of these 8 lanes: free, and the three of their offers
def Eight(i: U32) -> U32:
  U32.add(79, i)

# where the first lane has parked its place, while it does work of others; 0: it is there
def Aside() -> U32:
  83

# whether the entries have changed in this turn: then Top comes at its end
def Again() -> U32:
  84

# whether this lane goes to the blocks that push frames in time: a helper, and the first lane when it has a checkpoint
def Early.var() -> U32:
  85

def Vars() -> U32:
  86

# the first lane has not seen yet which forks are there; no lanes in this turn; no pieces; the host was asked for them; they are there; a stop, whose
# collection has not ended. From Mode.none on, a lane notes the forks that it comes to
def Mode.new() -> U32:
  0

def Mode.off() -> U32:
  1

def Mode.none() -> U32:
  2

def Mode.asked() -> U32:
  3

def Mode.many() -> U32:
  4

def Mode.stop() -> U32:
  5

# Words of a slice, for a stop. How often each lane has epochs, and the parity of its dispatches
def At.epoch() -> U32:
  47

def At.parity() -> U32:
  48

# the mode; the two banks of the epoch; the two of the first page of the pieces, from the bit 16 on how many they are, and from 24 on their size
def At.mode() -> U32:
  49

def At.epochs() -> U32:
  50

def At.pieces() -> U32:
  52

# the first page of the pieces, and how many; how much fewer than Lanes the host allows, as a shift
def At.base() -> U32:
  54

def At.many() -> U32:
  55

def At.less() -> U32:
  57

# how much smaller a piece is, as a shift; the pages that a stop would need now
def At.class() -> U32:
  100

def At.need() -> U32:
  101

# the checkpoint: where the words of the call are, its function, and the registers from, to, top and full
def At.back() -> U32:
  58

# of the first lane: the pages that all others use, and whether one is full; how many lanes there were, in two banks; whether one with a piece was
# away in this epoch. The epoch, and 1, for which the piece of this lane was made; whether it is full
def At.used() -> U32:
  80

def At.made() -> U32:
  86

def At.full() -> U32:
  87

# how often a lane collected
def At.count() -> U32:
  88

# whether the first lane needs more memory to show cells: 1 when it does, 2 when the host was asked, 3 when it refused
def At.short() -> U32:
  89

def At.width() -> U32:
  82

def At.away.now() -> U32:
  84

# the record of the own work; those of the entries that have a result, by bits; a bank to write in the next dispatch, or 0, and its value
def At.own() -> U32:
  102

def At.ready() -> U32:
  103

def At.echo() -> U32:
  104

# how many free lanes the first lane saw; the same in two banks
def At.free() -> U32:
  106

def At.free.said() -> U32:
  107

# the place that the first lane has parked; the record that it waits for there; in how many dispatches it had nothing to do since; whether it
# is to run the call itself when it comes back
def At.park() -> U32:
  119

def At.wait() -> U32:
  120

def At.idle() -> U32:
  121

def At.solo() -> U32:
  122

# of the first lane: the buffer for which the program has asked for pages. The next dispatch keeps the answer, also when the work that asked is cancelled then
def At.asks() -> U32:
  123

# of the first lane: where the memory behind the checkpoint starts, in bytes, 0 without one; how many bytes before the pieces held no cell when they came;
# how large the old space was then
def At.ground() -> U32:
  124

def At.hole() -> U32:
  125

def At.live() -> U32:
  126

# whether the stop is the last one in the turn: 1; or the one before it: 2. The checkpoint stays until the last one has its memory
def At.last() -> U32:
  127

# of Bulk: whether the last word of the old space comes next; how many words of a cell are still to copy, from where, and to where
def At.follow() -> U32:
  96

def At.copy() -> U32:
  97

# the parity of the dispatches without the lanes from 2^k on
def At.away() -> U32:
  90

# the most pages of each other lane, and the most lanes. With little memory a piece has a half of them, a quarter or an eighth, and the first lane
# takes nurseries that are as much smaller
def Helper.pages() -> U32:
  64

def Lanes() -> U32:
  64

# how much the first lane may fill in a dispatch without a look at the memory
def Margin.pages() -> U32:
  8

# the pages that the first lane still gets behind the pieces, beside a copy of all that it has
def Spare.pages() -> U32:
  128

# the words of the nursery of the first lane and of each other one, and how much an old space may grow before it moves
def Nursery() -> U32:
  262144

def Helper.nursery() -> U32:
  32768

def Slack() -> U32:
  65536

# so many turns before the end of its dispatch, a lane gets ready to offer
def Soon.turns() -> U32:
  400

# in how many dispatches without work the first lane waits for a result, before it runs the call itself
def Patience() -> U32:
  64

# how much memory, in bytes, the lanes fill before a stop, beside twice what lived after the last one, and 2^19 for each piece, as the
# first nursery of each lane counts
def Stop.bytes() -> U32:
  8388608

def Bits() -> Nat:
  6n

# the offered entries, with the one of the lane's own work; and all of them
def Entries() -> Nat:
  8n

def Entries.most() -> U32:
  24

def K(x: U32) -> Sh.Exp:
  Ma.K(x)

def V(i: U32) -> Sh.Exp:
  Ma.V(i)

# how many lanes take part
def Width() -> Sh.Exp:
  V(Vars())

# whether this lane does the work of an offer, or none: each lane but the first, and that one too when it has parked its place
def Lent() -> Sh.Exp:
  Ma.Join(V(Me()), V(Aside()))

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

# the word i of the slice of the first lane
def First(i: Sh.Exp) -> Sh.Exp:
  M(Ma.Sub(i, V(Base())))

# the counts that the host reads (Model/host/src/machine.rs): the lanes that the program has work for; the collections of the first
# lane; the stops; its turns; where the collections of the others are, and how many
def Host.offer() -> U32:
  5

def Host.own() -> U32:
  11

def Host.stops() -> U32:
  12

def Host.turns() -> U32:
  13

def Host.others() -> U32:
  14

def Bump(+i: U32, n: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Put(0, K(i), Ma.Add(Sh.Exp.at{0, K(i)}, n), c)

# the words before the counts of the other lanes
def Counts() -> Sh.Exp:
  Ma.Mul(K(Lanes()), Pitch())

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

def Reg.gaps() -> U32:
  44

def Reg.lim() -> U32:
  50

# where the old space goes in a collection of all of it: Reg.old, but in a stop
def Reg.slide() -> U32:
  56

def Reg.base() -> U32:
  54

# registers with the pages of the memory: that the program uses, and that it has
def Pages.used() -> U32:
  32

def Pages.all() -> U32:
  34

# where the nursery and the old space of one lane start, in bytes
def Start.bytes() -> U32:
  8192

def Old.bytes() -> U32:
  U32.add(Start.bytes(), U32.shln(Nursery(), 3n))

# where the old space of another lane starts in its piece
def Helper.old() -> U32:
  U32.add(Start.bytes(), U32.shln(Helper.nursery(), 3n))

def Lim.bytes() -> U32:
  U32.sub(Old.bytes(), 512)

# the frame at the bottom, in bytes (Compiler/Runtime)
def Bottom.bytes() -> U32:
  16

# where the frame of the entry i is in the cells
def Root(i: Sh.Exp) -> Sh.Exp:
  Ma.Sub(Ma.Add(Ma.Shr(Reg(Reg.base()), 2), Ma.Shl(i, 1)), K(1918))

def Root.put(i: Sh.Exp, l: Sh.Exp, h: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Let(U0(), Root(i), Ma.Put(1, V(U0()), l, Ma.Put(1, Ma.Add(V(U0()), K(1)), h, c)))

# Records and the board
# ---------------------

# the word i of the record at a
def Rec(a: Sh.Exp, i: Sh.Exp) -> Sh.Exp:
  Sh.Exp.at{1, Ma.Add(Ma.Shr(a, 2), i)}

def Rec.put(a: Sh.Exp, i: Sh.Exp, e: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Put(1, Ma.Add(Ma.Shr(a, 2), i), e, c)

# the bank that the next dispatch reads
def Later() -> Sh.Exp:
  Ma.Xor(V(Bank()), K(1))

# the record of the entry i
def Entry.rec(i: Sh.Exp) -> Sh.Exp:
  M(Ma.Add(K(64), Ma.Shl(i, 1)))

def Entry.phase(i: Sh.Exp) -> Sh.Exp:
  M(Ma.Add(K(65), Ma.Shl(i, 1)))

# whether the entry i has a result
def Entry.done(i: Sh.Exp) -> Sh.Exp:
  Ma.And(Ma.Shift(Sh.Bin.shr{}, V(Ready()), i), K(1))

# Phases of an entry: 0 not offered; 1 a lane has it, and this one is in F; 2 the first lane runs the call beside; 3 the own work; 4 it cannot be offered;
# 5 this lane is about to leave

# Entries
# -------

# what the last entry is, after a change of them; the collector reads how many there are, and how many words it may keep (Compiler/Runtime/lanes.bend)
def Top() -> Sh.Code:
  Ma.Put(1, Ma.Sub(Ma.Shr(Reg(Reg.base()), 2), K(1920)), V(Ent()), Ma.Put(1, Ma.Sub(Ma.Shr(Reg(Reg.base()), 2), K(2)), Pick(Ma.Join(V(Me()), Ma.Join(Ma.Eq(V(Mode()), K(Mode.many())), Ma.Join(Ma.Eq(V(Mode()), K(Mode.stop())), Ma.Eq(V(Mode()), K(Mode.new()))))), K(0), K(24)), Ma.Let(Aged(), Pick(Ma.Lt(V(Ent()), V(Aged())), V(Ent()), V(Aged())), Ma.Let(Fc(), Pick(Ma.Lt(V(Ent()), V(Fc())), V(Ent()), V(Fc())), Ma.Let(Ripe(), Pick(Ma.Lt(V(Ent()), V(Ripe())), V(Ent()), V(Ripe())),
    Ma.Let(Spec(), Ma.Or0(Ma.Ge(V(Ent()), V(Spec())), V(Spec())), Ma.Let(Ready(), Ma.And(V(Ready()), Ma.Sub(Ma.Shift(Sh.Bin.shl{}, K(1), Pick(Ma.Lt(V(Ent()), K(8)), V(Ent()), K(8))), K(1))),
    Ma.Let(Watch(), None32(), Ma.Let(Phase(), K(0), When(V(Ent()), Ma.Let(Watch(), Sh.Exp.at{1, Root(Ma.Sub(V(Ent()), K(1)))},
      When(Ma.Eq(V(Ent()), V(Fc())), Ma.Let(Phase(), M(Last(1)), Ma.End())))))))))))))

# Top, once at the end of this turn: most changes are the last thing that a turn has to do with the entries
def Tops() -> Sh.Code:
  Ma.Let(Again(), K(1), Ma.End())

def Top.late() -> Sh.Code:
  When(V(Again()), Ma.Let(Again(), K(0), Top()))

# nobody needs the result of the entry i any more
def Drop(+i: Sh.Exp) -> Sh.Code:
  When(Ma.And(Ma.Ne(Entry.phase(i), K(3)), Ma.And(Ma.Ne(Entry.rec(i), K(0)), Ma.Eq(Entry.done(i), K(0)))), Rec.put(Entry.rec(i), Ma.Add(K(9), Later()), K(1), Ma.End()))

def Pop() -> Sh.Code:
  Seq(When(V(Phase()), Drop(Ma.Sub(V(Ent()), K(1)))), Ma.Let(Ent(), Ma.Sub(V(Ent()), K(1)), Tops()))

# drop the offered entries from the number n on, but not that of the lane's own work
def Drops(n: Sh.Exp) -> Sh.Code:
  Ma.Let(T2(), n, Each(~(i => When(Ma.And(Ma.Ge(K(i), V(T2())), Ma.Lt(K(i), V(Fc()))), Drop(K(i)))), Entries(), 0))

# go to G, in GL and GH, with the value KL, KH
def Deliver() -> Sh.Code:
  Ma.Let(T2(), Ma.Shl(V(Ma.Fp()), 1),
    Ma.Put(0, V(T2()), V(KL()), Ma.Put(0, Ma.Add(V(T2()), K(1)), V(KH()),
      Ma.Put(0, Ma.Add(V(T2()), K(2)), V(GL()), Ma.Put(0, Ma.Add(V(T2()), K(3)), V(GH()),
        Ma.Let(Ma.Next(), Ma.Add(Sh.Exp.at{1, Ma.Shr(V(GL()), 2)}, K(1)), Ma.Let(Ma.Many.var(), K(0), Ma.Let(Taken(), K(1), Ma.End()))))))))

# go to G with the result of the last entry
def Deliver.last() -> Sh.Code:
  Ma.Let(T(), M(Last(0)), Ma.Let(KL(), Rec(V(T()), K(4)), Ma.Let(KH(), Rec(V(T()), K(5)), Seq(Pop(), Deliver()))))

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
  When(Ma.And(Ma.And(Flags(V(KL())), K(1)), Ma.And(Ma.Ne(V(KL()), V(Watch())), Ma.And(Ma.And(V(On()), Ma.Lt(K(Mode.off()), V(Mode()))), Ma.And(Ma.Lt(V(Ent()), K(Entries.most())), Choice())))),
    Root.put(V(Ent()), V(KL()), V(KH()), Ma.Let(Ent(), Ma.Add(V(Ent()), K(1)), Tops())))

def Mode.put(+m: U32, c: Sh.Code) -> Sh.Code:
  Ma.Let(Mode(), K(m), Hold(K(At.mode()), K(m), c))

# The forks that are there
# ------------------------
#
# The lane machine may come when a program runs already, in the module of ./impl.bend, which notes no fork. The largest ones are on the stack then. So at its
# first jump the first lane walks down the stack, and then has the entries that it would have, had it seen them come. It walks twice, as the number of the
# last fork says which entry each one is. 4 frames are a turn. When the dispatch ends before that, there are no entries: a stack may be longer than all turns

# begin at the frame of this jump, which comes again after the walk
def Learn() -> Sh.Code:
  Ma.Let(Late.var(), K(0), Ma.Let(CL(), V(KL()), Ma.Let(CH(), V(KH()), Ma.Let(KF(), K(0), Ma.Let(J(), K(0), Ma.Let(Ent(), K(0),
    Ma.Let(Stage(), K(12), Ma.Let(Ma.Next(), V(Ma.Pc()), Ma.Let(Ma.Many.var(), K(0), Ma.Let(Taken(), K(1), Ma.End()))))))))))

# whether there is a frame at CL
def Learn.is_more() -> Sh.Exp:
  Ma.And(IsFrame(V(CH())), Ma.Ne(V(CL()), K(Bottom.bytes())))

# KF: how many forks there are; the second time, J is 1, and KF says how many there are below this frame
def Learn.step() -> Sh.Code:
  When(Learn.is_more(), Seq(When(Ma.And(Flags(V(CL())), K(1)), Sh.Code.if{V(J()),
      Ma.Let(KF(), Ma.Sub(V(KF()), K(1)), When(Ma.Lt(V(KF()), K(Entries.most())), Root.put(V(KF()), V(CL()), V(CH()), Ma.Let(Ent(), Ma.Add(V(Ent()), K(1)), Ma.End())))),
      Ma.Let(KF(), Ma.Add(V(KF()), K(1)), Ma.End()), Ma.End()}),
    Ma.Let(T2(), Ma.Add(Ma.Shr(V(CL()), 2), K(2)), Ma.Let(CL(), Sh.Exp.at{1, V(T2())}, Ma.Let(CH(), Sh.Exp.at{1, Ma.Add(V(T2()), K(1))}, Ma.End())))))

def Learn.end(n: Sh.Exp) -> Sh.Code:
  Ma.Let(Ent(), n, Ma.Let(Stage(), K(0), Mode.put(Mode.none(), Top())))

def Learn.pass() -> Sh.Code:
  Seq(Each(~(_ => Learn.step()), 4n, 0),
    Sh.Code.if{Learn.is_more(), Sh.Code.if{V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(V(Ma.Left()), K(1)), Ma.End()), Learn.end(K(0)), Ma.End()},
      Sh.Code.if{Ma.And(Ma.Eq(V(J()), K(0)), Ma.Ne(V(KF()), K(0))), Ma.Let(J(), K(1), Ma.Let(CL(), V(KL()), Ma.Let(CH(), V(KH()), Ma.End()))), Learn.end(V(Ent())), Ma.End()}, Ma.End()})

# whether the first lane is to make pieces
def Bare() -> Sh.Exp:
  Ma.And(Ma.And(Ma.Eq(V(Me()), K(0)), Ma.Eq(V(Mode()), K(Mode.none()))), Ma.And(V(On()), Ma.Lt(K(1), Width())))

# leave out an entry that cannot be offered: it has no record
def Skip() -> Sh.Code:
  When(Ma.And(Ma.Lt(V(Fc()), V(Ripe())), Ma.Lt(V(Fc()), K(8))), When(Ma.Eq(Entry.rec(V(Fc())), K(0)), Ma.Let(Fc(), Ma.Add(V(Fc()), K(1)), Ma.End())))

# where the old space may end before all of it, or its young part, moves (the registers to and full): l, h are the two halves. The collector may have put them past 2^32
def Ends.put(+l: Sh.Exp, +h: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Put(0, K(22), l, Ma.Put(0, K(23), h, Ma.Put(0, K(26), l, Ma.Put(0, K(27), h, c))))

# the old space starts at this place
def Freeze(end: Sh.Exp) -> Sh.Code:
  Ma.Let(T(), end, Ma.Put(0, K(Reg.old()), V(T()), Ma.Put(0, K(Reg.slide()), V(T()), Ma.Put(0, K(20), V(T()), Ma.Put(0, K(24), V(T()), Ma.Let(T(), Ma.Add(V(T()), K(U32.shln(Slack(), 3n))), Ends.put(V(T()), Ma.Lt(V(T()), K(U32.shln(Slack(), 3n))), Ma.End())))))))

# the bytes of a nursery of this lane
def Nursery.bytes() -> Sh.Exp:
  Pick(V(Me()), K(U32.shln(Helper.nursery(), 3n)), Ma.Shift(Sh.Bin.shr{}, K(U32.shln(Nursery(), 3n)), M(K(At.class()))))

# the nursery that starts at the address a, and is empty
def Nursery.put(a: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Let(U0(), a, Ma.Put(0, K(Reg.start()), V(U0()), Ma.Put(0, K(16), V(U0()), Ma.Let(U0(), Ma.Add(V(U0()), Nursery.bytes()),
    Ma.Put(0, K(Reg.lim()), Ma.Sub(V(U0()), K(512)), Ma.Put(0, K(18), Ma.Sub(V(U0()), K(512)), c))))))

# whether the memory has room for another nursery at the end of the old space, and for a copy of what it will hold. For the first lane a stop must have its memory after that too:
# At.need says how much, as the dispatch began, and the old space may have grown since
def Nursery.fits() -> Sh.Exp:
  Pick(V(Me()), Ma.Lt(Ma.Shl(Nursery.bytes(), 1), Ma.Sub(Reg(28), Reg(24))),
    Ma.And(Ma.Lt(Ma.Add(M(K(At.need())), Ma.Shr(Nursery.bytes(), 15)), Reg(Pages.all())), Ma.Lt(Ma.Add(Ma.Shr(Reg(24), 16), Ma.Shr(Nursery.bytes(), 15)), Reg(Pages.all()))))

# whether from the address a on the nursery has less than a quarter of its room. a may be past its end, in the 512 bytes of the spare words. The memory may end near 2^32, so
# nothing is added to a
def Cramped(a: Sh.Exp) -> Sh.Exp:
  Ma.Lt(Ma.Sub(Ma.Add(Reg(Reg.lim()), K(512)), a), Ma.Add(Ma.Shr(Nursery.bytes(), 2), K(512)))

# the empty nursery has little room left, as cells that the lane showed are in it: take a new one at the end of the old space
def Nursery.next() -> Sh.Code:
  When(Ma.And(Cramped(Reg(Reg.start())), Nursery.fits()),
    Ma.Let(U0(), Ma.Add(Reg(24), Nursery.bytes()),
      Ma.Put(0, K(Reg.start()), Reg(24), Ma.Put(0, K(16), Reg(24), Ma.Put(0, K(Reg.lim()), Ma.Sub(V(U0()), K(512)), Ma.Put(0, K(18), Ma.Sub(V(U0()), K(512)),
        Seq(When(Ma.Lt(Reg(28), V(U0())), Ma.Put(0, K(Pages.used()), Ma.Shr(Ma.Add(V(U0()), K(65535)), 16), Ma.Put(0, K(28), Ma.Shl(Reg(Pages.used()), 16), Ma.End()))), Freeze(V(U0())))))))))

# whether a lane that shows its cells now still has room for more, in this nursery or in another one. Else it would collect again and
# again. A helper then says that its piece is full, and the first lane asks the host for more at the end of the dispatch
def Roomy() -> Sh.Exp:
  Ma.Join(Ma.Eq(Cramped(Pick(Ma.Eq(Reg(18), Reg(Reg.lim())), Reg(16), Reg(Reg.start()))), K(0)), Nursery.fits())

def Short() -> Sh.Code:
  Sh.Code.if{V(Me()), Hold(K(At.full()), K(1), Ma.End()), Sh.Code.if{Ma.Eq(M(K(At.short())), K(3)), Hold(K(At.full()), K(1), Ma.End()), When(Ma.Eq(M(K(At.short())), K(0)), Hold(K(At.short()), K(1), Ma.End())), Ma.End()}, Ma.End()}

# show all cells that there are, at a jump: none of them moves or changes until a stop. The nursery starts behind them. Cells past the old
# space, where a function had asked for much room, become a part of it
# the flags of a new record are 0: whoever reads its other words has seen a flag
def Record.flags() -> Sh.Code:
  +a = Reg(16)
  Rec.put(a, K(2), K(0), Rec.put(a, K(3), K(0), Rec.put(a, K(6), K(0), Rec.put(a, K(7), K(0), Rec.put(a, K(9), K(0), Rec.put(a, K(10), K(0), Ma.End()))))))

# the record of the entry i. After a stop, its frame may be one whose call beside runs already: then it gets none
def Record(+i: U32) -> Sh.Code:
  When(Ma.And(Ma.Ge(K(i), V(Ripe())), Ma.Lt(K(i), V(Ent()))), Ma.Let(U0(), Root(K(i)), Hold(K(U32.add(64, U32.shln(i, 1n))), K(0), Hold(K(U32.add(65, U32.shln(i, 1n))), K(4),
    When(Ma.And(Flags(Sh.Exp.at{1, V(U0())}), K(1)), Hold(K(U32.add(64, U32.shln(i, 1n))), Reg(16), Hold(K(U32.add(65, U32.shln(i, 1n))), K(0),
      Seq(Record.flags(),
        Rec.put(Reg(16), K(0), Sh.Exp.at{1, V(U0())}, Rec.put(Reg(16), K(1), Sh.Exp.at{1, Ma.Add(V(U0()), K(1))}, Ma.Put(0, K(16), Ma.Add(Reg(16), K(48)), Ma.End())))))))))))

def Show() -> Sh.Code:
  Seq(When(Ma.Ne(Reg(18), Reg(Reg.lim())), Ma.Put(0, K(24), Reg(16), Ma.Put(0, K(16), Reg(Reg.start()), Ma.Put(0, K(18), Reg(Reg.lim()), Ma.End())))),
    Ma.Put(0, K(Reg.start()), Reg(16), Seq(Freeze(Reg(24)), Seq(Nursery.next(), When(Cramped(Reg(Reg.start())), Short())))))

# a step of the walk down from the top frame to the one below F: the last frame with the flag 2 that it sees is the G
# of F. A frame above the end was made by F or by the call beside, whose own frames are above G
def Below() -> Sh.Code:
  When(V(T()), Sh.Code.if{Ma.Eq(V(CL()), V(Stop())), Ma.Let(T(), K(0), Ma.Let(Came(), K(1), Ma.End())),
    Seq(When(Ma.And(Flags(V(CL())), K(2)), Ma.Let(GL(), V(CL()), Ma.Let(GH(), V(CH()), Ma.End()))),
      Ma.Let(T2(), Ma.Add(Ma.Shr(V(CL()), 2), K(2)), Ma.Let(CL(), Sh.Exp.at{1, V(T2())}, Ma.Let(CH(), Sh.Exp.at{1, Ma.Add(V(T2()), K(1))}, Ma.Let(T(), IsFrame(V(CH())), Ma.End()))))), Ma.End()})

# this lane leaves: the record of the last entry says so from the next dispatch on. When the result comes in this one, the lane still takes it.
# What it writes for that has 192 bytes, and past the end of the nursery there are 512
# The first lane forgets that its memory is short: the host gives no memory in the dispatch in which it leaves
def Leave() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.Add(Reg(18), K(320)), Reg(16)), GiveUp(), Hold(Last(1), K(5), Root.put(Ma.Sub(V(Ent()), K(1)), V(GL()), V(GH()), Ma.Let(U0(), Reg(16),
    Rec.put(V(U0()), K(0), Ma.Sub(V(Ent()), K(1)), Rec.put(V(U0()), K(2), V(GL()), Rec.put(V(U0()), K(3), V(GH()),
      Seq(Each(~(i => When(Ma.Lt(Ma.Add(K(i), K(1)), V(Ent())), Ma.Let(T(), Root(K(i)), Rec.put(V(U0()), K(U32.add(4, U32.shln(i, 2n))), Sh.Exp.at{1, V(T())}, Rec.put(V(U0()), K(U32.add(5, U32.shln(i, 2n))), Sh.Exp.at{1, Ma.Add(V(T()), K(1))},
          Rec.put(V(U0()), K(U32.add(6, U32.shln(i, 2n))), Entry.rec(K(i)), Rec.put(V(U0()), K(U32.add(7, U32.shln(i, 2n))), Entry.phase(K(i)), Ma.End()))))))), Entries(), 0),
        Rec.put(M(Last(0)), K(8), V(U0()), Rec.put(M(Last(0)), Ma.Add(K(6), Later()), K(1), Ma.Put(0, K(16), Ma.Add(V(U0()), K(192)),
          Seq(Show(), Hold(K(17), K(4), Hold(K(At.short()), K(0), Ma.Let(Join(), K(1), Ma.Let(Ma.Next(), V(Ma.Pc()), Ma.Let(Ma.Many.var(), K(0), Ma.Let(Taken(), K(1), Ma.Let(Ma.Run(), K(0), Ma.End())))))))))))))))))), Ma.End()}

# The first lane parks its place
# ------------------------------
#
# All that it has there is in cells that are shown, so nothing moves until the next stop, and it comes back before one. At
# At.park are the words of its two frames, then 16 words of its entries, the 16 of their frames, and 8 registers.

def Park.frames() -> Sh.Exp:
  Ma.Shl(V(Ma.Two()), 1)

def Park.bytes() -> Sh.Exp:
  Ma.Add(Ma.Shl(V(Ma.Two()), 3), K(192))

# the word i after the frames
def Park.at(i: U32) -> Sh.Exp:
  Ma.Add(Ma.Add(Ma.Shr(M(K(At.park())), 2), Park.frames()), K(i))

def Park.regs(~f: U32 -> U32 -> Sh.Code) -> Sh.Code:
  Seq(f(32, Ent()), Seq(f(33, Fc()), Seq(f(34, Ripe()), Seq(f(35, Ready()), Seq(f(36, Ma.Fp()), Seq(f(37, Ma.Alt()), Seq(f(38, Ma.Acc()), f(39, Ma.Pc()))))))))

def Park() -> Sh.Code:
  Hold(Last(1), K(5), Hold(K(At.wait()), M(Last(0)), Hold(K(At.idle()), K(0), Hold(K(At.park()), Reg(16),
    Seq(Each(~(i => Ma.Put(1, Park.at(i), M(K(U32.add(64, i))), Ma.Put(1, Park.at(U32.add(16, i)), Sh.Exp.at{1, Ma.Add(Root(K(0)), K(i))}, Ma.End()))), 16n, 0),
      Seq(Park.regs(~(i => v => Ma.Put(1, Park.at(i), V(v), Ma.End()))),
        Ma.Put(0, K(16), Ma.Add(Reg(16), Park.bytes()), Seq(Show(), Ma.Let(Aside(), M(K(At.park())), Ma.Let(Ent(), K(0), Ma.Let(Join(), K(0), Ma.Let(Stage(), K(10), Ma.Let(CH(), K(0),
          Ma.Let(Ma.Next(), V(Ma.Pc()), Ma.Let(Ma.Many.var(), K(0), Ma.Let(Taken(), K(1), Tops()))))))))))))))))

# a lane begins, or the first lane is back at its place: all that it showed stays, and all else in its memory is garbage. The work before may have
# ended at any turn, also in the middle of a collection. So its registers start again, and nothing of a cell is still to copy
def Clean() -> Sh.Code:
  Ma.Put(0, K(16), Reg(Reg.start()), Ma.Put(0, K(18), Reg(Reg.lim()), Hold(K(At.follow()), K(0), Hold(K(At.copy()), K(0), Freeze(Reg(Reg.old()))))))

# the words i from CH on, in the parked place and in the frames
def Park.word(i: U32) -> Sh.Exp:
  Ma.Add(Ma.Add(Ma.Shr(M(K(At.park())), 2), V(CH())), K(i))

def Park.local(i: U32) -> Sh.Exp:
  Ma.Add(Ma.Add(Ma.Shl(Ma.Deep(K(1)), 1), V(CH())), K(i))

# 8 words of the frames in a pass, from CH on: to the parked place, or back from it
def Park.pass() -> Sh.Code:
  Seq(Each(~(i => When(Ma.Lt(Ma.Add(V(CH()), K(i)), Park.frames()), Sh.Code.if{Ma.Eq(V(Stage()), K(10)), Ma.Put(1, Park.word(i), Sh.Exp.at{0, Park.local(i)}, Ma.End()),
      Ma.Put(0, Park.local(i), Sh.Exp.at{1, Park.word(i)}, Ma.End()), Ma.End()})), 8n, 0),
    Ma.Let(CH(), Ma.Add(V(CH()), K(8)), When(Ma.Ge(V(CH()), Park.frames()), Sh.Code.if{Ma.Eq(V(Stage()), K(10)), Ma.Let(Stage(), K(0), Hold(K(17), K(0), Ma.Let(Ma.Run(), K(0), Ma.End()))),
      Ma.Let(Stage(), K(0), Seq(Each(~(i => Hold(K(U32.add(64, i)), Sh.Exp.at{1, Park.at(i)}, Ma.Put(1, Ma.Add(Root(K(0)), K(i)), Sh.Exp.at{1, Park.at(U32.add(16, i))}, Ma.End()))), 16n, 0),
        Seq(Park.regs(~(i => v => Ma.Let(v, Sh.Exp.at{1, Park.at(i)}, Ma.End()))), Hold(K(At.park()), K(0), Hold(K(17), K(0), Ma.Let(Aside(), K(0), Ma.Let(Ma.Sp(), K(1), Ma.Let(Join(), K(1), Seq(Clean(), Top()))))))))), Ma.End()})))

# the first lane, with no work, away from its place: whether it goes back
def Park.look() -> Sh.Code:
  +there = Rec(M(K(At.wait())), Ma.Add(K(2), V(Bank())))
  Hold(K(At.idle()), Ma.Add(M(K(At.idle())), K(1)), Ma.Let(T(), Ma.Join(V(Wish()), Ma.Lt(K(Patience()), M(K(At.idle())))), When(Ma.Join(there, V(T())),
    Hold(K(At.solo()), Ma.And(Ma.Eq(there, K(0)), Ma.Ne(V(T()), K(0))), Ma.Let(Stage(), K(11), Ma.Let(CH(), K(0), Ma.Let(Ma.Run(), K(1), Ma.End())))))))

# the call beside starts under KL. It is the own work of the lane, or another lane has it
def Beside() -> Sh.Code:
  Ma.Let(Join(), K(0), Ma.Let(GL(), K(0), Ma.Let(Came(), K(0), Ma.Let(CL(), V(KL()), Ma.Let(CH(), V(KH()), Ma.Let(T(), K(1),
    Ma.Let(Stop(), Sh.Exp.at{1, Ma.Add(Ma.Shr(Sh.Exp.at{1, Root(Ma.Sub(V(Ent()), K(1)))}, 2), K(2))}, Seq(Below(), Seq(Below(), Seq(Below(), Seq(Below(), Seq(Below(),
    Sh.Code.if{Ma.And(V(Came()), Ma.Ne(V(GL()), K(0))),
      Sh.Code.if{Ma.Eq(V(Phase()), K(3)), Root.put(Ma.Sub(V(Ent()), K(1)), V(GL()), V(GH()), Ma.Let(Watch(), V(GL()), Ma.End())),
        Ma.Let(J(), Rec(M(Last(0)), Ma.Add(K(2), V(Bank()))), Sh.Code.if{Ma.Join(Entry.done(Ma.Sub(V(Ent()), K(1))), Ma.Eq(V(J()), K(2))), Deliver.last(),
          Sh.Code.if{Ma.Eq(V(J()), K(3)), Pop(), Sh.Code.if{Lent(), Leave(), Root.put(Ma.Sub(V(Ent()), K(1)), V(GL()), V(GH()),
            Sh.Code.if{Ma.And(Ma.And(Ma.And(Ma.Eq(M(K(At.solo())), K(0)), Ma.Ne(V(Ma.Left()), K(0))), Ma.Eq(V(Wish()), K(0))), Ma.And(Ma.Eq(V(Flat()), K(0)), Ma.And(Ma.Eq(Reg(18), Reg(Reg.lim())), Ma.Lt(Ma.Add(Reg(16), Park.bytes()), Reg(18))))), Park(),
              Hold(K(At.solo()), K(0), Hold(Last(1), K(2), Ma.Let(Spec(), V(Ent()), Tops()))), Ma.End()}), Ma.End()}, Ma.End()}, Ma.End()}), Ma.End()},
      Sh.Code.if{Ma.Eq(V(Phase()), K(3)), GiveUp(), Pop(), Ma.End()}, Ma.End()}))))))))))))

# a jump that goes on with the frame KL
def Under() -> Sh.Code:
  Sh.Code.if{V(Join()), Beside(), Note(), Ma.End()}

# go on in the function at f, whose words are there, after a collection
def Collect(f: Sh.Exp, n: Sh.Exp) -> Sh.Code:
  Ma.Let(T2(), n, When(Ma.Lt(V(T2()), K(41)), Ma.Let(U0(), Ma.Shl(Ma.Add(V(Ma.Fp()), V(T2())), 1),
    Ma.Put(0, V(U0()), K(0), Ma.Put(0, Ma.Add(V(U0()), K(1)), K(0), Ma.Put(0, Ma.Add(V(U0()), K(2)), f, Ma.Put(0, Ma.Add(V(U0()), K(3)), K(1920),
      Ma.Let(Ma.Next(), Ma.Add(Sh.Exp.at{3, Ma.Add(Sh.Exp.at{3, K(1)}, Ma.Add(V(T2()), K(1)))}, K(1)), Ma.End()))))))))

# say of the own work that it has a result (2), or never will have one (3), and do nothing then
def Say(+x: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Rec.put(M(K(At.own())), Ma.Add(K(2), Later()), x, Hold(K(At.echo()), Ma.Add(M(K(At.own())), Ma.Shl(Ma.Add(K(2), V(Bank())), 2)), Hold(K(U32.add(At.echo(), 1)), x, Hold(K(17), K(0), c))))

# go on in place of the lane that left the own work of this one
def Adopt() -> Sh.Code:
  Ma.Let(U0(), Rec(M(K(At.own())), K(8)), Ma.Let(GL(), Rec(V(U0()), K(2)), Ma.Let(GH(), Rec(V(U0()), K(3)), Ma.Let(Ent(), Rec(V(U0()), K(0)), Ma.Let(CL(), V(U0()),
    Seq(Each(~(i => When(Ma.Lt(K(i), V(Ent())), Root.put(K(i), Rec(V(CL()), K(U32.add(4, U32.shln(i, 2n)))), Rec(V(CL()), K(U32.add(5, U32.shln(i, 2n)))),
        Hold(K(U32.add(64, U32.shln(i, 1n))), Rec(V(CL()), K(U32.add(6, U32.shln(i, 2n)))), Hold(K(U32.add(65, U32.shln(i, 1n))), Rec(V(CL()), K(U32.add(7, U32.shln(i, 2n)))), Ma.End()))))), Entries(), 0),
      Hold(K(At.own()), M(K(64)), Ma.Let(Fc(), V(Ent()), Ma.Let(Ripe(), V(Ent()), Ma.Let(Ready(), K(0), Seq(Tops(), Deliver())))))))))))

# the own work has its value: it goes to its record, unless the lane that offered has left. The bank of the dispatch after the next one gets it too
def Finish() -> Sh.Code:
  Ma.Let(U0(), Ma.Shl(V(Ma.Alt()), 1), Ma.Let(KL(), Sh.Exp.at{0, V(U0())}, Ma.Let(KH(), Sh.Exp.at{0, Ma.Add(V(U0()), K(1))},
    Sh.Code.if{Rec(M(K(At.own())), Ma.Add(K(6), V(Bank()))), Adopt(),
      Rec.put(M(K(At.own())), K(4), V(KL()), Rec.put(M(K(At.own())), K(5), V(KH()), Say(K(2), Ma.Let(Ent(), K(0), Ma.Let(Taken(), K(1), Ma.Let(Ma.Run(), K(0), Seq(Show(), Tops()))))))), Ma.End()})))

# a return to the frame KL
def Back() -> Sh.Code:
  Seq(When(V(Join()), Ma.Let(Join(), K(0), Sh.Code.if{Ma.Eq(V(Phase()), K(3)), GiveUp(), Seq(Pop(), Top.late()), Ma.End()})),
    When(Ma.Eq(V(KL()), V(Watch())),
      Sh.Code.if{Ma.Eq(V(Phase()), K(1)), Ma.Let(Join(), K(1), Ma.End()), Sh.Code.if{Ma.Eq(V(Phase()), K(3)), Finish(), Pop(), Ma.End()}, Ma.End()}))

# the first entry whose call this lane runs, though the child has its result: go on after it
def Late() -> Sh.Code:
  Ma.Let(Late.var(), K(0), Ma.Let(KF(), K(8), Seq(Each(~(i => When(Ma.And(Ma.Eq(V(KF()), K(8)), Ma.And(Ma.Lt(K(i), V(Fc())), Ma.And(Ma.Eq(M(Entry(i, 1)), K(2)), Entry.done(K(i))))), Ma.Let(KF(), K(i), Ma.End()))), Entries(), 0),
    When(Ma.Lt(V(KF()), K(8)), Ma.Let(Ent(), Ma.Add(V(KF()), K(1)), Ma.Let(Join(), K(0),
      Ma.Let(T2(), Root(V(KF())), Ma.Let(GL(), Sh.Exp.at{1, V(T2())}, Ma.Let(GH(), Sh.Exp.at{1, Ma.Add(V(T2()), K(1))}, Deliver.last())))))))))

# whether to get ready to offer: the lane has no arrays, no entry is ripe, one is there since the dispatch began, so it is not a small
# one, a child is free, and the dispatch ends soon
def Soon() -> Sh.Exp:
  Ma.And(Ma.And(Ma.Eq(V(Fc()), V(Ripe())), Ma.Lt(V(Fc()), V(Aged()))), Ma.And(Ma.Join(Ma.And(Ma.Ne(V(Allowed()), K(0)), Ma.Eq(V(Spec()), K(0))), Bare()), Ma.And(Ma.Eq(V(Flat()), K(0)), Ma.Lt(V(Ma.Left()), K(Soon.turns())))))

# Pieces
# ------

# the pages for the pieces, for a copy of all that is before them, for the next nursery of the first lane, and for what it does next
def Pieces.need() -> Sh.Exp:
  Ma.Add(Ma.Add(Ma.Sub(Ma.Shl(M(K(At.base())), 1), K(U32.shrn(Old.bytes(), 16n))), Ma.Shift(Sh.Bin.shr{}, K(U32.add(Spare.pages(), U32.shrn(Nursery(), 13n))), M(K(At.class())))), Ma.Mul(M(K(At.many())), V(Piece())))

# the pieces are there: the first lane goes on behind them, with a new nursery
def Pieces.start() -> Sh.Code:
  Nursery.put(Ma.Shl(Ma.Add(M(K(At.base())), Ma.Mul(M(K(At.many())), V(Piece()))), 16), Seq(When(Ma.Lt(Reg(28), V(U0())), Ma.Put(0, K(Pages.used()), Ma.Shr(Ma.Add(V(U0()), K(65535)), 16), Ma.Put(0, K(28), Ma.Shl(Reg(Pages.used()), 16), Ma.End()))),
    Seq(Freeze(V(U0())), Hold(K(At.full()), K(0), Hold(K(At.short()), K(0), Hold(K(At.need()), Pieces.need(), Mode.put(Mode.many(), Ma.Let(Allowed(), K(1), Tops()))))))))

# the size of the pieces
def Class.put(e: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Hold(K(At.class()), e, Ma.Let(Piece(), Ma.Shift(Sh.Bin.shr{}, K(Helper.pages()), M(K(At.class()))), c))

def Pieces.fit() -> Sh.Exp:
  Ma.Ge(Reg(Pages.all()), Pieces.need())

def Pieces.ask() -> Sh.Code:
  Mode.put(Mode.asked(), Ma.Put(0, K(3), K(1), Ma.Put(0, K(4), Ma.Sub(Pieces.need(), Reg(Pages.all())), Ma.Stop(K(4)))))

# the most pieces for the lanes of this dispatch that the host may allow. The number of the epoch must not come round, so there are none near its end: a turn
# has at most three more stops then
def Pieces.most() -> Sh.Exp:
  Ma.Or0(Ma.Lt(M(K(At.epoch())), K(4294967288)), Ma.And(Ma.Sub(Width(), K(1)), Ma.Shift(Sh.Bin.shr{}, K(U32.sub(Lanes(), 1)), M(K(At.less())))))

# what the host said: it is asked again only after it has refused, for smaller pieces, then for fewer
def Pieces.answer() -> Sh.Code:
  Ma.Put(0, K(Pages.all()), Sh.Exp.at{0, K(4)}, Mode.put(Mode.none(),
    When(Ma.Eq(Pieces.fit(), K(0)), Seq(Sh.Code.if{Ma.Lt(M(K(At.class())), K(3)), Class.put(Ma.Add(M(K(At.class())), K(1)), Ma.End()),
        Hold(K(At.many()), Ma.Shr(M(K(At.many())), 1), Hold(K(At.less()), Ma.Sub(K(6), Sh.Exp.ones{M(K(At.many()))}), Ma.End())), Ma.End()},
      Sh.Code.if{M(K(At.many())), When(Ma.Eq(Pieces.fit(), K(0)), Pieces.ask()), Mode.put(Mode.off(), Ma.End()), Ma.End()}))))

# get ready to offer the first call, in the function at f, whose words are there. This collection is one that one lane would not make. So
# there has to be memory for it, and for the pieces after it, before it begins: a refusal then changes nothing
def Pieces.want(+f: Sh.Exp) -> Sh.Code:
  Hold(K(At.many()), Pieces.most(), When(M(K(At.many())),
    Hold(K(At.base()), Ma.Shr(Ma.Add(Pick(Ma.Lt(Reg(24), Reg(16)), Ma.Shr(Reg(16), 3), Ma.Add(Ma.Shr(Reg(24), 3), Ma.Shr(Ma.Sub(Reg(16), Reg(Reg.start())), 3))), K(16383)), 13),
      Sh.Code.if{Pieces.fit(), Collect(f, Sh.Exp.at{3, f}), Pieces.ask(), Ma.End()})))

# a lane has collected, and is about to go on with a call, whose words are at the end of its old space: make pieces, when there is memory for them. The
# first time in a turn, keep that as the checkpoint
def Pieces.make() -> Sh.Code:
  Hold(K(At.many()), Pieces.most(), Hold(K(At.base()), Ma.Shr(Ma.Add(Reg(24), K(65535)), 16), When(Ma.And(Ma.Ne(M(K(At.many())), K(0)), Pieces.fit()),
    Hold(K(At.live()), Ma.Sub(Reg(24), Reg(Reg.old())), Sh.Code.if{M(K(At.ground())), Hold(K(At.hole()), Nursery.bytes(), Ma.End()),
      Hold(K(At.back()), Sh.Exp.at{0, Ma.Shl(Ma.Add(V(Ma.Fp()), Ma.Add(V(Ma.PD()), K(6))), 1)}, Hold(K(U32.add(At.back(), 1)), Ma.X(),
        Hold(K(U32.add(At.back(), 2)), Reg(20), Hold(K(U32.add(At.back(), 3)), Reg(22), Hold(K(U32.add(At.back(), 4)), Reg(24), Hold(K(U32.add(At.back(), 5)), Reg(26),
          Hold(K(At.hole()), K(0), Hold(K(At.ground()), Ma.Shl(M(K(At.base())), 16), Ma.Let(Early.var(), K(1), Ma.End()))))))))), Pieces.start()}))))

# The stop
# --------

# all other lanes forget what they do, from the next dispatch on, and this lane ends its part of this one. The host counts it
def Epoch.next(c: Sh.Code) -> Sh.Code:
  Hold(K(At.epoch()), Ma.Add(M(K(At.epoch())), K(1)), Bump(Host.stops(), K(1), Ma.Let(Ma.Run(), K(0), c)))

# this lane has no offers and no work
def Forget() -> Sh.Code:
  Ma.Let(Fc(), K(0), Ma.Let(Ripe(), K(0), Ma.Let(Aged(), K(0), Ma.Let(Spec(), K(0), Ma.Let(Late.var(), K(0), Ma.Let(Join(), K(0),
    Ma.Let(Ready(), K(0), Hold(K(At.echo()), K(0), Hold(K(At.used()), K(0), Hold(K(U32.add(At.used(), 1)), K(0), Hold(K(At.away.now()), K(0), Ma.End())))))))))))

# what the other lanes have used of their pieces, in pages; and whether one is full. What a lane said before it was away may be too little, so
# then it is all
def Used.pages() -> Sh.Exp:
  Pick(M(K(At.away.now())), Ma.Mul(M(K(At.many())), V(Piece())), M(K(At.used())))

def Used.full() -> Sh.Exp:
  M(K(U32.add(At.used(), 1)))

# how many bytes from a on to the end of the nursery
def Rest.from(+a: Sh.Exp) -> Sh.Exp:
  Ma.Or0(Ma.Lt(a, Reg(Reg.lim())), Ma.Sub(Reg(Reg.lim()), a))

# how many bytes at the end of the nursery hold no cell. In a room the nursery is empty
def Nursery.rest() -> Sh.Exp:
  Rest.from(Pick(Ma.Eq(Reg(18), Reg(Reg.lim())), Reg(16), Reg(Reg.start())))

# whether a stop leaves the checkpoint where it is
def Grounded() -> Sh.Exp:
  Ma.And(Ma.Ne(M(K(At.ground())), K(0)), Ma.Ne(M(K(At.last())), K(1)))

# where the memory starts that a stop collects: behind the checkpoint, or that of one lane
def Ground() -> Sh.Exp:
  Pick(Grounded(), M(K(At.ground())), K(Start.bytes()))

# how many bytes from there on hold no cell: what the others have not used, the nursery before the pieces, the rest of this one, and at the end of a turn the
# first nursery, which is before the checkpoint
def Gaps() -> Sh.Exp:
  Ma.Add(Ma.Add(Ma.Or0(Ma.Eq(V(Mode()), K(Mode.many())), Ma.Shl(Ma.Sub(Ma.Mul(M(K(At.many())), V(Piece())), Used.pages()), 16)), M(K(At.hole()))), Nursery.rest())

# whether there is memory for a copy of all, with the cells before the checkpoint
def Last.fits() -> Sh.Exp:
  Ma.Lt(Ma.Add(Ma.Shr(Reg(24), 16), Ma.Shr(Ma.Sub(Reg(24), Ma.Add(Gaps(), K(Old.bytes()))), 16)), Ma.Sub(Reg(Pages.all()), K(2)))

# stop the other lanes, and collect all behind the checkpoint, then go on in the function at f, whose words are there. The entries stay, but none is
# offered. At the end of a turn nobody needs the checkpoint after that, and the state is that of one lane again. When there is little memory, that takes two
# collections: one behind the checkpoint, where little is in use then, and one of all that is left
def Halt(+f: Sh.Exp) -> Sh.Code:
  Seq(When(Ma.And(Ma.Eq(V(Wish()), K(2)), Ma.Ne(M(K(At.ground())), K(0))), Sh.Code.if{Ma.Join(M(K(At.last())), Last.fits()), Hold(K(At.last()), K(1), Hold(K(At.hole()), Ma.Add(M(K(At.hole())), K(U32.sub(Old.bytes(), Start.bytes()))), Ma.End())), Hold(K(At.last()), K(2), Ma.End()), Ma.End()}),
    Ma.Put(0, K(Reg.gaps()), Ma.Shr(Gaps(), 3), Epoch.next(Mode.put(Mode.stop(), Ma.Let(Allowed(), K(0), Ma.Let(Wish(), K(0),
      Ma.Put(0, K(Reg.slide()), Pick(Grounded(), Ma.Add(M(K(At.ground())), Nursery.bytes()), K(Old.bytes())),
        Ma.Put(0, K(Reg.old()), Ground(), Ma.Put(0, K(20), Ground(), Ends.put(K(0), K(0),
          Seq(Forget(), Seq(Tops(), Collect(f, Sh.Exp.at{3, f})))))))))))))

# whether the arrays, when there are any, start again: no word of them is 0 but the one with the size of their memory
def Arrays.clear() -> Sh.Code:
  When(V(Flat()), Ma.Let(Flat(), K(0), Each(~(i => When(Ma.Ne(K(U32.shrn(i, 1n)), K(1)), Ma.Put(2, K(i), K(0), Ma.End()))), 14n, 0)))

# go back to the checkpoint, with one lane until the end of the turn, and no wish for more memory. It has the low halves of to and full: past 2^32 they are too small then, and the old space moves earlier
def Back.go() -> Sh.Code:
  Hold(K(At.short()), K(0), Hold(K(At.last()), K(0), Hold(K(At.park()), K(0), Hold(K(At.solo()), K(0), Hold(K(17), K(0), Ma.Let(Aside(), K(0), Epoch.next(Mode.put(Mode.off(), Ma.Let(Allowed(), K(0), Ma.Let(Wish(), K(0), Ma.Let(Ent(), K(0),
    Ma.Put(0, K(Reg.start()), K(Start.bytes()), Ma.Put(0, K(Reg.lim()), K(Lim.bytes()), Ma.Put(0, K(16), K(Start.bytes()), Ma.Put(0, K(18), K(Lim.bytes()), Hold(K(At.ground()), K(0), Hold(K(At.hole()), K(0), Ma.Let(Early.var(), K(0), Ma.Put(0, K(Reg.slide()), K(Old.bytes()), Ma.Put(0, K(Reg.old()), K(Old.bytes()), Ma.Put(0, K(Reg.gaps()), K(0),
      Ma.Put(0, K(20), M(K(U32.add(At.back(), 2))), Ends.put(K(0), K(0), Ma.Put(0, K(22), M(K(U32.add(At.back(), 3))), Ma.Put(0, K(24), M(K(U32.add(At.back(), 4))), Ma.Put(0, K(26), M(K(U32.add(At.back(), 5))),
        Seq(Forget(), Seq(Tops(), Seq(Arrays.clear(),
          Ma.Let(Ma.Sp(), K(1), Ma.Let(Ma.Fp(), Ma.Deep(K(1)), Ma.Let(Ma.Alt(), Ma.Add(V(Ma.Fp()), Ma.Shr(V(Ma.Two()), 1)), Ma.Let(Ma.Acc(), None32(),
            Ma.Let(U0(), Ma.Shl(V(Ma.Fp()), 1), Ma.Let(T(), M(K(U32.add(At.back(), 1))),
              Ma.Put(0, V(U0()), M(K(At.back())), Ma.Put(0, Ma.Add(V(U0()), K(1)), K(0), Ma.Put(0, Ma.Add(V(U0()), K(2)), V(T()), Ma.Put(0, Ma.Add(V(U0()), K(3)), K(1920),
                Ma.Let(Ma.Next(), Ma.Add(Sh.Exp.at{3, Ma.Add(Sh.Exp.at{3, K(1)}, Ma.Add(Sh.Exp.at{3, V(T())}, K(42)))}, K(1)), Ma.End()))))))))))))))))))))))))))))))))))))))))

# the nursery after a collection, when shown cells left little of it: another one. A lane that gets none would collect again and again. So a
# helper gives up, and its piece is full, and the first lane asks for more memory. With arrays the old space must not move: a sweep reads it from its start on
def Settle() -> Sh.Code:
  When(Ma.And(Ma.And(V(On()), Ma.Eq(V(Flat()), K(0))), Ma.And(Ma.Eq(Reg(18), Reg(Reg.lim())), Cramped(Reg(Reg.start())))),
    Sh.Code.if{Nursery.fits(), Nursery.next(), Seq(Short(), When(V(Me()), GiveUp())), Ma.End()})

# a lane has collected, and goes on with the entries that the collection has kept
def Collected() -> Sh.Code:
  Ma.Let(Ent(), Sh.Exp.at{1, Ma.Sub(Ma.Shr(Reg(Reg.base()), 2), K(1920))}, Seq(When(Ma.Ne(V(Mode()), K(Mode.stop())), Sh.Code.if{V(Me()), Hold(K(At.count()), Ma.Add(M(K(At.count())), K(1)), Ma.End()), Bump(Host.own(), K(1), Ma.End()), Ma.End()}),
    Seq(When(Ma.Eq(V(Mode()), K(Mode.stop())), Ma.Put(0, K(Reg.start()), Ground(), Ma.Put(0, K(16), Ground(), Ma.Put(0, K(18), Ma.Sub(Reg(Reg.old()), K(512)), Ma.Put(0, K(Reg.lim()), Ma.Sub(Reg(Reg.old()), K(512)), Hold(K(At.hole()), K(0), Hold(K(At.full()), K(0), Mode.put(Mode.none(), Sh.Code.if{Ma.Eq(M(K(At.last())), K(1)), Hold(K(At.last()), K(0), Hold(K(At.ground()), K(0), Ma.Let(Early.var(), K(0), Ma.End()))), When(M(K(At.last())), Ma.Let(Wish(), K(2), Ma.Let(Goes(), K(1), Ma.End()))), Ma.End()})))))))),
      Seq(When(Ma.And(Ma.And(Ma.Lt(V(Ripe()), V(Ent())), Bare()), Ma.And(Ma.Eq(V(Flat()), K(0)), Ma.Eq(Reg(18), Reg(Reg.lim())))), Pieces.make()), Seq(Settle(), Tops())))))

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
        Seq(When(Ma.And(is_goto, Ma.And(V(On()), Ma.Eq(V(KL()), K(Bottom.bytes())))), When(Ma.Eq(Sh.Exp.at{1, K(U32.shrn(Bottom.bytes(), 2n))}, Ma.X()), Seq(When(Ma.Eq(V(Mode()), K(Mode.off())), Mode.put(Mode.none(), Ma.End())), When(Ma.Ne(M(K(At.ground())), K(0)), Ma.Let(Wish(), K(2), Ma.Let(Ent(), K(0), Ma.Let(Join(), K(0), Tops()))))))),
          Seq(When(IsFrame(V(KH())), Sh.Code.if{Ma.And(Ma.Shr(V(Late.var()), 1), Ma.Ne(V(Ma.Left()), K(0))), Learn(), Sh.Code.if{Ma.And(is_goto, Ma.Eq(Sh.Exp.at{1, Ma.Shr(V(KL()), 2)}, Ma.X())), Back(), Under(), Ma.End()}, Ma.End()}),
          When(Ma.And(V(Goes()), Ma.Lt(Changed(), Ma.And(V(Late.var()), K(1)))), Late()))), Ma.End()}))))

# whether to stop the other lanes now. A lane that is in F, before the call beside, soon is not
def Due() -> Sh.Exp:
  Ma.And(Ma.Eq(V(Aside()), K(0)), Ma.Join(Ma.Eq(V(Wish()), K(2)), Ma.And(V(Wish()), Ma.And(Ma.Eq(V(Join()), K(0)), Ma.Lt(V(Ma.Left()), K(Soon.turns()))))))

# the three operations that go on in another function with one value or two, when forks may have to do with them. This
# code is after the switch, so that it is there once
def Jumps() -> Sh.Code:
  Ma.Let(Taken(), K(0), Ma.Let(Goes(), K(0), Seq(When(Safe(), Before()),
    Seq(When(Ma.Eq(Changed(), K(0)), Seq(
      Sh.Code.if{Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}),
        Sh.Code.if{Ma.Eq(Ma.And(V(Ma.Code()), K(127)), K(Ma.Op.number(Ma.Op.jump_one{}))), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}, Ma.End()},
      When(V(Goes()), Sh.Code.if{Due(), Halt(V(KF())), When(Soon(), Sh.Code.if{Bare(), Pieces.want(V(KF())), Sh.Code.if{Roomy(), Seq(Each(~(i => Record(i)), Entries(), 0), Seq(Show(), Ma.Let(Ripe(), V(Ent()), Tops()))), Short(), Ma.End()}, Ma.End()}), Ma.End()}))), Ma.Let(Goes(), K(0), Ma.End())))))

# a helper writes only cells of its own
def Mine(c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.And(Ma.Ne(V(Me()), K(0)), Ma.Ge(Ma.Sub(Ma.X(), V(Lo())), Ma.Shl(V(Piece()), 16))), GiveUp(), c, Ma.End()}

def Alone(c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Lent(), GiveUp(), c, Ma.End()}

# the words of the arrays that a collection reads are 0 for a helper, which has no arrays. The first lane, away from its place, reads the words of its own program, and writes none. No collection reads the word 1, the size of
# their memory: that comes before a request for more of it, and a lane that does the work of an offer gives up there. Else the first lane would count pages that its program never gets
def Arrays(+c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.And(Ma.Ne(Lent(), K(0)), Ma.And(Ma.Lt(Ma.X(), K(64)), Ma.Ne(Ma.X(), K(8)))), Sh.Code.if{V(Me()), Ma.Both(K(0), K(0)), c, Ma.End()}, Alone(c), Ma.End()}

# a helper gets no more pages than it has. The first lane goes back to its checkpoint in place of an end without memory
def Asked(+c: Sh.Code) -> Sh.Code:
  Sh.Code.if{V(Me()), Sh.Code.if{Ma.Eq(V(Ma.PD()), K(4)), Ma.Put(0, K(4), K(0), Ma.Put(0, K(5), K(0), Ma.End())), GiveUp(), Ma.End()},
    Sh.Code.if{Ma.And(Ma.Eq(V(Ma.PD()), K(5)), Ma.Ne(M(K(At.ground())), K(0))), Back.go(), Seq(When(Ma.Eq(V(Ma.PD()), K(4)), Hold(K(At.asks()), Ma.X(), Ma.End())), c), Ma.End()}, Ma.End()}

# the work of a helper that ends in another way than with its value has no result
def Return(+c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.And(Safe(), Ma.Ne(Lent(), K(0))), Hold(K(At.full()), Ma.Ne(V(Me()), K(0)), GiveUp()), c, Ma.End()}

# one of these three operations, which goes on with the frame l, h: at once when it has nothing to do with forks, as is
# most often so, else Jumps does it. also: when else this operation has to do with them
def Marked(o: Ma.Op, l: Sh.Exp, h: Sh.Exp, also: Sh.Exp) -> Sh.Code:
  Ma.Let(Goes(), Ma.Join(also, Ma.Join(V(Join()), Ma.Join(V(Late.var()), Ma.Join(Due(), Soon())))),
    Seq(When(Ma.And(IsFrame(h), Ma.Eq(V(Goes()), K(0))), Ma.Let(Goes(), Ma.And(Flags(l), K(1)), Ma.End())),
      When(Ma.Eq(V(Goes()), K(0)), Ma.Op.code(o))))

# The collector in bulk
# ---------------------
#
# The code of Rt.scan and Rt.slide starts with an instruction that only goes on with the next one, and that has a mark
# (../Build/group.bend). Here it does the work of the function, more than one word in a turn, and comes back to itself until there is
# no more. It leaves each word of the memory and each register as the function does, whose own code then finds nothing to do.

def Bulk.at(a: Sh.Exp) -> Sh.Exp:
  Sh.Exp.at{1, Ma.Shr(a, 2)}

def Bulk.high(a: Sh.Exp) -> Sh.Exp:
  Sh.Exp.at{1, Ma.Add(Ma.Shr(a, 2), K(1))}

def Bulk.put(+a: Sh.Exp, l: Sh.Exp, h: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Put(1, Ma.Shr(a, 2), l, Ma.Put(1, Ma.Add(Ma.Shr(a, 2), K(1)), h, c))

# the local i, an address
def Bulk.local(i: U32) -> Sh.Exp:
  Ma.Shl(Ma.Add(V(Ma.Fp()), K(i)), 1)

# whether the word GL, GH points to a cell from the address l on and before h
def Bulk.within(l: Sh.Exp, h: Sh.Exp) -> Sh.Exp:
  Ma.And(Ma.Ne(Ma.And(V(GH()), K(32)), K(0)), Ma.And(Ma.Ge(V(GL()), l), Ma.Lt(V(GL()), h)))

# move the word at KL down to KF
def Slide.step() -> Sh.Code:
  When(Ma.Lt(V(KL()), Reg(24)), Ma.Let(GL(), Bulk.at(V(KL())), Ma.Let(GH(), Bulk.high(V(KL())),
    Ma.Let(GL(), Ma.Sub(V(GL()), Ma.Or0(Bulk.within(Reg(22), Reg(24)), Ma.Sub(V(KL()), V(KF())))),
      Bulk.put(V(KF()), V(GL()), V(GH()), Ma.Let(KL(), Ma.Add(V(KL()), K(8)), Ma.Let(KF(), Ma.Add(V(KF()), K(8)), Ma.End())))))))

def Slide.bulk() -> Sh.Code:
  Ma.Let(KL(), Sh.Exp.at{0, Bulk.local(0)}, Ma.Let(KF(), Sh.Exp.at{0, Bulk.local(1)}, Seq(Each(~(_ => Slide.step()), 8n, 0),
    Ma.Put(0, Bulk.local(0), V(KL()), Ma.Put(0, Bulk.local(1), V(KF()), Ma.Let(Ma.Next(), Pick(Ma.Lt(V(KL()), Reg(24)), V(Ma.Pc()), V(Ma.Next())), Ma.End()))))))

# T: whether KL is the address of a word whose cell is to move. Else go on to the next one
def Scan.find() -> Sh.Code:
  When(Ma.And(Ma.Eq(V(T()), K(0)), Ma.Lt(V(KL()), Reg(24))), Ma.Let(GL(), Bulk.at(V(KL())), Ma.Let(GH(), Bulk.high(V(KL())),
    Ma.Let(T(), Bulk.within(Reg(20), Reg(22)), When(Ma.Eq(V(T()), K(0)), Ma.Let(KL(), Ma.Add(V(KL()), K(8)), Ma.End()))))))

# the word i of the cell at GL, which has T2 words, to the one at U0
def Scan.word(+i: U32) -> Sh.Code:
  When(Ma.Lt(K(i), V(T2())), Bulk.put(Ma.Add(V(U0()), K(U32.shln(i, 3n))), Bulk.at(Ma.Add(V(GL()), K(U32.shln(i, 3n)))), Bulk.high(Ma.Add(V(GL()), K(U32.shln(i, 3n)))), Ma.End()))

# move the cell that the word at KL points to, or find where it is. T: whether the old space is longer now
def Scan.move() -> Sh.Code:
  Ma.Let(CL(), Bulk.at(V(GL())), Ma.Let(CH(), Bulk.high(V(GL())),
    Sh.Code.if{Ma.Eq(Ma.Shr(V(CH()), 7), K(Wo.Kind.fwd())), Ma.Let(T(), K(0), Ma.Put(1, Ma.Shr(V(KL()), 2), V(CL()), Ma.End())),
      Ma.Let(U0(), Reg(24), Ma.Let(T2(), Ma.And(V(GH()), K(15)), Ma.Let(T2(), Pick(V(T2()), V(T2()), Ma.Shr(V(CH()), 13)),
        Seq(Each(~(i => Scan.word(i)), 8n, 0), Bulk.put(V(GL()), V(U0()), K(Wo.High(Wo.Kind.fwd(), 0)),
          Ma.Put(1, Ma.Shr(V(KL()), 2), V(U0()), Ma.Put(0, K(24), Ma.Add(V(U0()), Ma.Shl(V(T2()), 3)),
            When(Ma.Lt(K(8), V(T2())), Hold(K(At.copy()), Ma.Sub(V(T2()), K(8)), Hold(K(U32.add(At.copy(), 1)), Ma.Add(V(GL()), K(64)), Hold(K(U32.add(At.copy(), 2)), Ma.Add(V(U0()), K(64)), Ma.End()))))))))))), Ma.End()}))

# the rest of a cell of more than 8 words
def Scan.rest() -> Sh.Code:
  Ma.Let(T2(), M(K(At.copy())), Ma.Let(GL(), M(K(U32.add(At.copy(), 1))), Ma.Let(U0(), M(K(U32.add(At.copy(), 2))), Seq(Each(~(i => Scan.word(i)), 8n, 0),
    Hold(K(At.copy()), Ma.Or0(Ma.Lt(K(8), V(T2())), Ma.Sub(V(T2()), K(8))), Hold(K(U32.add(At.copy(), 1)), Ma.Add(V(GL()), K(64)), Hold(K(U32.add(At.copy(), 2)), Ma.Add(V(U0()), K(64)), Ma.End())))))))

# the last word of the old space, after a cell moved there, else the word of the local 0. The function does the last one first too
def Scan.bulk() -> Sh.Code:
  Ma.Let(Ma.Next(), V(Ma.Pc()), Sh.Code.if{M(K(At.copy())), Scan.rest(),
    Ma.Let(T(), K(0), Sh.Code.if{M(K(At.follow())),
      Ma.Let(KL(), Ma.Sub(Reg(24), K(8)), Seq(Scan.find(), Seq(When(V(T()), Scan.move()), Hold(K(At.follow()), V(T()), Ma.End())))),
      Ma.Let(KL(), Sh.Exp.at{0, Bulk.local(0)}, Seq(Each(~(_ => Scan.find()), 4n, 0), Sh.Code.if{V(T()),
        Ma.Put(0, Bulk.local(0), Ma.Add(V(KL()), K(8)), Seq(Scan.move(), Hold(K(At.follow()), V(T()), Ma.End()))),
        Ma.Put(0, Bulk.local(0), V(KL()), When(Ma.Ge(V(KL()), Reg(24)), Ma.Let(Ma.Next(), Ma.Add(V(Ma.Pc()), K(4)), Ma.End()))), Ma.End()})), Ma.End()}), Ma.End()})

# go on in the function for many lanes, which has the same words, if this lane does
def Go.early() -> Sh.Code:
  When(V(Early.var()), Ma.Let(Ma.Next(), Ma.Add(Sh.Exp.at{3, Ma.Add(V(Ma.Pc()), K(4))}, K(1)), Ma.End()))

def Bulk() -> Sh.Code:
  Sh.Code.if{Ma.Eq(V(Ma.PA()), K(1)), Slide.bulk(), Sh.Code.if{Ma.Eq(V(Ma.PA()), K(2)), Scan.bulk(), Go.early(), Ma.End()}, Ma.End()}

# a new frame. A fork is noted at once, as the first call under it may push many frames before it jumps under this one. A lane that is in F
# on its way to the call beside does not note what it pushes there
def Pushed() -> Sh.Code:
  When(Ma.And(Ma.And(Safe(), Ma.Eq(V(Join()), K(0))), Ma.And(Flags(V(Ma.RL())), K(1))), Ma.Let(KL(), V(Ma.RL()), Ma.Let(KH(), V(Ma.RH()), Note())))

def Group.op(o: Ma.Op) -> Sh.Code:
  match o:
    case Ma.Op.jump_one{}:
      Marked(Ma.Op.jump_one{}, Ma.X(), Ma.XH(), K(0))
    case Ma.Op.jump_two{}:
      Marked(Ma.Op.jump_two{}, Ma.Y(), Ma.YH(), K(0))
    case Ma.Op.goto_one{}:
      Marked(Ma.Op.goto_one{}, Ma.Y(), Ma.YH(), Ma.Join(Ma.Eq(Ma.XH(), K(1920)), Ma.Join(Ma.Eq(Ma.Y(), V(Watch())), Ma.Eq(Ma.Y(), K(Bottom.bytes())))))
    case Ma.Op.new{}:
      Seq(Ma.Op.code(Ma.Op.new{}), When(IsFrame(Ma.YH()), Pushed()))
    case Ma.Op.go{}:
      Seq(Ma.Op.code(Ma.Op.go{}), When(Ma.And(Ma.Shr(V(Ma.Code()), 7), V(On())), Bulk()))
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
            Seq(When(Ma.Join(V(Goes()), V(Again())), Seq(When(V(Goes()), Jumps()), Top.late())), Ma.Tested(Ma.Let(Ma.Pc(), V(Ma.Next()), Sh.Code.if{V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(V(Ma.Left()), K(1)), Ma.End()), Ma.Let(Ma.Run(), K(0), Ma.End()), Ma.End()})))})))))))))))))

# Dispatches
# ----------

# where the word w of the board of the lane i is, in the bank that this dispatch reads
def Board(i: Sh.Exp, w: Sh.Exp) -> Sh.Exp:
  First(Ma.Add(Ma.Mul(i, Pitch()), Ma.Add(Ma.Add(Ma.Mul(V(Bank()), K(5)), K(109)), w)))

def Board.sum() -> Sh.Code:
  Ma.Let(T2(), Ma.Add(V(T2()), Ma.And(Ma.Shr(V(T()), 5), K(2047))), Ma.Let(U0(), Ma.Join(V(U0()), Ma.And(Ma.Shr(V(T()), 1), K(1))), Ma.End()))

# the bit b of T, as that of the lane i of these 8 in the variable v
def Board.bit(+v: U32, b: U32, i: U32, c: Sh.Code) -> Sh.Code:
  Ma.Let(v, Ma.Join(V(v), Ma.Shl(Ma.And(Ma.Shr(V(T()), b), K(1)), i)), c)

# read the board of the lane CH + i
def Board.see(+i: U32) -> Sh.Code:
  When(Ma.Lt(Ma.Add(V(CH()), K(i)), V(J())), Ma.Let(T(), Board(Ma.Add(V(CH()), K(i)), K(0)), When(Ma.Eq(Ma.Shr(V(T()), 16), Ma.And(M(K(At.epoch())), K(65535))),
    Board.bit(Eight(0), 0, i, Board.bit(Eight(1), 2, i, Board.bit(Eight(2), 3, i, Board.bit(Eight(3), 4, i, Board.sum())))))))

# the bits of these 8 lanes in their place in the words l and h
def Board.join(+l: U32, +h: U32, +e: U32, c: Sh.Code) -> Sh.Code:
  +x = Ma.Shift(Sh.Bin.shl{}, V(e), V(CH()))
  +low = Ma.Lt(V(CH()), K(32))
  Ma.Let(l, Ma.Join(V(l), Ma.Or0(low, x)), Ma.Let(h, Ma.Join(V(h), Pick(low, K(0), x)), c))

# read the board, for a lane that is free or has an offer, and for the first one. J: how many lanes count: those that are in this dispatch and were
# in the last one. The first lane also adds up the pages
def Board.begin() -> Sh.Code:
  Ma.Let(J(), First(Ma.Add(K(At.width()), V(Bank()))), Ma.Let(J(), Pick(Ma.Lt(Width(), V(J())), Width(), V(J())), Ma.Let(T2(), K(0), Ma.Let(U0(), K(0), Ma.Let(Stage(), K(1),
    Ma.Let(FL(), K(0), Ma.Let(FH(), K(0), Ma.Let(OL(), K(0), Ma.Let(OH(), K(0), Ma.Let(PL(), K(0), Ma.Let(PH(), K(0), Ma.Let(QL(), K(0), Ma.Let(QH(), K(0), Ma.End())))))))))))))

def Board.pass() -> Sh.Code:
  Ma.Let(CH(), Ma.Shl(Ma.Sub(V(Stage()), K(1)), 3), Ma.Let(Eight(0), K(0), Ma.Let(Eight(1), K(0), Ma.Let(Eight(2), K(0), Ma.Let(Eight(3), K(0),
    Seq(Each(~(i => Board.see(i)), 8n, 0), Board.join(FL(), FH(), Eight(0), Board.join(OL(), OH(), Eight(1), Board.join(PL(), PH(), Eight(2), Board.join(QL(), QH(), Eight(3),
      Ma.Let(Stage(), Pick(Ma.Lt(Ma.Add(V(CH()), K(8)), V(J())), Ma.Add(V(Stage()), K(1)), K(9)), Ma.End())))))))))))

# how many of the bits l, h there are; and those before the one of this lane
def Bits.count(l: Sh.Exp, h: Sh.Exp) -> Sh.Exp:
  Ma.Add(Sh.Exp.ones{l}, Sh.Exp.ones{h})

def Bits.before(+l: Sh.Exp, +h: Sh.Exp) -> Sh.Exp:
  +low = Ma.Sub(Bit(V(Me())), K(1))
  Pick(Ma.Lt(V(Me()), K(32)), Sh.Exp.ones{Ma.And(l, low)}, Ma.Add(Sh.Exp.ones{l}, Sh.Exp.ones{Ma.And(h, low)}))

def Bits.mine(l: Sh.Exp, h: Sh.Exp) -> Sh.Exp:
  Ma.And(Ma.Shift(Sh.Bin.shr{}, Pick(Ma.Lt(V(Me()), K(32)), l, h), V(Me())), K(1))

def Offers.of(+m: Sh.Exp, a: Sh.Exp, b: Sh.Exp, c: Sh.Exp) -> Sh.Exp:
  Ma.Add(Sh.Exp.ones{Ma.And(a, m)}, Ma.Add(Ma.Shl(Sh.Exp.ones{Ma.And(b, m)}, 1), Ma.Shl(Sh.Exp.ones{Ma.And(c, m)}, 2)))

# how many offers the lanes of the bits m have, of those whose counts are in the three words
def Offers(m: Sh.Exp, a: Sh.Exp, b: Sh.Exp, c: Sh.Exp) -> Sh.Exp:
  Offers.of(m, a, b, c)

def Offers.all() -> Sh.Exp:
  Ma.Add(Offers(None32(), V(OL()), V(PL()), V(QL())), Offers(None32(), V(OH()), V(PH()), V(QH())))

# those of the lanes before this one
def Offers.before() -> Sh.Exp:
  +low = Ma.Sub(Bit(V(Me())), K(1))
  Pick(Ma.Lt(V(Me()), K(32)), Offers(low, V(OL()), V(PL()), V(QL())), Ma.Add(Offers(None32(), V(OL()), V(PL()), V(QL())), Offers(low, V(OH()), V(PH()), V(QH()))))

# J: the lane with the offer T2 of all, and T2: which one of its offers; the counts of the lanes from J on are in GL, GH and CL. A step for the
# lower n lanes
def Bits.step(+n: U32) -> Sh.Code:
  Ma.Let(KL(), Offers(K(U32.sub(U32.shln(1, U32.to_nat(n)), 1)), V(GL()), V(GH()), V(CL())), When(Ma.Ge(V(T2()), V(KL())),
    Ma.Let(T2(), Ma.Sub(V(T2()), V(KL())), Ma.Let(GL(), Ma.Shr(V(GL()), n), Ma.Let(GH(), Ma.Shr(V(GH()), n), Ma.Let(CL(), Ma.Shr(V(CL()), n), Ma.Let(J(), Ma.Add(V(J()), K(n)), Ma.End())))))))

def Bits.find() -> Sh.Code:
  Ma.Let(J(), K(0), Ma.Let(GL(), V(OL()), Ma.Let(GH(), V(PL()), Ma.Let(CL(), V(QL()), Ma.Let(KL(), Offers(None32(), V(GL()), V(GH()), V(CL())),
    Seq(When(Ma.Ge(V(T2()), V(KL())), Ma.Let(T2(), Ma.Sub(V(T2()), V(KL())), Ma.Let(GL(), V(OH()), Ma.Let(GH(), V(PH()), Ma.Let(CL(), V(QH()), Ma.Let(J(), K(32), Ma.End())))))),
      Seq(Bits.step(16), Seq(Bits.step(8), Seq(Bits.step(4), Seq(Bits.step(2), Bits.step(1))))))))))) 

# those offers of this lane that others take in this dispatch: as many as there are free lanes for, past the offers before them
def Given() -> Sh.Code:
  Ma.Let(T2(), Ma.And(Ma.Shr(Board(V(Me()), K(0)), 2), K(7)), When(Ma.And(Ma.Ne(V(T2()), K(0)), Ma.Eq(Ma.Shr(Board(V(Me()), K(0)), 16), Ma.And(M(K(At.epoch())), K(65535)))),
    When(Ma.Lt(V(Me()), V(J())), Ma.Let(KL(), Offers.before(), Ma.Let(KH(), Bits.count(V(FL()), V(FH())), Ma.Let(KL(), Ma.Or0(Ma.Lt(V(KL()), V(KH())), Ma.Sub(V(KH()), V(KL()))),
      Ma.Let(KL(), Pick(Ma.Lt(V(KL()), V(T2())), V(KL()), V(T2())), Each(~(i => When(Ma.Lt(K(i), V(KL())), Hold(Ma.Add(K(65), Ma.Shl(V(Fc()), 1)), K(1), Ma.Let(Fc(), Ma.Add(V(Fc()), K(1)), Ma.End())))), 4n, 0))))))))

# whether the entry i has a result now
def Heard(+i: U32) -> Sh.Code:
  When(Ma.And(Ma.Lt(K(i), V(Fc())), Ma.And(Ma.Ne(Entry.rec(K(i)), K(0)), Ma.Ne(Entry.phase(K(i)), K(3)))),
    When(Ma.Eq(Rec(Entry.rec(K(i)), Ma.Add(K(2), V(Bank()))), K(2)), Ma.Let(Ready(), Ma.Join(V(Ready()), K(U32.shln(1, U32.to_nat(i)))), Ma.End())))

# a call that this lane runs has its result
def Lates() -> Sh.Code:
  Each(~(i => When(Ma.And(Ma.Lt(K(i), V(Fc())), Ma.And(Ma.Eq(M(Entry(i, 1)), K(2)), Entry.done(K(i)))), Ma.Let(Late.var(), K(1), Ma.End()))), Entries(), 0)

def Word.put(w: U32, e: Sh.Exp, c: Sh.Code) -> Sh.Code:
  Ma.Put(0, K(w), e, c)

# whether this lane has used its piece in this epoch
def Made() -> Sh.Exp:
  Ma.Eq(M(K(At.made())), Ma.Add(M(K(At.epoch())), K(1)))

# the memory of a helper that starts for the first time in this epoch. The memory of a new piece was used before, so the word that says how
# many frames are watched and the one that says how many words a collection may not keep get their high halves here
def Fresh() -> Sh.Code:
  Seq(When(Ma.Eq(Made(), K(0)), Hold(K(At.made()), Ma.Add(M(K(At.epoch())), K(1)), Ma.Put(0, K(Reg.start()), Ma.Add(V(Lo()), K(Start.bytes())), Ma.Put(0, K(Reg.base()), Ma.Add(V(Lo()), K(Start.bytes())), Ma.Put(1, Ma.Sub(Ma.Shr(Ma.Add(V(Lo()), K(Start.bytes())), 2), K(1919)), K(0), Ma.Put(1, Ma.Sub(Ma.Shr(Ma.Add(V(Lo()), K(Start.bytes())), 2), K(1)), K(0), Ma.Put(0, K(Reg.old()), Ma.Add(V(Lo()), K(Helper.old())), Ma.Put(0, K(Reg.lim()), Ma.Add(V(Lo()), K(U32.sub(Helper.old(), 512))), Ma.End())))))))),
    Ma.Put(0, K(28), Ma.Add(V(Lo()), Ma.Shl(V(Piece()), 16)), Ma.End()))

# enter the frame of the record T, with a hole
def Enter() -> Sh.Code:
  Ma.Let(GL(), Rec(V(T()), K(0)), Ma.Let(GH(), Rec(V(T()), K(1)), Hold(K(At.own()), V(T()),
      Seq(Seq(When(V(Me()), Fresh()), Clean()), Hold(K(17), K(1), Ma.Let(Ent(), K(1), Ma.Let(Fc(), K(1), Ma.Let(Ripe(), K(1), Ma.Let(Ready(), K(0), Hold(K(64), M(K(At.own())), Hold(K(65), K(3), Root.put(K(0), V(GL()), V(GH()), Ma.Let(Ma.Sp(), K(1), Ma.Let(Join(), K(1),
        Ma.Let(Ma.Fp(), Ma.Deep(K(1)), Ma.Let(Ma.Alt(), Ma.Add(V(Ma.Fp()), Ma.Shr(V(Ma.Two()), 1)),
          Ma.Let(T2(), Ma.Shl(V(Ma.Fp()), 1), Ma.Put(0, V(T2()), K(0), Ma.Put(0, Ma.Add(V(T2()), K(1)), K(Wo.High(Wo.Kind.opq(), 0)), Ma.Put(0, Ma.Add(V(T2()), K(2)), V(GL()), Ma.Put(0, Ma.Add(V(T2()), K(3)), V(GH()),
            Ma.Let(Ma.Pc(), Ma.Add(Sh.Exp.at{1, Ma.Shr(V(GL()), 2)}, K(1)), Ma.Let(Ma.Acc(), None32(), Ma.End())))))))))))))))))))))))

# whether this lane was in the last dispatch
def Was.here() -> Sh.Exp:
  Ma.Join(Ma.Eq(V(Me()), K(0)), Ma.Lt(V(Me()), First(Ma.Add(K(At.width()), V(Bank())))))

# a lane that is about to leave: when the result is there now, it goes on, from the same jump. Else it is free, and what it said is in the other bank too. A lane
# that was away waits until it has seen both banks, and until whoever has its work reads the bank that it wrote
def Leave.end() -> Sh.Code:
  Ma.Let(T(), M(Last(0)), Sh.Code.if{Rec(V(T()), Ma.Add(K(2), V(Bank()))), Hold(K(17), K(1), Ma.End()),
    When(Ma.And(Was.here(), Rec(V(T()), Ma.Add(K(6), V(Bank())))), Rec.put(V(T()), Ma.Add(K(6), Later()), K(1), Hold(K(17), K(0), Ma.Let(Ent(), K(0), Ma.Let(Fc(), K(0), Ma.Let(Ripe(), K(0), Ma.Let(Join(), K(0), Ma.End()))))))), Ma.End()})

# Work that does not count any more ends like work that failed: at the end of this dispatch. So the first lane looks for its own place in the next one
# the offers that others take; then, for a lane that does the work of offers, one that it takes, whether it leaves, and whether its work counts
def Work.start() -> Sh.Code:
  Seq(When(Ma.And(Board(V(Me()), K(0)), K(29)), Seq(Given(), When(Ma.And(Ma.Ne(Lent(), K(0)), Bits.mine(V(FL()), V(FH()))), Ma.Let(T2(), Bits.before(V(FL()), V(FH())), When(Ma.Lt(V(T2()), Offers.all()),
      Seq(Bits.find(), Ma.Let(T(), Board(V(J()), Ma.Add(V(T2()), K(1))), Enter()))))))),
    When(Lent(), Seq(When(Ma.Eq(M(K(17)), K(4)), Leave.end()),
      Seq(When(Ma.Eq(M(K(17)), K(1)), When(Rec(M(K(At.own())), Ma.Add(K(9), V(Bank()))), Hold(K(17), K(5), Ma.Let(Fail(), K(1), Ma.End())))),
        Ma.Let(Ma.Run(), Ma.Eq(M(K(17)), K(1)), When(Ma.And(Ma.And(Ma.Ne(V(Aside()), K(0)), Ma.Eq(V(Fail()), K(0))), Ma.Join(Ma.Eq(V(Ma.Run()), K(0)), V(Wish()))), Park.look()))))))

# a new epoch: all that this lane did is no more
def Epoch.see() -> Sh.Code:
  Ma.Let(T(), First(Ma.Add(K(At.epochs()), V(Bank()))), When(Ma.Ne(V(T()), M(K(At.epoch()))),
    Hold(K(At.epoch()), V(T()), Hold(K(At.follow()), K(0), Hold(K(At.copy()), K(0), Hold(K(At.full()), K(0), Ma.Let(Ent(), K(0), Seq(Forget(), Hold(K(17), K(0), Ma.End())))))))))

# how many bytes there are behind the pieces, up to the end of the old space
def Behind() -> Sh.Exp:
  Ma.Sub(Reg(24), Ma.Shl(Ma.Add(M(K(At.base())), Ma.Mul(M(K(At.many())), V(Piece()))), 16))

# the pages that a stop needs: all up to the end of the old space, and a copy of what is in use behind the checkpoint, as far as the first lane knows. When the memory has
# little more than that, it asks for more, and after a refusal it stops the others while a copy still has room
def Early() -> Sh.Code:
  Hold(K(At.need()), Ma.Add(Ma.Shr(Reg(24), 16), Ma.Add(M(K(At.used())), Ma.Add(K(Margin.pages()), Ma.Shr(Ma.Sub(Ma.Add(Behind(), Ma.Shl(M(K(At.base())), 16)),
      Ma.Add(Ma.Add(M(K(At.ground())), M(K(At.hole()))), Nursery.rest())), 16)))),
    When(Ma.Ge(M(K(At.need())), Reg(Pages.all())), Sh.Code.if{Ma.Eq(M(K(At.short())), K(3)), Ma.Let(Wish(), K(1), Ma.End()), Short(), Ma.End()}))

# how much memory the lanes filled since the pieces came, and how much there was then, in bytes; with much more of it, a stop helps, and with
# a full piece, or with more lanes than pieces, when it is not little: else lanes that come and go make one stop after the other. What a lane that is
# away has filled does not count here: when that is too little, the stop gets no memory, and the turn goes back to the checkpoint
def Wishes() -> Sh.Code:
  Ma.Let(T(), Ma.Add(Ma.Sub(Behind(), Nursery.bytes()), Ma.Shl(M(K(At.used())), 16)),
    Ma.Let(T2(), M(K(At.live())),
      Ma.Let(Wish(), Ma.Join(Ma.Lt(Ma.Add(Ma.Add(Ma.Shr(V(T2()), 1), K(U32.shrn(Stop.bytes(), 2n))), Ma.Shl(M(K(At.many())), 17)), Ma.Shr(V(T()), 2)),
        Ma.And(Ma.Join(Ma.Ne(Ma.Add(M(K(At.full())), Used.full()), K(0)), Ma.Lt(M(K(At.many())), Pieces.most())), Ma.Lt(Ma.Shr(V(T2()), 1), V(T())))), Early())))

# the first lane at the start of a dispatch. It offers, and shows its cells, only while there are pieces: the checkpoint has a nursery that starts where
# that of one lane does
def Owner.start() -> Sh.Code:
  Seq(When(M(K(At.asks())), Ma.Put(0, Ma.Add(K(30), Ma.Shl(M(K(At.asks())), 2)), Sh.Exp.at{0, K(4)}, Hold(K(At.asks()), K(0), Ma.End()))),
  Seq(When(Ma.Eq(V(Mode()), K(Mode.many())), Hold(K(At.used()), V(T2()), Hold(K(U32.add(At.used(), 1)), V(U0()), Hold(K(At.free()), Bits.count(V(FL()), V(FH())), When(Ma.Ge(M(K(At.many())), Width()), Hold(K(At.away.now()), K(1), Ma.End())))))),
    Seq(When(Ma.Eq(V(Mode()), K(Mode.asked())), Pieces.answer()),
    Seq(When(Ma.Eq(M(K(At.short())), K(2)), Sh.Code.if{Ma.Lt(Reg(Pages.all()), Sh.Exp.at{0, K(4)}), Ma.Put(0, K(Pages.all()), Sh.Exp.at{0, K(4)}, Hold(K(At.short()), K(0), Ma.End())), Hold(K(At.short()), K(3), Ma.End()), Ma.End()}),
    Sh.Code.if{Ma.Eq(V(Mode()), K(Mode.many())), Wishes(), Ma.Let(Allowed(), K(0), Ma.End()), Ma.End()}))))

# what this lane said of its work goes to the other bank too, in the first dispatch that does not read it: a lane that was away may wait one more. It gets no
# work before that, as only a lane that was in the last dispatch does
def Echo() -> Sh.Code:
  When(Ma.And(Ma.Ne(M(K(At.echo())), K(0)), Ma.Ne(Ma.And(Ma.Shr(M(K(At.echo())), 2), K(1)), V(Bank()))),
    Ma.Put(1, Ma.Shr(M(K(At.echo())), 2), M(K(U32.add(At.echo(), 1))), Hold(K(At.echo()), K(0), Ma.End())))

# what a lane reads first; then the board, when it needs that
def Group.start() -> Sh.Code:
  Seq(Ma.Machine.resume(V(Turns())), Ma.Let(Rel(), Ma.Add(K(128), Ma.Shl(V(Ma.Two()), 5)), When(V(On()), Ma.Let(Ma.Run(), K(1), Ma.Let(Stage(), K(9),
    Ma.Let(Ent(), M(K(20)), Ma.Let(Join(), M(K(21)), Ma.Let(Spec(), M(K(22)), Ma.Let(Ready(), M(K(At.ready())), Ma.Let(Fc(), M(K(44)), Ma.Let(Ripe(), M(K(45)), Ma.Let(Bank(), M(K(At.parity())), Ma.Let(Early.var(), Ma.Join(V(Me()), M(K(At.ground()))),
      Sh.Code.if{V(Me()), Ma.Let(Bank(), Ma.Xor(V(Bank()), First(Ma.Add(K(At.away()), Sh.Exp.ones{Ma.Sub(V(Pr.Peer.parent_bit()), K(1))}))),
          Seq(Epoch.see(), Ma.Let(Mode(), K(Mode.none()), Ma.Let(Piece(), Ma.Shift(Sh.Bin.shr{}, K(Helper.pages()), Ma.Shr(First(Ma.Add(K(At.pieces()), V(Bank()))), 24)), Ma.Let(T(), Ma.And(Board(V(Me()), K(0)), K(29)), Ma.End()))))),
        Ma.Let(Mode(), M(K(At.mode())), Ma.Let(Aside(), M(K(At.park())), Ma.Let(Piece(), Ma.Shift(Sh.Bin.shr{}, K(Helper.pages()), M(K(At.class()))), Ma.Let(T(), Ma.Eq(V(Mode()), K(Mode.many())), Ma.End())))),
        Seq(Echo(), When(V(T()), Board.begin()))})))))))))))))

# then what it does in this dispatch, by what it read
def Group.decide() -> Sh.Code:
  Ma.Let(Stage(), K(0), Ma.Let(Allowed(), First(Ma.Add(K(At.free.said()), V(Bank()))), Ma.Let(Aged(), V(Ent()), Seq(Each(~(i => Heard(i)), Entries(), 0), Seq(Sh.Code.if{V(Me()), Ma.Let(Lo(), Ma.Shl(Ma.Add(Ma.And(First(Ma.Add(K(At.pieces()), V(Bank()))), K(65535)), Ma.Mul(Ma.Sub(V(Me()), K(1)), V(Piece()))), 16), Ma.End()), Owner.start(), Ma.End()},
    Seq(Work.start(), When(Ma.And(Ma.Eq(V(Stage()), K(0)), Ma.And(V(Ma.Run()), Ma.Ne(Reg(Reg.start()), K(0)))), Seq(When(Ma.Eq(V(Me()), K(0)), Ma.Let(Flat(), Ma.Ne(Sh.Exp.at{2, K(0)}, K(0)), When(Ma.Eq(V(Mode()), K(Mode.new())), Ma.Let(Late.var(), K(2), Ma.End())))), Seq(Lates(), Top())))))))))

def Group.pass() -> Sh.Code:
  Sh.Code.if{V(Stage()), Sh.Code.if{Ma.Lt(V(Stage()), K(9)), Board.pass(), Sh.Code.if{Ma.Eq(V(Stage()), K(9)), Group.decide(), Sh.Code.if{Ma.Eq(V(Stage()), K(12)), Learn.pass(), Park.pass(), Ma.End()}, Ma.End()}, Ma.End()}, Group.turn(), Ma.End()}

# the board of this lane, for the next dispatch
def Report() -> Sh.Code:
  Seq(Skip(), Ma.Let(T(), Ma.Or0(Lent(), Ma.And(Ma.And(Ma.Eq(M(K(17)), K(0)), Ma.Join(Ma.Eq(V(Me()), K(0)), Ma.Eq(M(K(At.full())), K(0)))), Ma.Lt(V(Me()), Ma.Add(Ma.And(Ma.Shr(First(Ma.Add(K(At.pieces()), V(Bank()))), 16), K(255)), K(1))))),
    Ma.Let(T2(), Pick(Ma.Lt(V(Ripe()), K(8)), V(Ripe()), K(8)), Ma.Let(T2(), Ma.Or0(Ma.And(Ma.Lt(V(Fc()), V(T2())), Ma.Eq(V(Spec()), K(0))), Ma.Sub(V(T2()), V(Fc()))), Ma.Let(T2(), Pick(Ma.Lt(V(T2()), K(4)), V(T2()), K(4)), Seq(Each(~(i => When(Ma.And(Ma.Lt(K(i), V(T2())), Ma.Eq(Entry.rec(Ma.Add(V(Fc()), K(i))), K(0))), Ma.Let(T2(), K(i), Ma.End()))), 4n, 0),
      Ma.Let(U0(), Ma.Or0(V(Me()), Ma.Or0(Made(), Ma.Shr(Ma.Add(Ma.Sub(Reg(Reg.old()), V(Lo())), K(65535)), 16))), Ma.Let(J(), Ma.Add(Ma.Mul(Later(), K(5)), K(109)),
        Hold(V(J()), Ma.Join(V(T()), Ma.Join(Ma.Shl(V(T2()), 2), Ma.Join(Ma.Shl(Ma.Or0(V(Me()), M(K(At.full()))), 1), Ma.Join(Ma.Shl(V(U0()), 5), Ma.Shl(M(K(At.epoch())), 16))))),
          Each(~(i => When(Ma.Lt(K(i), V(T2())), Hold(Ma.Add(V(J()), K(U32.inc(i))), Entry.rec(Ma.Add(V(Fc()), K(i))), Ma.End()))), 4n, 0))))))))))

# what the first lane says to all others, in the bank that the next dispatch reads; the parity for those that are not there;
# and what it says to the host. With a request, the word of the offer is 0: it is the high half of the answer, as the program reads it
def Owner.end() -> Sh.Code:
  Ma.Let(T(), Later(), Hold(Ma.Add(K(At.epochs()), V(T())), M(K(At.epoch())), Hold(Ma.Add(K(At.free.said()), V(T())), M(K(At.free())), Hold(Ma.Add(K(At.width()), V(T())), Width(),
    Hold(Ma.Add(K(At.pieces()), V(T())), Ma.Or0(Ma.Eq(V(Mode()), K(Mode.many())), Ma.Join(M(K(At.base())), Ma.Join(Ma.Shl(M(K(At.many())), 16), Ma.Shl(M(K(At.class())), 24)))),
      Seq(When(Ma.And(Ma.Eq(M(K(At.short())), K(1)), Ma.Eq(Sh.Exp.at{0, K(0)}, K(0))), Hold(K(At.short()), K(2), Ma.Put(0, K(3), K(1), Ma.Put(0, K(4), Ma.Shift(Sh.Bin.shr{}, K(Spare.pages()), M(K(At.class()))), Ma.Put(0, K(0), K(4), Ma.End()))))),
        Seq(Each(~(c => When(Ma.Ge(K(U32.shln(1, U32.to_nat(c))), Width()), Hold(K(U32.add(At.away(), c)), Ma.Xor(M(K(U32.add(At.away(), c))), K(1)), Ma.End()))), Bits(), 0),
          Ma.Put(0, K(Host.offer()), Ma.Or0(Ma.Eq(Sh.Exp.at{0, K(0)}, K(0)), Ma.Pick(Ma.Eq(V(Mode()), K(Mode.off())), K(1), Ma.Pick(Ma.And(Ma.Ne(V(Aged()), K(0)), Ma.Ne(V(Ent()), K(0))), Ma.Shift(Sh.Bin.shr{}, K(Lanes()), M(K(At.less()))),
              Ma.Pick(V(Ent()), Sh.Exp.at{0, K(Host.offer())}, Ma.Ne(Sh.Exp.at{0, K(Host.offer())}, K(0)))))),
            Ma.Put(0, K(Host.others()), Ma.Add(Counts(), K(1)), Ma.Put(0, K(U32.inc(Host.others())), K(U32.sub(Lanes(), 1)),
              Bump(Host.turns(), Ma.Sub(V(Turns()), V(Ma.Left())), Ma.End())))))))))))

# a jump with a wrong number of words ends the program (6). The work of an offer ends without a value then, and the host must not hear of it
def Wrong() -> Sh.Code:
  When(Ma.And(Ma.Ne(Lent(), K(0)), Ma.Eq(Sh.Exp.at{0, K(0)}, K(6))), Ma.Put(0, K(0), K(0), Ma.Let(Fail(), K(1), Ma.End())))

def Group.end() -> Sh.Code:
  Seq(Wrong(), Seq(When(Ma.And(V(Fail()), Ma.Ne(Lent(), K(0))), Seq(Drops(K(0)), Ma.Let(Ent(), K(0), Ma.Let(Fc(), K(0), Ma.Let(Ripe(), K(0), Ma.Let(Join(), K(0), Say(K(3), Ma.End()))))))),
    Seq(Ma.Machine.save(), When(V(On()), Seq(Report(),
      Hold(K(45), V(Ripe()), Hold(K(20), V(Ent()), Hold(K(21), V(Join()), Hold(K(22), V(Spec()), Hold(K(44), V(Fc()), Hold(K(At.ready()), V(Ready()), Hold(K(At.parity()), Ma.Xor(M(K(At.parity())), K(1)),
        Sh.Code.if{V(Me()), Ma.Put(0, Ma.Sub(Ma.Add(Counts(), V(Me())), V(Base())), M(K(At.count())), Ma.End()), Owner.end(), Ma.End()}))))))))))))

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

# the greatest power of two that is at most the variable v, which is from 1 to 127
def Floor(+v: U32, c: Sh.Code) -> Sh.Code:
  Ma.Let(v, Ma.Join(V(v), Ma.Shr(V(v), 1)), Ma.Let(v, Ma.Join(V(v), Ma.Shr(V(v), 2)), Ma.Let(v, Ma.Join(V(v), Ma.Shr(V(v), 4)), Ma.Let(v, Ma.Shr(Ma.Add(V(v), K(1)), 1), c))))

# when control has a slice for each lane, and the counts after them, a power of two of lanes takes part, else one
def Group.wide(d: Sh.Code) -> Sh.Code:
  +room = V(U32.inc(Vars()))
  +slot = Ma.Add(Ma.Mul(Sh.Exp.lane{}, Group.pitch()), Ma.Add(K(151), Ma.Shl(Sh.Exp.at{3, K(4)}, 5)))
  Ma.Let(On(), Ma.Ge(room, Ma.Add(Ma.Mul(K(Lanes()), Group.pitch()), K(Lanes()))),
    Ma.Let(Vars(), Pick(V(On()), Pick(Ma.Lt(Width(), K(Lanes())), Width(), K(Lanes())), K(1)), Floor(Vars(),
      When(Ma.Lt(Sh.Exp.lane{}, Width()), Seq(When(V(On()), Pr.Peer.begin(Width(), slot, Ma.End())), d)))))

def Group.shader() -> Sh.Shader:
  Sh.Shader{Vars(),
    Group.wide(Ma.Let(Me(), Sh.Exp.lane{}, Ma.Let(Base(), Ma.Mul(Sh.Exp.lane{}, Group.pitch()), Ma.Let(Turns(), Sh.Exp.at{0, K(2)}, Group.slice(Group.start()))))),
    V(Ma.Run()), Group.slice(Group.pass()),
    When(Ma.Lt(Sh.Exp.lane{}, Width()), Group.slice(Group.end()))}

def Group.words() -> List<&2, U32>:
  Sh.Dispatch.words(Group.shader())

# The machine that a program starts with
# --------------------------------------
#
# The driver needs a long time to build the module above. So a program with forks has two modules, and starts in the one of
# ./impl.bend, with the same code. At the end of each eighth dispatch, that one asks whether the other module is
# ready. When it is, the next dispatch but one runs it, and it goes on from the same state. The turns are those of
# ./impl.bend, so waiting costs nothing in a turn. The question has no dispatch of its own.

# registers: how many dispatches there were; the words 4 and 3 of control, which the question and its answer may not change, as the
# program may still read them; whether it asked; and whether control has a slice for each lane, as the start of the program says
def Wait.count() -> U32:
  46

def Wait.kept() -> U32:
  47

def Wait.asked() -> U32:
  49

def Wait.wide() -> U32:
  52

def Wait.start() -> Sh.Code:
  When(Sh.Exp.at{0, K(Wait.asked())}, Ma.Put(0, K(Wait.asked()), K(0), Ma.Put(0, K(1), Sh.Exp.at{0, K(4)},
    Ma.Put(0, K(4), Sh.Exp.at{0, K(Wait.kept())}, Ma.Put(0, K(3), Sh.Exp.at{0, K(U32.inc(Wait.kept()))}, Ma.End())))))

def Wait.end() -> Sh.Code:
  Ma.Put(0, K(Wait.count()), Ma.Add(Sh.Exp.at{0, K(Wait.count())}, K(1)),
    When(Ma.And(Ma.And(Ma.Eq(Sh.Exp.at{0, K(0)}, K(0)), Ma.Eq(Sh.Exp.at{0, K(1)}, K(0))), Ma.And(Sh.Exp.at{0, K(Wait.wide())}, Ma.Eq(Ma.And(Sh.Exp.at{0, K(Wait.count())}, K(7)), K(0)))),
      Ma.Put(0, K(Wait.kept()), Sh.Exp.at{0, K(4)}, Ma.Put(0, K(U32.inc(Wait.kept())), Sh.Exp.at{0, K(3)}, Ma.Put(0, K(Wait.asked()), K(1),
        Ma.Put(0, K(3), K(1), Ma.Put(0, K(0), K(7), Ma.End())))))))

def Wait.shader() -> Sh.Shader:
  Sh.Shader{Ma.Vars.count(),
    Sh.Code.if{Sh.Exp.lane{}, Ma.End(), Seq(Wait.start(), Ma.Machine.resume(Sh.Exp.at{0, K(2)})), Ma.End()},
    V(Ma.Run()), Ma.Turn(),
    Sh.Code.if{Sh.Exp.lane{}, Ma.End(), Seq(Ma.Machine.save(), Wait.end()), Ma.End()}}

def Wait.words() -> List<&2, U32>:
  Sh.Dispatch.words(Wait.shader())
