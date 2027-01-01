import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./group.bend as Sl
import ./assign.bend as A
import ./board_text.bend as Bt
import ./board_case.bend as Ca
import ./lets.bend as L
import ./places.bend as P
import ./banks_text.bend as T
import ./banks.bend as Bk
import ./banks_run.bend as R
import ./banks_peers.bend as Pe
import ./banks_hears.bend as He
import ./banks_end.bend as En

# Two dispatches on which all premises of the statements of the banks hold
# =========================================================================
#
# At first nobody was in a dispatch. Then come 4 lanes, and after them 16. The frames have one word.

def Xs() -> Data:
  List<&2, U32>

def Puts(ps: List<&2, Ca.Put>, t: Tr.Tree<Word(32n)>) -> Tr.Tree<Word(32n)>:
  match ps:
    case Nil{}:
      t
    case Con{Ca.Put{+l, +i, x}, rest}:
      Tr.Tree.set(Word(32n), Puts(rest, t), P.At(l, 1n, i), Me.Word.of(x))

# n lanes turned their parity, and the epoch 7 is there
def Parities(n: Nat) -> List<&2, Ca.Put>:
  match n:
    case 0n:
      Nil{}
    case 1n+(+p):
      Con{Ca.Put{p, 48n, 1}, Parities(p)}

def Memory(+ps: List<&2, Ca.Put>) -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{65536, Puts(ps, Tr.Tree.none{}), Tr.Tree.none{}}), 3,
    Mm.Buffer{8, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 4, Me.Word.of(1)), Tr.Tree.none{}})}

def M0() -> Mm.Buffers:
  Memory([Ca.Put{0n, 47n, 7}, Ca.Put{0n, 50n, 7}])

# after 4 lanes: they turned, and the classes from 4, 8, 16 and 32 on
def M1() -> Mm.Buffers:
  Memory(List.append(&2, Ca.Put, Parities(4n), [Ca.Put{0n, 92n, 1}, Ca.Put{0n, 93n, 1}, Ca.Put{0n, 94n, 1}, Ca.Put{0n, 95n, 1}, Ca.Put{0n, 47n, 7}, Ca.Put{0n, 51n, 7}, Ca.Put{3n, 47n, 6}]))

# after 16: the first 4 lanes are back at 0, the next 12 turned once; the classes from 16 and 32 on turned a second time
def M2() -> Mm.Buffers:
  Memory([Ca.Put{4n, 48n, 1}, Ca.Put{5n, 48n, 1}, Ca.Put{6n, 48n, 1}, Ca.Put{7n, 48n, 1}, Ca.Put{8n, 48n, 1}, Ca.Put{9n, 48n, 1}, Ca.Put{10n, 48n, 1}, Ca.Put{11n, 48n, 1}, Ca.Put{12n, 48n, 1}, Ca.Put{13n, 48n, 1}, Ca.Put{14n, 48n, 1}, Ca.Put{15n, 48n, 1}, Ca.Put{0n, 92n, 1}, Ca.Put{0n, 93n, 1}, Ca.Put{0n, 47n, 8}, Ca.Put{0n, 50n, 8}])

def fine.none() -> T.Banks.fine(M0(), 1n, False{}):
  ({==}, ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), ((0, (0, ({==}, ({==}, {==})))), Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def first() -> T.Dispatched(M0(), M1(), 1n, 4n, False{}, 7):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), ({==}, {==})))

def second() -> T.Dispatched(M1(), M2(), 1n, 16n, True{}, 8):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), ({==}, {==})))

# so the bank is 1 after 4 lanes, and 0 again after 16 others
def fine.four() -> T.Banks.fine(M1(), 1n, True{}):
  Bk.kept()(M0())(M1())(1n)(2n)(False{})(7)({==})(fine.none())(first())

def fine.more() -> T.Banks.fine(M2(), 1n, False{}):
  Bk.kept()(M1())(M2())(1n)(4n)(True{})(8)({==})(fine.four())(second())

# The code on M1
# --------------

def Lane(+l: Nat, +ks: L.Sets()) -> Xs():
  L.Puts(L.And.more(ks, [L.Known{G.Base(), Gr.U(Nat.mul(l, Sl.Slice.size(1n)))}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(1n))}]), L.Puts([L.Known{G.Vars(), 4}], Sr.Zeros(90n)))

# the lane 5 was away: its parity is 0, and still it finds the bank 1
def bank.away() -> {Me.Exp.eval(R.Bank.exp(), 5, Lane(5n, [L.Known{Pr.Peer.parent_bit(), 4}, L.Known{G.Bank(), 0}]), M1()) == Some{1} : Maybe<&2, U32>}:
  R.finds.bank()(Lane(5n, [L.Known{Pr.Peer.parent_bit(), 4}, L.Known{G.Bank(), 0}]))(M1())(1n)(5n)(True{})(0)({==})({==})(fine.four())({==})({==})({==})({==})({==})({==})

# the lane 3 was there, and has the parity 1
def bank.there() -> {Me.Exp.eval(R.Bank.exp(), 3, Lane(3n, [L.Known{Pr.Peer.parent_bit(), 2}, L.Known{G.Bank(), 1}]), M1()) == Some{1} : Maybe<&2, U32>}:
  R.finds.bank()(Lane(3n, [L.Known{Pr.Peer.parent_bit(), 2}, L.Known{G.Bank(), 1}]))(M1())(1n)(3n)(True{})(1)({==})({==})(fine.four())({==})({==})({==})({==})({==})({==})

def peers.last() -> Sigma<Xs(), ws => Sigma<U32, y => Bt.Vars.has(ws, Pr.Peer.parent_bit(), 2) & Bt.Vars.but([Pr.Peer.parent_bit(), Pr.Peer.children(), Pr.Peer.clock()], Lane(3n, Nil{}), ws) &
    (@+cs: Mm.Buffers -> {Bt.Hold.go(M1(), 1n, 3n, 23n, y) == Some{cs} : Maybe<&2, Mm.Buffers>} -> {Me.Code.run(Pr.Peer.begin(G.Width(), T.Clock(), Ma.End()), 3, 0, 0, Lane(3n, Nil{}), M1()) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>})>>:
  Pe.peers()(Lane(3n, Nil{}))(M1())(1n)(3n)(4)(0)({==})({==})({==})({==})({==})

def Got(m: Maybe<&2, Mm.Buffers>) -> Mm.Buffers:
  Maybe.default(&2, Mm.Buffers, m, M0())

# the lane 3 knows the epoch 6, and hears of 7
def Now() -> Mm.Buffers:
  Got(T.Heard(False{}, M1(), 1n, 3n, 7))

def hears.last() -> Sigma<Xs(), ws => {Me.Code.run(G.Group.slice(G.Epoch.see()), 3, 0, 0, Lane(3n, [L.Known{G.Bank(), 1}]), M1()) == Some{Me.St{ws, Now()}} : Maybe<&2, Me.St>} & Bt.Vars.but(He.Kept(), Lane(3n, [L.Known{G.Bank(), 1}]), ws)>:
  He.hears()(Lane(3n, [L.Known{G.Bank(), 1}]))(M1())(1n)(3n)(True{})(7)(6)(Now())({==})(({==}, {==}))({==})({==})({==})({==})({==})

def hears.new() -> Bt.Slot.is(Now(), 1n, 3n, 47n, 7):
  {==}

def turns.last() -> {Me.Code.run(R.Flip(48), 3, 0, 0, Lane(3n, Nil{}), M1()) == Some{Me.St{Lane(3n, Nil{}), Got(Bt.Hold.go(M1(), 1n, 3n, 48n, 0))}} : Maybe<&2, Me.St>}:
  R.turns()(Lane(3n, Nil{}))(M1())(1n)(3n)(1)(Got(Bt.Hold.go(M1(), 1n, 3n, 48n, 0)))({==})({==})({==})({==})({==})

# the first lane of a dispatch with 4 lanes counts the 4 classes that are away
def Counted() -> Mm.Buffers:
  Got(T.Counted(6n, 0n, M1(), 1n, 4n))

def counts.first() -> {Me.Code.run(G.Group.slice(T.Away()), 0, 0, 0, Lane(0n, Nil{}), M1()) == Some{Me.St{Lane(0n, Nil{}), Counted()}} : Maybe<&2, Me.St>}:
  R.counts()(Lane(0n, Nil{}))(M1())(1n)(4n)(Counted())({==})({==})({==})({==})({==})({==})

def counted.first() -> T.Classes.turned(6n, M1(), Counted(), 1n, 4n):
  En.counted(M1(), Counted(), 1n, 4n, {==})

def says.first() -> {Me.Code.run(G.Group.slice(G.Hold(Ma.Add(G.K(G.At.epochs()), G.V(G.T())), G.M(G.K(G.At.epoch())), Ma.End())), 0, 0, 0, Lane(0n, [L.Known{G.T(), 0}]), M1()) ==
    Some{Me.St{Lane(0n, [L.Known{G.T(), 0}]), Got(Bt.Hold.go(M1(), 1n, 0n, 50n, 7))}} : Maybe<&2, Me.St>}:
  R.says()(Lane(0n, [L.Known{G.T(), 0}]))(M1())(1n)(True{})(7)(Got(Bt.Hold.go(M1(), 1n, 0n, 50n, 7)))({==})({==})({==})({==})({==})({==})
