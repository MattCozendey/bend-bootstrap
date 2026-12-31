# States that meet the premises of Scan.turn
# ==========================================
#
# Few: the words of ./scan_real.bend, where nothing is left to copy. More: a cell of 10 words moved from 2 to 13 and 8 of its words are there, so
# that 2 are left, and its last word comes next.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./slide_real.bend as Re2
import ./scan_real.bend as Sr
import ./scan_spec.bend as Sp
import ./turn_spec.bend as Ts
import ./turn_bulk.bend as Tb
import ./turn_row.bend as Tw
import ./turn_next.bend as Tn

def Zeros(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{0, Zeros(p)}

# the frame is at 200, the slice of the lane at 500 and the program counter at 40, and the lane has 9 turns in the dispatch
def Vars() -> List<&2, U32>:
  Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Zeros(100n), Ma.Fp(), 200), Gr.Rel(), 500), Ma.Pc(), 40), Gr.On(), 1), Ma.Left(), 9), Ma.Run(), 1)

def Noted(d: Mm.Buffer, i: U32, x: U32) -> Mm.Buffer:
  Mm.Buffer.with_word(d, i, Me.Word.of(x))

# control for s, for cells that move from lo to hi
def Slice(+lo: Nat, +hi: Nat, s: Ts.Kept) -> Mm.Buffer:
  match s:
    case Ts.Kept{_, top, x, last, k, a, c}:
      Noted(Noted(Noted(Noted(Noted(Noted(Noted(Noted(Mm.Buffer{1024, Tr.Tree.none{}, Tr.Tree.none{}}, 20, Cd.Low8(lo)), 22, Cd.Low8(hi)), 24, Cd.Low8(top)), Ts.Local(200), Cd.Low8(x)), Ts.Follow(500), Me.Bit(last)), Ts.Many(500), U32.from_nat(k)), Ts.From(500), Cd.Low8(a)), Ts.Into(500), Cd.Low8(c))

# the marked instruction of Rt.scan is at 40
def Code() -> Mm.Buffer:
  Noted(Noted(Noted(Noted(Mm.Buffer{64, Tr.Tree.none{}, Tr.Tree.none{}}, 40, 189), 41, 2), 42, 0), 43, 4)

def Memory(+lo: Nat, +hi: Nat, +s: Ts.Kept) -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 0, Slice(lo, hi, s)), 1, Re2.Written(Ts.Kept.words(s), 0, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}})), 3, Code())

def Few() -> Ts.Kept:
  Ts.Kept{Sr.Words(), 7n, 6n, False{}, 0n, 0n, 0n}

def few.good() -> Sp.Good(Re2.Numbers(), 1n, Sr.Words(), Memory(2n, 6n, Few())):
  (((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Re2.Pointer(4n))), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Re2.Pointer(4n))), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Re2.Pointer(2n))), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Re2.Pointer(2n))), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    Unit{}))))))), ({==}, {==}))

def few() -> Tb.Out(Re2.Numbers(), 1n, Vars(), 200, 500, 40, 2n, 6n, 6n, 16n, Few(), Gr.Scan.bulk(), Vars(), Memory(2n, 6n, Few())):
  Tb.turn()(Re2.Numbers(), 1n, Vars(), Memory(2n, 6n, Few()), 200, 500, 40, 2n, 6n, 6n, 16n, Few(), ({==}, ({==}, {==})), {==}, {==}, few.good(), {==}, {==}, {==}, {==}, {==},
    (({==}, {==}), (({==}, {==}), (({==}, {==}), (0, (0, (({==}, {==}), Unit{})))))), Unit{}, (({==}, {==}), ({==}, Unit{})),
    (Inr{(Nt.Cell.con{}, (True{}, (2n, (False{}, ({==}, Inr{(({==}, {==}), Inr{(2n, (({==}, {==}), ({==}, ({==}, ({==}, {==})))))})})))))},
      (Inr{(Nt.Cell.con{}, (True{}, (4n, (False{}, ({==}, Inr{(({==}, {==}), Inr{(2n, (({==}, {==}), ({==}, ({==}, ({==}, {==})))))})})))))}, (Inl{{==}}, (Inl{{==}}, Unit{})))))

# all 8 steps are left, and the scan is over after them
def few.row() -> Tw.Ends(8n, Ts.Kept.pass(Few()), 2n, 6n, 16n, S.Pass.steps(8n, Sr.Start(), 2n, 6n)):
  ({==}, ({==}, Sr.fine()))

# a turn of the machine from there
def few.next() -> Tn.Nexts(Re2.Numbers(), 1n, 200, 500, 40, 2n, 6n, 6n, 16n, S.Pass.steps(8n, Sr.Start(), 2n, 6n), Vars(), Memory(2n, 6n, Few()), 9, 1, Few(), 8n):
  Tn.next()(Re2.Numbers(), 1n, 200, 500, 40, 2n, 6n, 6n, 16n, S.Pass.steps(8n, Sr.Start(), 2n, 6n), Vars(), Memory(2n, 6n, Few()), 9, 1, Few(), 8n, {==}, {==}, {==}, {==}, {==}, {==}, ({==}, ({==}, {==})),
    (((((({==}, {==}), ({==}, ({==}, ({==}, {==})))), (({==}, {==}), {==})), ((({==}, {==}), ({==}, {==})), ((0, {==}), ((0, {==}), (0, {==}))))),
      ((few.good(), (({==}, {==}), (({==}, {==}), (({==}, {==}), (0, (0, (({==}, {==}), Unit{}))))))), ((Unit{}, (({==}, {==}), ({==}, Unit{}))), few.row())))))

def More.words() -> List<&2, Nt.Wd>:
  [Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.fwd{13n}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Re2.Pointer(13n), Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}]

def More() -> Ts.Kept:
  Ts.Kept{More.words(), 23n, 13n, True{}, 2n, 10n, 21n}

def more.good() -> Sp.Good(Re2.Numbers(), 1n, More.words(), Memory(2n, 12n, More())):
  (((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.fwd{13n})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.fwd{13n})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Re2.Pointer(13n))), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Re2.Pointer(13n))), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    Unit{}))))))))))))))))))))), ({==}, {==}))

def more() -> Tb.Out(Re2.Numbers(), 1n, Vars(), 200, 500, 40, 2n, 12n, 12n, 32n, More(), Gr.Scan.bulk(), Vars(), Memory(2n, 12n, More())):
  Tb.turn()(Re2.Numbers(), 1n, Vars(), Memory(2n, 12n, More()), 200, 500, 40, 2n, 12n, 12n, 32n, More(), ({==}, ({==}, {==})), {==}, {==}, more.good(), {==}, {==}, {==}, {==}, {==},
    (({==}, {==}), (({==}, {==}), (({==}, {==}), (Cd.Low8(10n), (Cd.Low8(21n), (({==}, {==}), ({==}, {==}))))))), (({==}, {==}), ({==}, {==})), (({==}, {==}), ({==}, {==})),
    (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{})))))
