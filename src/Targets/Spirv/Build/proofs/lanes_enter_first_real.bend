# The first work of a lane in an epoch: a state that there is
# ===========================================================
#
# The memory of ./lanes_enter_real.bend, with one place more among the notes: the 8 pages from the page 33 on, which are behind the nursery of the first lane and before its old space. The lane 1 gets them.

import Base
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/state.bend as Ls
import ./lanes_apart.bend as Ap
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_topped.bend as Td2
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_jumps_real.bend as Jr
import ./lanes_note_real.bend as Nre
import ./lanes_enter_real.bend as Er
import ./lanes_enter_first.bend as Ef

# the piece, its nursery and what the machine adds to its start
def B() -> Nat:
  U32.to_nat(270336)

def J() -> Nat:
  U32.to_nat(65536)

def H() -> Nat:
  U32.to_nat(32768)

def D() -> Nat:
  U32.to_nat(33728)

def Kk() -> Nat:
  U32.to_nat(65536)

def Pc() -> U32:
  8

def Rel() -> U32:
  384

def Notes() -> List<&2, Gc.Spot>:
  Ap.app([Gc.Spot{40n, 6n}], Con{Gc.Spot{B(), J()}, Nil{}})

def Start() -> Nat:
  Rt.Layout.start(Tune.layout())

def After() -> Mm.Buffers:
  Be.Begun(Tune.layout(), H(), D(), B(), Pc(), Rel(), 5, Er.Buffers())

def made() -> St.There(Fc.Freshed(Cd.Low8(B()), Pc(), Rel(), 5), Er.Buffers()):
  ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((1572864, ({==}, {==})), ((1572864, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), Unit{}))))))))

def cleaned() -> St.There(Be.Cleaned(Nat.add(Start(), B()), Nat.add(D(), B()), Nat.add(Nat.add(H(), Start()), B()), Rel()), Be.Placed(B(), Pc(), Rel(), 5, Er.Buffers())):
  ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), ((512, ({==}, {==})), Unit{}))))))))))))

def fine() -> S.Cells.fine(Tune.layout(), S.Cells{Er.Mem(), [Gc.Spot{32n, 2n}], Notes(), [S.Lane{0n, Jr.Start()}]}):
  ((({==}, Inl{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}), Unit{}), (({==}, (({==}, Unit{}), (({==}, ({==}, Unit{})), Unit{}))), {==}))

# The registers after Clean
# -------------------------

def adr(+a: Nat, +i: Nat, z: {0 == Er.Hi(Nt.Wd.adr{a}) : U32}, f: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, h: W.Holds(After(), 0, Ls.At(i), Cd.Low8(a), 0)) -> Ls.Has(Er.Names(), Nt.Wd.adr{a}, After(), 0, i):
  (Cd.Low8(a), (0, (((f, Unit{}), (Equal.sym(U32, Lr.Number(Er.Names(), Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), Ex.number.k(Er.Names(), Cd.Low8(a))), z)), h)))

def zero(+i: Nat, h: W.Holds(After(), 0, Ls.At(i), 0, 0)) -> Ls.Has(Er.Names(), Nt.Wd.num{0n}, After(), 0, i):
  (0, (0, ((({==}, Unit{}), ({==}, {==})), h)))

def space() -> S.Space.at(Er.Names(), After(), Ef.Mine(Kk(), H(), B(), J(), Nt.Wd.num{0n})):
  ((adr(U32.to_nat(271360), 8n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(304064), 9n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(304128), 10n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(369664), 11n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(304128), 12n, {==}, {==}, ({==}, {==})),
    (adr(U32.to_nat(369664), 13n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(335872), 14n, {==}, {==}, ({==}, {==})), (zero(15n, ({==}, {==})), Unit{})))))))),
    (adr(U32.to_nat(271360), 20n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(304128), 21n, {==}, {==}, ({==}, {==})), (zero(22n, ({==}, {==})), (adr(U32.to_nat(304064), 25n, {==}, {==}, ({==}, {==})), adr(U32.to_nat(271360), 27n, {==}, {==}, ({==}, {==})))))))

# LEMMA: `first` holds for this state
def first() -> Ef.Out(Er.Names(), Nre.Marks(), Er.Mem(), [Gc.Spot{32n, 2n}], [Gc.Spot{40n, 6n}], Nil{}, [S.Lane{0n, Jr.Start()}], 0n, B(), Ef.Mine(Kk(), H(), B(), J(), Nt.Wd.num{0n}), After()):
  Ef.first(Er.Names(), Nre.Marks(), Er.Mem(), [Gc.Spot{32n, 2n}], [Gc.Spot{40n, 6n}], Nil{}, [S.Lane{0n, Jr.Start()}], 0n, Kk(), H(), B(), J(), D(), Nt.Wd.num{0n}, Pc(), Rel(), 5, Er.Buffers(), Er.Pages(), {==}, Er.wide(), {==}, made(), cleaned(), fine(), {==}, {==}, Er.memory(), space())
