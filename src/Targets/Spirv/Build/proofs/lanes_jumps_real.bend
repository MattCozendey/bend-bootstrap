# The laws of ./lanes_jumps.bend speak of states that there are
# =============================================================
#
# The slice of the lane 1 of 4, whose frames have 8 words of 64 bits: its links start at the word 384 of control.

import Base
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sd
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J

def Rel() -> U32:
  384

type Spot is Data:
  Spot{i: U32, x: U32}

# a buffer of n words with these, and 0 in all others
def Words(xs: List<&2, Spot>) -> Tr.Tree<Word(32n)>:
  match xs:
    case Nil{}:
      Tr.Tree.none{}
    case Con{Spot{i, x}, rest}:
      Tr.Tree.set(Word(32n), Words(rest), i, Me.Word.of(x))

def Buffers(+control: List<&2, Spot>, +cells: List<&2, Spot>) -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 1, Mm.Buffer{1572864, Words(cells), Tr.Tree.none{}}), 0, Mm.Buffer{4096, Words(control), Tr.Tree.none{}})

def Vars(us: Le.Sets()) -> List<&2, U32>:
  Le.Puts(us, Sd.Zeros(Nat.add(U32.to_nat(G.Vars()), 2n)))

# Say
# ---
# The own work of the lane has its record at the word 1000 of the memory, in the first dispatch of an even bank.

def Say.vars() -> List<&2, U32>:
  Vars([Le.Known{G.Rel(), Rel()}, Le.Known{G.Bank(), 0}])

def Say.buffers() -> Mm.Buffers:
  Buffers([Spot{U32.add(Rel(), G.At.own()), 8000}], Nil{})

def say() -> Gc.And(S.Vars.has(Say.vars(), G.Rel(), J.Link.word(8n, 0)), Gc.And(S.Vars.has(Say.vars(), G.Bank(), 0), Gc.And(S.Link.is(Say.buffers(), 8n, G.At.own(), S.Bytes(U32.to_nat(1000))),
  Gc.And({N.fits(Nu.n32(), Nat.mul(8n, U32.to_nat(1000))) == True{} : Bool}, Gc.And(J.Read.some(Say.buffers(), 1, U32.add(Ls.At(U32.to_nat(1000)), U32.add(2, J.Other(0)))),
    Gc.And(J.Read.some(Say.buffers(), 0, J.Link.word(8n, G.At.echo())), Gc.And(J.Read.some(Say.buffers(), 0, J.Link.word(8n, U32.inc(G.At.echo()))), J.Read.some(Say.buffers(), 0, J.Link.word(8n, 17))))))))):
  ({==}, ({==}, ({==}, ({==}, ((0, {==}), ((0, {==}), ((0, {==}), (0, {==}))))))))

# Under
# -----

def Under.vars() -> List<&2, U32>:
  Vars([Le.Known{G.Join(), 1}])

def under() -> S.Vars.has(Under.vars(), G.Join(), J.Bit(True{})):
  {==}

# Before
# ------
# A goto to the function at the word 500, which is the one of the frame at the word 1030 of the memory: a return.

def Before.vars() -> List<&2, U32>:
  Vars([Le.Known{Ma.Code(), J.Goto()}, Le.Known{Ma.XL(), 500}, Le.Known{Ma.XHi(), 0}, Le.Known{Ma.YL(), 8240}, Le.Known{Ma.YHi(), 1536}, Le.Known{Ma.PD(), 0}])

def Before.buffers() -> Mm.Buffers:
  Buffers(Nil{}, [Spot{2060, 500}])

def before() -> Gc.And({List.length(&2, U32, Before.vars()) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(S.Vars.has(Before.vars(), Ma.Code(), J.Goto()), Gc.And(S.Vars.has(Before.vars(), Ma.XL(), 500), Gc.And(S.Vars.has(Before.vars(), Ma.XHi(), 0),
  Gc.And(S.Vars.has(Before.vars(), Ma.YL(), 8240), Gc.And(S.Vars.has(Before.vars(), Ma.YHi(), 1536), Gc.And(S.Vars.has(Before.vars(), Ma.PD(), 0), Gc.And(S.Vars.has(Before.vars(), G.Late.var(), 0), Gc.And(S.Vars.has(Before.vars(), Ma.Left(), 0), Gc.And({Bool.and(J.Jump.is_goto(J.Goto()), U32.is_eq(0, 1920)) == False{} : Bool},
    Gc.And({Bool.and(J.Jump.is_goto(J.Goto()), U32.is_eq(J.Jump.word(J.Goto(), 500, 8240), G.Bottom.bytes())) == False{} : Bool},
      Gc.Alt({J.Jump.is_frame(J.Jump.word(J.Goto(), 0, 1536)) == False{} : Bool}, Gc.And({Me.Read(Before.buffers(), 1, U32.shrn(J.Jump.word(J.Goto(), 500, 8240), 2n)) == Some{500} : Maybe<&2, U32>}, {J.Jump.learns(0, 0) == False{} : Bool}))))))))))))):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Inr{({==}, {==})})))))))))))

# and the way is back to the frame
def before.way() -> {J.Jump.way(J.Goto(), 500, J.Jump.word(J.Goto(), 0, 1536), 500) == J.Way.back{} : J.Way}:
  {==}

# Before.learns
# -------------
# The same return as the first jump of the first lane, which has to look which forks are there, and has 5 turns left. The instruction is at 77.

def Learn.vars() -> List<&2, U32>:
  Vars([Le.Known{G.Late.var(), 2}, Le.Known{Ma.Left(), 5}, Le.Known{Ma.Pc(), 77}, Le.Known{Ma.Code(), J.Goto()}, Le.Known{Ma.XL(), 500}, Le.Known{Ma.XHi(), 0}, Le.Known{Ma.YL(), 8240}, Le.Known{Ma.YHi(), 1536}, Le.Known{Ma.PD(), 0}])

def learns() -> Gc.And({List.length(&2, U32, Learn.vars()) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(S.Vars.has(Learn.vars(), Ma.Code(), J.Goto()), Gc.And(S.Vars.has(Learn.vars(), Ma.XL(), 500), Gc.And(S.Vars.has(Learn.vars(), Ma.XHi(), 0), Gc.And(S.Vars.has(Learn.vars(), Ma.YL(), 8240), Gc.And(S.Vars.has(Learn.vars(), Ma.YHi(), 1536), Gc.And(S.Vars.has(Learn.vars(), Ma.PD(), 0), Gc.And(S.Vars.has(Learn.vars(), G.Late.var(), 2), Gc.And(S.Vars.has(Learn.vars(), Ma.Left(), 5), Gc.And({Bool.and(J.Jump.is_goto(J.Goto()), U32.is_eq(0, 1920)) == False{} : Bool}, Gc.And({Bool.and(J.Jump.is_goto(J.Goto()), U32.is_eq(J.Jump.word(J.Goto(), 500, 8240), G.Bottom.bytes())) == False{} : Bool}, Gc.And(S.Vars.has(Learn.vars(), Ma.Pc(), 77), Gc.And({J.Jump.is_frame(J.Jump.word(J.Goto(), 0, 1536)) == True{} : Bool}, {U32.is_ne(5, 0) == True{} : Bool}))))))))))))):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))))))

# the variable i after a run
def After(e: Maybe<&2, Me.St>, +i: U32) -> Maybe<&2, U32>:
  match e:
    case None{}:
      None{}
    case Some{Me.St{vs, _}}:
      Me.At(U32, vs, i, 0)

def learns.run() -> {After(Me.Code.run(G.Before(), 0, 0, 0, Learn.vars(), Before.buffers()), G.Stage()) == Some{12} : Maybe<&2, U32>}:
  {==}

# Before.lates
# ------------
# The lane runs the call beside of its only offer itself (phase 2), and the record of the offer, at the word 40 of the memory, has the value 7 now. The jump gives 11 to the function at the word 500. The frame that
# waits for the value is at the word 32, and its function is at 900.

def Late.vars() -> List<&2, U32>:
  Vars([Le.Known{G.Rel(), Rel()}, Le.Known{G.On(), 1}, Le.Known{G.Ent(), 1}, Le.Known{G.Fc(), 1}, Le.Known{G.Ripe(), 1}, Le.Known{G.Ready(), 1}, Le.Known{G.Phase(), 2}, Le.Known{G.Watch(), 256}, Le.Known{G.Late.var(), 1}, Le.Known{Ma.Left(), 5}, Le.Known{Ma.Fp(), 8},
    Le.Known{Ma.Code(), J.Goto()}, Le.Known{Ma.XL(), 500}, Le.Known{Ma.XHi(), 0}, Le.Known{Ma.YL(), 11}, Le.Known{Ma.YHi(), 0}, Le.Known{Ma.PD(), 0}])

def Late.buffers() -> Mm.Buffers:
  Buffers([Spot{54, 8192}, Spot{448, 320}, Spot{449, 2}], [Spot{64, 900}, Spot{84, 7}, Spot{130, 256}, Spot{131, 1536}])

def lates() -> Gc.And({List.length(&2, U32, Late.vars()) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(S.Vars.has(Late.vars(), Ma.Code(), J.Goto()), Gc.And(S.Vars.has(Late.vars(), Ma.XL(), 500), Gc.And(S.Vars.has(Late.vars(), Ma.XHi(), 0), Gc.And(S.Vars.has(Late.vars(), Ma.YL(), 11), Gc.And(S.Vars.has(Late.vars(), Ma.YHi(), 0), Gc.And(S.Vars.has(Late.vars(), Ma.PD(), 0), Gc.And(S.Vars.has(Late.vars(), G.Late.var(), 1), Gc.And(S.Vars.has(Late.vars(), Ma.Left(), 5), Gc.And({Bool.and(J.Jump.is_goto(J.Goto()), U32.is_eq(0, 1920)) == False{} : Bool}, Gc.And({Bool.and(J.Jump.is_goto(J.Goto()), U32.is_eq(J.Jump.word(J.Goto(), 500, 11), G.Bottom.bytes())) == False{} : Bool}, Gc.Alt({J.Jump.is_frame(J.Jump.word(J.Goto(), 0, 0)) == False{} : Bool}, Gc.And({Me.Read(Late.buffers(), 1, U32.shrn(J.Jump.word(J.Goto(), 500, 11), 2n)) == Some{0} : Maybe<&2, U32>}, {J.Jump.learns(1, 5) == False{} : Bool}))))))))))))):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Inl{{==}})))))))))))

# the late value is looked at after the way, which does nothing here
def lates.yes() -> {J.Jump.lates(1, 0, 0, 1) == True{} : Bool}:
  {==}

# and the lane goes on behind the first word of the function of the frame, without the offer
def lates.next() -> {After(Me.Code.run(G.Before(), 0, 0, 0, Late.vars(), Late.buffers()), Ma.Next()) == Some{901} : Maybe<&2, U32>}:
  {==}

def lates.value() -> {After(Me.Code.run(G.Before(), 0, 0, 0, Late.vars(), Late.buffers()), G.KL()) == Some{7} : Maybe<&2, U32>}:
  {==}

def lates.entries() -> {After(Me.Code.run(G.Before(), 0, 0, 0, Late.vars(), Late.buffers()), G.Ent()) == Some{0} : Maybe<&2, U32>}:
  {==}

# Back.past
# ---------
# The first lane at the start of the program: its nursery is from the word 1024 on, its old space from 475136 on, and it has 786432 words. It has no entry, and a value
# goes to the frame at the word 1030.

def Back.vars() -> List<&2, U32>:
  Vars([Le.Known{G.Rel(), Rel()}, Le.Known{G.On(), 1}, Le.Known{G.Watch(), 4294967295}, Le.Known{G.KL(), 8240}, Le.Known{G.KH(), 1536}])

def Back.buffers() -> Mm.Buffers:
  Buffers([Spot{16, 8192}, Spot{18, 2104832}, Spot{20, 3801088}, Spot{22, 4325376}, Spot{24, 3801088}, Spot{26, 4325376}, Spot{28, 6291456}, Spot{40, 8192}, Spot{42, 3801088}, Spot{50, 2104832}, Spot{54, 8192}], Nil{})

def Start() -> S.Space:
  S.Space{U32.to_nat(1024), U32.to_nat(263104), U32.to_nat(1024), U32.to_nat(475136),
    Gc.Regs{U32.to_nat(1024), U32.to_nat(263104), Nt.Wd.adr{U32.to_nat(475136)}, Nt.Wd.adr{U32.to_nat(540672)}, U32.to_nat(475136), U32.to_nat(540672), U32.to_nat(786432), Nt.Wd.num{0n}}, S.Lay{Nil{}, Nil{}}}

def Names() -> Lr.Nums:
  Lr.Nums{Pl.Places.none(), Lb.Labels.none(), Nil{}}

# the address of the word a, at the word i of control
def adr(+a: Nat, +i: Nat, z: {0 == Lr.Hi(Names(), Cd.Wd.ref(Nt.Wd.adr{a})) : U32}, f: {Nt.Wd.fit(Nt.Wd.adr{a}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, h: W.Holds(Back.buffers(), 0, Ls.At(i), Cd.Low8(a), 0)) -> Ls.Has(Names(), Nt.Wd.adr{a}, Back.buffers(), 0, i):
  (Cd.Low8(a), (0, (((f, Unit{}), (Equal.sym(U32, Lr.Number(Names(), Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), Ex.number.k(Names(), Cd.Low8(a))), z)), h)))

def zero(+i: Nat, h: W.Holds(Back.buffers(), 0, Ls.At(i), 0, 0)) -> Ls.Has(Names(), Nt.Wd.num{0n}, Back.buffers(), 0, i):
  (0, (0, ((({==}, Unit{}), ({==}, {==})), h)))

def start() -> S.Space.at(Names(), Back.buffers(), Start()):
  +hp = {adr(U32.to_nat(1024), 8n, {==}, {==}, ({==}, {==})) : Ls.Has(Names(), Nt.Wd.adr{U32.to_nat(1024)}, Back.buffers(), 0, 8n)}
  ((hp, (adr(U32.to_nat(263104), 9n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(475136), 10n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(540672), 11n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(475136), 12n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(540672), 13n, {==}, {==}, ({==}, {==})),
    (adr(U32.to_nat(786432), 14n, {==}, {==}, ({==}, {==})), (zero(15n, ({==}, {==})), Unit{})))))))),
    (adr(U32.to_nat(1024), 20n, {==}, {==}, ({==}, {==})), (adr(U32.to_nat(475136), 21n, {==}, {==}, ({==}, {==})), (zero(22n, ({==}, {==})), (adr(U32.to_nat(263104), 25n, {==}, {==}, ({==}, {==})), adr(U32.to_nat(1024), 27n, {==}, {==}, ({==}, {==})))))))

def back() -> Gc.And({List.length(&2, U32, Back.vars()) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(J.Tracks(None{}, Nil{}, Nil{}, False{}, False{}, Back.vars(), Back.buffers(), Names(), Nil{}, 8n, S.Cells{Nil{}, Nil{}, Nil{}, [S.Lane{0n, Start()}]}, Start()),
  Gc.And(S.Vars.has(Back.vars(), G.KL(), 8240), Gc.And(S.Vars.has(Back.vars(), G.KH(), 1536), Gc.And(J.Last.is(Back.vars(), 0, 4294967295), {U32.is_eq(8240, 4294967295) == False{} : Bool}))))):
  ({==}, ((0n, (({==}, ({==}, ({==}, (((Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, {==}))))), ({==}, (0n, ({==}, Inl{{==}})))), {==})))), (({==}, {==}), (Unit{}, (Unit{}, (Unit{}, (start(), Unit{}))))))), ({==}, ({==}, (({==}, {==}), {==})))))
