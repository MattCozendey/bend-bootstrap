# Where the two frames of a lane are between two turns
# ====================================================
#
# Number 51 of handover/worker/round.txt (GAP 4 of handover/gaps/FIVES.txt). Framed: both frames of the machine are in their places (Frame of ./lanes_turn_puts.bend). It stands beside There of ./lanes_next_turn.bend, for all its cases but Past, and There keeps its shape.
# Banks says more: the two frames are the two banks of one depth, 12 at most. A function of the runtime that is called has a bound of 7 at most (Depths of ../../../../Compiler/Select/proofs/valid.bend), and the lane begins at the depth 1. Below the depth 12 a frame of 8 words, the least there is, would end too near to the links.
# LEMMA framed: Framed from Banks. LEMMA call: Banks at a call. LEMMA halted: Banks at a halted call, where the collection of a stop begins.
# Two laws are open:
#   Way.law    Banks on the way of a lane from its last call
#   Stop.law   Banks on the way through the collection of a stop

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/control_own.bend as Co
import ../../Model/shared/memory.bend as Mm
import ./lanes_hosted.bend as Ho
import ./lanes_meets.bend as Mt
import ./lanes_next_turn.bend as Nx
import ./lanes_now.bend as N
import ./lanes_placed.bend as Pl
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_turn_puts.bend as P
import ./lanes_words.bend as Lw

# What is said
# ------------

def Framed(+two: Nat, z: S.Cpu) -> Data:
  match z:
    case S.Cpu{_, +fp, +alt, _, _}:
      K.P2(P.Frame(two, fp), P.Frame(two, alt))

def Banks(+top: Nat, z: S.Cpu) -> Data:
  match z:
    case S.Cpu{_, +fp, +alt, _, _}:
      Hp.Ex(Nat, sp => Hp.Ex(Bool, bank => Gc.And(Gc.Le(sp, 12n), Gc.And({fp == Gr.U(Fr.Fp(sp, top, bank)) : U32}, {alt == Gr.U(Fr.Alt(sp, top, bank)) : U32}))))

# The laws
# --------

# OTHER (turns, from Road.law): d is the last call on the way, and the lane takes a turn in its run
def Way.law() -> Type:
  @+q0: Ck.Rule -> @+last: Bool -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+d: Mt.Pose -> @+cs: S.Cells -> @+zd: S.Cpu -> @+vd: Mm.Buffers -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hs: N.Halfs() ->
    Mt.Here(g, x, l, d, zd, vd, cs) -> Ho.On(as, False{}, l, g, zd, vd, zh, vh, hs) -> Gc.Alt(Gc.Alt(Nx.Step(q0, last, g, x, l, d, cs, zh, vh), Nx.Bulk(g, zh, vh)), Nx.Gave(q0, last, l, g, zh, vh)) -> Banks(Pl.Top(g), zh)

# OTHER (the collector): x is the machine at the halted call, and z where the lane is in the collection
def Stop.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+c: Ss.Call -> @+ck: Maybe<&2, Ss.Call> -> @+v: Mm.Buffers -> @+x: S.Cpu -> @+z: S.Cpu -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+j: Nat -> @+last: Bool -> @+ps: List<&2, Gc.Spot> ->
    N.Halts.body(g, q, c, ck, v, x, z, u, w, j, last, ps) -> Banks(Pl.Top(g), z)

# The bound
# ---------

def M(+top: Nat, +sp: Nat) -> Nat:
  Nat.mul(sp, Nat.double(top))

def self(+top: Nat) -> Gc.Le(top, Nat.double(top)):
  Li.le([top], [], Li.E.v{0n}, Li.E.d{Li.E.v{0n}}, Unit{}, {==})

def wide(+top: Nat, +ge: Gc.Le(8n, top)) -> Gc.Le(16n, Nat.double(top)):
  Li.le([top], [Li.Two{Li.E.k{8n}, Li.E.v{0n}}, Li.Two{Li.E.k{8n}, Li.E.v{0n}}], Li.E.k{16n}, Li.E.d{Li.E.v{0n}}, (ge, (ge, Unit{})), {==})

# a bank begins one bank or less behind the base of its depth
def begins(+top: Nat, +sp: Nat, bank: Bool) -> Gc.Le(Fr.Fp(sp, top, bank), Nat.add(Nat.add(64n, M(top, sp)), Nat.double(top))):
  match bank:
    case False{}:
      K.le.add(Nat.add(64n, M(top, sp)), Nat.double(top))
    case True{}:
      Li.le([M(top, sp), top], [], Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, Unit{}, {==})

# the arithmetic: 42 slots from there are still before the links
def room(+top: Nat, +sp: Nat, +f: Nat, +le: Gc.Le(sp, 12n), +ge: Gc.Le(8n, top), +h: Gc.Le(f, Nat.add(Nat.add(64n, M(top, sp)), Nat.double(top)))) -> Gc.Le(Nat.add(Nat.add(f, f), 84n), Co.Rel(Nat.double(top))):
  Li.lin([Nat.double(top), M(top, sp), f], [Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{64n}, Li.Ex.v{1n}}, Li.Ex.v{0n}}}, Li.Hy{2n, Li.Ex.v{1n}, Li.Ex.mul{12n, Li.Ex.v{0n}}}, Li.Hy{6n, Li.Ex.k{16n}, Li.Ex.v{0n}}],
    Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.k{84n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, {==}, (h, (Fr.mul.le.l(sp, 12n, Nat.double(top), le), (wide(top, ge), {==}))))

def placed(+top: Nat, +two: Nat, +sp: Nat, +bank: Bool, +fp: U32, +e: {two == Nat.double(top) : Nat}, +le: Gc.Le(sp, 12n), +ge: Gc.Le(8n, top), +f: {fp == Gr.U(Fr.Fp(sp, top, bank)) : U32}) -> P.Frame(two, fp):
  (Fr.Fp(sp, top, bank), (f, (Fr.fp.ge64(sp, top, bank), (%Equal.sym(Nat, two, Nat.double(top), e) : Gc.Le(Nat.add(Nat.add(Fr.Fp(sp, top, bank), Fr.Fp(sp, top, bank)), 84n), Co.Rel(_)); room(top, sp, Fr.Fp(sp, top, bank), le, ge, begins(top, sp, bank))))))

def other(+sp: Nat, +top: Nat, bank: Bool) -> {Fr.Alt(sp, top, bank) == Fr.Fp(sp, top, Bool.not(bank)) : Nat}:
  match bank:
    case False{}:
      {==}
    case True{}:
      {==}

# LEMMA. two: the words of a slice for its frames, and top: the words of one bank
def framed(+top: Nat, +two: Nat, z: S.Cpu, +e: {two == Nat.double(top) : Nat}, +ge: Gc.Le(8n, top), h: Banks(top, z)) -> Framed(two, z):
  match z h:
    case S.Cpu{_, +fp, +alt, _, _} Tuple{+sp, Tuple{+bank, Tuple{+le, Tuple{+f, +a}}}}:
      (placed(top, two, sp, bank, fp, e, le, ge, f), placed(top, two, sp, Bool.not(bank), alt, e, le, ge, (%other(sp, top, bank) : {alt == Gr.U(_) : U32}; a)))

# At a call
# ---------

def call.at(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, cs, s)) -> Banks(top, x):
  match x cs h:
    case S.Cpu{_, _, _, _, _} S.Cells{_, _, _, _} Tuple{+bank, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{+f, +a}}, _}}}}:
      (1n, (bank, ({==}, (f, a))))

# LEMMA
def call(g: N.Prog, +l: Nat, +c: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, h: N.Prog.calls(g, l, c, w, x, v, cs, s)) -> Banks(Pl.Top(g), x):
  match g h:
    case N.Prog{_, +n, _, +top, _, +ms} h:
      call.at(n, ms, top, l, c, w, x, v, cs, s, h)

# LEMMA
def halted(g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, x: S.Cpu, +v: Mm.Buffers, +ps: List<&2, Gc.Spot>, h: N.Halted.at(g, q, c, ck, x, v, ps)) -> Banks(Pl.Top(g), x):
  match g x h:
    case N.Prog{_, _, _, _, _, _} S.Cpu{_, _, _, _, _} Tuple{+bank, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{+f, +a}}, _}}}}}}}:
      (1n, (bank, ({==}, (f, a))))
