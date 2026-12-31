# No way goes on at a mark
# ========================
#
# FACT stuck: when the lane made no step yet (old is 0), no question is open and the machine is at an instruction with a mark (189), there is no way of one step or more with Says of ./lanes_says.bend. A plain turn is none at a mark
# (N.Unmarked), Says allows a turn with a mark there only behind another one, and the host puts nothing without a question. So with an empty schedule Ways.law of ./lanes_ways.bend and Turns.law of ./lanes_turns.bend are false for each function
# whose code starts with a mark: Rt.slide, Rt.scan (Bulk.words of ../group.bend) and each block with a front (Words.left there).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ./lanes_block.bend as Bl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy

def Mu() -> Data:
  Maybe<&2, U32>

def Cpu.pc(d: S.Cpu) -> U32:
  match d:
    case S.Cpu{pc, _, _, _, _}:
      pc

def pc.of(d: S.Cpu, +vs: Tr.Vs(), c: S.Vars.cpu(vs, d)) -> S.Vars.has(vs, Ma.Pc(), Cpu.pc(d)):
  match d c:
    case S.Cpu{_, _, _, _, _} Tuple{a, _}:
      a

def turned(+d: S.Cpu, +v: Mm.Buffers, +vs: Tr.Vs(), +h: {Me.Read(v, 3, Cpu.pc(d)) == Some{189} : Mu()}, c: S.Vars.has(vs, Ma.Pc(), Cpu.pc(d)), u: N.Unmarked(vs, v)) -> Empty:
  match u:
    case Tuple{+pc, Tuple{+k, Tuple{a, Tuple{+b, e}}}}:
      +p = {Tr.at.one(Cpu.pc(d), pc, Me.At(U32, vs, Ma.Pc(), 0), c, a) : {Cpu.pc(d) == pc : U32}}
      +q = {Tr.at.one(189, k, Me.Read(v, 3, pc), (%p : {Me.Read(v, 3, _) == Some{189} : Mu()}; h), b) : {189 == k : U32}}
      K.ft(Empty, (%Equal.sym(U32, 189, k, q) : {U32.is_eq(U32.and(_, 255), 189) == False{} : Bool}; e))

def quiet(+v: Mm.Buffers, +z: S.Control.is(v, 0, 0), a: Sy.Asks(v)) -> Empty:
  match a:
    case Tuple{+x, Tuple{r, e}}:
      K.ft(Empty, (%Equal.sym(U32, 0, x, Tr.at.one(0, x, Me.Read(v, 0, 0), z, r)) : {U32.is_eq(_, 0) == False{} : Bool}; e))

def step(a: Tr.Act, +rest: Tr.Acts(), +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +z: S.Control.is(v, 0, 0), +h: {Me.Read(v, 3, Cpu.pc(d)) == Some{189} : Mu()}, s: Tr.Step(a, two, d, v, d1, u, gs),
  y: Sy.Step.says(a, False{}, False{}, Sy.Is.more(rest), q, two, d, v, d1, u)) -> Empty:
  match a s y:
    case Tr.Act.turn{} Tuple{+vs, Tuple{+ws, Tuple{Tuple{_, Tuple{c, _}}, Tuple{Tuple{Tuple{_, m}, _}, _}}}} _:
      turned(d, v, vs, h, pc.of(d, vs, c), m)
    case Tr.Act.bulk{_, _} _ y:
      y
    case Tr.Act.host{_} _ y:
      quiet(v, z, y)

# FACT
def stuck(+a: Tr.Act, +rest: Tr.Acts(), +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), +h: {Me.Read(v, 3, Cpu.pc(d)) == Some{189} : Mu()}, y: Sy.Says(Con{a, rest}, 0n, False{}, q, ps, two, d, v)) -> Empty:
  match y:
    case Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{s, Tuple{t, _}}}}}:
      step(a, rest, q, two, d, v, d1, u, gs, z, h, s, t)

def ways.at(bs: Tr.Acts(), +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), +h: {Me.Read(v, 3, Cpu.pc(d)) == Some{189} : Mu()}, far: Gc.Le(1n, List.length(&2, Tr.Act, bs)), y: Sy.Says(bs, 0n, False{}, q, ps, two, d, v)) -> Empty:
  match bs far y:
    case Nil{} far _:
      K.ff(Empty, far)
    case Con{+a, +rest} _ y:
      stuck(a, rest, q, ps, two, d, v, z, h, y)

# FACT: what Ways.law gives for a way to another function is false there
def ways(+g: P.Stop, +ev: I.Env, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), +h: {Me.Read(v, 3, Cpu.pc(d)) == Some{189} : Mu()}, r: Wy.Reaches(Wk.Aim.stop{g}, ev, q, ps, two, d, v, Nil{})) -> Empty:
  match r:
    case Tuple{+bs, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{far, Tuple{_, Tuple{_, y}}}}}}}}:
      ways.at(bs, q, ps, two, d, v, z, h, far, y)
