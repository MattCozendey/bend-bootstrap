# No cell is half moved, on the way of one lane
# ==============================================
#
# For Done.law. Only the module of many lanes moves cells. Before the first call of a turn no scan is open, and no step of the way opens one: LEMMA turn, LEMMA host. So the first module makes no turn with cells (Cells.at of ./lanes_ways.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/may_first.bend as Fi
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_host.bend as Bh
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lane_group.bend as Lg
import ./lanes_solo_turn.bend as Ot
import ./lanes_done_turned.bend as Td

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Whole(+m: Mm.Buffers, +two: Nat) -> Data:
  Yes(Mk.Whole(m, two))

def none(+m: Mm.Buffers, +two: Nat, h: N.Scan.none(m, two)) -> Whole(m, two):
  (+a, +b) = h
  %Equal.sym(Mu(), Mk.Link(m, two, 96), Some{0}, a) : Yes(Mk.Nought(_) && Mk.Nought(Mk.Link(m, two, 97)))
  %Equal.sym(Mu(), Mk.Link(m, two, 97), Some{0}, b) : Yes(True{} && Mk.Nought(_))
  {==}

def same(+m: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +a: {Mk.Link(m, two, 96) == Mk.Link(w, two, 96) : Mu()}, +b: {Mk.Link(m, two, 97) == Mk.Link(w, two, 97) : Mu()}, h: Whole(m, two)) -> Whole(w, two):
  %a : Yes(Mk.Nought(_) && Mk.Nought(Mk.Link(w, two, 97)))
  %b : Yes(Mk.Nought(Mk.Link(m, two, 96)) && Mk.Nought(_))
  h

def kept(+two: Nat, +f: Ac.Fits(two), +vs: B.Vars(), +m: Mm.Buffers, +ws: B.Vars(), +m2: Mm.Buffers, +run: Td.Runs(vs, m, ws, m2), +may: Yes(Fi.Touches.may(Gr.U(two), Td.T0(vs, m))), +i: Nat, +l: {Nat.is_lt(i, 128n) == True{} : Bool}) -> {Mk.Link(m, two, Gr.U(i)) == Mk.Link(m2, two, Gr.U(i)) : Mu()}:
  %Gr.nat(Sl.Slice.links(two), i) : {Me.Read(m, 0, _) == Me.Read(m2, 0, _) : Mu()}
  Equal.sym(Mu(), Me.Read(m2, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))), Me.Read(m, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))), Ot.kept(Gr.U(two), vs, m, ws, m2, run, may, Gr.U(Nat.add(Sl.Slice.links(two), i)), Ot.past(two, f, i, l)))

def may.of(+two: Nat, +last: Bool, +m: Mm.Buffers, +vs: B.Vars(), h: Td.Ok(two, last, m, Td.T0(vs, m))) -> Yes(Fi.Touches.may(Gr.U(two), Td.T0(vs, m))):
  ((may, _), _) = h
  may

def turn.of(+two: Nat, +i: U32, +more: Bool, +last: Bool, +r: Ck.Rule, +vs: B.Vars(), +d: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +f: Ac.Fits(two), +rn: B.Runs(vs, two, d, i), +says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, d, m, d1, m2), +lk: Wy.Looks(Tr.Act.turn{}, two, d, m), mk: Lg.Makes(vs, m, d1, m2), h: Whole(m, two)) -> Whole(m2, two):
  (+ws, (+run, _)) = mk
  +may = {may.of(two, last, m, vs, Td.ok(two, last, more, r, i, vs, d, m, d1, m2, ws, rn, run, says, lk)) : Yes(Fi.Touches.may(Gr.U(two), Td.T0(vs, m)))}
  same(m, m2, two, kept(two, f, vs, m, ws, m2, run, may, 96n, {==}), kept(two, f, vs, m, ws, m2, run, may, 97n, {==}), h)

# LEMMA
def turn(+two: Nat, +i: U32, +more: Bool, +last: Bool, +r: Ck.Rule, +vs: B.Vars(), +d: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +gs: N.Halfs(), +f: Ac.Fits(two), +rn: B.Runs(vs, two, d, i), +says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, d, m, d1, m2), +lk: Wy.Looks(Tr.Act.turn{}, two, d, m), st: Tr.Step(Tr.Act.turn{}, two, d, m, d1, m2, gs), h: Whole(m, two)) -> Whole(m2, two):
  turn.of(two, i, more, last, r, vs, d, m, d1, m2, f, rn, says, lk, Lg.step(two, i, vs, d, m, d1, m2, gs, rn, st), h)

# the host writes no word behind the first 39 ones
def place(+x: Nat, +i: Nat) -> {Nat.add(39n, Nat.add(89n, Nat.add(i, x))) == Nat.add(Nat.add(128n, x), i) : Nat}:
  %K.add.comm(x, i) : {Nat.add(128n, _) == Nat.add(128n, Nat.add(x, i)) : Nat}
  {==}

def below(+x: Nat, +i: Nat, h: Gc.Lt(i, 128n)) -> Gc.Lt(Nat.add(89n, Nat.add(i, x)), Nat.add(217n, x)):
  K.le.lt(Nat.add(89n, Nat.add(i, x)), Nat.add(217n, x), Li.lin([x, i], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.k{89n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{217n}, Li.Ex.v{0n}}, {==}, (K.lt.le(i, 128n, h), {==})))

def puts(+two: Nat, +m: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +l: Gc.Lt(i, 128n), b: S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), m, 0, 39n, w, 0, 39n)) -> {Mk.Link(m, two, Gr.U(i)) == Mk.Link(w, two, Gr.U(i)) : Mu()}:
  +x = {Nat.mul(32n, two) : Nat}
  %Gr.nat(Sl.Slice.links(two), i) : {Me.Read(m, 0, _) == Me.Read(w, 0, _) : Mu()}
  %place(x, i) : {Me.Read(m, 0, Gr.U(_)) == Me.Read(w, 0, Gr.U(_)) : Mu()}
  Bh.both.at(Nat.add(217n, x), Nat.add(89n, Nat.add(i, x)), m, 0, 39n, w, below(x, i, l), b)

# LEMMA
def host(+two: Nat, +m: Mm.Buffers, +w: Mm.Buffers, p: N.Break.puts(m, w, two), h: Whole(m, two)) -> Whole(w, two):
  ((_, (_, (_, (_, (_, (+b, _)))))), _) = p
  same(m, w, two, puts(two, m, w, 96n, {==}, b), puts(two, m, w, 97n, {==}, b), h)
