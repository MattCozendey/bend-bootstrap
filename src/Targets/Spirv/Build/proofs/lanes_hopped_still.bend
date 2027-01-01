# What a turn to a function touches
# =================================
#
# As ./lanes_jump_calm.bend and ./lanes_behind_still.bend, for each operation that goes to a function (Hopped of ./lanes_hopped.bend), sure or not. LEMMA still: the memory, the arrays and the code are as they were, and control has its size

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/lane_same.bend as La
import ./lanes_over_run.bend as Ov
import ./lanes_sprung.bend as Sp
import ../../Machine/proofs/stores_both.bend as Bo
import ./lanes_state.bend as S
import ./lanes_jump_calm.bend as Jc
import ./lanes_track.bend as Tr
import ./lanes_behind_still.bend as Sl
import ./lanes_hopped.bend as Hh

def same.word(+v: Mm.Buffers, +pc: U32, +k: U32, +k2: U32, +r: {Me.Read(v, 3, pc) == Some{k} : Sp.Mu()}, +r2: {Me.Read(v, 3, pc) == Some{k2} : Sp.Mu()}, +s: Hh.Goes(U32.and(k, 255))) -> Hh.Goes(U32.and(k2, 255)):
  %(Tr.at.one(k, k2, Me.Read(v, 3, pc), r, r2) : {k == k2 : U32}) : Hh.Goes(U32.and(_, 255))
  s

def jump.case(+c: U32, h: Hh.Goes(c)) -> Jc.Yes(Jc.Case.calm(Jc.Ops(), U32.and(c, 127), 0)):
  match h:
    case Inl{Inl{+e}}:
      %Equal.sym(U32, U32.and(c, 127), 62, e) : Jc.Yes(Jc.Case.calm(Jc.Ops(), _, 0))
      {==}
    case Inl{Inr{Inl{+e}}}:
      %Equal.sym(U32, U32.and(c, 127), 63, e) : Jc.Yes(Jc.Case.calm(Jc.Ops(), _, 0))
      {==}
    case Inl{Inr{Inr{+e}}}:
      %Equal.sym(U32, U32.and(c, 127), 64, e) : Jc.Yes(Jc.Case.calm(Jc.Ops(), _, 0))
      {==}
    case Inr{Inl{+e}}:
      %Equal.sym(U32, U32.and(c, 127), 65, e) : Jc.Yes(Jc.Case.calm(Jc.Ops(), _, 0))
      {==}
    case Inr{Inr{+e}}:
      %Equal.sym(U32, U32.and(c, 127), 66, e) : Jc.Yes(Jc.Case.calm(Jc.Ops(), _, 0))
      {==}

def sw(+ws: Jc.Vs(), +m: Mm.Buffers, +c: U32, +hc: La.V(ws, Ma.Code(), c), +s: Hh.Goes(c)) -> Jc.Yes(Jc.All.calm(T.Code.touches(Ks.Turn.sw(), 0, 0, 0, ws, m))):
  +d = {Ma.Tested(Ks.Turn.tail()) : Sh.Code}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Sp.Low(), 0, ws, m), Some{U32.and(c, 127)}, Ov.code.is(ws, m, c, hc)) : Jc.Yes(Jc.All.calm(T.Next(_, x => Jc.Switch.on(Jc.Ops(), d, 0, 0, 0, ws, m, x))))
  Jc.both(T.Code.touches(Jc.Ops(), 0, U32.and(c, 127), 0, ws, m), T.After(Me.Code.run(Jc.Ops(), 0, U32.and(c, 127), 0, ws, m), us => ds => T.Code.touches(d, 0, 0, 0, us, ds)), Jc.cases(Jc.Ops(), 0, U32.and(c, 127), 0, ws, m, jump.case(c, s)),
    Jc.after(Me.Code.run(Jc.Ops(), 0, U32.and(c, 127), 0, ws, m), us => ds => T.Code.touches(d, 0, 0, 0, us, ds), +us => +ds => Jc.code(d, 0, 0, 0, us, ds, {==})))

def sw.at(+v: Mm.Buffers, +pc: U32, +ws: Jc.Vs(), +m: Mm.Buffers, +k: U32, +r: {Me.Read(v, 3, pc) == Some{k} : Maybe<&2, U32>}, +s: Hh.Goes(U32.and(k, 255)), h: Sp.Headed(v, pc, ws)) -> Jc.Yes(Jc.All.calm(T.Code.touches(Ks.Turn.sw(), 0, 0, 0, ws, m))):
  match h:
    case Tuple{+k2, Tuple{+r2, +c}}:
      sw(ws, m, U32.and(k2, 255), c, same.word(v, pc, k, k2, r, r2, s))

def turn(+vs: Jc.Vs(), +v: Mm.Buffers, +pc: U32, +k: U32, +full: La.Fits(vs), +hp: La.V(vs, Ma.Pc(), pc), +r: {Me.Read(v, 3, pc) == Some{k} : Maybe<&2, U32>}, +s: Hh.Goes(U32.and(k, 255))) -> Jc.Yes(Jc.All.calm(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))):
  Jc.seq(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, 0, vs, v, {==}, {==}, +ws => +ds => +q => sw.at(v, pc, ws, ds, k, r, s, Sp.headed(vs, v, pc, ws, ds, full, hp, q)))

def calm(d: S.Cpu, +two: Nat, +v: Mm.Buffers, +vm: Jc.Vs(), fm: Tr.From(two, vm, d), h: Hh.Hopped(d, v)) -> Jc.Yes(Jc.All.calm(Bo.Touches(Ma.Turn(), 0, vm, v))):
  match d fm h:
    case S.Cpu{+pc, _, _, _, _} Tuple{+f, Tuple{Tuple{+hp, _}, _}} Tuple{+k, Tuple{+r, +s}}:
      turn(vm, v, pc, k, Ov.fits.full(vm, f), hp, r, s)

# LEMMA
def still(+d: S.Cpu, +two: Nat, +v: Mm.Buffers, +vm: Jc.Vs(), +ws: Jc.Vs(), +v2: Mm.Buffers, +fm: Tr.From(two, vm, d), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}, +h: Hh.Hopped(d, v)) -> Sl.Still(v, v2):
  Sl.ran(v, vm, ws, v2, calm(d, two, v, vm, fm, h), Bo.run(Ma.Turn(), 0, vm, v, v, ws, v2, run, Sl.self(Bo.Touches(Ma.Turn(), 0, vm, v), v)))
