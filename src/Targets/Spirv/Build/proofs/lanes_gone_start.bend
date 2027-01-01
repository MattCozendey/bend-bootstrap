# A lane that left, in the memory of its pass
# ===========================================
#
# The lane waits for the offer i1 (the task Waits of ./lanes_gone_lists.bend), and the state says it in the memory cs. LEMMA many, LEMMA off: its room in the memory U of the pass, where the cells are another tree, as ./lanes_gone_turn.bend and ./lanes_gone_turn_off.bend ask.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_again_runs.bend as Ru
import ./lanes_again_step.bend as Sp
import ./lanes_ghost.bend as Gh
import ./lanes_ghost_lane.bend as Gx
import ./lanes_gives_facts.bend as Gf3
import ./lanes_gone_goes.bend as Gg
import ./lanes_gone_lists.bend as Gl
import ./lanes_gone_turn_off.bend as Gu3
import ./lanes_left_case.bend as Ca
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_tasks.bend as Tk
import ./lanes_rest_whole.bend as Rw
import ./lanes_state.bend as S
import ./lanes_waits_open.bend as O
import ./lanes_waits_top.bend as Wt

def Xs() -> Data:
  List<&2, U32>

def real.at(+y: Rt.Layout, cl: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +e: {W.Size(u, 1) == W.Size(cs, 1) : Maybe<&2, U32>}, h: N.Cells.real(y, cs, cl)) -> N.Cells.real(y, u, cl):
  match cl h:
    case S.Cells{_, _, _, _} Tuple{+a, Tuple{+n, Tuple{+b, +d}}}:
      (a, (n, (Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(cs, 1), Some{n}, e, b), d)))

# LEMMA
def real(+g: N.Prog, +cl: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +id: Nat, +i: U32, +y: U32, +gh: Gx.Ghost(g, cl, cs, u, id, i, y)) -> N.Cells.real(N.Prog.layout(g), u, cl):
  match gh:
    case Tuple{Tuple{+o, _}, Tuple{+ce, _}}:
      real.at(N.Prog.layout(g), cl, cs, u, Gh.size.cells(cs, u, o), Gx.real(g, cl, cs, ce))

def leaves(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +ob: Nat, +said: Re.Nats(), +cl: S.Cells, +u: Mm.Buffers, +k: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: List<&2, S.Entry>, h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, wd}, ob, said, cl, u, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es))) -> Hp.Ex(U32, b => N.Task.leaves(g, b, e, said, cl, u, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es))):
  match h:
    case Inl{x}:
      Empty.absurd(Hp.Ex(U32, b => N.Task.leaves(g, b, e, said, cl, u, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es))), x)
    case Inr{Inl{x}}:
      Empty.absurd(Hp.Ex(U32, b => N.Task.leaves(g, b, e, said, cl, u, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es))), x)
    case Inr{Inr{Inl{x}}}:
      (r, x)
    case Inr{Inr{Inr{Inl{x}}}}:
      (N.Other(r), x)
    case Inr{Inr{Inr{Inr{Inl{Tuple{x, _}}}}}}:
      Empty.absurd(Hp.Ex(U32, b => N.Task.leaves(g, b, e, said, cl, u, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es))), x)
    case Inr{Inr{Inr{Inr{Inr{x}}}}}:
      Empty.absurd(Hp.Ex(U32, b => N.Task.leaves(g, b, e, said, cl, u, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es))), x)

def task(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: List<&2, S.Entry>, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +dd: Mm.Buffer, +own: Nat, +hf: U32, +y1: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, hf, y1), +w64: Gc.Le(wd, 64n), +de: Tk.Dealt(g, N.Other(Me.Bit(c)), cl, cs), +ti: N.Task.in(Ca.Ts(b, a), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)), mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> Hp.Ex(U32, z => N.Task.leaves(g, z, e, S.Said.ids(N.All.said(a)), cl, Ru.U(cs, dd), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es))):
  leaves(Ca.Ix(b, j), g, q, s, Me.Bit(c), e, wd, 1n+k, S.Said.ids(N.All.said(a)), cl, Ru.U(cs, dd), k, id, o, fs, i1, o1, r1, f1, es, Gf3.at(Re.Tasks.but(Ca.Ts(b, a), 0n), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es), Ca.Ix(b, j), O.T(g, q, s, c, e, wd), 1n+k, S.Said.ids(N.All.said(a)), cl, Ru.U(cs, dd),
    Gx.tasks(Ca.Ix(b, j), g, q, s, Me.Bit(c), e, wd, 1n+k, Ca.Ts(b, a), S.Said.ids(N.All.said(a)), cl, cs, Ru.U(cs, dd), own, hf, y1, w64, Sp.bit(c), gh, de, Wt.tasks(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo)),
    Rw.inner(Ca.Ts(b, a), 0n, 1n+k, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es), {==}, {==}, ti)))

def many.at(+g: N.Prog, +e: U32, +said: Re.Nats(), +cl: S.Cells, +u: Mm.Buffers, +k: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: List<&2, S.Entry>, +re: N.Cells.real(N.Prog.layout(g), u, cl), +ps: N.Spaces.pages(N.Cells.lanes(cl), N.Prog.layout(g)), h: Hp.Ex(U32, z => N.Task.leaves(g, z, e, said, cl, u, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)))) -> Gg.Goes(g, k, S.Own{id, o, fs}, es, i1, cl, u, e):
  match h:
    case Tuple{+b, h1}:
      Gg.goes(g, b, e, said, cl, u, k, S.Own{id, o, fs}, es, i1, o1, r1, f1, re, ps, h1)

def off.at(+g: N.Prog, +e: U32, +said: Re.Nats(), +cl: S.Cells, +u: Mm.Buffers, +k: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: List<&2, S.Entry>, +re: N.Cells.real(N.Prog.layout(g), u, cl), h: Hp.Ex(U32, z => N.Task.leaves(g, z, e, said, cl, u, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)))) -> Gu3.Goes(g, k, S.Own{id, o, fs}, es, i1, cl, u, e):
  match h:
    case Tuple{+b, h1}:
      Gu3.goes(g, b, e, said, cl, u, k, S.Own{id, o, fs}, es, i1, o1, r1, f1, re, h1)

# LEMMA
def many(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: List<&2, S.Entry>, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +dd: Mm.Buffer, +own: Nat, +hf: U32, +y1: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, hf, y1), +w64: Gc.Le(wd, 64n), +de: Tk.Dealt(g, N.Other(Me.Bit(c)), cl, cs), +ti: N.Task.in(Ca.Ts(True{}, a), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)), mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, cl), +ps: N.Spaces.pages(N.Cells.lanes(cl), N.Prog.layout(g))) -> Gg.Goes(g, k, S.Own{id, o, fs}, es, i1, cl, Ru.U(cs, dd), e):
  many.at(g, e, S.Said.ids(N.All.said(a)), cl, Ru.U(cs, dd), k, id, o, fs, i1, o1, r1, f1, es, real(g, cl, cs, Ru.U(cs, dd), own, hf, y1, gh), ps, task(g, q, s, c, e, wd, d, k, w0, most, a, j, us, id, o, fs, i1, o1, r1, f1, es, vs, bs, cs, True{}, cl, dd, own, hf, y1, gh, w64, de, ti, mo))

# LEMMA
def off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +es: List<&2, S.Entry>, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +dd: Mm.Buffer, +own: Nat, +hf: U32, +y1: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, hf, y1), +w64: Gc.Le(wd, 64n), +de: Tk.Dealt(g, N.Other(Me.Bit(c)), cl, cs), +ti: N.Task.in(Ca.Ts(False{}, a), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)), mo: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, False{}, cl)) -> Gu3.Goes(g, k, S.Own{id, o, fs}, es, i1, cl, Ru.U(cs, dd), e):
  off.at(g, e, S.Said.ids(N.All.said(a)), cl, Ru.U(cs, dd), k, id, o, fs, i1, o1, r1, f1, es, real(g, cl, cs, Ru.U(cs, dd), own, hf, y1, gh), task(g, q, s, c, e, wd, d, k, w0, most, a, j, us, id, o, fs, i1, o1, r1, f1, es, vs, bs, cs, False{}, cl, dd, own, hf, y1, gh, w64, de, ti, mo))
