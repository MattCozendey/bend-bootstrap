# The start of the next turn in a lane
# ====================================
#
# Rt.alloc made room for the input and the host put its bytes there (last_alloc.bend of ../../../../Compiler/Select/proofs/own). FACT first: then Rt.run comes to the code of Rt.turn, in 2 steps and one for each byte, and from
# there to the first call of the turn, or it is stuck there as Flow is (lane_open.bend). The heap at this call is one of the lane, and the places where the lane never writes have the words that they had, but for the bottom frame.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/own/deep.bend as Dp
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_runs.bend as Lr
import ../../../../Compiler/Select/proofs/own/begin_found.bend as Bf
import ../../../../Compiler/Select/proofs/own/own_turn_spec.bend as TsN
import ./lane_open.bend as Lo

def Words() -> Data:
  List<&2, Nt.Wd>

def No() -> Gc.Lim:
  Gc.Lim.none{}

def Len(+i: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), i)

# the lane l, whose memory is m now, with the registers r at the start and us behind them
def Now(+l: Ls.Lane(), +r: Gc.Regs, +pg: Nat, +us: Words(), +m: Words()) -> Ow.Own:
  Ow.Own.lane{Ls.q(l), Ls.ks(l), Ls.ens(l), r, m, us, Ls.ts(l), pg}

def Here.now(+l: Ls.Lane(), +r: Gc.Regs, +pg: Nat, +us: Words(), h: Ss.Here) -> Ow.Own:
  match h:
    case Ss.Here{+m, _, _, _, _}:
      Now(l, r, pg, us, m)

def Here.rest(+o: Ow.Own, h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, _, _, _, _}:
      Bf.Rest(o, m)

# the steps up to the code of Rt.turn
def Steps(+i: List<&2, Word(8n)>) -> Nat:
  2n+Len(i)

# fs: the program; f: what waits for the input; a: where it is
def First(+l: Ls.Lane(), +x: Ss.Fix, +us: Words(), +fs: List<&2, Nt.Fun>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +a: Nat) -> Type:
  Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, Gc.And(SsQ.Here.tight(Here.now(l, r, Hp.Eng.pages(g), us, h), x, h), Here.rest(Lr.With(l, r, Hp.Eng.pages(g), us), h)), b =>
    Sigma<&1, &1, (@+p: Nat -> Gc.And({Ts.Turn.run(Nat.add(Steps(i), p), a, Len(i), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs) == Nt.Ins.run(p, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r, Hp.Eng.pages(g), us), h), fs) : Nt.Res},
      Lo.Opens(Here.now(l, r, Hp.Eng.pages(g), us, h), fs, h, x, f, i, p, Leg.run(p, Ts.Turn.code(), [w], SsQ.Here.state(Here.now(l, r, Hp.Eng.pages(g), us, h), h), fs)))), u =>
        (@+p: Nat -> Gc.Lt(p, Steps(i)) -> {Ts.Turn.run(p, a, Len(i), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs) == Nt.Res.more{} : Nt.Res})>>>>

def stays(+ps: List<&2, Gc.Spot>, +m: Words()) -> Sh.Stays(ps, m, m):
  (Kp.same.refl(ps, m), {==})

def tight(+l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +us: Words(), +r0: Gc.Regs, +pg: Nat, +z: Gc.Tree, +i: List<&2, Word(8n)>, +fl: Nt.Wd, +few: Ri.Flat(fl, max), +w: Nt.Wd, h: Ss.Here, b: TsN.Begun(Lr.With.deep(l, r0, pg, us), y, No(), max, fl, z, i, h, w)) ->
  Gc.And(SsQ.Here.tight(Here.now(l, r0, pg, us, h), Ss.Fix{y, No(), max, st, ps}, h), Here.rest(Lr.With(l, r0, pg, us), h)):
  match h b:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{Tuple{live, Tuple{fe, rest}}, Tuple{room, _}}:
      (((live, ((%Equal.sym(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), fl, fe) : Ri.Flat(_, max); few), (stays(Ls.ks(l), m), stays(Ls.ts(l), m)))), room), rest)

def opens(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +us: Words(), +fs: List<&2, Nt.Fun>, +r0: Gc.Regs, +pg: Nat, +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +fl: Nt.Wd, +w: Nt.Wd, h: Ss.Here, +p: Nat,
  live: SsQ.Here.tight(Here.now(l, r0, pg, us, h), Ss.Fix{y, No(), max, st, ps}, h), b: TsN.Begun(Lr.With.deep(l, r0, pg, us), y, No(), max, fl, Op.Next.tree(f), i, h, w)) ->
  Lo.Opens(Here.now(l, r0, pg, us, h), fs, h, Ss.Fix{y, No(), max, st, ps}, f, i, p, Leg.run(p, Ts.Turn.code(), [w], SsQ.Here.state(Here.now(l, r0, pg, us, h), h), fs)):
  match h b:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{_, Tuple{_, Tuple{hn, Tuple{hw, Tuple{hk, _}}}}}:
      Lo.opens(Now(l, r0, pg, us, m), fs, f, Ss.Fix{y, No(), max, st, ps}, (fine, Unit{}), p, i, Ss.Here{m, r, g, new, old}, live, good, hn, w, hw, hk)

def first.of(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +us: Words(), +fs: List<&2, Nt.Fun>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)), +i: List<&2, Word(8n)>, +a: Nat, +fl: Nt.Wd, +few: Ri.Flat(fl, max),
  s: Sigma<&1, &1, Nt.Wd, w => Sigma<&1, &1, Ss.Here, h => Sigma<&1, &1, TsN.Begun(Lr.With.deep(l, r, Hp.Eng.pages(g), us), y, No(), max, fl, Op.Next.tree(f), i, h, w), b =>
    Sigma<&1, &1, (@+p: Nat -> {Ts.Turn.run(Nat.add(2n+Len(i), p), a, Len(i), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs) == Nt.Ins.run(p, Ts.Turn.code(), [w], SsQ.Here.state(Lr.With(l, r, Hp.Eng.pages(g), us), h), fs) : Nt.Res}), u =>
      (@+p: Nat -> Gc.Lt(p, 2n+Len(i)) -> {Ts.Turn.run(p, a, Len(i), Ow.state(Lr.With(l, r, Hp.Eng.pages(g), us), m, r, g), fs) == Nt.Res.more{} : Nt.Res})>>>>) -> First(l, Ss.Fix{y, No(), max, st, ps}, us, fs, m, r, g, f, i, a):
  (+w, (+h, (+b, (goes, less)))) = s
  +pg = Hp.Eng.pages(g)
  +t = {tight(l, y, max, st, ps, us, r, pg, Op.Next.tree(f), i, fl, few, w, h, b) : Gc.And(SsQ.Here.tight(Here.now(l, r, pg, us, h), Ss.Fix{y, No(), max, st, ps}, h), Here.rest(Lr.With(l, r, pg, us), h))}
  (w, (h, (t, (+p => (goes(p), opens(l, y, fine, max, st, ps, us, fs, r, pg, f, good, i, fl, w, h, p, L.fst(SsQ.Here.tight(Here.now(l, r, pg, us, h), Ss.Fix{y, No(), max, st, ps}, h), Here.rest(Lr.With(l, r, pg, us), h), t), b)), less))))

def flats(-l: Ls.Lane(), -y: Rt.Layout, -max: Nat, -z: Gc.Tree, -i: List<&2, Word(8n)>, -a: Nat, -ws: Words(), -m: Words(), -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, h: Dp.Input.is(Ls.at(l, r, Hp.Eng.pages(g)), y, No(), max, z, i, a, Hp.Turned.goes{ws, m, r, g, new, old})) -> Ow.Flats(Ls.own(l), m, max):
  (_, (_, (_, (_, (_, (_, (f, _))))))) = h
  f

# FACT first
def first(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +us: Words(), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(W.Funs(y), fs), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +f: Maybe<&2, Fl.Val>, +good: Ss.T(Op.Next.is_good(f)),
  +i: List<&2, Word(8n)>, +a: Nat, +ws: Words(), +input: Dp.Input.is(Ls.at(l, r, Hp.Eng.pages(g)), y, No(), max, Op.Next.tree(f), i, a, Hp.Turned.goes{ws, m, r, g, new, old})) -> First(l, Ss.Fix{y, No(), max, st, ps}, us, fs, m, r, g, f, i, a):
  +fl = Nt.Mem.get(m, Nt.Flat.at())
  +fs9 = {flats(l, y, max, Op.Next.tree(f), i, a, ws, m, r, g, new, old, input) : Ow.Flats(Ls.own(l), m, max)}
  first.of(l, y, fine, max, st, ps, us, fs, m, r, g, f, good, i, a, fl, Ow.flats.arr(Ls.own(l), m, max, fs9),
    Lr.starts(l, y, fine, max, us, fs, linked, m, r, g, new, old, Op.Next.tree(f), i, a, ws, fl, Bf.since.flats(Lr.With(l, r, Hp.Eng.pages(g), us), m, max, fs9), input, Ri.next.free(f)))
