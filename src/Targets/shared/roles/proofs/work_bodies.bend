# What the code of a call does in a helper
# ========================================
#
# The rounds of any/ say it for the functions of a role, with what the heap keeps (Since of any/since.bend). Here they are as Runs of work_step.bend: for
# Rt.eval, Rt.apply and Rt.call, for a block of the program, and for the block of Array.new.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/found.bend as Fo
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ./any/fine.bend as Hv
import ./any/sim_block.bend as Bk9
import ./any/sim_rapply2.bend as Ra9
import ./any/sim_rcall.bend as Rl9
import ./any/sim_round.bend as Rd9
import ./any/sim_rsplit.bend as Re9
import ./any/sim_spec.bend as Ss9
import ./any/since.bend as Nw
import ./block_entry.bend as Be
import ./main_end_spec.bend as Me
import ./run_keeps.bend as Rk
import ./state.bend as Sa
import ./steps.bend as St
import ./work_enter.bend as We
import ./work_round.bend as Wd
import ./work_step.bend as Ws
import ./work_turn.bend as Wt

def Funs() -> Data:
  List<&2, Nt.Fun>

def Wds() -> Data:
  List<&2, Nt.Wd>

# The heap
# --------

def hp.at(r: Gc.Regs, +s: Gc.Regs, +b: Nat, +e: {s == Hp.Regs.at(r, b) : Gc.Regs}, h: Gc.Le(Gc.Regs.hp(r), Gc.Regs.hp(s))) -> Gc.Le(Gc.Regs.hp(r), b):
  match r h:
    case Gc.Regs{+hp, +l, +f, +t, +p, +u, +d, +n} h:
      +q = Equal.cong(Gc.Regs, Nat, x => Gc.Regs.hp(x), s, Gc.Regs{b, l, f, t, p, u, d, n}, e)
      %q : Gc.Le(hp, _)
      h

# the words from 24 to the first cell
def Words(+x: Ss.Fix) -> Nat:
  Nw.Count(x)

def after(+x: Ss.Fix, h0: Ss.Here, h: Ss.Here, s: Nw.Since(x, h0, h)) -> Rk.After(Words(x), h0, h):
  match h0 h s:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, +r2, _, _, _} Tuple{_, Tuple{Tuple{kp, Tuple{_, Tuple{+b, Tuple{+e, _}}}}, Tuple{lo, up}}}:
      (kp, (lo, (b, (e, hp.at(r, r2, b, e, up)))))

# The next call
# -------------

# a bound of the steps of a code: those of a code that is too short, and the step to the next call
def Bound(+x: Ss.Fix) -> Nat:
  Nat.add(Sn.Code.steps(x), 1n)

def Fix.of(r: Sa.Role) -> Ss.Fix:
  match r:
    case Sa.Role{x, _, _, _, _, _}:
      x

def comes(+x: Ss.Fix, +gs: Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +h0: Ss.Here, +d: Ss.Call, +p: Nat, +e: Nt.Res, c: Ss9.Is.call(gs, h0, x, d, p, e)) -> Wd.Comes(Sa.Role{x, gs, b, s, cs, q}, Words(x), h0, d, p, e):
  (+g, (+ws, (+h, (eq, (nm, (ti, (al, (gd, si)))))))) = c
  (g, (ws, (h, (eq, ((nm, (ti, (al, gd))), after(x, h0, h, si))))))

# The rounds
# ----------

def fuel(+x: Ss.Fix, +n: Nat, +p: Nat, f: Rd.Fuel(n, 1n, p)) -> St.Fuel(Bound(x), n, p):
  Ws.fuel.more(Sn.Code.steps(x), 1n, n, p, f)

# FACT: a round of any/ is a turn of the helper
def turn(+x: Ss.Fix, +gs: Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +h0: Ss.Here, +n: Nat, +c: Ss.Call, +e: Nt.Res, z: Rd9.Round(gs, h0, x, Sn.Code.steps(x), 1n, n, c, e)) -> Wt.Turn(Sa.Role{x, gs, b, s, cs, q}, Words(x), h0, Bound(x), n, c, e):
  match z:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{_, a}}}:
      Inr{Inl{Inr{a}}}
    case Inr{Inr{Inl{Tuple{eq, l}}}}:
      Inr{Inr{Inl{(eq, K.lt.add(n, Sn.Code.steps(x), 1n, l))}}}
    case Inr{Inr{Inr{Inl{Tuple{m, _}}}}}:
      Inr{Inl{Inl{m}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{+i, Tuple{+u, Tuple{+d, Tuple{+p, Tuple{ph, Tuple{st, Tuple{en, Tuple{_, Tuple{fu, cm}}}}}}}}}}}}}}:
      Inr{Inr{Inr{Inl{(i, (u, (d, (p, (ph, (st, (en, (fuel(x, n, p, fu), comes(x, gs, b, s, cs, q, h0, d, p, e, cm)))))))))}}}}
    case Inr{Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+p, Tuple{st, Tuple{go, Tuple{lt, Tuple{_, Tuple{fu, cm}}}}}}}}}}}}:
      Inr{Inr{Inr{Inr{(d, (p, (st, (go, (lt, (fuel(x, n, p, fu), comes(x, gs, b, s, cs, q, h0, d, p, e, cm)))))))}}}}

# for a block: Flow goes from the start of its code
def turn.ends(+x: Ss.Fix, +gs: Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +h0: Ss.Here, +n: Nat, +c: Ss.Call, +t: Fl.Step, +et: {Ss.Call.step(Ss.Fix.bs(x), c) == t : Fl.Step}, +e: Nt.Res, z: Ss9.Ends(gs, h0, x, Sn.Code.steps(x), 1n, n, t, e)) ->
  Wt.Turn(Sa.Role{x, gs, b, s, cs, q}, Words(x), h0, Bound(x), n, c, e):
  match z:
    case Inl{w}:
      Inl{(%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), t, et) : Ss.Ends.wrong(x, _); w)}
    case Inr{Inl{Tuple{_, a}}}:
      Inr{Inl{Inr{a}}}
    case Inr{Inr{Inl{Tuple{eq, l}}}}:
      Inr{Inr{Inl{(eq, K.lt.add(n, Sn.Code.steps(x), 1n, l))}}}
    case Inr{Inr{Inr{Inl{Tuple{m, _}}}}}:
      Inr{Inl{Inl{m}}}
    case Inr{Inr{Inr{Inr{Tuple{+i, Tuple{+u, Tuple{+d, Tuple{+p, Tuple{ph, Tuple{st, Tuple{tl, Tuple{fu, cm}}}}}}}}}}}}:
      Inr{Inr{Inr{Inl{(i, (u, (d, (p, ((%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), t, et) : Ss.Path(i, Ss.Fix.bs(x), _, u); ph), (st, (Inl{tl}, (fuel(x, n, p, fu), comes(x, gs, b, s, cs, q, h0, d, p, e, cm)))))))))}}}}

# The calls of the runtime
# ------------------------

def eval.at(+x: Ss.Fix, +gs: Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +fx: Ss.Fix.fine(x), +ag: Hv.Fine(gs), +v: Fl.Val, +fs: Be.Fms(), +ws: Wds(), +h: Ss.Here, +n: Nat, hp: Ws.Heap(Sa.Role{x, gs, b, s, cs, q}, Ss.Call.eval{v, fs}, ws, h), +room: Ss.Here.room(h, Nat.add(3n, Fl.Split.room()))) ->
  Wt.Turn(Sa.Role{x, gs, b, s, cs, q}, Words(x), h, Bound(x), n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), ws, Ss.Here.state(h), gs)):
  match hp:
    case Tuple{+live, Tuple{+all, +good}}:
      turn(x, gs, b, s, cs, q, h, n, Ss.Call.eval{v, fs}, Nt.Ins.run(n, Dp.Eval.code(), ws, Ss.Here.state(h), gs), Re9.body(gs, ag, x, fx, n, v, fs, good, h, live, room, ws, all))

def apply.at(+x: Ss.Fix, +gs: Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +fx: Ss.Fix.fine(x), +t: Bool, +v: Fl.Val, +u: Fl.Val, +fs: Be.Fms(), +ws: Wds(), +h: Ss.Here, +n: Nat, hp: Ws.Heap(Sa.Role{x, gs, b, s, cs, q}, Ss.Call.apply{t, v, u, fs}, ws, h), +room: Ss.Here.room(h, 3n)) ->
  Wt.Turn(Sa.Role{x, gs, b, s, cs, q}, Words(x), h, Bound(x), n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, Dp.Apply.code(t), ws, Ss.Here.state(h), gs)):
  match hp:
    case Tuple{+live, Tuple{+all, +good}}:
      turn(x, gs, b, s, cs, q, h, n, Ss.Call.apply{t, v, u, fs}, Nt.Ins.run(n, Dp.Apply.code(t), ws, Ss.Here.state(h), gs), Ra9.body(gs, t, x, fx, n, v, u, fs, good, h, live, room, ws, all))

def call.at(+x: Ss.Fix, +gs: Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +fx: Ss.Fix.fine(x), +t: Bool, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: Be.Fms(), +ws: Wds(), +h: Ss.Here, +n: Nat, hp: Ws.Heap(Sa.Role{x, gs, b, s, cs, q}, Ss.Call.call{t, lb, v, u, fs}, ws, h), +room: Ss.Here.room(h, 3n)) ->
  Wt.Turn(Sa.Role{x, gs, b, s, cs, q}, Words(x), h, Bound(x), n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Dp.Call.code(t), ws, Ss.Here.state(h), gs)):
  match hp:
    case Tuple{+live, Tuple{+all, +good}}:
      turn(x, gs, b, s, cs, q, h, n, Ss.Call.call{t, lb, v, u, fs}, Nt.Ins.run(n, Dp.Call.code(t), ws, Ss.Here.state(h), gs), Rl9.body(gs, t, x, fx, n, lb, v, u, fs, good, h, live, room, ws, all))

# the parts of a good call of a block
def good.way(+w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms(), g: Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs))) -> Ss.T(Ss.Way.suits(w, vs)):
  K.and.l(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), g))

def good.vals(+w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms(), g: Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs))) -> Ss.T(Re.Val.is_good(vs, Re.Place.held{})):
  K.and.r(Ss.Way.suits(w, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), g))

def good.frames(+w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms(), g: Ss.T(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs))) -> Ss.T(Re.Frames.are_good(fs)):
  K.and.r(Ss.Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), g)

def ends.at(+x: Ss.Fix, +gs: Funs(), +fx: Ss.Fix.fine(x), +ag: Hv.Fine(gs), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms(), +c2: Fl.Code, +c0: Nt.Ins, +find: Fo.In(Ss.Fix.bs(x), Fl.Block{f, w, Be.Len(vs), c2}), +fits: Ss.T(Fl.Code.fits(c2, U32.to_nat(Fs.Room.most()))),
  +ws: Wds(), +h: Ss.Here, +n: Nat, +live: Ss.Here.live(x, h), +all: Ss.Here.all(h, Re.Block.trees(w, f, vs, fs), ws), +room: Ss.Here.room(h, Fl.Code.room(c2)), +gw: Ss.T(Ss.Way.suits(w, vs)), +gv: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +gf: Ss.T(Re.Frames.are_good(fs)), bd: Be.Body(Ss.Fix.bs(x), f, w, vs, c2, c0)) ->
  Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(n, c0, ws, Ss.Here.state(h), gs)):
  match bd:
    case Inl{+e}:
      %Equal.sym(Nt.Ins, c0, Sn.Gen.code(E.Way.gen(w, Be.Len(vs), c2)), e) : Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(n, _, ws, Ss.Here.state(h), gs))
      Bk9.plain.body(gs, ag, x, fx, U32.to_nat(Fs.Room.most()), w, vs, fs, f, gf, gv, gw, c2, fits, n, h, ws, live, room, all)
    case Inr{Tuple{+t, Tuple{+blks, Tuple{+ew, Tuple{+eb, +e}}}}}:
      %Equal.sym(Nt.Ins, c0, Be.Fast(vs, c2), e) : Ss9.Ends(gs, h, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{c2, vs, fs}}, Nt.Ins.run(n, _, ws, Ss.Here.state(h), gs))
      Bk9.fast.body(gs, ag, x, fx, U32.to_nat(Fs.Room.most()), t, blks, vs, fs, f, gf, gv, (%ew : Ss.T(Ss.Way.suits(_, vs)); gw), c2, (%ew : Fo.In(Ss.Fix.bs(x), Fl.Block{f, _, Be.Len(vs), c2}); find), eb, fits, n, h, ws, live, room, (%ew : Ss.Here.all(h, Re.Block.trees(_, f, vs, fs), ws); all))

def block.at(+x: Ss.Fix, +gs: Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +fx: Ss.Fix.fine(x), +ag: Hv.Fine(gs), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms(), +c2: Fl.Code, +c0: Nt.Ins, +find: Fo.In(Ss.Fix.bs(x), Fl.Block{f, w, Be.Len(vs), c2}),
  +step: {Ss.Block.step(w, Fl.Block.find(Ss.Fix.bs(x), f), vs, fs) == Fl.Step.next{Fl.State{c2, vs, fs}} : Fl.Step}, +fits: Ss.T(Fl.Way.fits(w, Be.Len(vs)) && Fl.Code.fits(c2, U32.to_nat(Fs.Room.most()))), +ws: Wds(), +h: Ss.Here, +n: Nat, hp: Ws.Heap(Sa.Role{x, gs, b, s, cs, q}, Ss.Call.block{f, w, vs, fs}, ws, h), +room: Ss.Here.room(h, Fl.Code.room(c2)),
  +bd: Be.Body(Ss.Fix.bs(x), f, w, vs, c2, c0)) -> Wt.Turn(Sa.Role{x, gs, b, s, cs, q}, Words(x), h, Bound(x), n, Ss.Call.block{f, w, vs, fs}, Nt.Ins.run(n, c0, ws, Ss.Here.state(h), gs)):
  match hp:
    case Tuple{+live, Tuple{+all, +good}}:
      turn.ends(x, gs, b, s, cs, q, h, n, Ss.Call.block{f, w, vs, fs}, Fl.Step.next{Fl.State{c2, vs, fs}}, step, Nt.Ins.run(n, c0, ws, Ss.Here.state(h), gs),
        ends.at(x, gs, fx, ag, f, w, vs, fs, c2, c0, find, K.and.r(Fl.Way.fits(w, Be.Len(vs)), Fl.Code.fits(c2, U32.to_nat(Fs.Room.most())), fits), ws, h, n, live, all, room, good.way(w, vs, fs, good), good.vals(w, vs, fs, good), good.frames(w, vs, fs, good), bd))

def Fine(r: Sa.Role) -> Data:
  match r:
    case Sa.Role{+x, +gs, _, _, _, _}:
      K.P2(Ss.Fix.fine(x), Hv.Fine(gs))

# FACT
def eval(r: Sa.Role, +fine: Fine(r), +v: Fl.Val, +fs: Be.Fms()) -> Ws.Runs(r, Words(Fix.of(r)), Ss.Call.eval{v, fs}, Nat.add(3n, Fl.Split.room()), Dp.Eval.code(), Bound(Fix.of(r))):
  match r fine:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{+fx, +ag}:
      +ws => +h => +n => +hp => +room =>
        eval.at(x, gs, b, s, cs, q, fx, ag, v, fs, ws, h, n, hp, room)

def apply(r: Sa.Role, +fine: Fine(r), +t: Bool, +v: Fl.Val, +u: Fl.Val, +fs: Be.Fms()) -> Ws.Runs(r, Words(Fix.of(r)), Ss.Call.apply{t, v, u, fs}, 3n, Dp.Apply.code(t), Bound(Fix.of(r))):
  match r fine:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{+fx, _}:
      +ws => +h => +n => +hp => +room =>
        apply.at(x, gs, b, s, cs, q, fx, t, v, u, fs, ws, h, n, hp, room)

def call(r: Sa.Role, +fine: Fine(r), +t: Bool, +lb: List<&2, Word(8n)>, +v: Fl.Val, +u: Fl.Val, +fs: Be.Fms()) -> Ws.Runs(r, Words(Fix.of(r)), Ss.Call.call{t, lb, v, u, fs}, 3n, Dp.Call.code(t), Bound(Fix.of(r))):
  match r fine:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{+fx, _}:
      +ws => +h => +n => +hp => +room =>
        call.at(x, gs, b, s, cs, q, fx, t, lb, v, u, fs, ws, h, n, hp, room)

# FACT: a block of the program
def block(r: Sa.Role, +fine: Fine(r), +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms(), +c2: Fl.Code, +c0: Nt.Ins, +find: Fo.In(Wd.Role.bs(r), Fl.Block{f, w, Be.Len(vs), c2}), +step: {Ss.Block.step(w, Fl.Block.find(Wd.Role.bs(r), f), vs, fs) == Fl.Step.next{Fl.State{c2, vs, fs}} : Fl.Step},
  +fits: Ss.T(Fl.Way.fits(w, Be.Len(vs)) && Fl.Code.fits(c2, U32.to_nat(Fs.Room.most()))), +bd: Be.Body(Wd.Role.bs(r), f, w, vs, c2, c0)) -> Ws.Runs(r, Words(Fix.of(r)), Ss.Call.block{f, w, vs, fs}, Fl.Code.room(c2), c0, Bound(Fix.of(r))):
  match r fine:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{+fx, +ag}:
      +ws => +h => +n => +hp => +room =>
        block.at(x, gs, b, s, cs, q, fx, ag, f, w, vs, fs, c2, c0, find, step, fits, ws, h, n, hp, room, bd)
