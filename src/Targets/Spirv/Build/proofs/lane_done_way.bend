# The end of a turn, in turns of the machine
# ==========================================
#
# FACT ends: from a lane at the call of Rt.done, whatever the host answers, the machine comes before the return of the status that the turn ends with, or before that of no more memory; what it says to the host is then in the
# memory. From ./lane_last.bend and `way` of ../../Link/proofs/lane_ways.bend. The number of steps is Ds.Done.steps, so no premise says that Native has enough of them.
#
# The premises h and pe allow the registers of a lane (Regs of ../../Link/proofs/state.bend, Reg.is_valid of ../../Link/proofs/valid.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Se
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_runs.bend as Lr
import ../../../../Compiler/Select/proofs/own/own_done_spec.bend as DsN
import ../../../../Compiler/Select/proofs/own/own_done_ends.bend as DeN
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/walk.bend as Hw
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/rel.bend as Lr9
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ins_turns.bend as Tu
import ../../Link/proofs/lane_ways.bend as Wa
import ./lanes_block.bend as Bl
import ./lane_here.bend as He
import ./lane_last.bend as La
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_runs.bend as Ru

def Words() -> Data:
  List<&2, Nt.Wd>

# Where the walk begins. known: with the variables vs and the buffers v, and what the host does from there on. along: at the machine z with the buffers v, and the lane has made the steps as since then (./lanes_runs.bend)
type Begin is Data:
  Begin{ev: I.Env, vs: Hw.Vs(), v: Mm.Buffers, b: Nat, ts: Tu.Rounds(), gs: Tu.Grants()}
  Begin.along{ev: I.Env, z: S.Cpu, v: Mm.Buffers, as: Tr.Acts()}

def Begin.ev(a: Begin) -> I.Env:
  match a:
    case Begin{ev, _, _, _, _, _}:
      ev
    case Begin.along{ev, _, _, _}:
      ev

# The answers oks of the engine are those of the host. Along a schedule nothing is said of them
def Fits(a: Begin, +oks: List<&2, Bool>) -> Data:
  match a:
    case Begin{+ev, _, _, _, _, +gs}:
      Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), gs, oks)
    case Begin.along{_, _, _, _}:
      Unit

# the machine comes to the end e
def End(a: Begin, +e: Wk.Aim) -> Data:
  match a:
    case Begin{+ev, +vs, +v, +b, +ts, +gs}:
      Tu.Ends(e, vs, v, b, ts, gs, ev)
    case Begin.along{+ev, +z, +v, +as}:
      Ru.Reaches(e, ev, z, v, as)

# before the return of the word w, in the state s
def Last(+a: Begin, +w: Nt.Wd, +s: Nt.State) -> Data:
  End(a, Wk.Aim.last{w, s})

# where the run of n steps of the code c goes, there the machine comes
def Follows(+T: Begin, +n: Nat, +us: Words(), +c: Nt.Ins, +st: I.St) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Fits(T, oks), @+a: Wk.Aim -> Wa.Natural(a, n, c, us, I.St.nt(st, Begin.ev(T), oks), I.Env.fs(Begin.ev(T))) -> End(T, a))>

def along.of(+ev: I.Env, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +n: Nat, +us: Words(), +c: Nt.Ins, +st: I.St, h: Sigma<&2, &1, List<&2, Bool>, oks => @+a: Wk.Aim -> Wa.Natural(a, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) -> Ru.Reaches(a, ev, z, v, as)>) -> Follows(Begin.along{ev, z, v, as}, n, us, c, st):
  (+oks, go) = h
  (oks, (Unit{}, go))

# from Ways.law
def along(all: Wy.Ways.law(), +ev: I.Env, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +n: Nat, +f: Nt.Fn, +us: Words(), +c: Nt.Ins, +st: I.St, m: Ru.Made(n, ev, st, f, us, c, z, v, as)) -> Follows(Begin.along{ev, z, v, as}, n, us, c, st):
  along.of(ev, z, v, as, n, us, c, st, Ru.way(all, n, ev, st, f, us, c, z, v, as, m))

# as DsN.Ended, with the registers us of the lane behind the first eight
def Turn(+T: Begin, +l: Ls.Lane(), +x: Ss.Fix, +us: Words(), t: Fs.Turn) -> Data:
  match t:
    case Fs.Turn.halt{+out}:
      Hp.Ex(Nt.State, s => Gc.And(Last(T, Nt.Status.ok(), s), {Nt.State.read(s) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}))
    case Fs.Turn.ask{+req, +k}:
      Hp.Ex(Ss.Here, h => Gc.And(Last(T, Nt.Status.more(), R.State.wide(SsQ.Here.state(Ls.own(l), h), us)), Gc.And({Nt.State.read(R.State.wide(SsQ.Here.state(Ls.own(l), h), us)) == Some{req} : Maybe<&2, List<&2, Word(8n)>>},
        Gc.And(Ls.Here.live(l, x, h), Gc.And(DsN.Here.next(Ls.deep(l), h, Re.Tree.of(k)), Ss.T(Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{})))))))
    case Fs.Turn.none{}:
      Hp.Ex(Nt.State, s => Last(T, Nt.Status.none(), s))
    case _:
      Empty

def Ended(+T: Begin, +l: Ls.Lane(), +x: Ss.Fix, +us: Words(), +v: Fl.Val) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, s => Last(T, Nt.Status.memory(), s)), Turn(T, l, x, us, Fs.Val.turn(v)))

def read.wide(s: Nt.State, +us: Words()) -> {Nt.State.read(R.State.wide(s, us)) == Nt.State.read(s) : Maybe<&2, List<&2, Word(8n)>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def turn.of(t: Fs.Turn, +T: Begin, +l: Ls.Lane(), +x: Ss.Fix, +us: Words(), +r0: Nt.Res, +r: Nt.Res, +e: {r0 == R.Res.wide(r, us) : Nt.Res}, go: (@+w: Nt.Wd -> @+s: Nt.State -> {r0 == Nt.Res.ret{w, s} : Nt.Res} -> Last(T, w, s)), h: DsN.Ended(l, x, t, r)) -> Turn(T, l, x, us, t):
  match t h:
    case Fs.Turn.halt{+out} Tuple{+s, Tuple{+a, b}}:
      (R.State.wide(s, us), (go(Nt.Status.ok())(R.State.wide(s, us))((%a : {r0 == R.Res.wide(_, us) : Nt.Res}; e)),
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Nt.State.read(R.State.wide(s, us)), Nt.State.read(s), Some{out}, read.wide(s, us), b)))
    case Fs.Turn.ask{+req, +k} Tuple{+h1, Tuple{+a, Tuple{b, rest}}}:
      +s = SsQ.Here.state(Ls.own(l), h1)
      (h1, (go(Nt.Status.more())(R.State.wide(s, us))((%a : {r0 == R.Res.wide(_, us) : Nt.Res}; e)),
        (Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Nt.State.read(R.State.wide(s, us)), Nt.State.read(s), Some{req}, read.wide(s, us), b), rest)))
    case Fs.Turn.none{} Tuple{+s, +a}:
      (R.State.wide(s, us), go(Nt.Status.none())(R.State.wide(s, us))((%a : {r0 == R.Res.wide(_, us) : Nt.Res}; e)))
    case Fs.Turn.wrong{} h0:
      Empty.absurd(Turn(T, l, x, us, Fs.Turn.wrong{}), h0)
    case Fs.Turn.more{} h0:
      Empty.absurd(Turn(T, l, x, us, Fs.Turn.more{}), h0)

def goal.of(+T: Begin, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +v: Fl.Val, +n: Nat, +enough: Gc.Le(Ds.Done.steps(max, v), n), +r0: Nt.Res, +r: Nt.Res, +e: {r0 == R.Res.wide(r, us) : Nt.Res}, go: (@+w: Nt.Wd -> @+s: Nt.State -> {r0 == Nt.Res.ret{w, s} : Nt.Res} -> Last(T, w, s)),
  h: DeN.Goal(l, Lr.Bare(Gc.Lim.none{}, y, max), v, n, r)) -> Ended(T, l, Lr.Bare(Gc.Lim.none{}, y, max), us, v):
  match h:
    case Inl{Tuple{_, lt}}:
      Se.no.both(Ended(T, l, Lr.Bare(Gc.Lim.none{}, y, max), us, v), n, Ds.Done.steps(max, v), K.lt.le(n, Ds.Done.steps(max, v), lt), enough)
    case Inr{Inl{Tuple{Tuple{+s, +a}, _}}}:
      Inl{(R.State.wide(s, us), go(Nt.Status.memory())(R.State.wide(s, us))((%a : {r0 == R.Res.wide(_, us) : Nt.Res}; e)))}
    case Inr{Inr{t}}:
      Inr{turn.of(Fs.Val.turn(v), T, l, Lr.Bare(Gc.Lim.none{}, y, max), us, r0, r, e, go, t)}

# the engine of Native with the answers oks
def Eng(+pg: Nat, +max: Nat, +oks: List<&2, Bool>) -> Hp.Eng:
  Hp.Eng{pg, max, oks}

# the registers of the lane, the first eight and us behind them
def Regs(+r: Gc.Regs, +us: Words()) -> Words():
  List.append(&2, Nt.Wd, Gc.Regs.words(r), us)

def Side(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: He.Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Gc.Regs, +pg: Nat, +oks: List<&2, Bool>, +new: He.Spots(), +old: He.Spots(), +zs: Gc.Tree) -> Data:
  He.Side(y, max, q, us, ks, w, x, None{}, m, r, Eng(pg, max, oks), new, old, zs)

# the premises do not look at the answers
def side.oks(+y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: He.Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Gc.Regs, +pg: Nat, +oks: List<&2, Bool>, +oks2: List<&2, Bool>, +new: He.Spots(), +old: He.Spots(), +zs: Gc.Tree, h: Side(y, max, q, us, ks, w, x, m, r, pg, oks, new, old, zs)) ->
  Side(y, max, q, us, ks, w, x, m, r, pg, oks2, new, old, zs):
  h

def fn.code(+n: Nat, +f: Nt.Fn, +ws: Words(), +c: Nt.Ins, +s: Nt.State, +fs: List<&2, Nt.Fun>, e: {Wk.Code(f, ws, fs) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Gc.Fn.run(n, f, ws, s, fs) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Ins>, Wk.Code(f, ws, fs), Some{c}, e) : {Nt.Res.code(_, c0 => Nt.Ins.run(n, c0, ws, s, fs)) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}
  {==}

def ended.of(+T: Begin, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: He.Spots(), +w: Nat, +m: Words(), +g: Hp.Eng, +v: Fl.Val, +n: Nat, +low: Gc.Le(Nu.n24(), w), +enough: Gc.Le(Ds.Done.steps(max, v), n), +r0: Nt.Res, go: (@+w1: Nt.Wd -> @+s: Nt.State -> {r0 == Nt.Res.ret{w1, s} : Nt.Res} -> Last(T, w1, s)),
  h: La.Ended(y, max, q, us, ks, w, m, g, v, n, low, r0)) -> Hp.Ex(Ls.Lane(), l => Gc.And({Ls.rec(l) == La.Rec(q, ks, w, m, g) : Ls.Rec}, Ended(T, l, Lr.Bare(Gc.Lim.none{}, y, max), us, v))):
  (+st, (+pa, (+r, (+e, goal)))) = h
  +l = La.Lane(q, ks, w, m, g, low, st, pa)
  (l, ({==}, goal.of(T, l, y, max, us, v, n, enough, r0, r, e, go, goal)))

# what the machine does, with answers oks that fit to those of the host
def Out(+T: Begin, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: He.Spots(), +w: Nat, +m: Words(), +pg: Nat, +v: Fl.Val) -> Data:
  Hp.Ex(List<&2, Bool>, oks => Gc.And(Fits(T, oks), Hp.Ex(Ls.Lane(), l => Gc.And({Ls.rec(l) == La.Rec(q, ks, w, m, Eng(pg, max, oks)) : Ls.Rec}, Ended(T, l, Lr.Bare(Gc.Lim.none{}, y, max), us, v)))))

def out.of(+T: Begin, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +max: Nat, +em: {max == Md.Max(I.Env.most(Begin.ev(T))) : Nat}, +q: R.Places, +us: Words(), +ks: He.Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Gc.Regs, +pg: Nat, +new: He.Spots(), +old: He.Spots(), +zs: Gc.Tree,
  +low: Gc.Le(Nu.n24(), w), +side: Side(y, max, q, us, ks, w, x, m, r, pg, Nil{}, new, old, zs), +linked: Gc.Funs.in(W.Funs(y), I.Env.fs(Begin.ev(T))), +n: Nat, +v: Fl.Val, +enough: Gc.Le(Ds.Done.steps(max, v), n), +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +ws: Words(),
  +seen: Bl.Sees.each(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})), m, new, old, ks, ws), +c: Nt.Ins, +e: {Wk.Code(Nt.Fn.rt{0n}, ws, I.Env.fs(Begin.ev(T))) == Some{c} : Maybe<&2, Nt.Ins>},
  h: Follows(T, n, ws, c, I.St{m, Regs(r, us), pg})) -> Out(T, y, max, q, us, ks, w, m, pg, v):
  (+oks, (ho, go)) = h
  +g = {Eng(pg, max, oks) : Hp.Eng}
  +s = Lm.St(m, r, g, us)
  +r0 = Gc.Fn.run(n, Nt.Fn.rt{0n}, ws, s, I.Env.fs(Begin.ev(T)))
  (oks, (ho, ended.of(T, y, max, q, us, ks, w, m, g, v, n, low, enough, r0,
    +w1 => +s1 => e1 => go(Wk.Aim.last{w1, s1})((%em : {Nt.Ins.run(n, c, ws, Nt.State{m, Regs(r, us), pg, _, oks}, I.Env.fs(Begin.ev(T))) == Nt.Res.ret{w1, s1} : Nt.Res}; Equal.trans(Nt.Res, Nt.Ins.run(n, c, ws, s, I.Env.fs(Begin.ev(T))), r0, Nt.Res.ret{w1, s1}, Equal.sym(Nt.Res, r0, Nt.Ins.run(n, c, ws, s, I.Env.fs(Begin.ev(T))), fn.code(n, Nt.Fn.rt{0n}, ws, c, s, I.Env.fs(Begin.ev(T)), e)), e1))),
    La.ends(y, fine, wide, max, q, us, ks, w, x, m, r, g, new, old, zs, low, side.oks(y, max, q, us, ks, w, x, m, r, pg, Nil{}, oks, new, old, zs, side), I.Env.fs(Begin.ev(T)), linked, n, v, good, ws, seen))))

# FACT ends
def ends(+ev: I.Env, +hm: {Md.Has.host(I.Env.most(ev)) == Lr9.Nums.has_host(I.Env.n(ev)) : Bool}, +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()}, +vs: Hw.Vs(), +v0: Mm.Buffers, +b: Nat, +ts: Tu.Rounds(), +gs: Tu.Grants(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +max: Nat, +em: {max == Md.Max(I.Env.most(ev)) : Nat},
  +q: R.Places, +us: Words(), +ks: He.Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Gc.Regs, +pg: Nat, +new: He.Spots(), +old: He.Spots(), +zs: Gc.Tree, +low: Gc.Le(Nu.n24(), w), +side: Side(y, max, q, us, ks, w, x, m, r, pg, Nil{}, new, old, zs), +linked: Gc.Funs.in(W.Funs(y), I.Env.fs(ev)), +v: Fl.Val,
  +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +ws: Words(), +seen: Bl.Sees.each(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})), m, new, old, ks, ws), +c: Nt.Ins, +e: {Wk.Code(Nt.Fn.rt{0n}, ws, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, +pe: I.Env.pe(ev, v0),
  h: H.Comes(Nt.Fn.rt{0n}, ws, ev, H.Low(), I.St{m, Regs(r, us), pg}, v0, gs, Hw.Start(vs, v0, b, ts, gs, I.Env.qs(ev)))) -> Out(Begin{ev, vs, v0, b, ts, gs}, y, max, q, us, ks, w, m, pg, v):
  +n = Ds.Done.steps(max, v)
  out.of(Begin{ev, vs, v0, b, ts, gs}, y, fine, wide, max, em, q, us, ks, w, x, m, r, pg, new, old, zs, low, side, linked, n, v, K.le.refl(n), good, ws, seen, c, e, Wa.way(n, ev, hm, hx, Nt.Fn.rt{0n}, ws, c, I.St{m, Regs(r, us), pg}, vs, v0, b, ts, gs, pe, e, h))

# FACT ends.along: the same along a schedule
def ends.along(all: Wy.Ways.law(), +ev: I.Env, +z: S.Cpu, +v0: Mm.Buffers, +as: Tr.Acts(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +max: Nat, +em: {max == Md.Max(I.Env.most(ev)) : Nat},
  +q: R.Places, +us: Words(), +ks: He.Spots(), +w: Nat, +x: Nat, +m: Words(), +r: Gc.Regs, +pg: Nat, +new: He.Spots(), +old: He.Spots(), +zs: Gc.Tree, +low: Gc.Le(Nu.n24(), w), +side: Side(y, max, q, us, ks, w, x, m, r, pg, Nil{}, new, old, zs), +linked: Gc.Funs.in(W.Funs(y), I.Env.fs(ev)), +v: Fl.Val,
  +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +ws: Words(), +seen: Bl.Sees.each(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})), m, new, old, ks, ws), +c: Nt.Ins, +e: {Wk.Code(Nt.Fn.rt{0n}, ws, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>},
  made: Ru.Made(Ds.Done.steps(max, v), ev, I.St{m, Regs(r, us), pg}, Nt.Fn.rt{0n}, ws, c, z, v0, as)) -> Out(Begin.along{ev, z, v0, as}, y, max, q, us, ks, w, m, pg, v):
  +n = Ds.Done.steps(max, v)
  out.of(Begin.along{ev, z, v0, as}, y, fine, wide, max, em, q, us, ks, w, x, m, r, pg, new, old, zs, low, side, linked, n, v, K.le.refl(n), good, ws, seen, c, e, along(all, ev, z, v0, as, n, Nt.Fn.rt{0n}, ws, c, I.St{m, Regs(r, us), pg}, made))
