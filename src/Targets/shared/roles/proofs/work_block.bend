# Work.block.law: a call of the program in a helper
# =================================================
#
# LAW block.law: the text of steps.bend. A call c runs its function (work_enter.bend), whose code comes to the next call (work_bodies.bend). When Flow made
# no step, the next call does the same as c and is nearer to a block, so this goes on at most three times. When it is the hook with a value, Reply.law says
# the rest (replied of work_any.bend): it starts as far as the helper is.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/found.bend as Fd
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_block.bend as Bk
import ../../../../Compiler/Select/proofs/sim_dispatch.bend as Dp
import ../../../../Compiler/Select/proofs/sim_entry.bend as E
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Spirv/tuning.bend as Tuns
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../worker.bend as Wo
import ./any/fine.bend as Hv
import ./answer_law.bend as Al
import ./block_entry.bend as Be
import ./collect_laid.bend as La
import ./collect_pure.bend as Cp
import ./collect_room.bend as Cr
import ./collect_talk.bend as Ct
import ./frames_over.bend as Fo
import ./helper_known.bend as Hk
import ./hook_found.bend as Hf
import ./job_next.bend as Jn
import ./main_end_spec.bend as Me
import ./main_rests.bend as Mr
import ./role_fine.bend as Rf
import ./run_keeps.bend as Rk
import ./state.bend as Sa
import ./steps.bend as St
import ./talk_held.bend as Th
import ./work_any.bend as Wy
import ./work_block_room.bend as Br
import ./work_bodies.bend as Wb
import ./work_collect.bend as Wc
import ./work_enter.bend as We
import ./work_few.bend as Wf
import ./work_found.bend as Wn
import ./work_place.bend as Wp
import ./work_room.bend as Wr
import ./work_round.bend as Wd
import ./work_step.bend as Ws
import ./work_turn.bend as Wt
import ./layout_fits.bend as Lf
import ./valid_big.bend as Bg

def Wds() -> Data:
  List<&2, Nt.Wd>

# What is known of the helper
# ---------------------------

def Hooks(r: Sa.Role) -> Data:
  match r:
    case Sa.Role{+x, +gs, +b, +s, _, _}:
      K.P2(Hf.Is(gs, Cu.Hook.fn(), Wo.Fun.reply(b, Tu.pays())), Mr.Slots.fine(x, s))

# asks: the collection of the helper. fine: its blocks and its functions of the runtime. ready: no block pushes the hook. cv: where the slots are
def Helper(+y: Rt.Layout, +r: Sa.Role) -> Data:
  K.P2(Wr.Role.asks(y, r), K.P2(Wb.Fine(r), K.P2(Fo.Ready(Wd.Role.bs(r)), K.P2(Rk.Covers(Wb.Words(Wb.Fix.of(r)), Rk.Role.slots(r)), Hooks(r)))))

# What a call runs
# ----------------

# the code c0 of the function of c, which asks for m0 words
def Code.of(+r: Sa.Role, c: Ss.Call, +m0: Nat, +c0: Nt.Ins) -> Data:
  match c:
    case Ss.Call.done{_}:
      Empty
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Hp.Ex(Fl.Code, c2 => Gc.And(Fd.In(Wd.Role.bs(r), Fl.Block{f, w, Be.Len(vs), c2}), Gc.And({Ss.Block.step(w, Fl.Block.find(Wd.Role.bs(r), f), vs, fs) == Fl.Step.next{Fl.State{c2, vs, fs}} : Fl.Step},
        Gc.And(Ss.T(Fl.Way.fits(w, Be.Len(vs)) && Fl.Code.fits(c2, U32.to_nat(Fs.Room.most()))), Gc.And({m0 == Fl.Code.room(c2) : Nat}, Be.Body(Wd.Role.bs(r), f, w, vs, c2, c0))))))
    case Ss.Call.eval{_, _}:
      K.P2({m0 == Nat.add(3n, Fl.Split.room()) : Nat}, {c0 == Dp.Eval.code() : Nt.Ins})
    case Ss.Call.apply{+t, _, _, _}:
      K.P2({m0 == 3n : Nat}, {c0 == Dp.Apply.code(t) : Nt.Ins})
    case Ss.Call.call{+t, _, _, _, _}:
      K.P2({m0 == 3n : Nat}, {c0 == Dp.Call.code(t) : Nt.Ins})

def Runs.at(+r: Sa.Role, +c: Ss.Call, +m0: Nat, +c0: Nt.Ins) -> Type:
  Ws.Runs(r, Wb.Words(Wb.Fix.of(r)), c, m0, c0, Wb.Bound(Wb.Fix.of(r)))

# FACT: this code is one of work_bodies.bend
def runs(+r: Sa.Role, +fine: Wb.Fine(r), c: Ss.Call, +m0: Nat, +c0: Nt.Ins, h: Code.of(r, c, m0, c0)) -> Runs.at(r, c, m0, c0):
  match c h:
    case Ss.Call.done{+v} h:
      Empty.absurd(Runs.at(r, Ss.Call.done{v}, m0, c0), h)
    case Ss.Call.block{+f, +w, +vs, +fs} Tuple{+c2, Tuple{+find, Tuple{+step, Tuple{+fits, Tuple{+em, +bd}}}}}:
      %Equal.sym(Nat, m0, Fl.Code.room(c2), em) : Runs.at(r, Ss.Call.block{f, w, vs, fs}, _, c0)
      Wb.block(r, fine, f, w, vs, fs, c2, c0, find, step, fits, bd)
    case Ss.Call.eval{+v, +fs} Tuple{+em, +ec}:
      %Equal.sym(Nat, m0, Nat.add(3n, Fl.Split.room()), em) : Runs.at(r, Ss.Call.eval{v, fs}, _, c0)
      %Equal.sym(Nt.Ins, c0, Dp.Eval.code(), ec) : Runs.at(r, Ss.Call.eval{v, fs}, Nat.add(3n, Fl.Split.room()), _)
      Wb.eval(r, fine, v, fs)
    case Ss.Call.apply{+t, +v, +u, +fs} Tuple{+em, +ec}:
      %Equal.sym(Nat, m0, 3n, em) : Runs.at(r, Ss.Call.apply{t, v, u, fs}, _, c0)
      %Equal.sym(Nt.Ins, c0, Dp.Apply.code(t), ec) : Runs.at(r, Ss.Call.apply{t, v, u, fs}, 3n, _)
      Wb.apply(r, fine, t, v, u, fs)
    case Ss.Call.call{+t, +lb, +v, +u, +fs} Tuple{+em, +ec}:
      %Equal.sym(Nat, m0, 3n, em) : Runs.at(r, Ss.Call.call{t, lb, v, u, fs}, _, c0)
      %Equal.sym(Nt.Ins, c0, Dp.Call.code(t), ec) : Runs.at(r, Ss.Call.call{t, lb, v, u, fs}, 3n, _)
      Wb.call(r, fine, t, lb, v, u, fs)

# A call enters its function
# --------------------------

# how the block of c is found, when c calls one
def Entry(+r: Sa.Role, c: Ss.Call) -> Data:
  match c:
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Hk.Role.entry(r, f, w, vs, fs)
    case _:
      Unit

# a stretch ends, or the helper is at the code of c
def Starts(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +n: Nat, +e: Nt.Res) -> Data:
  Either<&2, &2, Br.Short(r, t, us, St.Runs.near(qs, i), 1n+Wr.Steps(r), n, e), Hp.Ex(Nat, m0 => Hp.Ex(Nt.Ins, c0 => Gc.And(We.Enters(r, t, us, k, o, i, c, ds, vs, qs, m0, c0, 1n+Wr.Steps(r), n, e), Code.of(r, c, m0, c0))))>

# the function of a block takes the words of its call
def words.of(+w: Fl.Way, +vs: Fl.Val, +fs: Be.Fms(), +f: Nt.Fn, +ws: Wds(), h: Ss.Here, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), +way: Ss.T(Ss.Way.suits(w, vs)), +all: Ss.Here.all(h, Re.Block.trees(w, f, vs, fs), ws)) -> {E.Way.words(w, Be.Len(vs)) == Gc.Tree.count(Re.Block.trees(w, f, vs, fs)) : Nat}:
  match h all:
    case Ss.Here{+m, +r, +g, +new, +old} +all:
      Equal.trans(Nat, E.Way.words(w, Be.Len(vs)), Nv.Wds.length(ws), Gc.Tree.count(Re.Block.trees(w, f, vs, fs)), Equal.sym(Nat, Nv.Wds.length(ws), E.Way.words(w, Be.Len(vs)), E.count(w, vs, Ss.Here{m, r, g, new, old}, fs, f, ws, good, way, all)),
        Cp.all.count(Re.Block.trees(w, f, vs, fs), m, new, old, ws, all))

# the word of the call and its heap
def At(+r: Sa.Role, +c: Ss.Call, +g: Ss.Go, +ws: Wds(), +h: Ss.Here) -> Data:
  Gc.And(Gc.And({Ss.Go.fn(g) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(g, c))), Gc.And(Ss.Here.all(h, Ss.Call.trees(c), ws), Ss.T(Ss.Call.is_good(c))))

def at.of(r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Wds(), +h: Ss.Here, w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h)) -> At(r, c, g, ws, h):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (_, (_, (_, ((nm, (_, (all, good))), _)))) = w
      (nm, (all, good))

def fix.fine(r: Sa.Role, h: Wb.Fine(r)) -> We.Fine(r):
  match r h:
    case Sa.Role{_, _, _, _, _, _} Tuple{a, _}:
      a

# c is wrong in Flow
def wrong.now(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Wds(), +h: Ss.Here, w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h),
  +e: {Wt.Step(r, c) == Fl.Step.wrong{} : Fl.Step}) -> Sa.Works.wrong(r, us):
  Jn.wrong(r, us, k, i, c, Wd.jobs.of(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w), Wt.wrongs.of(r, c, 0n, Equal.trans(Fl.Step, Fl.State.run(0n, Wd.Role.bs(r), Wt.Step(r, c)), Wt.Step(r, c), Fl.Step.wrong{}, Jn.run.none(Wd.Role.bs(r), Wt.Step(r, c)), e)))

def small.eval() -> Gc.Le(Nat.add(3n, Fl.Split.room()), U32.to_nat(Gc.Ask.most())):
  {==}

def small.three() -> Gc.Le(3n, U32.to_nat(Gc.Ask.most())):
  {==}

def starts.block(+y: Rt.Layout, +r: Sa.Role, +ra: Wr.Role.asks(y, r), +fx: We.Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +f: Nt.Fn, +wy: Fl.Way, +vl: Fl.Val, +fs: Be.Fms(), +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Wds(), +h: Ss.Here,
  +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(Ss.Call.block{f, wy, vl, fs})), 40n), +w: Sa.Work.runs(r, t, us, k, o, i, Ss.Call.block{f, wy, vl, fs}, ds, vs, qs, g, ws, h), +n: Nat, at: At(r, Ss.Call.block{f, wy, vl, fs}, g, ws, h), z: Hk.Role.entry(r, f, wy, vl, fs)) ->
  Starts(r, t, us, k, o, i, Ss.Call.block{f, wy, vl, fs}, ds, vs, qs, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match at z:
    case Tuple{_, _} Inl{+e}:
      Inl{Inl{wrong.now(r, t, us, k, o, i, Ss.Call.block{f, wy, vl, fs}, ds, vs, qs, g, ws, h, w, e)}}
    case Tuple{Tuple{+nm, +su}, Tuple{+all, +good}} Inr{Inl{+x}}:
      Inl{Inr{Inr{Inl{Inr{Inr{Be.trap(Me.Role.funs(r), f, wy, vl, fs, x, g, n, ws, h, nm, su, Wb.good.vals(wy, vl, fs, good), Wb.good.way(wy, vl, fs, good), all)}}}}}}
    case Tuple{_, Tuple{+all, +good}} Inr{Inr{Tuple{+c2, Tuple{+c0, Tuple{+find, Tuple{+step, Tuple{+fits, Tuple{+fnd, +bd}}}}}}}}:
      +c = {Ss.Call.block{f, wy, vl, fs} : Ss.Call}
      +m0 = Fl.Code.room(c2)
      +fnd2 = {(%words.of(wy, vl, fs, f, ws, h, Wb.good.vals(wy, vl, fs, good), Wb.good.way(wy, vl, fs, good), all) : {Nt.Fun.find(Me.Role.funs(r), f) == Some{Sl.Fun.of(m0, f, _, c0)} : Maybe<&2, Nt.Fun>}; fnd) : We.Funs.has(r, c, m0, c0)}
      Inr{(m0, (c0, (We.enter(y, r, ra, fx, t, us, k, o, i, c, ds, vs, qs, g, ws, h, few, w, m0, Bk.small(c2, K.and.r(Fl.Way.fits(wy, Be.Len(vl)), Fl.Code.fits(c2, U32.to_nat(Fs.Room.most())), fits)), c0, fnd2, n), (c2, (find, (step, (fits, ({==}, bd))))))))}

def starts.few(+y: Rt.Layout, +r: Sa.Role, +ra: Wr.Role.asks(y, r), +fx: We.Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, c: Ss.Call, own: Fo.Own.call(c), ent: Entry(r, c), +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Wds(), +h: Ss.Here,
  +few: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), 40n), +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h), +n: Nat) -> Starts(r, t, us, k, o, i, c, ds, vs, qs, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match c own ent:
    case Ss.Call.done{+v} own _:
      Empty.absurd(Starts(r, t, us, k, o, i, Ss.Call.done{v}, ds, vs, qs, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))), own)
    case Ss.Call.block{+f, +wy, +vl, +fs} _ ent:
      starts.block(y, r, ra, fx, t, us, k, o, i, f, wy, vl, fs, ds, vs, qs, g, ws, h, few, w, n, at.of(r, t, us, k, o, i, Ss.Call.block{f, wy, vl, fs}, ds, vs, qs, g, ws, h, w), ent)
    case Ss.Call.eval{+v, +fs} _ _:
      +c = {Ss.Call.eval{v, fs} : Ss.Call}
      Inr{(Nat.add(3n, Fl.Split.room()), (Dp.Eval.code(), (We.enter(y, r, ra, fx, t, us, k, o, i, c, ds, vs, qs, g, ws, h, few, w, Nat.add(3n, Fl.Split.room()), small.eval(), Dp.Eval.code(), Wn.eval(y, r, ra, v, fs), n), ({==}, {==}))))}
    case Ss.Call.apply{+t0, +v, +u, +fs} _ _:
      +c = {Ss.Call.apply{t0, v, u, fs} : Ss.Call}
      Inr{(3n, (Dp.Apply.code(t0), (We.enter(y, r, ra, fx, t, us, k, o, i, c, ds, vs, qs, g, ws, h, few, w, 3n, small.three(), Dp.Apply.code(t0), Wn.apply(y, r, ra, t0, v, u, fs), n), ({==}, {==}))))}
    case Ss.Call.call{+t0, +lb, +v, +u, +fs} _ _:
      +c = {Ss.Call.call{t0, lb, v, u, fs} : Ss.Call}
      Inr{(3n, (Dp.Call.code(t0), (We.enter(y, r, ra, fx, t, us, k, o, i, c, ds, vs, qs, g, ws, h, few, w, 3n, small.three(), Dp.Call.code(t0), Wn.call(y, r, ra, t0, lb, v, u, fs), n), ({==}, {==}))))}

def few.of(r: Sa.Role, +c: Ss.Call, +fx: We.Fine(r), +good: Ss.T(Ss.Call.is_good(c))) -> Wf.Fits(Wd.Role.bs(r), c):
  match r:
    case Sa.Role{+x, _, _, _, _, _}:
      Wf.few(x, fx, c, good)

def good.at(+r: Sa.Role, +c: Ss.Call, +g: Ss.Go, +ws: Wds(), +h: Ss.Here, a: At(r, c, g, ws, h)) -> Ss.T(Ss.Call.is_good(c)):
  (_, (_, z)) = a
  z

def starts.or(+y: Rt.Layout, +r: Sa.Role, +ra: Wr.Role.asks(y, r), +fx: We.Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, own: Fo.Own.call(c), ent: Entry(r, c), +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Wds(), +h: Ss.Here,
  +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h), +n: Nat, z: Wf.Fits(Wd.Role.bs(r), c)) -> Starts(r, t, us, k, o, i, c, ds, vs, qs, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match z:
    case Inl{+e}:
      Inl{Inl{wrong.now(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w, e)}}
    case Inr{+l}:
      starts.few(y, r, ra, fx, t, us, k, o, i, c, own, ent, ds, vs, qs, g, ws, h, K.lt.le(Gc.Tree.count(Ss.Call.trees(c)), 41n, l), w, n)

# FACT
def starts(+y: Rt.Layout, +r: Sa.Role, +ra: Wr.Role.asks(y, r), +fx: We.Fine(r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, own: Fo.Own.call(c), ent: Entry(r, c), +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Wds(), +h: Ss.Here,
  +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h), +n: Nat) -> Starts(r, t, us, k, o, i, c, ds, vs, qs, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  starts.or(y, r, ra, fx, t, us, k, o, i, c, own, ent, ds, vs, qs, g, ws, h, w, n, few.of(r, c, fx, good.at(r, c, g, ws, h, at.of(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w))))

# One call
# --------

# enough steps for one call, and for the hook with a value
def One(+r: Sa.Role) -> Nat:
  Nat.add(1n+Wr.Steps(r), Wb.Bound(Wb.Fix.of(r)))

def one.of(+y: Rt.Layout, +r: Sa.Role, +kn: Helper(y, r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +own: Fo.Own.call(c), +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +n: Nat, +e: Nt.Res, z: Starts(r, t, us, k, o, i, c, ds, vs, qs, n, e)) ->
  Wt.Turned(r, t, us, k, o, i, c, ds, vs, qs, One(r), n, e):
  match kn z:
    case Tuple{_, _} Inl{+w}:
      Inl{Ws.lifted(r, t, us, St.Runs.near(qs, i), 1n+Wr.Steps(r), Wb.Bound(Wb.Fix.of(r)), n, e, Br.short.next(r, t, us, St.Runs.near(qs, i), 1n+Wr.Steps(r), n, e, w))}
    case Tuple{_, Tuple{+fine, Tuple{+F, Tuple{+cv, _}}}} Inr{Tuple{+m0, Tuple{+c0, Tuple{+en, +cd}}}}:
      Ws.step(r, t, us, k, o, i, c, ds, vs, qs, Wb.Words(Wb.Fix.of(r)), cv, F, own, m0, c0, 1n+Wr.Steps(r), Wb.Bound(Wb.Fix.of(r)), n, e, runs(r, fine, c, m0, c0, cd), en)

def stop.of(+y: Rt.Layout, +r: Sa.Role, +kn: Helper(y, r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +no: {Ws.is.next(r, c) == False{} : Bool}, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +n: Nat, +e: Nt.Res, z: Starts(r, t, us, k, o, i, c, ds, vs, qs, n, e)) ->
  Ws.Stopped(r, t, us, k, o, i, c, ds, vs, qs, One(r), n, e):
  match kn z:
    case Tuple{_, _} Inl{+w}:
      Inl{Ws.short.lifted(r, t, us, St.Runs.near(qs, i), 1n+Wr.Steps(r), Wb.Bound(Wb.Fix.of(r)), n, e, w)}
    case Tuple{_, Tuple{+fine, Tuple{+F, Tuple{+cv, _}}}} Inr{Tuple{+m0, Tuple{+c0, Tuple{+en, +cd}}}}:
      Ws.stop(r, t, us, k, o, i, c, ds, vs, qs, Wb.Words(Wb.Fix.of(r)), cv, F, no, m0, c0, 1n+Wr.Steps(r), Wb.Bound(Wb.Fix.of(r)), n, e, runs(r, fine, c, m0, c0, cd), en)

# The hook with a value
# ---------------------

def Hook.steps(+r: Sa.Role) -> Nat:
  2n+Wr.Steps(r)

def reply.at(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +y: Rt.Layout, +ra: Wr.Role.asks(y, Sa.Role{x, gs, b, s, cs, q}), +fx: Ss.Fix.fine(x), hk: Hooks(Sa.Role{x, gs, b, s, cs, q}), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Wds(), +h: Ss.Here,
  +w: Sa.Work.runs(Sa.Role{x, gs, b, s, cs, q}, t, us, k, o, i, Ss.Give.call(v, [Sa.Hook.frame()]), ds, vs, qs, g, ws, h), +n: Nat) -> St.Work.next(Sa.Role{x, gs, b, s, cs, q}, t, us, St.Runs.near(qs, i), Hook.steps(Sa.Role{x, gs, b, s, cs, q}), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), gs)):
  match hk:
    case Tuple{+found, +in}:
      Wy.replied(x, gs, b, Tu.pays(), found, s, cs, q, t, us, k, o, i, v, ds, vs, qs, g, ws, h, fx, in, y, ra, w, n)

def reply(+y: Rt.Layout, r: Sa.Role, kn: Helper(y, r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +v: Fl.Val, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Wds(), +h: Ss.Here,
  +w: Sa.Work.runs(r, t, us, k, o, i, Ss.Give.call(v, [Sa.Hook.frame()]), ds, vs, qs, g, ws, h), +n: Nat) -> St.Work.next(r, t, us, St.Runs.near(qs, i), Hook.steps(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match r kn:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{+ra, Tuple{Tuple{+fx, _}, Tuple{_, Tuple{_, hk}}}}:
      reply.at(x, gs, b, s, cs, q, y, ra, fx, hk, t, us, k, o, i, v, ds, vs, qs, g, ws, h, w, n)

# The helper of the builder
# -------------------------

# what a target has to say of its layout. It is erased, so the kernel does not write out its numbers in this type
def Target(-memory: Rt.Layout) -> Data:
  K.P2(Cr.Laid(memory), Ss.T(Lm.Layout.fits(Sl2.Layout.role(memory))))

def words.same(+y: Rt.Layout, r: Sa.Role, h: Wr.Role.asks(y, r), c: Rk.Covers(Wp.Words(Sl2.Layout.role(y)), Rk.Role.slots(r))) -> Rk.Covers(Wb.Words(Wb.Fix.of(r)), Rk.Role.slots(r)):
  match r h:
    case Sa.Role{Ss.Fix{+z, +l, +max, +st, +ps}, +gs, +b, +s, _, _} Tuple{Tuple{+ez, _}, _}:
      %Equal.sym(Rt.Layout, z, Sl2.Layout.role(y), ez) : Rk.Covers(Wb.Words(Ss.Fix{_, l, max, st, ps}), s)
      c

def slots.in(+y: Rt.Layout, r: Sa.Role, h: Wr.Role.asks(y, r)) -> Mr.Slots.fine(Wb.Fix.of(r), Rk.Role.slots(r)):
  match r h:
    case Sa.Role{Ss.Fix{+z, +l, +max, +st, +ps}, +gs, +b, Sl2.Slots{+a, +c}, _, _} Tuple{Tuple{+ez, Tuple{+es, _}}, Tuple{_, Tuple{_, Tuple{+la, +rm}}}}:
      %Equal.sym(Rt.Layout, z, Sl2.Layout.role(y), ez) : Mr.Slots.fine(Ss.Fix{_, l, max, st, ps}, Sl2.Slots{a, c})
      Wc.in.of(Sl2.Layout.role(y), a, c, (%Equal.sym(Sl2.Slots, Sl2.Slots{a, c}, Sl2.Slots.of(y), es) : Gc.Le(40n, Sl2.Slots.states(_)); la), (%Equal.sym(Sl2.Slots, Sl2.Slots{a, c}, Sl2.Slots.of(y), es) : Ct.Room(Sl2.Layout.role(y), _, 40n); rm))

def Hook.in(r: Sa.Role) -> Data:
  match r:
    case Sa.Role{_, +gs, +b, _, _, _}:
      Hf.Is(gs, Cu.Hook.fn(), Wo.Fun.reply(b, Tu.pays()))

def hooks.of(r: Sa.Role, h: Hook.in(r), s: Mr.Slots.fine(Wb.Fix.of(r), Rk.Role.slots(r))) -> Hooks(r):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (h, s)


def hook.in(~memory: Rt.Layout, ~limits: Cfg.Limits, tg: Target(memory), q: Fs.Prog, +src: Rup.Source, +max: Nat, ok: Al.Fine(q), +e: {Wo.Prog.worker(~memory, ~limits, ~Tu.pays(), q) == Some{src} : Maybe<&2, Rup.Source>}) -> Hook.in(Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max)):
  match tg q ok:
    case Tuple{_, +ft} Fs.Prog{+st, +ps} Tuple{+o, _}:
      Hf.worker(~memory, ~limits, ft, src, Fs.Prog{st, ps}, o, e)

def bodies.fine(r: Sa.Role, h: Rf.Role.fine(r)) -> Wb.Fine(r):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      h

def role.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, h: St.Work.is_of(~memory, ~limits, src, max, names, r, run)) -> K.P2(Rf.Role.fine(r), Hook.in(r)):
  match run h:
    case Ro.Run{+q, +p, +i, +rs} Tuple{Tuple{+good, +e}, Tuple{+er, Tuple{+fine, _}}}:
      (fine, (%Equal.sym(Sa.Role, r, Rf.Work.role(~memory, ~limits, q, src, Gc.Lim.none{}, max), er) : Hook.in(_); hook.in(~memory, ~limits, tg, q, src, max, Al.good.fine(~limits, q, p, i, rs, good), e)))

def helper.with(+y: Rt.Layout, +r: Sa.Role, k: Hk.Known(y, r), f: K.P2(Rf.Role.fine(r), Hook.in(r))) -> Helper(y, r):
  match k f:
    case Tuple{+ra, Tuple{_, +F}} Tuple{+rf, +hk}:
      (ra, (bodies.fine(r, rf), (F, (words.same(y, r, ra, Wp.covers(y, r, ra)), hooks.of(r, hk, slots.in(y, r, ra))))))

def target.laid(+memory: Rt.Layout, tg: Target(memory)) -> Cr.Laid(memory):
  (a, _) = tg
  a

# FACT
def helper(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +h: St.Work.is_of(~memory, ~limits, src, max, names, r, run)) -> Helper(memory, r):
  helper.with(memory, r, Hk.known(~memory, ~limits, target.laid(memory, tg), src, max, names, r, run, h), role.of(~memory, ~limits, tg, src, max, names, r, run, h))

def entry(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +h: St.Work.is_of(~memory, ~limits, src, max, names, r, run), c: Ss.Call, own: Fo.Own.call(c)) -> Entry(r, c):
  match c own:
    case Ss.Call.done{_} _:
      Unit{}
    case Ss.Call.block{+f, +w, +vs, +fs} +no:
      Hk.enters(~memory, ~limits, src, max, names, r, run, h, f, no, w, vs, fs)
    case Ss.Call.eval{_, _} _:
      Unit{}
    case Ss.Call.apply{_, _, _, _} _:
      Unit{}
    case Ss.Call.call{_, _, _, _, _} _:
      Unit{}

# One call after the other
# ------------------------

# enough steps for the calls of ranks below k, and the hook after them
def Steps(+r: Sa.Role, k: Nat) -> Nat:
  match k:
    case 0n:
      Hook.steps(r)
    case 1n+j:
      Nat.add(One(r), Steps(r, j))

def hook.less(+r: Sa.Role, k: Nat) -> Gc.Le(Hook.steps(r), Steps(r, k)):
  match k:
    case 0n:
      K.le.refl(Hook.steps(r))
    case 1n+(+j):
      K.le.trans(Hook.steps(r), Steps(r, j), Nat.add(One(r), Steps(r, j)), hook.less(r, j), K.le.right(One(r), Steps(r, j)))

# from a call of a rank below k
def Goes(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +j: Nat) -> Type:
  @+d: Ss.Call -> Fo.Own.call(d) -> Gc.Lt(Rd.Call.rank(d), j) -> @+g: Ss.Go -> @+ws: Wds() -> @+h: Ss.Here -> Sa.Work.runs(r, t, us, k, o, i, d, ds, vs, qs, g, ws, h) -> @+n: Nat ->
  St.Work.next(r, t, us, St.Runs.near(qs, i), Steps(r, j), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)))

# the call d after c: the hook with a value, or one of the program
def goes.on(+y: Rt.Layout, +r: Sa.Role, +kn: Helper(y, r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +j: Nat, rec: Goes(r, t, us, k, o, i, ds, vs, qs, j), +d: Ss.Call, w: Wd.Which(d), +lt: Gc.Lt(Rd.Call.rank(d), j),
  +g: Ss.Go, +ws: Wds(), +h: Ss.Here, +wr: Sa.Work.runs(r, t, us, k, o, i, d, ds, vs, qs, g, ws, h), +n: Nat) -> St.Work.next(r, t, us, St.Runs.near(qs, i), Steps(r, j), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match w:
    case Inl{ow}:
      rec(d)(Wt.own.of(d, ow))(lt)(g)(ws)(h)(wr)(n)
    case Inr{Tuple{+v, +e}}:
      Wy.wide(r, t, us, St.Runs.near(qs, i), Hook.steps(r), Steps(r, j), hook.less(r, j), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)),
        reply(y, r, kn, t, us, k, o, i, v, ds, vs, qs, g, ws, h, (%e : Sa.Work.runs(r, t, us, k, o, i, _, ds, vs, qs, g, ws, h); wr), n))

def turned(+y: Rt.Layout, +r: Sa.Role, +kn: Helper(y, r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +j: Nat, rec: Goes(r, t, us, k, o, i, ds, vs, qs, j), +lt: Gc.Lt(Rd.Call.rank(c), 1n+j), +n: Nat, +e: Nt.Res,
  z: Wt.Turned(r, t, us, k, o, i, c, ds, vs, qs, One(r), n, e)) -> St.Work.next(r, t, us, St.Runs.near(qs, i), Steps(r, 1n+j), n, e):
  match z:
    case Inl{w}:
      Ws.lifted(r, t, us, St.Runs.near(qs, i), One(r), Steps(r, j), n, e, w)
    case Inr{Tuple{+d, Tuple{+p, Tuple{+l2, Tuple{+ov, Tuple{+fu, Tuple{+g, Tuple{+ws, Tuple{+h, Tuple{+eq, +wr}}}}}}}}}}:
      Wd.later(r, t, us, St.Runs.near(qs, i), One(r), Steps(r, j), n, p, e, fu, (%Equal.sym(Nt.Res, e, Ss.Go.run(p, g, ws, Ss.Here.state(h), Me.Role.funs(r)), eq) : St.Work.next(r, t, us, St.Runs.near(qs, i), Steps(r, j), p, _);
        goes.on(y, r, kn, t, us, k, o, i, ds, vs, qs, j, rec, d, Wd.which(d, ov), K.lt.le.lt(Rd.Call.rank(d), Rd.Call.rank(c), j, l2, K.lt.le(Rd.Call.rank(c), 1n+j, lt)), g, ws, h, wr, p)))

def begins(+y: Rt.Layout, +r: Sa.Role, kn: Helper(y, r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, own: Fo.Own.call(c), ent: Entry(r, c), +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: Wds(), +h: Ss.Here,
  +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h), +n: Nat) -> Starts(r, t, us, k, o, i, c, ds, vs, qs, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match kn:
    case Tuple{+ra, Tuple{+fine, _}}:
      starts(y, r, ra, fix.fine(r, fine), t, us, k, o, i, c, own, ent, ds, vs, qs, g, ws, h, w, n)

def goes(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +isr: St.Work.is_of(~memory, ~limits, src, max, names, r, run), +kn: Helper(memory, r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), j: Nat) ->
  Goes(r, t, us, k, o, i, ds, vs, qs, j):
  match j:
    case 0n:
      +d => ow => lt => +g => +ws => +h => wr => +n => K.lt.zero(St.Work.next(r, t, us, St.Runs.near(qs, i), Steps(r, 0n), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))), Rd.Call.rank(d), lt)
    case 1n+(+m):
      +d => +ow => +lt => +g => +ws => +h => +wr => +n =>
        turned(memory, r, kn, t, us, k, o, i, d, ds, vs, qs, m, goes(~memory, ~limits, src, max, names, r, run, isr, kn, t, us, k, o, i, ds, vs, qs, m), lt, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)),
          one.of(memory, r, kn, t, us, k, o, i, d, ow, ds, vs, qs, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)), begins(memory, r, kn, t, us, k, o, i, d, ow, entry(~memory, ~limits, src, max, names, r, run, isr, d, ow), ds, vs, qs, g, ws, h, wr, n)))


# a call has a rank below 3
def eval.rank(v: Fl.Val) -> Gc.Lt(Rd.Eval.rank(v), 3n):
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.con{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def rank(c: Ss.Call) -> Gc.Lt(Rd.Call.rank(c), 3n):
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{+v, _}:
      eval.rank(v)
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

# The law
# -------

# LAW: Work.block.law of steps.bend, for a target whose layout has place for the slots
def block.law(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Target(memory)) -> St.Work.block.law(~memory, ~limits, ~(r => Steps(r, 3n))):
  +src => +max => +names => +r => +run => +isr => +t => +us => +k => +o => +i => +c => own => +ds => +vs => +qs => +g => +ws => +h => +w => +n =>
    goes(~memory, ~limits, src, max, names, r, run, isr, helper(~memory, ~limits, tg, src, max, names, r, run, isr), t, us, k, o, i, ds, vs, qs, 3n)(c)(Wt.own.of(c, own))(rank(c))(g)(ws)(h)(w)(n)

# with the numbers of the targets, so that the solver sees them
def wasm() -> St.Work.block.law(~Tune.layout(), ~Tune.limits(), ~(r => Steps(r, 3n))):
  block.law(~Tune.layout(), ~Tune.limits(), (La.wasm(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm())))

def spirv() -> St.Work.block.law(~Tuns.layout(), ~Tuns.limits(), ~(r => Steps(r, 3n))):
  block.law(~Tuns.layout(), ~Tuns.limits(), (La.spirv(), Bg.fits.at(~Tuns.layout(), Tuns.layout(), {==}, Lf.spirv())))
