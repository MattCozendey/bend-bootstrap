# roles: the hook of a main
# =========================
#
# The cut of a frame (../cut.bend) pushes the frame of the source program and calls the hook. Fun.answer of ../main.bend stands
# there: it takes the value that came for the offer from its slot, and gives it to this frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sb
import ../../../../Compiler/Select/proofs/sim_env.bend as Sv
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../main.bend as Ma
import ../../../../Compiler/Runtime/proofs/gc_zero.bend as Dz
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts
import ./mark.bend as Mk
import ./state.bend as St
import ./main_kept.bend as Ke
import ./main_mark.bend as Mm
import ./main_cell.bend as Mc
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./main_settle.bend as Se
import ./main_offerless.bend as Mt
import ./main_settled.bend as Sd

# the value y, or the list of it: they have one word
def same.tree(+y: Fl.Val, +u: Fl.Val, h: St.Level.same(y, u)) -> {Re.Tree.of(y) == Re.Tree.of(u) : Gc.Tree}:
  match h:
    case Inl{e}: Equal.cong(Fl.Val, Gc.Tree, v => Re.Tree.of(v), y, u, e)
    case Inr{e}: Equal.cong(Fl.Val, Gc.Tree, v => Re.Tree.of(v), Fl.Val.con{y, Fl.Val.nil{}}, u, e)

def same.good(+y: Fl.Val, +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(y)), +good: Ss.T(Re.Val.is_good(y, Re.Place.value{})), h: St.Level.same(y, u)) -> Ss.T(Re.Val.is_good(u, Re.Place.value{})):
  match h:
    case Inl{e}: (%e : Ss.T(Re.Val.is_good(_, Re.Place.value{})); good)
    case Inr{e}: (%e : Ss.T(Re.Val.is_good(_, Re.Place.value{})); K.and.i(Fl.Val.is_term(y) && Re.Val.is_good(y, Re.Place.value{}), True{}, K.and.i(Fl.Val.is_term(y), Re.Val.is_good(y, Re.Place.value{}), term, good), {==}))

# the memory when the slot i is free
def Freed(+m: T.Mem(), +xs: T.Slots(), +a: Nat, +c: Nat, +i: Nat) -> T.Mem():
  Fe.Free.mem(Ke.Is.in(xs, i), xs, m, a, c, i)

def loose.free(+y: Rt.Layout, +a: Nat, +c: Nat, +xs: T.Slots(), +m: T.Mem(), +in: Ke.Slots.in(y, a, c), +hc: Gc.Le(T.Len(xs), c), +i: Nat, l: Mm.Loose(m)) -> Mm.Loose(Freed(m, xs, a, c, i)):
  match l:
    case Tuple{+d, Tuple{+cc, Tuple{+k, Tuple{Tuple{e1, h1}, Tuple{Tuple{e2, h2}, Tuple{e3, h3}}}}}}:
      +n = {Freed(m, xs, a, c, i) : T.Mem()}
      (d, (cc, (k, ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, Ke.free.low(y, a, c, xs, m, in, hc, i, 25n, ({==}, ({==}, {==}))), e1), h1),
        ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 28n), Nt.Mem.get(m, 28n), Nt.Wd.num{cc}, Ke.free.low(y, a, c, xs, m, in, hc, i, 28n, ({==}, ({==}, {==}))), e2), h2),
          (Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{k}, Ke.free.low(y, a, c, xs, m, in, hc, i, 38n, ({==}, ({==}, {==}))), e3), h3))))))

# the first word of a frame
def frame.head(fr: Fl.Frame) -> Nt.Wd:
  match fr:
    case Fl.Frame{f, vs}: Nt.Wd.hdr{2n+Fl.Val.length(vs), f}

def frame.exp(fr: Fl.Frame, +fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +kw: Nt.Wd, +ls: T.Mem(), +hk: Ss.Here.holds(h, Re.Frames.tree(Con{fr, fs}), kw), +e0: Nt.Exp, +has: {Nt.State.exp(Ss.Here.state(h), e0, ls) == Some{kw} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e0, 0n}, ls) == Some{frame.head(fr)} : Maybe<&2, Nt.Wd>}:
  match fr hk:
    case Fl.Frame{+f, +vs} +hk: Mc.head.exp(x, fine, h, live, 2n+Fl.Val.length(vs), f, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}, kw, ls, hk, e0, has)

# FACT: the code. n: the next ticket
def answer.does(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +b: Nat, +gs: R.Funs(), +linked: Se.Slots.linked(b, a, c, gs), +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{n} : Nt.Wd}, +t: Nat, +yw: Nt.Wd, +at: {T.At(xs, Se.Last(n)) == Some{T.Full{t, yw}} : T.Slot()}, +fw: Nt.Wd, +ow: Nt.Wd, +kw: Nt.Wd, +fr: Fl.Frame, +fs: List<&2, Fl.Frame>,
  +hk: Ah.Holds(Re.Frames.tree(Con{fr, fs}), m, new, old, kw), +u: Nat, +ran: Se.Free.ran(xs, m, r, g, a, c, b, gs, Se.Last(n), u)) ->
  Do.Does(Do.Fun.body(Ma.Fun.answer(b, Sl2.Slots{a, c})), u, [fw, ow, kw], R.St(m, r, g), gs, Gc.Wd.run(u, frame.head(fr), [yw, kw], R.St(Freed(m, xs, a, c, Se.Last(n)), r, g), gs)):
  +i = {Se.Last(n) : Nat}
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +tb = {Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Th.Table(ss, xs, m, new, old, a, c)}
  +m2 = {Freed(m, xs, a, c, i) : T.Mem()}
  +h2 = {Ss.Here{m2, r, g, new, old} : Ss.Here}
  +x = {Ss.Fix{y, q, max, ds, ps} : Ss.Fix}
  +ls3 = {[fw, ow, kw] : T.Mem()}
  +ls4 = {[fw, ow, kw, Nt.Wd.num{i}] : T.Mem()}
  +ls5 = {[fw, ow, kw, Nt.Wd.num{i}, yw] : T.Mem()}
  +ls6 = {[fw, ow, kw, Nt.Wd.num{i}, yw, Nt.Wd.num{0n}] : T.Mem()}
  +both = {Ke.free.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, i) : Gc.And(Ah.Keeps(m, new, old, m2, new, old), Ke.Stand(y, q, max, a, c, Ts.Free(Ke.Is.in(xs, i), ss, i), Fe.Free(Ke.Is.in(xs, i), xs, i), m2, r, g, new, old))}
  +k2 = {L.fst(Ah.Keeps(m, new, old, m2, new, old), Ke.Stand(y, q, max, a, c, Ts.Free(Ke.Is.in(xs, i), ss, i), Fe.Free(Ke.Is.in(xs, i), xs, i), m2, r, g, new, old), both) : Ah.Keeps(m, new, old, m2, new, old)}
  +l2 = {Mg.here.live(y, q, max, ds, ps, a, c, Ts.Free(Ke.Is.in(xs, i), ss, i), Fe.Free(Ke.Is.in(xs, i), xs, i), m2, r, g, new, old, L.snd(Ah.Keeps(m, new, old, m2, new, old), Ke.Stand(y, q, max, a, c, Ts.Free(Ke.Is.in(xs, i), ss, i), Fe.Free(Ke.Is.in(xs, i), xs, i), m2, r, g, new, old), both)) : Ss.Here.live(x, h2)}
  +z = {Gc.Wd.run(u, frame.head(fr), [yw, kw], R.St(m2, r, g), gs) : Nt.Res}
  +ek = {Sv.exp.loc(h2, 2n, ls6, kw, {==}) : {Nt.State.exp(Ss.Here.state(h2), Rt.L(2n), ls6) == Some{kw} : Maybe<&2, Nt.Wd>}}
  (Nt.Wd.num{i}, (Se.next.exp(Ss.Here{m, r, g, new, old}, ls3, n, few, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 26n, Nt.Wd.num{n}, Mg.low.ticket(), e26, ls3)),
    (yw, (R.value.exp(xs, m, r, g, a, c, Gc.Regs.end(r), Ke.place(y, q, max, a, c, r, g, new, old, in, live), ls4, Rt.L(3n), i, Ke.tb.raw(ss, xs, m, new, old, a, c, tb), {==}, t, yw, at),
      Se.free.does(xs, m, r, g, new, old, a, c, b, gs, Rt.L(3n), i, ls5, {==}, Nt.Ins.goto{Nt.Exp.load{Rt.L(2n), 0n}, [Rt.L(4n), Rt.L(2n)]}, u, ran, z,
        ([yw, kw], (frame.head(fr), (Se.two.exps(h2, Rt.L(4n), Rt.L(2n), ls6, yw, kw, Sv.exp.loc(h2, 4n, ls6, yw, {==}), ek), (frame.exp(fr, fs, x, fine, h2, l2, kw, ls6, Ah.keep(Re.Frames.tree(Con{fr, fs}), m, new, old, m2, new, old, k2, kw, hk), Rt.L(2n), ek), {==})))))))))

# Slots.free has too few steps, or it does not start
def Free.none(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +b: Nat, +gs: R.Funs(), +i: Nat, p: Nat) -> Data:
  match p:
    case 0n: Unit
    case 1n+(+u): {Gc.Fn.run(u, Nt.Fn.rt{Sl2.Code.free(Ma.Code.slots(b))}, [Nt.Wd.num{i}], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}

def free.any(p: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +b: Nat, +gs: R.Funs(), +e: Nt.Exp, +i: Nat, +ls: T.Mem(), +he: R.Num(m, r, g, ls, e, i), +d: Nt.Ins, no: Free.none(m, r, g, b, gs, i, p)) -> Dz.Dies(Sl2.Slot.free(Ma.Code.slots(b), e, d), p, ls, R.St(m, r, g), gs):
  match p no:
    case 0n _: Unit{}
    case 1n+(+u) +no: Se.free.dies(m, r, g, new, old, b, gs, e, i, ls, he, d, u, no)

# with too few steps
def answer.dies(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +b: Nat, +gs: R.Funs(), +linked: Se.Slots.linked(b, a, c, gs), +n: Nat, +few: Gc.Le(n, Ma.Open.most()), +e26: {Nt.Mem.get(m, 26n) == Nt.Wd.num{n} : Nt.Wd}, +t: Nat, +yw: Nt.Wd, +at: {T.At(xs, Se.Last(n)) == Some{T.Full{t, yw}} : T.Slot()}, +fw: Nt.Wd, +ow: Nt.Wd, +kw: Nt.Wd, p: Nat, no: Free.none(m, r, g, b, gs, Se.Last(n), p)) -> Dz.Dies(Do.Fun.body(Ma.Fun.answer(b, Sl2.Slots{a, c})), p, [fw, ow, kw], R.St(m, r, g), gs):
  +i = {Se.Last(n) : Nat}
  +live = {Ke.st.live(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Hp.Live(y, q, max, r, g, new, old)}
  +tb = {Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Th.Table(ss, xs, m, new, old, a, c)}
  +ls3 = {[fw, ow, kw] : T.Mem()}
  +ls4 = {[fw, ow, kw, Nt.Wd.num{i}] : T.Mem()}
  +ls5 = {[fw, ow, kw, Nt.Wd.num{i}, yw] : T.Mem()}
  (Nt.Wd.num{i}, (Se.next.exp(Ss.Here{m, r, g, new, old}, ls3, n, few, Ke.low.load(y, q, max, a, c, m, r, g, new, old, in, live, 26n, Nt.Wd.num{n}, Mg.low.ticket(), e26, ls3)),
    (yw, (R.value.exp(xs, m, r, g, a, c, Gc.Regs.end(r), Ke.place(y, q, max, a, c, r, g, new, old, in, live), ls4, Rt.L(3n), i, Ke.tb.raw(ss, xs, m, new, old, a, c, tb), {==}, t, yw, at),
      free.any(p, m, r, g, new, old, b, gs, Rt.L(3n), i, ls5, {==}, Nt.Ins.goto{Nt.Exp.load{Rt.L(2n), 0n}, [Rt.L(4n), Rt.L(2n)]}, no)))))

def next.top(t: Ro.Talk, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: T.Mem(), h: Th.Main.has(t, ms, ss, m)) -> {Nt.Mem.get(m, 26n) == Nt.Wd.num{1n+Mt.len(ms)} : Nt.Wd}:
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{e, _}}}: e

# the heap after the hook
def Answer.here(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +xs: T.Slots(), +a: Nat, +c: Nat, +i: Nat) -> Ss.Here:
  Ss.Here{Freed(m, xs, a, c, i), r, g, new, old}

def give.with(+b: Nat, +u: Fl.Val, fr: Fl.Frame, +fs: List<&2, Fl.Frame>, +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +gf: Ss.T(Re.Frames.are_good(Con{fr, fs}))) -> Ss.T(Ss.Call.is_good(Ss.Give.call(u, Con{fr, fs}))):
  match fr gf:
    case Fl.Frame{+f, +vs} +gf:
      +hv = Re.Val.is_good(vs, Re.Place.held{})
      +ff = Re.Frames.are_good(fs)
      K.and.i(Re.Val.is_good(u, Re.Place.value{}) && hv, ff, K.and.i(Re.Val.is_good(u, Re.Place.value{}), hv, gu, K.and.l(hv, ff, gf)), K.and.r(hv, ff, gf))

# the call that the hook makes, by the first word of the frame
def give.all(+h: Ss.Here, +y: Fl.Val, +u: Fl.Val, fr: Fl.Frame, +fs: List<&2, Fl.Frame>, +same: {Re.Tree.of(y) == Re.Tree.of(u) : Gc.Tree}, +yw: Nt.Wd, +kw: Nt.Wd, +hy: Ss.Here.holds(h, Re.Tree.of(y), yw), +hk: Ss.Here.holds(h, Re.Frames.tree(Con{fr, fs}), kw)) ->
  Gc.And(Gc.And({Ss.Go.fn(Ss.Go.goto{frame.head(fr)}) == Some{Ss.Call.fn(Ss.Give.call(u, Con{fr, fs}))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(Ss.Go.goto{frame.head(fr)}, Ss.Give.call(u, Con{fr, fs})))), Ss.Here.all(h, Ss.Call.trees(Ss.Give.call(u, Con{fr, fs})), [yw, kw])):
  match fr hk:
    case Fl.Frame{+f, +vs} +hk: (({==}, {==}), (%same : Ss.Here.all(h, Re.Pair.trees(_, Re.Frames.tree(Con{Fl.Frame{f, vs}, fs})), [yw, kw]); Se.pair.all(h, Re.Tree.of(y), Re.Frames.tree(Con{Fl.Frame{f, vs}, fs}), yw, kw, hy, hk)))

# the parts are known
def answer.runs(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +run: Ro.Run, +p: St.Place, +rs: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +v: Fl.Val, +w: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +same: St.Level.same(v, w), +fr: Fl.Frame, +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, +found: Mg.Name(gs, Ma.Fun.answer(b, Sl2.Slots{a, c})), +linked: Se.Slots.linked(b, a, c, gs),
  +has: Th.Main.has(t, St.Rows.mines(rs), ss, m), +few: Gc.Le(1n+Mt.len(St.Rows.mines(rs)), Ma.Open.most()), +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(w, Con{fr, St.Rows.real(rs)}))), +rf: St.Rows.fine(cs, run, rs), +gf: Ss.T(Re.Frames.are_good(Con{fr, St.Rows.role(b, rs)})),
  +mk: Mk.Marked(r), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +tk: St.Main.talks(t, p), +room: Gc.Regs.room(r, 0n), +loose: Mm.Loose(m), +fw: Nt.Wd, +ow: Nt.Wd, +kw: Nt.Wd, +hk: Ah.Holds(Re.Frames.tree(Con{fr, St.Rows.role(b, rs)}), m, new, old, kw),
  +yw: Nt.Wd, +ey: {T.At(xs, Se.Last(1n+Mt.len(St.Rows.mines(rs)))) == Some{T.Full{2n, yw}} : T.Slot()}, +gy: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +hy: Ah.Holds(Re.Tree.of(v), m, new, old, yw), la: Se.Free.later(xs, m, r, g, a, c, b, gs, Se.Last(1n+Mt.len(St.Rows.mines(rs))), u)) ->
  Gc.Alt(Se.Short(u, c, Ss.Go.run(1n+u, o, [fw, ow, kw], R.St(m, r, g), gs)), Mr.Main.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, St.Now.give{w}, Con{St.Row{fr, None{}}, rs}, t, u, Ss.Go.run(1n+u, o, [fw, ow, kw], R.St(m, r, g), gs))):
  match la:
    case Inr{Tuple{+no, +lt}}:
      Inl{(Equal.trans(Nt.Res, Ss.Go.run(1n+u, o, [fw, ow, kw], R.St(m, r, g), gs), Gc.Fn.run(1n+u, Cu.Hook.fn(), [fw, ow, kw], R.St(m, r, g), gs), Nt.Res.more{}, Sb.go.run.of(o, 1n+u, Cu.Hook.fn(), names, 3n, Do.Fun.body(Ma.Fun.answer(b, Sl2.Slots{a, c})), [fw, ow, kw], R.St(m, r, g), gs, found, {==}),
        Dz.fun.dies(Ma.Fun.answer(b, Sl2.Slots{a, c}), 1n+u, [fw, ow, kw], R.St(m, r, g), gs, found, {==}, answer.dies(y, q, max, ds, ps, fine, a, c, in, ss, xs, m, r, g, new, old, h, b, gs, linked, 1n+Mt.len(St.Rows.mines(rs)), few, next.top(t, St.Rows.mines(rs), ss, m, has), 2n, yw, ey, fw, ow, kw, 1n+u, no))), lt)}
    case Inl{+ran}:
      +ms = {St.Rows.mines(rs) : List<&2, Th.Mine>}
      +n = {1n+Mt.len(ms) : Nat}
      +i = {Se.Last(n) : Nat}
      +tb = {Ke.st.table(y, q, max, a, c, ss, xs, m, r, g, new, old, h) : Th.Table(ss, xs, m, new, old, a, c)}
      +hc = {Ke.tb.few(ss, xs, m, new, old, a, c, tb) : Gc.Le(T.Len(xs), c)}
      +m2 = {Freed(m, xs, a, c, i) : T.Mem()}
      +ss2 = {Ts.Free(Ke.Is.in(xs, i), ss, i) : Th.Seens()}
      +xs2 = {Fe.Free(Ke.Is.in(xs, i), xs, i) : T.Slots()}
      +h2 = {Answer.here(m, r, g, new, old, xs, a, c, i) : Ss.Here}
      +fs = {St.Rows.role(b, rs) : List<&2, Fl.Frame>}
      +both = {Ke.free.stand(y, q, max, a, c, ss, xs, m, r, g, new, old, in, h, i) : Gc.And(Ah.Keeps(m, new, old, m2, new, old), Ke.Stand(y, q, max, a, c, ss2, xs2, m2, r, g, new, old))}
      +k2 = {L.fst(Ah.Keeps(m, new, old, m2, new, old), Ke.Stand(y, q, max, a, c, ss2, xs2, m2, r, g, new, old), both) : Ah.Keeps(m, new, old, m2, new, old)}
      +s2 = {L.snd(Ah.Keeps(m, new, old, m2, new, old), Ke.Stand(y, q, max, a, c, ss2, xs2, m2, r, g, new, old), both) : Ke.Stand(y, q, max, a, c, ss2, xs2, m2, r, g, new, old)}
      +e26 = {Ke.free.low(y, a, c, xs, m, in, hc, i, 26n, Mg.low.ticket()) : {Nt.Mem.get(m2, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}}
      +go = {Ss.Go.goto{frame.head(fr)} : Ss.Go}
      +ws = {[fw, ow, kw] : T.Mem()}
      +s = {R.St(m, r, g) : Nt.State}
      +z = {Gc.Wd.run(u, frame.head(fr), [yw, kw], Ss.Here.state(h2), gs) : Nt.Res}
      +fun = {Ma.Fun.answer(b, Sl2.Slots{a, c}) : Nt.Fun}
      +ga = {give.all(h2, v, w, fr, fs, same.tree(v, w, same), yw, kw, Ah.keep(Re.Tree.of(v), m, new, old, m2, new, old, k2, yw, hy), Ah.keep(Re.Frames.tree(Con{fr, fs}), m, new, old, m2, new, old, k2, kw, hk)) :
        Gc.And(Gc.And({Ss.Go.fn(go) == Some{Ss.Call.fn(Ss.Give.call(w, Con{fr, fs}))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(go, Ss.Give.call(w, Con{fr, fs})))), Ss.Here.all(h2, Ss.Call.trees(Ss.Give.call(w, Con{fr, fs})), [yw, kw]))}
      Inr{(go, ([yw, kw], (h2, (Equal.trans(Nt.Res, Ss.Go.run(1n+u, o, ws, s, gs), Gc.Fn.run(1n+u, Cu.Hook.fn(), ws, s, gs), z, Sb.go.run.of(o, 1n+u, Cu.Hook.fn(), names, 3n, Do.Fun.body(fun), ws, s, gs, found, {==}),
          Do.fun.run(fun, u, ws, s, gs, z, found, {==}, answer.does(y, q, max, ds, ps, fine, a, c, in, ss, xs, m, r, g, new, old, h, b, gs, linked, n, few, next.top(t, ms, ss, m, has), 2n, yw, ey, fw, ow, kw, fr, fs, hk, u, ran))),
        Mr.stays.runs(h2, y, q, max, ds, ps, gs, b, a, c, cs, pg, ss2, xs2, m2, run, p, St.Now.give{w}, Con{St.Row{fr, None{}}, rs}, t, go, [yw, kw], Mt.has.next(t, ms, ss, m, m2, Ke.Is.in(xs, i), Sd.in.len(ss, xs, m, new, old, a, c, tb, i), e26, has), at, rf,
          L.fst(Gc.And({Ss.Go.fn(go) == Some{Ss.Call.fn(Ss.Give.call(w, Con{fr, fs}))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(go, Ss.Give.call(w, Con{fr, fs})))), Ss.Here.all(h2, Ss.Call.trees(Ss.Give.call(w, Con{fr, fs})), [yw, kw]), ga),
          L.snd(Gc.And({Ss.Go.fn(go) == Some{Ss.Call.fn(Ss.Give.call(w, Con{fr, fs}))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(go, Ss.Give.call(w, Con{fr, fs})))), Ss.Here.all(h2, Ss.Call.trees(Ss.Give.call(w, Con{fr, fs})), [yw, kw]), ga),
          give.with(b, w, fr, fs, same.good(v, w, term, gy, same), gf), tk, (s2, (loose.free(y, a, c, xs, m, in, hc, i, loose), ({==}, (mk, (En.room.to(r, 0n, room), Equal.trans(Nt.Wd, Nt.Mem.get(m2, 30n), Nt.Mem.get(m, 30n), Nt.Wd.num{0n}, Ke.free.low(y, a, c, xs, m, in, hc, i, 30n, Mg.low.rest()), e30)))))))))))}

# The hook, for the relation
# --------------------------

# the role is at the hook with the frame fr of the source program on top: the cut has pushed it. y: the value in the slot
def Hook.runs(r: St.Role, +run: Ro.Run, +p: St.Place, +y: Fl.Val, +fr: Fl.Frame, +rs: List<&2, St.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: T.Mem(), +h: Ss.Here) -> Data:
  match r:
    case St.Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(St.Rows.fine(cs, run, rs), Gc.And(St.Cut.keeps(St.Role{x, gs, b, s, cs, q}, rs, y, t, h), Gc.And(Gc.And(Mk.Here.marked(h), Gc.And(St.Low.at(h, Ma.Rest.at(), 0n), St.Main.talks(t, p))),
        St.Call.at(x, Ss.Call.block{Cu.Hook.fn(), Fl.Way.fun{False{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, Con{fr, St.Rows.role(b, rs)}}, o, ws, h))))

def Hook.linked(+b: Nat, sl: Sl2.Slots, +gs: R.Funs()) -> Data:
  match sl:
    case Sl2.Slots{+a, +c}: Gc.And(Mg.Name(gs, Ma.Fun.answer(b, Sl2.Slots{a, c})), Se.Slots.linked(b, a, c, gs))

# the three words of the hook
def three.of(ws: T.Mem(), +x1: Gc.Tree, +x2: Gc.Tree, +x3: Gc.Tree, +m: T.Mem(), +new: Ke.Spots(), +old: Ke.Spots(), h: Ah.Holds.all(Gc.Tree.con{x1, Gc.Tree.con{x2, Gc.Tree.con{x3, Gc.Tree.nil{}}}}, m, new, old, ws)) ->
  Hp.Ex(Nt.Wd, a => Hp.Ex(Nt.Wd, b => Hp.Ex(Nt.Wd, c => Gc.And({ws == [a, b, c] : T.Mem()}, Ah.Holds(x3, m, new, old, c))))):
  match ws h:
    case Con{+a, Con{+b, Con{+c, Nil{}}}} Tuple{_, Tuple{_, Tuple{k, _}}}: (a, (b, (c, ({==}, k))))
    case Con{+a, Con{+b, Con{+c, Con{+d, +e}}}} Tuple{_, Tuple{_, Tuple{_, k}}}: Empty.absurd(Hp.Ex(Nt.Wd, a1 => Hp.Ex(Nt.Wd, b1 => Hp.Ex(Nt.Wd, c1 => Gc.And({Con{a, Con{b, Con{c, Con{d, e}}}} == [a1, b1, c1] : T.Mem()}, Ah.Holds(x3, m, new, old, c1))))), k)
    case Con{+a, Con{+b, Nil{}}} Tuple{_, Tuple{_, k}}: Empty.absurd(Hp.Ex(Nt.Wd, a1 => Hp.Ex(Nt.Wd, b1 => Hp.Ex(Nt.Wd, c1 => Gc.And({[a, b] == [a1, b1, c1] : T.Mem()}, Ah.Holds(x3, m, new, old, c1))))), k)
    case Con{+a, Nil{}} Tuple{_, k}: Empty.absurd(Hp.Ex(Nt.Wd, a1 => Hp.Ex(Nt.Wd, b1 => Hp.Ex(Nt.Wd, c1 => Gc.And({[a] == [a1, b1, c1] : T.Mem()}, Ah.Holds(x3, m, new, old, c1))))), k)
    case Nil{} k: Empty.absurd(Hp.Ex(Nt.Wd, a1 => Hp.Ex(Nt.Wd, b1 => Hp.Ex(Nt.Wd, c1 => Gc.And({Nil{} == [a1, b1, c1] : T.Mem()}, Ah.Holds(x3, m, new, old, c1))))), k)

def answer.with(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +run: Ro.Run, +p: St.Place, +rs: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +v: Fl.Val, +w: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +same: St.Level.same(v, w), +fr: Fl.Frame, +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, +found: Mg.Name(gs, Ma.Fun.answer(b, Sl2.Slots{a, c})), +linked: Se.Slots.linked(b, a, c, gs),
  +has: Th.Main.has(t, St.Rows.mines(rs), ss, m), +few: Gc.Le(1n+Mt.len(St.Rows.mines(rs)), Ma.Open.most()), +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(w, Con{fr, St.Rows.real(rs)}))), +rf: St.Rows.fine(cs, run, rs), +gf: Ss.T(Re.Frames.are_good(Con{fr, St.Rows.role(b, rs)})),
  +mk: Mk.Marked(r), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +tk: St.Main.talks(t, p), +room: Gc.Regs.room(r, 0n), +loose: Mm.Loose(m), +fw: Nt.Wd, +ow: Nt.Wd, +kw: Nt.Wd, +hk: Ah.Holds(Re.Frames.tree(Con{fr, St.Rows.role(b, rs)}), m, new, old, kw),
  full: Se.Full(T.At(xs, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rs)))), 2n, v, m, new, old)) ->
  Gc.And({Ss.Go.run(0n, o, [fw, ow, kw], R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Gc.Alt(Se.Short(u, c, Ss.Go.run(1n+u, o, [fw, ow, kw], R.St(m, r, g), gs)), Mr.Main.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, St.Now.give{w}, Con{St.Row{fr, None{}}, rs}, t, u, Ss.Go.run(1n+u, o, [fw, ow, kw], R.St(m, r, g), gs)))):
  match full:
    case Tuple{+yw, Tuple{+ey, Tuple{+gy, +hy}}}:
      (Equal.trans(Nt.Res, Ss.Go.run(0n, o, [fw, ow, kw], R.St(m, r, g), gs), Gc.Fn.run(0n, Cu.Hook.fn(), [fw, ow, kw], R.St(m, r, g), gs), Nt.Res.more{}, Sb.go.run.of(o, 0n, Cu.Hook.fn(), names, 3n, Do.Fun.body(Ma.Fun.answer(b, Sl2.Slots{a, c})), [fw, ow, kw], R.St(m, r, g), gs, found, {==}),
        Dz.fun.dies(Ma.Fun.answer(b, Sl2.Slots{a, c}), 0n, [fw, ow, kw], R.St(m, r, g), gs, found, {==}, answer.dies(y, q, max, ds, ps, fine, a, c, in, ss, xs, m, r, g, new, old, h, b, gs, linked, 1n+Mt.len(St.Rows.mines(rs)), few, next.top(t, St.Rows.mines(rs), ss, m, has), 2n, yw, ey, fw, ow, kw, 0n, Unit{}))),
        answer.runs(y, q, max, ds, ps, fine, gs, b, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, run, p, rs, t, u, v, w, term, same, fr, o, names, found, linked, has, few, at, rf, gf, mk, e30, tk, room, loose, fw, ow, kw, hk, yw, ey, gy, hy,
          Se.free.later(y, q, max, a, c, in, ss, xs, m, r, g, new, old, h, b, gs, linked, Se.Last(1n+Mt.len(St.Rows.mines(rs))), u)))

def hook.good(+fs: List<&2, Fl.Frame>, h: Ss.T(Ss.Call.is_good(Ss.Call.block{Cu.Hook.fn(), Fl.Way.fun{False{}}, Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, fs}))) -> Ss.T(Re.Frames.are_good(fs)):
  h

def answer.words(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +ds: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, ds, ps}), +gs: R.Funs(), +b: Nat, +a: Nat, +c: Nat, +in: Ke.Slots.in(y, a, c), +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Ke.Spots(), +old: Ke.Spots(), +h: Ke.Stand(y, q, max, a, c, ss, xs, m, r, g, new, old),
  +run: Ro.Run, +p: St.Place, +rs: List<&2, St.Row>, +t: Ro.Talk, +u: Nat, +v: Fl.Val, +w: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +same: St.Level.same(v, w), +fr: Fl.Frame, +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Cu.Hook.fn()} : Maybe<&2, Nt.Fn>}, +found: Mg.Name(gs, Ma.Fun.answer(b, Sl2.Slots{a, c})), +linked: Se.Slots.linked(b, a, c, gs),
  +has: Th.Main.has(t, St.Rows.mines(rs), ss, m), +few: Gc.Le(1n+Mt.len(St.Rows.mines(rs)), Ma.Open.most()), +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(w, Con{fr, St.Rows.real(rs)}))), +rf: St.Rows.fine(cs, run, rs), +gf: Ss.T(Re.Frames.are_good(Con{fr, St.Rows.role(b, rs)})),
  +mk: Mk.Marked(r), +e30: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}, +tk: St.Main.talks(t, p), +room: Gc.Regs.room(r, 0n), +loose: Mm.Loose(m), +ws: T.Mem(), +full: Se.Full(T.At(xs, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rs)))), 2n, v, m, new, old),
  k: Hp.Ex(Nt.Wd, w1 => Hp.Ex(Nt.Wd, w2 => Hp.Ex(Nt.Wd, w3 => Gc.And({ws == [w1, w2, w3] : T.Mem()}, Ah.Holds(Re.Frames.tree(Con{fr, St.Rows.role(b, rs)}), m, new, old, w3)))))) ->
  Gc.And({Ss.Go.run(0n, o, ws, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Gc.Alt(Se.Short(u, c, Ss.Go.run(1n+u, o, ws, R.St(m, r, g), gs)), Mr.Main.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, St.Now.give{w}, Con{St.Row{fr, None{}}, rs}, t, u, Ss.Go.run(1n+u, o, ws, R.St(m, r, g), gs)))):
  match k:
    case Tuple{+fw, Tuple{+ow, Tuple{+kw, Tuple{e, +hk}}}}:
      %Equal.sym(T.Mem(), ws, [fw, ow, kw], e) : Gc.And({Ss.Go.run(0n, o, _, R.St(m, r, g), gs) == Nt.Res.more{} : Nt.Res}, Gc.Alt(Se.Short(u, c, Ss.Go.run(1n+u, o, _, R.St(m, r, g), gs)), Mr.Main.goes(St.Role{Ss.Fix{y, q, max, ds, ps}, gs, b, Sl2.Slots{a, c}, cs, pg}, run, p, St.Now.give{w}, Con{St.Row{fr, None{}}, rs}, t, u, Ss.Go.run(1n+u, o, _, R.St(m, r, g), gs))))
      answer.with(y, q, max, ds, ps, fine, gs, b, a, c, in, cs, pg, ss, xs, m, r, g, new, old, h, run, p, rs, t, u, v, w, term, same, fr, o, names, found, linked, has, few, at, rf, gf, mk, e30, tk, room, loose, fw, ow, kw, hk, full)

# FACT d: the hook gives w, which is the value y or the list of it. The source program has the value w for the frame fr then: this is what the
# law of an offer says (Offer.gives), and it is a premise here
def answer(x: Ss.Fix, +gs: R.Funs(), +b: Nat, sl: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +y: Fl.Val, +w: Fl.Val, +term: Ss.T(Fl.Val.is_term(y)), +same: St.Level.same(y, w), +fr: Fl.Frame, +rs: List<&2, St.Row>, +o: Ss.Go, +ws: T.Mem(), h: Ss.Here,
  linked: Hook.linked(b, sl, gs), fine: Ss.Fix.fine(x), in: Mr.Slots.fine(x, sl), hook: Hook.runs(St.Role{x, gs, b, sl, cs, pg}, run, p, y, fr, rs, t, o, ws, h),
  +at: St.Run.at(run, p, Ss.Call.step(Fs.Prog.blocks(pg), Ss.Give.call(w, Con{fr, St.Rows.real(rs)}))), loose: Mm.Loose(Mr.Here.mem(h)), +u: Nat) ->
  Gc.And({Ss.Go.run(0n, o, ws, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}, Gc.Alt(Se.Short(u, Sl2.Slots.most(sl), Ss.Go.run(1n+u, o, ws, Ss.Here.state(h), gs)), Mr.Main.goes(St.Role{x, gs, b, sl, cs, pg}, run, p, St.Now.give{w}, Con{St.Row{fr, None{}}, rs}, t, u, Ss.Go.run(1n+u, o, ws, Ss.Here.state(h), gs)))):
  match x sl h linked fine in hook loose:
    case Ss.Fix{+y0, +q, +max, +ds, +ps} Sl2.Slots{+a, +c} Ss.Here{+m, +r, +g, +new, +old} Tuple{+found, +fl} +fine +in Tuple{+rf, Tuple{Tuple{_, Tuple{+ss, Tuple{Tuple{+xs, +tb}, Tuple{Tuple{+has, +fo}, Tuple{+few, +sl0}}}}}, Tuple{Tuple{+mk, Tuple{+e30, +tk}}, Tuple{Tuple{+names, _}, Tuple{Tuple{+live, +room}, Tuple{+all, +good}}}}}} +loose:
      +kt = {Re.Frames.tree(Con{fr, St.Rows.role(b, rs)}) : Gc.Tree}
      answer.words(y0, q, max, ds, ps, fine, gs, b, a, c, in, cs, pg, ss, xs, m, r, g, new, old, Mr.stand.of(y0, q, max, ds, ps, a, c, ss, xs, m, r, g, new, old, live, tb, fo), run, p, rs, t, u, y, w, term, same, fr, o, names, found, fl, has, few, at, rf, hook.good(Con{fr, St.Rows.role(b, rs)}, good), mk, e30, tk, room, loose, ws,
        Se.slot.full(ss, xs, m, new, old, a, c, tb, Nat.mul(2n, 1n+Mt.len(St.Rows.mines(rs))), 2n, y, sl0), three.of(ws, Re.Tree.of(St.Fun.val(Cu.Hook.fn())), Re.Tree.of(Fl.Val.opq{}), kt, m, new, old, all))
