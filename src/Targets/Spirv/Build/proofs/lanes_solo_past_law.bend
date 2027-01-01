# LAW: the turn behind the end of a run
# ======================================
#
# Past.law of ./lanes_solo_result.bend. The run of the call has its end: the lane is at a spot of ./lanes_solo_out.bend (walk of ./lanes_solo_past.bend), and the next turn goes to the next spot.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/step.bend as Ms
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_first.bend as Fi
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/status_turn.bend as Mst
import ../../Machine/proofs/status_frame.bend as Msf
import ../../Machine/proofs/host/rule.bend as Ru
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/group.bend as Sl
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/turn.bend as Tu
import ./lane_group.bend as Lg
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_words.bend as Lw
import ./lanes_program.bend as Pr
import ./lanes_turns.bend as Tu2
import ./lanes_says.bend as Sy
import ./lanes_sees.bend as Se
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm
import ./lanes_done_touches.bend as Dt
import ./lanes_over_run.bend as Ov
import ./lanes_quits.bend as Qt
import ./lanes_placed.bend as Pd
import ./lanes_road.bend as Rl
import ./lanes_limit.bend as Lm
import ./lanes_next_turn.bend as Nx
import ./lanes_big.bend as Bg
import ./lanes_solo_begin.bend as Sb
import ./lanes_solo_turn.bend as St
import ./lanes_solo_keeps.bend as Kp
import ./lanes_solo_road.bend as Rd
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_out.bend as Ou
import ./lanes_solo_past.bend as Pa
import ./lanes_solo_result.bend as Re

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def T0(+vs: St.Vs(), +v: Mm.Buffers) -> T.Touches():
  St.T0(vs, v)

# What the run gave
# -----------------

def Stuck(+x: Ss.Fix, +t: Fl.Step) -> Data:
  Hp.Ex(Nat, i => {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.stuck{} : Fl.Step})

def value(q: Bool) -> Nt.Wd:
  Bool.pick(Nt.Wd, q, Nt.Status.memory(), Nt.Status.none())

def Gave(+x: Ss.Fix, +t: Fl.Step, +w: Nt.Wd) -> Data:
  Hp.Ex(Bool, q => Gc.And({w == value(q) : Nt.Wd}, Gc.Alt({q == True{} : Bool}, Stuck(x, t))))

def Res.word(r: Nt.Res) -> Nt.Wd:
  match r:
    case Nt.Res.ret{w, _}:
      w
    case _:
      Nt.Wd.num{0n}

def gave.of(+x: Ss.Fix, +t: Fl.Step, +w: Nt.Wd, +a: Nt.State, h: Gc.Alt(Ss.Ends.stuck(x, t, Nt.Res.ret{w, a}), Ss.Ends.memory(x, t, Nt.Res.ret{w, a}))) -> Gave(x, t, w):
  match h:
    case Inl{Tuple{k, Inl{Tuple{+b, +e}}}}:
      (False{}, (Equal.cong(Nt.Res, Nt.Wd, r => Res.word(r), Nt.Res.ret{w, a}, Nt.Res.ret{Nt.Status.none(), b}, e), Inr{k}))
    case Inl{Tuple{k, Inr{+e}}}:
      K.ff(Gave(x, t, w), Equal.cong(Nt.Res, Bool, r => Re.Is.trap(r), Nt.Res.ret{w, a}, Nt.Res.trap{}, e))
    case Inr{Tuple{Tuple{+b, +e}, _}}:
      (True{}, (Equal.cong(Nt.Res, Nt.Wd, r => Res.word(r), Nt.Res.ret{w, a}, Nt.Res.ret{Nt.Status.memory(), b}, e), Inl{{==}}))

def gave(+x: Ss.Fix, c: Ss.Call, +w: Nt.Wd, +a: Nt.State, l: Ca.Live(c), h: Rl.Why.end(x, c, Nt.Res.ret{w, a})) -> Gave(x, Ss.Call.step(Ss.Fix.bs(x), c), w):
  match c l h:
    case Ss.Call.done{+r} l _:
      Empty.absurd(Gave(x, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.done{r}), w), l)
    case Ss.Call.block{+p, +b, +d, +e} _ h:
      gave.of(x, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{p, b, d, e}), w, a, h)
    case Ss.Call.eval{+p, +b} _ h:
      gave.of(x, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.eval{p, b}), w, a, h)
    case Ss.Call.apply{+p, +b, +d, +e} _ h:
      gave.of(x, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.apply{p, b, d, e}), w, a, h)
    case Ss.Call.call{+p, +b, +d, +e, +f} _ h:
      gave.of(x, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.call{p, b, d, e, f}), w, a, h)

def halves(q: Bool, n: Lr.Nums, +lo: U32, +hi: U32, h: Lr.Is(n, value(q), lo, hi)) -> Gc.And({lo == Ou.Says(q) : U32}, {hi == 0 : U32}):
  match q n h:
    case True{} Lr.Nums{_, _, _} Tuple{_, Tuple{a, b}}:
      (a, b)
    case False{} Lr.Nums{_, _, _} Tuple{_, Tuple{a, b}}:
      (a, b)

# The start of the way
# --------------------

def Facts(+g: N.Prog, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And({N.Prog.two(g) == Nat.double(Pd.Top(g)) : Nat}, Pr.Turn.in(N.Prog.nums(g), v)), Gc.Le(8n, Pd.Top(g)))

def facts.of(fx: Ss.Fix, +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, h: Pr.Loaded(fx, bs, n, y, top, two, ms, v)) -> Facts(N.Prog{bs, n, y, top, two, ms}, v):
  match fx h:
    case Ss.Fix{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{a, b}, Tuple{+ds, Tuple{_, Tuple{c, _}}}}}}:
      ((a, b), c)

def facts(g: N.Prog, +fx: Ss.Fix, +v: Mm.Buffers, h: B.Code.there(g, fx, v)) -> Facts(g, v):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{a, _}:
      facts.of(fx, bs, n, y, top, two, ms, v, a)

def words.two(+two: Nat, +tp: Nat, +e: {two == Nat.double(tp) : Nat}) -> {U32.from_nat(Nat.double(tp)) == Gr.U(two) : U32}:
  %e : {U32.from_nat(_) == Gr.U(two) : U32}
  Nu.u32.from(two)

def ends(+tp: Nat, +two: Nat, +e2: {two == Nat.double(tp) : Nat}) -> Gc.Le(Nat.double(Fr.Frame.end(tp)), Sl.Slice.size(two)):
  %e2 : Gc.Le(Nat.double(Nat.add(64n, Nat.mul(16n, _))), Sl.Slice.size(two))
  %Li.twice(Nat.add(64n, Nat.mul(16n, two))) : Gc.Le(_, Sl.Slice.size(two))
  Li.lin([two], [], Li.Ex.add{Li.Ex.add{Li.Ex.k{64n}, Li.Ex.mul{16n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{64n}, Li.Ex.mul{16n, Li.Ex.v{0n}}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==})

def room(+tp: Nat, +two: Nat, +v: Mm.Buffers, +e: {two == Nat.double(tp) : Nat}, +f: Ac.Fits(two), +sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +r4: F.At(v, 3, 4, Gr.U(two))) -> Fr.Room(v, tp):
  ((Sl.Slice.size(two), (sz, (Rd.size.fits(two, f), ends(tp, two, e)))), (%Equal.sym(U32, U32.from_nat(Nat.double(tp)), Gr.U(two), words.two(two, tp, e)) : F.At(v, 3, 4, _); r4))

def stay.sym(+v: Mm.Buffers, +w: Mm.Buffers, s: Pa.Stay(v, w)) -> Pa.Stay(w, v):
  (a, b) = s
  (Equal.sym(Mb(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), a), Equal.sym(Mu(), W.Size(w, 0), W.Size(v, 0), b))

# what is there when the run ends at u. v: the buffers now
def env(+g: N.Prog, +fx: Ss.Fix, +u: Mm.Buffers, +v: Mm.Buffers, +f: Ac.Fits(N.Prog.two(g)), +ho: Ca.Home(g, fx, v), +r4: F.At(v, 3, 4, Gr.U(N.Prog.two(g))), +e: {N.Prog.two(g) == Nat.double(Pd.Top(g)) : Nat}, +s: Pa.Stay(v, u), b: Bg.Big(u)) -> Ou.Env(Pd.Top(g), N.Prog.two(g), u):
  (Pa.room.stay(Pd.Top(g), v, u, s, room(Pd.Top(g), N.Prog.two(g), v, e, f, Ca.home.size(g, fx, v, ho), r4)), (Pa.told(v, u, 4, Gr.U(N.Prog.two(g)), Pa.code.of(v, u, s), r4), b))

def ins(+q: Bool, +n: Lr.Nums, +two: U32, +u: Mm.Buffers, +pc: U32, +fp: U32, +e: U32, +d: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32, i: Ms.Ins(two, u, pc, fp, 69, e, d, lo, hi, yl, yh), h: Gc.And({lo == Ou.Says(q) : U32}, {hi == 0 : U32})) -> Ms.Ins(two, u, pc, fp, 69, e, d, Ou.Says(q), 0, yl, yh):
  (+a, +b) = h
  %a : Ms.Ins(two, u, pc, fp, 69, e, d, _, 0, yl, yh)
  %b : Ms.Ins(two, u, pc, fp, 69, e, d, lo, _, yl, yh)
  i

def before.at(+g: N.Prog, +q: Bool, +n: Lr.Nums, z: S.Cpu, +u: Mm.Buffers, ti: Pr.Turn.in(n, u), c: Gc.And(S.Control.is(u, 0, 0), N.Ground.frame(0n, n, Pd.Top(g), u)), r: Qt.Returns(n, N.Prog.two(g), z, u, value(q))) -> Ou.Before(n, Pd.Top(g), N.Prog.two(g), Ou.Says(q), z, u):
  match z c r:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{z0, gf} Tuple{+e, Tuple{+d, Tuple{+lo, Tuple{+hi, Tuple{+yl, Tuple{+yh, Tuple{es, Tuple{i, hw}}}}}}}}:
      ((z0, es), ((gf, ti), (e, (d, (yl, (yh, ins(q, n, Gr.U(N.Prog.two(g)), u, pc, fp, e, d, lo, hi, yl, yh, i, halves(q, n, lo, hi, hw))))))))

def before.to(+g: N.Prog, +q: Bool, +w: Nt.Wd, +t: Nt.State, +z: S.Cpu, +u: Mm.Buffers, +e: {w == value(q) : Nt.Wd}, ti: Pr.Turn.in(N.Prog.nums(g), u), h: Qt.Quits(g, 0n, z, u, Nt.Res.ret{w, t})) -> Ou.Before(N.Prog.nums(g), Pd.Top(g), N.Prog.two(g), Ou.Says(q), z, u):
  (c, r) = h
  before.at(g, q, N.Prog.nums(g), z, u, ti, c, (%e : Qt.Returns(N.Prog.nums(g), N.Prog.two(g), z, u, _); r))

# Where the lane is
# -----------------

def Spot(+g: N.Prog, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Ou.Spot, y => Pa.There(y, g, s, N.Prog.nums(g), Pd.Top(g), N.Prog.two(g), z, v))

def spot.ret(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +q: Tr.Acts(), +w: Nt.Wd, +t: Nt.State, +z2: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +f: Ac.Fits(N.Prog.two(g)), +ho: Ca.Home(g, fx, v), +r4: F.At(v, 3, 4, Gr.U(N.Prog.two(g))), fa: Facts(g, v), +b: Bg.Big(u),
  k: Hp.Ex(Bool, p => Gc.And({w == value(p) : Nt.Wd}, Gc.Alt({p == True{} : Bool}, N.Stuck(g, s)))), +e: Qt.Quits(g, 0n, z2, u, Nt.Res.ret{w, t}), +h: Ov.Ups(q, N.Prog.two(g), z2, u, z, v)) -> Spot(g, s, z, v):
  ((+e2, +ti), +t8) = fa
  (+p, (+ew, wy)) = k
  +o = {Inl{Ov.of.returns(g, 0n, z2, u, w, t, e)} : Nx.Over(z2, u)}
  +st = {stay.sym(u, v, Pa.back(q, N.Prog.two(g), z2, u, z, v, o, h)) : Pa.Stay(v, u)}
  Pa.walk(q, Ou.Spot.back{p}, g, s, N.Prog.nums(g), Pd.Top(g), N.Prog.two(g), z2, u, z, v, words.two(N.Prog.two(g), Pd.Top(g), e2), K.le.trans(5n, 8n, Pd.Top(g), {==}, t8), St.two.fits(N.Prog.two(g), f),
    ((wy, o), (env(g, fx, u, v, f, ho, r4, e2, st, b), before.to(g, p, w, t, z2, u, ew, Pa.turn.host(N.Prog.nums(g), v, u, Pa.code.of(v, u, st), ti), e))), h)

# The status behind the turn
# --------------------------

def Stat(+g: N.Prog, +s: Fl.Step, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(w, 0, q), S.Yes(Sy.Status.of(Some{q}, False{}, Ru.Asks.of(Some{q}, Some{Sy.Cpu.fp(y)}, Me.Read(w, 0, 3), Me.Read(w, 0, 5))))), Gc.And(Ca.Status(q), Ca.Six(g, s, q))))

def stat.in(+g: N.Prog, +s: Fl.Step, +n: Lr.Nums, +tp: Nat, +xs: List<&2, Cd.Instr>, +l: U32, y: S.Cpu, +w: Mm.Buffers, +ro: Fr.Room(w, tp), h: Ou.In(n, tp, xs, l, y, w)) -> Stat(g, s, y, w):
  match y h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+bank, Tuple{_, Tuple{Tuple{+e, _}, Tuple{_, z0}}}}:
      (0, ((z0, (%Equal.sym(U32, fp, U32.from_nat(Fr.Fp(0n, tp, bank)), e) : S.Yes(Sy.Status.of(Some{0}, False{}, Ru.Asks.of(Some{0}, Some{_}, Me.Read(w, 0, 3), Me.Read(w, 0, 5)))); Tu.fp0.nz(w, tp, bank, ro))), (Inl{{==}}, Inl{{==}})))

def stat(x: Ou.Spot, +g: N.Prog, +s: Fl.Step, +n: Lr.Nums, +tp: Nat, +two: Nat, +y: S.Cpu, +w: Mm.Buffers, wy: Pa.Why(Ou.Next(x), g, s), +ro: Fr.Room(w, tp), h: Ou.At(n, tp, two, Ou.Next(x), y, w)) -> Stat(g, s, y, w):
  match x wy h:
    case Ou.Spot.back{+q} _ h:
      stat.in(g, s, n, tp, Tu.Turn.tail(), Ou.Says(q), y, w, ro, h)
    case Ou.Spot.one{+q} _ h:
      stat.in(g, s, n, tp, Tu.Turn.xs10(), Ou.Says(q), y, w, ro, h)
    case Ou.Spot.two{+q} _ h:
      stat.in(g, s, n, tp, Tu.Turn.xs11(), Ou.Says(q), y, w, ro, h)
    case Ou.Spot.none{+q} _ h:
      stat.in(g, s, n, tp, Tu.Turn.xs12(), Ou.Says(q), y, w, ro, h)
    case Ou.Spot.memory{True{}} _ h:
      stat.in(g, s, n, tp, Tu.Turn.xs18(), 1, y, w, ro, h)
    case Ou.Spot.memory{False{}} _ h:
      stat.in(g, s, n, tp, Tu.Turn.xs13(), 2, y, w, ro, h)
    case Ou.Spot.more{} _ h:
      stat.in(g, s, n, tp, Tu.Turn.xs17(), 2, y, w, ro, h)
    case Ou.Spot.six{} k h:
      (6, ((Pa.said.is(n, Tu.Turn.xs18(), 6, y, w, h), {==}), (Inr{Inr{Inr{{==}}}}, Inr{k})))
    case Ou.Spot.five{} _ h:
      (5, ((Pa.said.is(n, Nil{}, 5, y, w, h), {==}), (Inr{Inr{Inl{{==}}}}, Inl{{==}})))
    case Ou.Spot.trap{} _ h:
      (5, ((Pa.said.is(n, Nil{}, 5, y, w, h), {==}), (Inr{Inr{Inl{{==}}}}, Inl{{==}})))
    case Ou.Spot.end{} _ h:
      (5, ((Pa.said.is(n, Nil{}, 5, y, w, h), {==}), (Inr{Inr{Inl{{==}}}}, Inl{{==}})))

# The turn
# --------

def turns(+q: U32, +two: Nat, +i: U32, +vs: St.Vs(), +z: S.Cpu, +v: Mm.Buffers, +ws: St.Vs(), +y: S.Cpu, +w: Mm.Buffers, +f: Ac.Fits(two), rn: B.Runs(vs, two, z, i), +run: St.Runs(vs, v, ws, w), +cy: S.Vars.cpu(ws, y), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), sc: N.Scan.none(v, two),
  +may: S.Yes(Fi.Touches.may(Gr.U(two), T0(vs, v))), +s: S.Control.is(w, 0, q), +h: S.Yes(Sy.Status.of(Some{q}, False{}, Ru.Asks.of(Some{q}, Some{Sy.Cpu.fp(y)}, Me.Read(w, 0, 3), Me.Read(w, 0, 5)))), so: Ca.Status(q)) -> Gc.And(Ca.Turns(two, i, vs, v, ws, y, w, q), Ca.Alone(two, z, vs, v)):
  (+fu, (+cz, (+t, (+hr, +hl)))) = rn
  ((run, ((Lg.full.back(ws, Gt.turn.full(vs, v, ws, w, Lg.full.to(vs, fu), run)), (cy, (Wm.two.turn(vs, v, ws, w, Gr.U(two), t, run), St.counts(vs, v, ws, w, i, q, hr, hl, (%s : Sa.Alt(S.Yes(Mst.Nope(_)), Mst.Stopped(ws)); Mst.stops(Gr.U(two), vs, v, ws, w, z0, may, run)), run, Gt.mid(vs, v, Me.St{ws, w}, run))))),
    (s, (St.words(128n, two, f, vs, v, ws, w, run, may, {==}), (St.placed(y, z, q, False{}, vs, ws, Me.Read(w, 0, 3), Me.Read(w, 0, 5), cz, cy, pl, h, (%s : Sa.Alt(S.Yes(Mst.Nope(_)), {Mst.At(ws, Ma.Fp()) == Mst.At(vs, Ma.Fp()) : Mu()}); Msf.stays(Gr.U(two), vs, v, ws, w, z0, may, run))),
      ((so, St.grows(U32.is_eq(q, 4), q, False{}, Sy.Cpu.fp(y), w, {==}, h)), (St.kept(Gr.U(two), vs, v, ws, w, run, may, 52, {==}), St.kept(Gr.U(two), vs, v, ws, w, run, may, 5, {==})))))))),
    (St.blind(Gr.U(two), vs, v, may), Inr{sc}))

def may.of(+two: Nat, +i: U32, +vs: St.Vs(), +z: S.Cpu, +v: Mm.Buffers, +ws: St.Vs(), +w: Mm.Buffers, rn: B.Runs(vs, two, z, i), +run: St.Runs(vs, v, ws, w), +us: St.Vs(), fr: Tr.From(two, us, z), mu: S.Yes(Fi.Touches.may(Gr.U(two), T0(us, v)))) -> S.Yes(Fi.Touches.may(Gr.U(two), T0(vs, v))):
  (+fu, (+cz, (+t, _))) = rn
  (+fv, (+cu, +tu)) = fr
  %Equal.sym(T.Touches(), T0(vs, v), T0(us, v), Dt.turn(vs, us, v, Me.St{ws, w}, Wm.agree(vs, us, z, Gr.U(two), Lg.full.to(vs, fu), fv, cz, cu, t, tu), Lg.full.to(vs, fu), fv, run)) : S.Yes(Fi.Touches.may(Gr.U(two), _))
  mu

def halves.same(n: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : Mb()}) -> Sy.Halves.same(n, v, w, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{Sp.reads(w, v, 1, Gr.U(Nat.add(i, p)), e)}, halves.same(p, v, w, i, e))

def places.same(ps: List<&2, Gc.Spot>, +v: Mm.Buffers, +w: Mm.Buffers, +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : Mb()}) -> Sy.Places.same(ps, v, w):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest}:
      (halves.same(Nat.add(n, n), v, w, Nat.add(a, a), e), places.same(rest, v, w, e))

def enters.no(g: N.Prog, y: S.Cpu, +w: Mm.Buffers, h: N.Exits(y, w)) -> {N.Enters(g, y) == False{} : Bool}:
  match g y h:
    case N.Prog{+bs, +n, _, _, _, _} S.Cpu{+pc, _, _, +sp, _} Tuple{+b, _}:
      %Equal.sym(U32, sp, 0, b) : {(U32.is_eq(_, 1) && N.Starts.nums(n, N.Fns(bs), pc)) == False{} : Bool}
      {==}

def stays(+g: N.Prog, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +e: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(v, 1) : Mb()}, +ex: N.Exits(y, w), h: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), v, B.One(m, x))) -> Ca.Stays(g, m, x, v, y, w):
  (Kp.told.same(N.Prog.nums(g), N.Prog.marks(g), m, x, v, w, places.same([Se.Bottom()], v, w, e), h), (Equal.sym(Mu(), Me.Read(w, 1, Se.Cap.at(x)), Me.Read(v, 1, Se.Cap.at(x)), Sp.reads(w, v, 1, Se.Cap.at(x), e)), (enters.no(g, y, w, ex), Inr{ex})))

def did.with(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Ca.Words(), +x: S.Space, +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, +f: Ac.Fits(N.Prog.two(g)), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i), sc: N.Scan.none(v, N.Prog.two(g)), +y: S.Cpu, +w: Mm.Buffers, mk: Lg.Makes(vs, v, y, w),
  +us: St.Vs(), fr: Tr.From(N.Prog.two(g), us, z), mu: S.Yes(Fi.Touches.may(Gr.U(N.Prog.two(g)), T0(us, v))), a: Stat(g, s, y, w), b: Ca.Stays(g, m, x, v, y, w)) -> Re.Did(g, fx, s, m, x, i, vs, z, v):
  (+ws, (+run, +cy)) = mk
  (+q, ((+c, +h), (so, sx))) = a
  (ws, (y, (w, (q, ((turns(q, N.Prog.two(g), i, vs, z, v, ws, y, w, f, rn, run, cy, pl, z0, sc, may.of(N.Prog.two(g), i, vs, z, v, ws, w, rn, run, us, fr, mu), c, h, so), sx), Inl{b})))))

def did(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Ca.Words(), +x: S.Space, +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, +f: Ac.Fits(N.Prog.two(g)), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i), sc: N.Scan.none(v, N.Prog.two(g)), told: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), v, B.One(m, x)),
  +sp: Ou.Spot, wy: Pa.Why(sp, g, s), +t8: Gc.Le(8n, Pd.Top(g)), +en: Ou.Env(Pd.Top(g), N.Prog.two(g), v), h: Ou.Goes(N.Prog.nums(g), Pd.Top(g), N.Prog.two(g), Ou.Next(sp), z, v)) -> Re.Did(g, fx, s, m, x, i, vs, z, v):
  (+y, (+w, ((+us, (+gs, ((fr, mu), +st))), (+a, +e1)))) = h
  +e2 = {Pa.env.stay(Pd.Top(g), N.Prog.two(g), v, w, Pa.stay.turn(N.Prog.two(g), z, v, y, w, gs, st), Bg.step(Tr.Act.turn{}, N.Prog.two(g), z, v, y, w, gs, st, Pa.env.big(Pd.Top(g), N.Prog.two(g), v, en)), en) : Ou.Env(Pd.Top(g), N.Prog.two(g), w)}
  +ro = {Pa.env.room(Pd.Top(g), N.Prog.two(g), w, e2) : Fr.Room(w, Pd.Top(g))}
  did.with(g, fx, s, m, x, z, v, vs, i, f, pl, z0, rn, sc, y, w, Lg.step(N.Prog.two(g), i, vs, z, v, y, w, gs, rn, st), us, fr, Fi.loose(T0(us, v), Gr.U(N.Prog.two(g)), mu), stat(sp, g, s, N.Prog.nums(g), Pd.Top(g), N.Prog.two(g), y, w, Pa.why.next(sp, g, s, wy), ro, a),
    stays(g, m, x, v, y, w, e1, Pa.exits(sp, N.Prog.nums(g), Pd.Top(g), N.Prog.two(g), y, w, K.le.trans(3n, 8n, Pd.Top(g), {==}, t8), ro, Pa.env.word(Pd.Top(g), N.Prog.two(g), w, e2), a), told))

def did.spot(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Ca.Words(), +x: S.Space, +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, +f: Ac.Fits(N.Prog.two(g)), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i), sc: N.Scan.none(v, N.Prog.two(g)), told: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), v, B.One(m, x)), fa: Facts(g, v), h: Spot(g, s, z, v)) -> Re.Did(g, fx, s, m, x, i, vs, z, v):
  ((+e2, _), +t8) = fa
  (+sp, ((wy, _), (+en, +a))) = h
  did(g, fx, s, m, x, z, v, vs, i, f, pl, z0, rn, sc, told, sp, wy, t8, en, Ou.goes(sp, N.Prog.nums(g), Pd.Top(g), N.Prog.two(g), z, v, Pa.live(sp, N.Prog.nums(g), Pd.Top(g), N.Prog.two(g), z, v, z0, a), words.two(N.Prog.two(g), Pd.Top(g), e2), K.le.trans(5n, 8n, Pd.Top(g), {==}, t8), Pa.env.room(Pd.Top(g), N.Prog.two(g), v, en), Pa.env.word(Pd.Top(g), N.Prog.two(g), v, en), Pa.env.big(Pd.Top(g), N.Prog.two(g), v, en), a))

# The law
# -------

def spot.why(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +w: Nt.Wd, +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, r: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), h: Gave(x, Ss.Call.step(Ss.Fix.bs(x), c), w)) -> Hp.Ex(Bool, p => Gc.And({w == value(p) : Nt.Wd}, Gc.Alt({p == True{} : Bool}, N.Stuck(g, s)))):
  match h:
    case Tuple{+p, Tuple{a, Inl{b}}}:
      (p, (a, Inl{b}))
    case Tuple{+p, Tuple{a, Inr{k}}}:
      (p, (a, Inr{Re.stuck.run(g, x, s, c, e, r, k)}))

def spot(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +q: Tr.Acts(), w: Nt.Res, +z2: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +f: Ac.Fits(N.Prog.two(g)), +ho: Ca.Home(g, fx, v), +z0: S.Control.is(v, 0, 0), +has: Tu2.Prog.has(g, fx, v), +r4: F.At(v, 3, 4, Gr.U(N.Prog.two(g))), fa: Facts(g, v), r: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), l: Ca.Live(c),
  y: Rl.Why.end(Rd.R(fx), c, w), b: Bg.Big(u), e: Qt.Quits(g, 0n, z2, u, w), h: Ov.Ups(q, N.Prog.two(g), z2, u, z, v)) -> Spot(g, s, z, v):
  match w y e:
    case Nt.Res.ret{+w, +t} y e:
      spot.ret(g, fx, s, q, w, t, z2, u, z, v, f, ho, r4, fa, b, spot.why(g, Rd.R(fx), s, c, w, Rd.blocks(g, fx, v, has), r, gave(Rd.R(fx), c, w, t, l, y)), e, h)
    case Nt.Res.trap{} _ +e:
      Nx.trap.on(q, Spot(g, s, z, v), g, z2, u, z, v, e, z0, h)
    case Nt.Res.wrong{} _ e:
      Empty.absurd(Spot(g, s, z, v), e)
    case Nt.Res.more{} _ e:
      Empty.absurd(Spot(g, s, z, v), e)

def go(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, +f: Ac.Fits(N.Prog.two(g)), +ho: Ca.Home(g, fx, v), pl: S.Placed(z), +sd: Ca.Stand(g, fx, s, c, m, x, hs, z, v), +z0: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i), pr: Rd.Parts(g, fx, v), h: Nx.Past(g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), z, v)) -> Re.Did(g, fx, s, m, x, i, vs, z, v):
  (+has, (+r4, _)) = pr
  (+w, (+z2, (+u, (+q, (((y, b), e), (ups, _)))))) = h
  +ca = {Re.stand.calls(g, fx, s, c, m, x, hs, z, v, sd) : Ca.Calls(g, s, c)}
  +fa = {facts(g, fx, v, Re.home.code(g, fx, v, ho)) : Facts(g, v)}
  did.spot(g, fx, s, m, x, z, v, vs, i, f, pl, z0, rn, Re.scan.of(g, s, c, v, Rd.stand.run(g, fx, s, c, m, x, hs, z, v, sd)), Re.places.told(g, m, x, v, Re.places.of(g, fx, m, x, v, Re.stand.space(g, fx, s, c, m, x, hs, z, v, sd))), fa,
    spot(g, fx, s, c, q, w, z2, u, z, v, f, ho, z0, has, r4, fa, Re.runs.of(g, s, c, ca), Re.live.of(g, s, c, ca), y, b, e, ups))

# LAW
def past() -> Re.Past.law():
  +g => +fx => +s => +c => +k => +m => +x => +hs => +z => +v => +vs => +i => _ => +f => +ho => pl => +sd => +z0 => +rn => h =>
    go(g, fx, s, c, k, m, x, hs, z, v, vs, i, f, ho, pl, sd, z0, rn, Rd.prog(g, fx, v, Re.home.code(g, fx, v, ho)), h)

# LAW: Next.law from the road and the limit
def next(r1: Rl.Road.law(), r2: Rl.Road.law(), kl: Lm.Keeps.law()) -> Ca.Next.law():
  Re.next(r1, r2, kl, past())
