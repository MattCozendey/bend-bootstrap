# One turn more of a lane in its call: the cases of a step
# =======================================================
#
# Step.law of ./lanes_inside_goes.bend: the walk of the lane makes one turn more, from z and w to z1 and u1. LEMMA step, with one premise for each kind of place behind it:
#
#   stay   the status is 0, and the machine is at no start of a function: it is in the call still
#   trap   the status is not 0
#   call   the machine is at the next call
#   back   the turn was the return from a collection

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_on_view.bend as V
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_sees.bend as Se
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_rest.bend as Re
import ./lanes_went.bend as We
import ./lanes_steps.bend as Ts
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_quits_saves.bend as Qs
import ./lanes_lane_vars.bend as Lv
import ./lanes_turn_last.bend as Lg
import ./lanes_inside_law.bend as I
import ./lanes_inside_count.bend as Co
import ./lanes_inside_on.bend as On
import ./lanes_inside_view.bend as Iv
import ./lanes_inside_busy.bend as Bu
import ./lanes_bulk.bend as Bk
import ./lanes_inside_step.bend as St
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_kept.bend as Ky
import ./lanes_inside_same.bend as Sm
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_before.bend as Bf
import ./lanes_inside_ran.bend as Rn
import ./lanes_inside_turned.bend as Td
import ./lanes_inside_moves.bend as Mv
import ./lanes_inside_after.bend as Af
import ./lanes_inside_run.bend as Ru
import ./lanes_inside_plain.bend as Pl
import ./lanes_inside_still.bend as Sl
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_meets.bend as Mt
import ./lanes_block.bend as Bl
import ./lanes_live.bend as Lw
import ./lanes_next_turn.bend as Nx
import ./lanes_next_means.bend as Me2
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./lanes_kept_rule.bend as Kr
import ./lanes_host_starts.bend as Hs
import ./lanes_hosted.bend as Ho
import ./lanes_since_flag.bend as Sf
import ./lanes_track.bend as Tr
import ./lanes_behind_here.bend as Be
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_start.bend as Bs
import ./lanes_behind_open.bend as Bo
import ./lanes_jump_tasks.bend as J
import ./lanes_turns.bend as Tu
import ./lanes_stands_watch.bend as Wtr
import ./lanes_stands_now.bend as No
import ./lanes_here_slice.bend as Hsl
import ./lanes_inside_save.bend as Isv
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Lg0
import ../../tuning.bend as Tnn
import ./lane_named.bend as Nn
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ./lanes_inside_goes.bend as Go
import ./lanes_solo_keeps.bend as Skp
import ./lanes_says.bend as Sy
import ./lanes_quits.bend as Qt
import ./lanes_road.bend as Rl
import ../../../../Shared/proofs/numop.bend as Nuo
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/host/rule.bend as Rua

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The place behind the turn
# -------------------------

type Site is Data:
  Site.stay{}
  Site.trap{}
  Site.call{}
  Site.back{}

def Site.is(r: Site, +more: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers) -> Data:
  match r:
    case Site.stay{}:
      Gc.And(S.Control.is(u1, 0, 0), N.Rests(g, z1, u1))
    case Site.trap{}:
      Gc.And(Hp.Ex(U32, n => Gc.And(S.Control.is(u1, 0, n), {U32.is_eq(n, 0) == False{} : Bool})), Nx.Ahead(more, g, x, l, d, cs, z, w, z1, u1))
    case Site.call{}:
      Hp.Ex(Mt.Pose, e => Hp.Ex(N.Halfs(), hs => Gc.And(Tu.Clear.last(Some{Mt.Pose.call(e)}, g, z, w, z1), Mt.Next(1n, g, x, l, d, cs, e, z1, u1, hs))))
    case Site.back{}:
      Gc.Alt(Tr.Backs(True{}, N.Prog.two(g), z, w), Mt.Return.at(Nx.T(), g, z, w))

# the turn of the walk
def Made(+more: Bool, +last: Bool, +q: Ck.Rule, +g: N.Prog, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs()) -> Data:
  Gc.And(Tr.Step(Nx.T(), N.Prog.two(g), z, w, z1, u1, gs), Sy.Step.says(Nx.T(), False{}, more, last, q, N.Prog.two(g), z, w, z1, u1))

# PREMISE, of each kind of place
def Site.law(+r: Site, +q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: Es() -> @+vm: Vs() -> @+more: Vs() -> @+s: S.Space -> @+k: Nt.Wd -> @+at: Ah.At -> @+j: Nat -> @+z: S.Cpu -> @+w: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+pg: Nat -> @+d: Mt.Pose -> @+p: Bl.Where -> @+n: Nat -> @+goes: Bool -> @+z1: S.Cpu -> @+u1: Mm.Buffers -> @+gs: N.Halfs() ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), a) -> Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}) -> Me2.Low(own, es, Bl.Call.below(c)) -> Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n) ->
      Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), St.Prog(I.Tn(h)), z, w, z1, u1, gs) -> Site.is(r, goes, St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1) -> Go.Ends(h, x, u, a, cs, own, es, vm, more, s, at, Ah.Now{j, z, w, t, last})

def Sites(+q: L.Deed) -> Type:
  Site.law(Site.stay{}, q) & Site.law(Site.trap{}, q) & Site.law(Site.call{}, q) & Site.law(Site.back{}, q)

# Which one it is
# ---------------

# with its kind
def Found(+more: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers) -> Data:
  Hp.Ex(Site, r => Site.is(r, more, g, x, l, d, cs, z, w, z1, u1))

# the status is there, when the turn says one
def asked(a: Maybe<&2, U32>, +more: Bool, +f: U32, +p: Maybe<&2, U32>, +q: Maybe<&2, U32>, h: {Sy.Status.of(a, more, Rua.Asks.of(a, Some{f}, p, q)) == True{} : Bool}) -> Hp.Ex(U32, n => {a == Some{n} : Maybe<&2, U32>}):
  match a:
    case None{}:
      K.ff(Hp.Ex(U32, n => {None{} == Some{n} : Maybe<&2, U32>}), h)
    case Some{+n}:
      (n, {==})

def rests.if(b: Bool, +n: U32, +more: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, e: {U32.is_eq(n, 0) == b : Bool}, +s: S.Control.is(u1, 0, n), +ah: Nx.Ahead(more, g, x, l, d, cs, z, w, z1, u1), +r: N.Rests(g, z1, u1)) -> Found(more, g, x, l, d, cs, z, w, z1, u1):
  match b:
    case True{}:
      (Site.stay{}, ((%Nuo.eq.of(n, 0, e) : S.Control.is(u1, 0, _); s), r))
    case False{}:
      (Site.trap{}, ((n, (s, e)), ah))

def rests(+more: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +ah: Nx.Ahead(more, g, x, l, d, cs, z, w, z1, u1), +r: N.Rests(g, z1, u1), h: Hp.Ex(U32, n => S.Control.is(u1, 0, n))) -> Found(more, g, x, l, d, cs, z, w, z1, u1):
  match h:
    case Tuple{+n, +s}:
      rests.if(U32.is_eq(n, 0), n, more, g, x, l, d, cs, z, w, z1, u1, {==}, s, ah, r)

# the end of the run leaves the machine in its call, or the status is 6
def quits(r: Nt.Res, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +ah: Nx.Ahead(False{}, g, x, l, d, cs, z, w, z1, u1), +en: {N.Enters(g, z1) == False{} : Bool}, s: Qt.Quits(g, l, z1, u1, r)) -> Found(False{}, g, x, l, d, cs, z, w, z1, u1):
  match r s:
    case Nt.Res.ret{+k, +t} Tuple{Tuple{+a, _}, b}:
      (Site.stay{}, (a, (en, Inl{Skp.above.one(N.Prog.nums(g), N.Prog.two(g), z1, u1, k, b)})))
    case Nt.Res.trap{} +a:
      (Site.trap{}, ((6, (a, {==})), ah))
    case Nt.Res.wrong{} s:
      Empty.absurd(Found(False{}, g, x, l, d, cs, z, w, z1, u1), s)
    case Nt.Res.more{} s:
      Empty.absurd(Found(False{}, g, x, l, d, cs, z, w, z1, u1), s)

# the turn that goes on
def on(+g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +ah: Nx.Ahead(True{}, g, x, l, d, cs, z, w, z1, u1), h: Gc.And(Tu.Alone(g, z, w, z1), N.Above(z1)), hn: Hp.Ex(U32, n => S.Control.is(u1, 0, n))) -> Found(True{}, g, x, l, d, cs, z, w, z1, u1):
  match h:
    case Tuple{Inl{Tuple{+en, _}}, +ab}:
      rests(True{}, g, x, l, d, cs, z, w, z1, u1, ah, (en, Inl{ab}), hn)
    case Tuple{Inr{+b}, _}:
      (Site.back{}, Inl{b})

def off.at(r: Maybe<&2, Nt.Res>, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +ah: Nx.Ahead(False{}, g, x, l, d, cs, z, w, z1, u1), al: Tu.Alone(g, z, w, z1), s: Tu.Stops(g, l, z1, u1, r), hn: Hp.Ex(U32, n => S.Control.is(u1, 0, n))) -> Found(False{}, g, x, l, d, cs, z, w, z1, u1):
  match r al s:
    case _ Inr{+b} _:
      (Site.back{}, Inl{b})
    case None{} Inl{Tuple{+en, _}} Tuple{_, +ab}:
      rests(False{}, g, x, l, d, cs, z, w, z1, u1, ah, (en, Inl{ab}), hn)
    case Some{+w0} Inl{Tuple{+en, _}} s:
      quits(w0, g, x, l, d, cs, z, w, z1, u1, ah, en, s)

# the last turn before the next call, or before an end
def off(+g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +ah: Nx.Ahead(False{}, g, x, l, d, cs, z, w, z1, u1), h: Nx.Ahead(False{}, g, x, l, d, cs, z, w, z1, u1), hn: Hp.Ex(U32, n => S.Control.is(u1, 0, n))) -> Found(False{}, g, x, l, d, cs, z, w, z1, u1):
  match h:
    case Inl{Inl{+y}}:
      (Site.call{}, y)
    case Inl{Inr{+y}}:
      (Site.back{}, Inr{y})
    case Inr{Tuple{+r, Tuple{Tuple{al, _}, s}}}:
      off.at(r, g, x, l, d, cs, z, w, z1, u1, ah, al, s, hn)

def found(more: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +h: Nx.Ahead(more, g, x, l, d, cs, z, w, z1, u1), hn: Hp.Ex(U32, n => S.Control.is(u1, 0, n))) -> Found(more, g, x, l, d, cs, z, w, z1, u1):
  match more h:
    case True{} +h:
      on(g, x, l, d, cs, z, w, z1, u1, h, h, hn)
    case False{} +h:
      off(g, x, l, d, cs, z, w, z1, u1, h, h, hn)

def found.of(+more: Bool, +f: U32, +p: Maybe<&2, U32>, +q: Maybe<&2, U32>, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +h: Nx.Ahead(more, g, x, l, d, cs, z, w, z1, u1), st: {Sy.Status.of(Me.Read(u1, 0, 0), more, Rua.Asks.of(Me.Read(u1, 0, 0), Some{f}, p, q)) == True{} : Bool}) -> Found(more, g, x, l, d, cs, z, w, z1, u1):
  found(more, g, x, l, d, cs, z, w, z1, u1, h, asked(Me.Read(u1, 0, 0), more, f, p, q, st))

def found.at(+more: Bool, +last: Bool, +q: Ck.Rule, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +w: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +h: Nx.Ahead(more, g, x, l, d, cs, z, w, z1, u1), sy: Sy.Step.says(Nx.T(), False{}, more, last, q, N.Prog.two(g), z, w, z1, u1)) -> Found(more, g, x, l, d, cs, z, w, z1, u1):
  match sy:
    case Tuple{st, _}:
      found.of(more, Sy.Cpu.fp(z1), Me.Read(u1, 0, 3), Me.Read(u1, 0, 5), g, x, l, d, cs, z, w, z1, u1, h, st)

# Together
# --------

def by(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, +goes: Bool, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), rules: Sites(q), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)), +pc: Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n),
  +m: Made(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), St.Prog(I.Tn(h)), z, w, z1, u1, gs), f: Found(goes, St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1)) -> Go.Ends(h, x, u, a, cs, own, es, vm, more, s, at, Ah.Now{j, z, w, t, last}):
  match rules f:
    case Tuple{f, _} Tuple{Site.stay{}, +y}:
      f(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(right)(me)(to)(lo)(pc)(m)(y)
    case Tuple{_, Tuple{f, _}} Tuple{Site.trap{}, +y}:
      f(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(right)(me)(to)(lo)(pc)(m)(y)
    case Tuple{_, Tuple{_, Tuple{f, _}}} Tuple{Site.call{}, +y}:
      f(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(right)(me)(to)(lo)(pc)(m)(y)
    case Tuple{_, Tuple{_, Tuple{_, f}}} Tuple{Site.back{}, +y}:
      f(h)(x)(u)(a)(i)(cs)(xs)(ys)(own)(c)(es)(vm)(more)(s)(k)(at)(j)(z)(w)(t)(last)(pg)(d)(p)(n)(goes)(z1)(u1)(gs)(right)(me)(to)(lo)(pc)(m)(y)

def step.at(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +j: Nat, +z: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, rules: Sites(q), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, Ah.Now{j, z, w, t, last}), +lo: Me2.Low(own, es, Bl.Call.below(c)), +pc: Go.Past.call(h, own, c, es, s, k, at, Ah.Now{j, z, w, t, last}, pg, d, p, n),
  y: Nx.Step(Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), last, St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w)) -> Go.Ends(h, x, u, a, cs, own, es, vm, more, s, at, Ah.Now{j, z, w, t, last}):
  match y:
    case Tuple{+goes, Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+st, Tuple{+sy, +ah}}}}}}:
      by(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, goes, z1, u1, gs, rules, right, me, to, lo, pc, (st, sy), found.at(goes, last, Kr.Rule(Hs.Word.count(), Go.Fx(h, pg), p), St.Prog(I.Tn(h)), Go.Fx(h, pg), L.Here.l(h), d, S.Cells.with(Go.Cells.of(L.Here.l(h), s, at), Mt.Pose.mem(d)), z, w, z1, u1, ah, sy))

def step.now(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +vm: Vs(), +more: Vs(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, now: Ah.Now, +pg: Nat, +d: Mt.Pose, +p: Bl.Where, +n: Nat, rules: Sites(q), right: M.Right(I.Tn(h)), me: N.Means(I.Tn(h), a), +to: Go.Told(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now), +lo: Me2.Low(own, es, Bl.Call.below(c)), +pc: Go.Past.call(h, own, c, es, s, k, at, now, pg, d, p, n),
  y: Go.Next(Go.Case.step{}, h, s, at, now, pg, d, p)) -> Go.Ends(h, x, u, a, cs, own, es, vm, more, s, at, now):
  match now right me to lo pc y:
    case Ah.Now{+j, +z, +w, +t, +last} right me +to +lo +pc y:
      step.at(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, j, z, w, t, last, pg, d, p, n, rules, right, me, to, lo, pc, y)

# LEMMA
def step(+q: L.Deed, rules: Sites(q)) -> Go.Step.law(q):
  +h => +x => +u => +a => +i => +cs => +xs => +ys => +own => +c => +es => +vm => +more => +s => +k => +at => +now => +pg => +d => +p => +n => right => me => +to => +lo => +pc => y =>
    step.now(q, h, x, u, a, i, cs, xs, ys, own, c, es, vm, more, s, k, at, now, pg, d, p, n, rules, right, me, to, lo, pc, y)
