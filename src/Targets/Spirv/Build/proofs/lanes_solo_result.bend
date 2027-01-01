# LAW: one turn behind a call
# ===========================
#
# Next.law of ./lanes_solo_call.bend. The road since the call (./lanes_solo_road.bend) says where the next turn is: at the call again behind a collection, at the next call, in the call still, or at the end of its run. Each of these is a
# case of the law. When the run of the call had its end before, the turn is one of those with which the program says it to the host: Past.law, OPEN. That the registers keep the limit is Keeps.law of ./lanes_limit.bend, OPEN.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/walk_fast.bend as Wf
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../tuning.bend as Tn
import ../../Machine/proofs/host/rule.bend as Ru
import ./lane_named.bend as Nm
import ./lane_group.bend as Lg
import ./lanes_small.bend as Sm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_live.bend as V
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_bound.bend as Bo
import ./lanes_ground.bend as Gd
import ./lanes_memory.bend as Em
import ./lanes_offer_real.bend as Of
import ./lanes_goes.bend as Go
import ./lanes_sees.bend as Se
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_meets.bend as Mt
import ./lanes_kept_rule.bend as Kr
import ./lanes_road.bend as Rl
import ./lanes_next_turn.bend as Nx
import ./lanes_limit.bend as Lm
import ./lanes_over_run.bend as Ov
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_stands_watch.bend as Wt
import ./lanes_solo_begin.bend as Sb
import ./lanes_solo_near.bend as Ne
import ./lanes_solo_turn.bend as St
import ./lanes_solo_keeps.bend as Kp
import ./lanes_solo_next.bend as Nw
import ./lanes_solo_road.bend as Rd
import ./lanes_hosted.bend as Hg
import ./lanes_solo_call.bend as Ca
import ./lanes_cap_stays.bend as Cs
import ./lanes_inside_like.bend as Il
import ./lanes_walk_more.bend as Wm
import ./lanes_done_touches.bend as Dt
import ../../Machine/proofs/may_first.bend as Fi
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/together.bend as T9
import ../../Machine/impl.bend as Ma
import ../../../../Shared/proofs/lin.bend as Li

def Mu() -> Data:
  Maybe<&2, U32>

def Words() -> Data:
  List<&2, Nt.Wd>

def T() -> Tr.Act:
  Tr.Act.turn{}

def Two(+g: N.Prog) -> Nat:
  N.Prog.two(g)

# what Next.law gives
def Did(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Words(), +x: S.Space, +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Gc.And(Gc.And(Ca.Turns(N.Prog.two(g), i, vs, v, ws, y, w, q), Ca.Alone(N.Prog.two(g), z, vs, v)), Ca.Six(g, s, q)) & Either<Ca.Stays(g, m, x, v, y, w), B.Arrives(g, fx, s, y, w)>>>>>

# OPEN. Next.law where the run of the call had its end, at the place of the machine or before: it returns to the code behind the program, and that says the status to the host
def Past.law() -> Type:
  @+g: N.Prog -> @+fx: Ss.Fix -> @+s: Fl.Step -> @+c: Ss.Call -> @+k: Nt.Wd -> @+m: Words() -> @+x: S.Space -> @+hs: N.Halfs() -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+vs: B.Vars() -> @+i: U32 ->
    V.Never(N.Prog.blocks(g), s) -> Ac.Fits(N.Prog.two(g)) -> Ca.Home(g, fx, v) -> S.Placed(z) -> Ca.Stand(g, fx, s, c, m, x, hs, z, v) -> S.Control.is(v, 0, 0) -> B.Runs(vs, N.Prog.two(g), z, i) -> Nx.Past(g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), z, v) ->
      Did(g, fx, s, m, x, i, vs, z, v)

# The status 6
# ------------

def Is.six(r: Mu()) -> Bool:
  match r:
    case None{}:
      False{}
    case Some{q}:
      U32.is_eq(q, 6)

def Sixes(+g: N.Prog, +s: Fl.Step, +w: Mm.Buffers) -> Data:
  Gc.Alt({Is.six(Me.Read(w, 0, 0)) == False{} : Bool}, N.Stuck(g, s))

def six.of(+g: N.Prog, +s: Fl.Step, +w: Mm.Buffers, +q: U32, +e: S.Control.is(w, 0, q), h: Sixes(g, s, w)) -> Ca.Six(g, s, q):
  match h:
    case Inl{a}:
      Inl{(%e : {Is.six(_) == False{} : Bool}; a)}
    case Inr{k}:
      Inr{k}

def six.zero(+g: N.Prog, +s: Fl.Step, +w: Mm.Buffers, +e: S.Control.is(w, 0, 0)) -> Sixes(g, s, w):
  Inl{(%Equal.sym(Mu(), Me.Read(w, 0, 0), Some{0}, e) : {Is.six(_) == False{} : Bool}; {==})}

def six.pick(b: Bool, +q: U32, +a: Bool, +e: {U32.is_eq(q, 6) == b : Bool}, h: {Sy.Status.of(Some{q}, True{}, a) == True{} : Bool}) -> {U32.is_eq(q, 6) == False{} : Bool}:
  match b:
    case False{}:
      e
    case True{}:
      K.ff({U32.is_eq(q, 6) == False{} : Bool}, (%Q.eq.of(q, 6, e) : {Sy.Status.of(Some{_}, True{}, a) == True{} : Bool}; h))

# the way goes on: the status is 0 or 4
def six.more(r: Mu(), +a: Bool, h: {Sy.Status.of(r, True{}, a) == True{} : Bool}) -> {Is.six(r) == False{} : Bool}:
  match r h:
    case None{} _:
      {==}
    case Some{+q} h:
      six.pick(U32.is_eq(q, 6), q, a, {==}, h)

def Is.trap(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.trap{}:
      True{}
    case _:
      False{}

def stuck.of(+x: Ss.Fix, +t: Fl.Step, h: Gc.Alt(Ss.Ends.stuck(x, t, Nt.Res.trap{}), Ss.Ends.memory(x, t, Nt.Res.trap{}))) -> Hp.Ex(Nat, i => {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.stuck{} : Fl.Step}):
  match h:
    case Inl{Tuple{k, _}}:
      k
    case Inr{Tuple{Tuple{+s, +e}, _}}:
      K.ft(Hp.Ex(Nat, i => {Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.stuck{} : Fl.Step}), Equal.cong(Nt.Res, Bool, r => Is.trap(r), Nt.Res.trap{}, Nt.Res.ret{Nt.Status.memory(), s}, e))

def why.trap(+x: Ss.Fix, c: Ss.Call, l: Ca.Live(c), h: Rl.Why.end(x, c, Nt.Res.trap{})) -> Hp.Ex(Nat, i => {Fl.State.run(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)) == Fl.Step.stuck{} : Fl.Step}):
  match c l h:
    case Ss.Call.done{+r} l _:
      Empty.absurd(Hp.Ex(Nat, i => {Fl.State.run(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), Ss.Call.done{r})) == Fl.Step.stuck{} : Fl.Step}), l)
    case Ss.Call.block{+a, +b, +d, +e} _ h:
      stuck.of(x, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.block{a, b, d, e}), h)
    case Ss.Call.eval{+a, +b} _ h:
      stuck.of(x, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.eval{a, b}), h)
    case Ss.Call.apply{+a, +b, +d, +e} _ h:
      stuck.of(x, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.apply{a, b, d, e}), h)
    case Ss.Call.call{+a, +b, +d, +e, +f} _ h:
      stuck.of(x, Ss.Call.step(Ss.Fix.bs(x), Ss.Call.call{a, b, d, e, f}), h)

def stuck.run(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, r: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), h: Hp.Ex(Nat, i => {Fl.State.run(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)) == Fl.Step.stuck{} : Fl.Step})) -> N.Stuck(g, s):
  (+n, +r1) = r
  (+i, +w1) = h
  (Nat.add(n, i), Wf.run.back(n, i, N.Prog.blocks(g), s, Ss.Call.step(N.Prog.blocks(g), c), Fl.Step.stuck{}, r1, (%Equal.sym(S.Blocks(), N.Prog.blocks(g), Ss.Fix.bs(x), e) : {Fl.State.run(i, _, Ss.Call.step(_, c)) == Fl.Step.stuck{} : Fl.Step}; w1)))

def six.rest(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +y: S.Cpu, +w: Mm.Buffers, +more: Bool, +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +st: Sy.Status(y, w, more), r: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), l: Ca.Live(c),
  h: Hp.Ex(Nt.Res, k => Gc.Alt({more == True{} : Bool}, Gc.And(Rl.Why.end(x, c, k), Gc.Alt(S.Control.is(w, 0, 0), {k == Nt.Res.trap{} : Nt.Res}))))) -> Sixes(g, s, w):
  match h:
    case Tuple{+k, Inl{+a}}:
      Inl{six.more(Me.Read(w, 0, 0), Ru.Asks.of(Me.Read(w, 0, 0), Some{Sy.Cpu.fp(y)}, Me.Read(w, 0, 3), Me.Read(w, 0, 5)), (%a : Sy.Status(y, w, _); st))}
    case Tuple{+k, Inr{Tuple{_, Inl{+z}}}}:
      six.zero(g, s, w, z)
    case Tuple{+k, Inr{Tuple{wy, Inr{+a}}}}:
      Inr{stuck.run(g, x, s, c, e, r, why.trap(x, c, l, (%a : Rl.Why.end(x, c, _); wy)))}

# The turn
# --------

def did.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Words(), +x: S.Space, +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +r: Ck.Rule, sx: Sixes(g, s, w), t: St.Turned(N.Prog.two(g), i, vs, z, v, y, w, r), o: Either<Ca.Stays(g, m, x, v, y, w), B.Arrives(g, fx, s, y, w)>) -> Did(g, fx, s, m, x, i, vs, z, v):
  (+ws, (+q, ((+tn, +al), _))) = t
  (_, (_, (+c, _))) = tn
  (ws, (y, (w, (q, (((tn, al), six.of(g, s, w, q, c, sx)), o)))))

def layout.of(g: N.Prog, fx: Ss.Fix, +v: Mm.Buffers, +h: Tu.Prog.has(g, fx, v), +e: {N.Prog.layout(g) == Tn.layout() : Rt.Layout}) -> {Gd.Fix.layout(fx) == Tn.layout() : Rt.Layout}:
  match g fx h:
    case N.Prog{_, _, +y, _, _, _} Ss.Fix{+x, _, _, _, _} Tuple{Tuple{+a, _}, _}:
      Equal.trans(Rt.Layout, x, y, Tn.layout(), a, e)

# What the turn leaves
# --------------------

# the turn from the variables vs, and what it may touch
def Ran(+vs: B.Vars(), +two: Nat, +r: Ck.Rule, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(B.Vars(), ws => Gc.And(St.Runs(vs, v, ws, w), Gc.And(S.Yes(Fi.Touches.may(Gr.U(two), St.T0(vs, v))), Mo.Yes(Mo.Touches.may(r, St.T0(vs, v))))))

def ran.of(+two: Nat, +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +r: Ck.Rule, +more: Bool, +last: Bool, rn: B.Runs(vs, two, z, i), m: Lg.Makes(vs, v, y, w), says: Sy.Step.says(T(), False{}, more, last, r, two, z, v, y, w)) -> Ran(vs, two, r, v, w):
  (+fu, (+cz, (+t, _))) = rn
  (+ws, (+run, _)) = m
  (_, (+us, ((+fv, (+cu, +tu)), (+mu, (+mo, _))))) = says
  +e = {Equal.sym(T9.Touches(), St.T0(vs, v), St.T0(us, v), Dt.turn(vs, us, v, Me.St{ws, w}, Wm.agree(vs, us, z, Gr.U(two), Lg.full.to(vs, fu), fv, cz, cu, t, tu), Lg.full.to(vs, fu), fv, run)) : {St.T0(us, v) == St.T0(vs, v) : T9.Touches()}}
  (ws, (run, ((%e : S.Yes(Fi.Touches.may(Gr.U(two), _)); Sy.may.first(Gr.U(two), z, St.T0(us, v), mu)), (%e : Mo.Yes(Mo.Touches.may(r, _)); mo))))

def before.of(+y: Rt.Layout, +fx: Ss.Fix, x: S.Space, p: Bl.Where, +cs: S.Cells, +ly: {y == Tn.layout() : Rt.Layout}, wi: Bl.Where.is(0n, y, cs, x, p), li: N.Root.limits([S.Lane{0n, x}], y, fx, None{}), rd: N.Rested(y, None{}, 0n, 0, x)) -> Cs.Before(x, p):
  match x p wi li rd:
    case S.Space{+start, +lim, +base, +old, +r, +l2} Bl.Where{_, _, _, +w, _, _} Tuple{_, Tuple{_, Tuple{+eb, _}}} Tuple{+b, _} Tuple{+s, _}:
      +e0 = {Equal.cong(Rt.Layout, Nat, a => Rt.Layout.start(a), y, Tn.layout(), ly) : {Rt.Layout.start(y) == 1024n : Nat}}
      +ew = {Li.cancel(960n, w, 64n, K.trans3(Nat, Nat.add(w, 960n), base, Rt.Layout.start(y), 1024n, eb, b, e0)) : {w == 64n : Nat}}
      %Equal.sym(Nat, w, 64n, ew) : Gc.And(Gc.Le(Nat.add(960n, _), start), Cs.Small(_))
      ((%Equal.sym(Nat, start, 1024n, Equal.trans(Nat, start, Rt.Layout.start(y), 1024n, s, e0)) : Gc.Le(1024n, _); {==}), {==})

def parts.of(g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +v: Mm.Buffers, h: Ca.Space(g, fx, m, x, v)) -> Gc.And(N.Root.limits([S.Lane{0n, x}], N.Prog.layout(g), fx, None{}), N.Rested(N.Prog.layout(g), None{}, 0n, 0, x)):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{a, b}}}}:
      (a, b)

def cap.stays(fx: Ss.Fix, +y: Rt.Layout, +x: S.Space, +p: Bl.Where, +cs: S.Cells, +vs: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, +e: {Gd.Fix.layout(fx) == y : Rt.Layout}, wi: Bl.Where.is(0n, y, cs, x, p), be: Cs.Before(x, p), +run: St.Runs(vs, v, ws, w), mo: Mo.Yes(Mo.Touches.may(Kr.Rule(0n, Rd.R(fx), p), St.T0(vs, v)))) -> {Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}:
  match fx e mo:
    case Ss.Fix{+y2, _, _, +st, +ps} +e mo:
      Cs.stays(0n, 0n, y2, Gc.Lim.none{}, N.Pages.all(), st, ps, p, cs, x, St.T0(vs, v), v, w, (%Equal.sym(Rt.Layout, y2, y, e) : Bl.Where.is(0n, _, cs, x, p); wi), be, mo, Il.stores(Ma.Turn(), vs, v, Me.St{ws, w}, run))

def cap.of(+g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +vs: B.Vars(), +v: Mm.Buffers, +w: Mm.Buffers, +p: Bl.Where, pr: Rd.Parts(g, fx, v), +wi: Bl.Where.is(0n, N.Prog.layout(g), B.One(m, x), x, p), lr: Gc.And(N.Root.limits([S.Lane{0n, x}], N.Prog.layout(g), fx, None{}), N.Rested(N.Prog.layout(g), None{}, 0n, 0, x)), h: Ran(vs, N.Prog.two(g), Kr.Rule(0n, Rd.R(fx), p), v, w)) -> {Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}:
  (+has, (_, (+ly, _))) = pr
  (li, rd) = lr
  (+ws, (+run, (_, mo))) = h
  cap.stays(fx, N.Prog.layout(g), x, p, B.One(m, x), vs, v, ws, w, (%Equal.sym(Rt.Layout, N.Prog.layout(g), Tn.layout(), ly) : {Gd.Fix.layout(fx) == _ : Rt.Layout}; layout.of(g, fx, v, has, ly)), wi, before.of(N.Prog.layout(g), fx, x, p, B.One(m, x), ly, wi, li, rd), run, mo)

def space.turn(+g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +vs: B.Vars(), +v: Mm.Buffers, +w: Mm.Buffers, +r: Ck.Rule, +fw: Ac.Fits(N.Prog.two(g)), +e: {Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}, h: Ran(vs, N.Prog.two(g), r, v, w), sp: Ca.Space(g, fx, m, x, v)) -> Ca.Space(g, fx, m, x, w):
  (+ws, (+run, (+may, _))) = h
  Ca.space.link(g, fx, m, x, v, w, e, St.words(128n, N.Prog.two(g), fw, vs, v, ws, w, run, may, {==}), sp)

# At a call
# ---------

def space.spare(g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +v: Mm.Buffers, h: Ca.Space(g, fx, m, x, v)) -> B.Spare.at(N.Prog.layout(g), N.Prog.two(g), m, x, v):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{Tuple{_, Tuple{_, a}}, _}}:
      a

def space.limits(g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +v: Mm.Buffers, h: Ca.Space(g, fx, m, x, v)) -> N.Root.limits([S.Lane{0n, x}], N.Prog.layout(g), fx, None{}):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{b, _}}}}:
      b

def space.rested(g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +v: Mm.Buffers, h: Ca.Space(g, fx, m, x, v)) -> N.Rested(N.Prog.layout(g), None{}, 0n, 0, x):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, c}}}}:
      c

def first.of(+y: Rt.Layout, +fx: Ss.Fix, x: S.Space, h: N.Root.limits([S.Lane{0n, x}], y, fx, None{})) -> Em.First(fx, None{}, Go.Space.regs(x)):
  match x h:
    case S.Space{_, _, _, _, _, _} Tuple{_, a}:
      a

def Head(l: Words()) -> Nt.Wd:
  match l:
    case Nil{}:
      Nt.Wd.num{0n}
    case Con{w, _}:
      w

# the word is as it was
def spare(+y: Rt.Layout, +o: U32, +m: Words(), +x: S.Space, +m2: Words(), +k: N.Spare.kept(y, m, o), h: N.Stay(N.Lane.others(0n, y, B.One(m, x)), m2, m)) -> N.Spare.kept(y, m2, o):
  (_, (+e, _)) = h
  +a = Nat.sub(Rt.Layout.start(y), 1n)
  Equal.trans(Nt.Wd, Nt.Mem.get(m2, a), Nt.Mem.get(m, a), Nt.Wd.num{Se.Cap.of(o)}, Equal.cong(Words(), Nt.Wd, l => Head(l), Hp.Mem.words(1n, m2, a), Hp.Mem.words(1n, m, a), e), k)

def cap.like(x: S.Space, s2: S.Space, h: Tu.Space.like(x, s2)) -> {Se.Cap.at(x) == Se.Cap.at(s2) : U32}:
  match x s2 h:
    case S.Space{_, _, +b, _, _, _} S.Space{_, _, +b2, _, _, _} Tuple{_, Tuple{_, Tuple{+e, _}}}:
      %e : {Gr.U(Nat.add(Nat.double(Nat.sub(_, S.Watch.words())), 1918n)) == Gr.U(Nat.add(Nat.double(Nat.sub(b2, S.Watch.words())), 1918n)) : U32}
      {==}

def spare.at(+y: Rt.Layout, +two: Nat, +m: Words(), +x: S.Space, +m2: Words(), +s2: S.Space, +w: Mm.Buffers, sy: N.Stay(N.Lane.others(0n, y, B.One(m, x)), m2, m), +e: {Se.Cap.at(x) == Se.Cap.at(s2) : U32}, h: B.Spare.at(y, two, m, x, w)) -> B.Spare.at(y, two, m2, s2, w):
  (+o, (a, (k, b))) = h
  (o, (a, (spare(y, o, m, x, m2, k, sy), (%e : {Me.Read(w, 1, _) == Some{U32.from_nat(Se.Cap.of(o))} : Mu()}; b))))

def called.of(+g: N.Prog, +s: Fl.Step, +c: Ss.Call, h: Ca.Calls(g, s, c)) -> Ca.Called(g, s, c):
  (a, (b, (d, _))) = h
  (a, (b, d))

# the lane stands at d, with no watched frame
def Spot(+g: N.Prog, +fx: Ss.Fix, +x: S.Space, +d: Ss.Call, +m2: Words(), +s2: S.Space, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Bl.Where, p => Hp.Ex(Hp.Eng, e => Hp.Ex(Words(), us => Hp.Ex(Ss.Go, o => Gc.And(Tu.Stands(g, Rd.R(fx), 0n, d, y, w, S.Cells{m2, Nil{}, Nil{}, [S.Lane{0n, x}]}, s2, p, e, Gc.Tree.nil{}, us, o), Tu.Fresh(g, d, w))))))

def spot.limit(+g: N.Prog, +fx: Ss.Fix, +x: S.Space, +d: Ss.Call, +m2: Words(), +s2: S.Space, +y: S.Cpu, +w: Mm.Buffers, h: Spot(g, fx, x, d, m2, s2, y, w)) -> Lm.At(g, fx, d, y, w, s2):
  (+p, (+e, (+us, (+o, (st, fr))))) = h
  (S.Cells{m2, Nil{}, Nil{}, [S.Lane{0n, x}]}, (p, (e, (us, (o, (fr, st))))))

# the call before
def here.limit(+g: N.Prog, +fx: Ss.Fix, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +z: S.Cpu, +v: Mm.Buffers, h: Mt.Here(g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), z, v, B.One(m, x))) -> Gc.And(Gc.And(Nm.Fix.fine(Rd.R(fx)), {Ss.Call.is_good(c) == True{} : Bool}), Lm.At(g, fx, c, z, v, x)):
  (_, (_, (((fi, _), (fr, gd)), (+p, (+e, (+us, (+o, (_, sd)))))))) = h
  ((fi, gd), (B.One(m, x), (p, (e, (us, (o, (fr, sd)))))))

# the run of the program comes to the call c, and c has no more words than the run
def Ran.to(+g: N.Prog, +s: Fl.Step, +c: Ss.Call) -> Data:
  Gc.And(Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), Sm.Small(N.Prog.blocks(g), s, c))

# the way, but for its last turn, is in the run of the program
def Lasts(+as: Tr.Acts(), +two: Nat, +x0: S.Cpu, +u: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), a0 => Hp.Ex(S.Cpu, zh => Hp.Ex(Mm.Buffers, vh => Hp.Ex(N.Halfs(), gs => Gc.And({as == Tr.Join(a0, [T()]) : Tr.Acts()}, Gc.And(Ov.Ups(a0, two, x0, u, zh, vh), Tr.Step(T(), two, zh, vh, y, w, gs)))))))

def Cpu.sp(z: S.Cpu) -> U32:
  match z:
    case S.Cpu{_, _, _, +sp, _}:
      sp

# the way, and what the host put on it
def Went(+as: Tr.Acts(), +two: Nat, +x0: S.Cpu, +u: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Hp.Ex(N.Halfs(), ks => Tr.Track(as, two, x0, u, y, w, ks)), Lasts(as, two, x0, u, y, w)), Sy.Hosted(as, False{}, 0n, two, x0, u))

# behind its last turn the lane is at a call, so this turn too is one of the run
def above.at(z: S.Cpu, +e: {Cpu.sp(z) == 1 : U32}) -> N.Above(z):
  match z e:
    case S.Cpu{_, _, _, +sp, _} +e:
      %Equal.sym(U32, sp, 1, e) : {U32.is_eq(_, 0) == False{} : Bool}
      {==}

def call.sp(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, z: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, z, v, cs, s)) -> {Cpu.sp(z) == 1 : U32}:
  match z cs h:
    case S.Cpu{_, _, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{e, _}, _}}}}:
      e

def prog.sp(g: N.Prog, +l: Nat, +c: Ss.Call, +w: Nt.Wd, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, h: N.Prog.calls(g, l, c, w, z, v, cs, s)) -> {Cpu.sp(z) == 1 : U32}:
  match g h:
    case N.Prog{_, +n, _, +top, _, +ms} h:
      call.sp(n, ms, top, l, c, w, z, v, cs, s, h)

def at.above(+g: N.Prog, +fx: Ss.Fix, +d: Ss.Call, +y: S.Cpu, +w: Mm.Buffers, +s2: S.Space, h: Lm.At(g, fx, d, y, w, s2)) -> N.Above(y):
  (+cs, (+p, (+e, (+us, (+o, (_, (+k, (_, ((a, _), _))))))))) = h
  above.at(y, prog.sp(g, 0n, d, k, y, w, cs, s2, a))

def ups.add(as: Tr.Acts(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +ab: N.Above(y), +st: Tr.Step(T(), two, zh, vh, y, w, gs), h: Ov.Ups(as, two, z, v, zh, vh)) -> Ov.Ups(Tr.Join(as, [T()]), two, z, v, y, w):
  match as h:
    case Nil{} Tuple{+a, +b}:
      (y, (w, (gs, ((%a : Tr.Step(T(), two, _, v, y, w, gs); (%b : Tr.Step(T(), two, zh, _, y, w, gs); st)), (Inl{ab}, ({==}, {==}))))))
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+ks, Tuple{s, Tuple{o, h}}}}}:
      (d1, (u, (ks, (s, (o, ups.add(rest, two, d1, u, zh, vh, y, w, gs, ab, st, h))))))

def lasts(+as: Tr.Acts(), +two: Nat, +x0: S.Cpu, +u: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +ab: N.Above(y), h: Lasts(as, two, x0, u, y, w)) -> Ov.Ups(as, two, x0, u, y, w):
  (+a0, (+zh, (+vh, (+gs, (e, (o, st)))))) = h
  %Equal.sym(Tr.Acts(), as, Tr.Join(a0, [T()]), e) : Ov.Ups(_, two, x0, u, y, w)
  ups.add(a0, two, x0, u, zh, vh, y, w, gs, ab, st, o)

# the registers keep the limit on the way
def limit(kl: Lm.Keeps.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +x0: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +d: Ss.Call, +m2: Words(), +s2: S.Space, +y: S.Cpu, +w: Mm.Buffers, nv: V.Never(N.Prog.blocks(g), s), bd: Bo.Bound(g, fx, s), +ey: {Gd.Fix.layout(fx) == Tn.layout() : Rt.Layout}, run: Ran.to(g, s, c),
  a: Gc.And(Gc.And(Nm.Fix.fine(Rd.R(fx)), {Ss.Call.is_good(c) == True{} : Bool}), Lm.At(g, fx, c, x0, u, x)), +pl: N.Rested(N.Prog.layout(g), None{}, 0n, 0, x), tr: Went(as, N.Prog.two(g), x0, u, y, w), +b: Lm.At(g, fx, d, y, w, s2), +f: Em.First(fx, None{}, Go.Space.regs(x))) -> Em.First(fx, None{}, Go.Space.regs(s2)):
  ((+n, +r), +sm) = run
  ((+fi, +gd), +a1) = a
  (((+ks, +t), +la), +ho) = tr
  Lm.keeps(kl, g, fx, s, c, x, d, s2, nv, bd, (n, (x0, (u, (as, (y, (w, (ks, (((r, sm), ((fi, (gd, pl)), ey)), (a1, (((t, lasts(as, N.Prog.two(g), x0, u, y, w, at.above(g, fx, d, y, w, s2, b), la)), ho), b)))))))))), f)

# LEMMA: behind the turn the lane is at the call d
def lands(kl: Lm.Keeps.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +x0: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +d: Ss.Call, +m2: Words(), +s2: S.Space, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, nv: V.Never(N.Prog.blocks(g), s), bd: Bo.Bound(g, fx, s), run: Ran.to(g, s, c), pr: Rd.Parts(g, fx, v), +sp: Ca.Space(g, fx, m, x, w),
  he: Mt.Here(g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), x0, u, B.One(m, x)), tr: Went(as, N.Prog.two(g), x0, u, y, w), cd: Ca.Called(g, s, d), +li: Tu.Space.like(x, s2), sy: N.Stay(N.Lane.others(0n, N.Prog.layout(g), B.One(m, x)), m2, m), size: {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}, +h: Spot(g, fx, x, d, m2, s2, y, w)) -> Ca.At(g, fx, s, d, m2, s2, y, w):
  (+has, (_, (+ly, _))) = pr
  (+p, (+e, (+us, (+o, (+st, +fr))))) = h
  Nw.at(g, fx, Rd.R(fx), s, m, x, d, m2, s2, y, w, [S.Lane{0n, x}], p, e, us, o, ly, w, sp, li, st, fr, cd, size,
    limit(kl, g, fx, s, c, k, m, x, x0, u, as, d, m2, s2, y, w, nv, bd, layout.of(g, fx, v, has, ly), run, here.limit(g, fx, c, k, m, x, x0, u, he), space.rested(g, fx, m, x, w, sp), tr, spot.limit(g, fx, x, d, m2, s2, y, w, h), first.of(N.Prog.layout(g), fx, x, space.limits(g, fx, m, x, w, sp))), spare.at(N.Prog.layout(g), N.Prog.two(g), m, x, m2, s2, w, sy, cap.like(x, s2, li), space.spare(g, fx, m, x, w, sp)))

# At a place, in one shape: the call d is one of the run
def Lands(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Words(), +x: S.Space, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Words(), m2 => Hp.Ex(S.Space, s2 => Gc.And(Ca.Called(g, s, d), Gc.And(Gc.And(Tu.Space.like(x, s2), N.Stay(N.Lane.others(0n, N.Prog.layout(g), B.One(m, x)), m2, m)), Spot(g, fx, x, d, m2, s2, y, w))))))

def take.nil(i: Nat) -> {Lc.take(i, Gc.Tree.nil{}) == Gc.Tree.nil{} : Gc.Tree}:
  match i:
    case 0n:
      {==}
    case 1n+k:
      {==}

def again(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +y: S.Cpu, +w: Mm.Buffers, cd: Ca.Called(g, s, c), h: Ne.Again(g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), B.One(m, x), y, w)) -> Lands(g, fx, s, m, x, y, w):
  (+p, (+i, (+o, (+m2, (+s1, (+e, (+us, ((st, fr), (li, sy))))))))) = h
  (c, (m2, (s1, (cd, ((li, sy), (p, (e, (us, (o, ((%take.nil(i) : Tu.Stands(g, Rd.R(fx), 0n, c, y, w, S.Cells{m2, Nil{}, Nil{}, [S.Lane{0n, x}]}, s1, p, e, _, us, o); st), fr))))))))))

def like.of(a: Mt.Pose, b: Mt.Pose, h: Mt.Stays(a, b)) -> Tu.Space.like(Nx.Pose.space(a), Nx.Pose.space(b)):
  match a b h:
    case Mt.Pose{_, _, _, _, _} Mt.Pose{_, _, _, _, _} Tuple{l, _}:
      l

def like(+bs: S.Blocks(), +a: Mt.Pose, +b: Mt.Pose, h: Mt.Blocks(1n, bs, a, b)) -> Tu.Space.like(Nx.Pose.space(a), Nx.Pose.space(b)):
  (+d, ((_, (st, _)), (_, +e))) = h
  %e : Tu.Space.like(Nx.Pose.space(a), Nx.Pose.space(_))
  like.of(a, d, st)

def comes.at(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +y: S.Cpu, +w: Mm.Buffers, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(Rd.R(fx)) : S.Blocks()}, cd: Ca.Called(g, s, c), +d: Ss.Call, +w2: Nt.Wd, +m2: Words(), +s2: S.Space, +zs: Gc.Tree, +bl: Mt.Blocks(1n, N.Prog.blocks(g), Sb.Pose(c, k, m, x), Mt.Pose{d, w2, m2, s2, zs}),
  sy: N.Stay(N.Lane.others(0n, N.Prog.layout(g), B.One(m, x)), m2, m), h: Mt.Here(g, Rd.R(fx), 0n, Mt.Pose{d, w2, m2, s2, zs}, y, w, S.Cells{m2, Nil{}, Nil{}, [S.Lane{0n, x}]})) -> Lands(g, fx, s, m, x, y, w):
  (_, (_, ((_, (((+nb, +th), +sc), _)), (+p, (+e, (+us, (+o, (_, sd)))))))) = h
  (d, (m2, (s2, (Nw.called(g, Rd.R(fx), s, Sb.Pose(c, k, m, x), Mt.Pose{d, w2, m2, s2, zs}, eb, bl, th, cd), ((like(N.Prog.blocks(g), Sb.Pose(c, k, m, x), Mt.Pose{d, w2, m2, s2, zs}, bl), sy),
    (p, (e, (us, (o, ((%Nw.trees(N.Prog.blocks(g), Sb.Pose(c, k, m, x), Mt.Pose{d, w2, m2, s2, zs}, bl) : Tu.Stands(g, Rd.R(fx), 0n, d, y, w, S.Cells{m2, Nil{}, Nil{}, [S.Lane{0n, x}]}, s2, p, e, _, us, o); sd), ((nb, th), sc)))))))))))

def comes(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +y: S.Cpu, +w: Mm.Buffers, +eb: {N.Prog.blocks(g) == Ss.Fix.bs(Rd.R(fx)) : S.Blocks()}, cd: Ca.Called(g, s, c), +e: Mt.Pose, +hs: N.Halfs(), h: Mt.Next(1n, g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), B.One(m, x), e, y, w, hs)) -> Lands(g, fx, s, m, x, y, w):
  match e h:
    case Mt.Pose{+d, +w2, +m2, +s2, +zs} Tuple{+bl, Tuple{+j, Tuple{_, Tuple{_, Tuple{sy, he}}}}}:
      comes.at(g, fx, s, c, k, m, x, y, w, eb, cd, d, w2, m2, s2, zs, bl, sy, he)

# The cases
# ---------

def at.zero(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +z: S.Cpu, +v: Mm.Buffers, h: Ca.At(g, fx, s, c, m, x, z, v)) -> S.Control.is(v, 0, 0):
  (_, (_, (a, _))) = h
  a

def did.land(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Words(), +x: S.Space, +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +r: Ck.Rule, +more: Bool, +last: Bool, +gs: N.Halfs(), +fw: Ac.Fits(N.Prog.two(g)), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), sc: N.Scan.none(v, N.Prog.two(g)), +rn: B.Runs(vs, N.Prog.two(g), z, i), st: Tr.Step(T(), N.Prog.two(g), z, v, y, w, gs), says: Sy.Step.says(T(), False{}, more, last, r, N.Prog.two(g), z, v, y, w),
  +d: Ss.Call, +m2: Words(), +s2: S.Space, +a: Ca.At(g, fx, s, d, m2, s2, y, w)) -> Did(g, fx, s, m, x, i, vs, z, v):
  +o = {at.zero(g, fx, s, d, m2, s2, y, w, a) : S.Control.is(w, 0, 0)}
  did.of(g, fx, s, m, x, i, vs, z, v, y, w, r, six.zero(g, s, w, o), St.turned(N.Prog.two(g), i, vs, z, v, y, w, gs, r, more, last, fw, rn, pl, z0, sc, st, says, Inr{(0, (o, Inl{{==}}))}), Inr{Ca.at.arrives(g, fx, s, d, m2, s2, y, w, a)})

def size.of(+g: N.Prog, +fx: Ss.Fix, +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, ho: Ca.Home(g, fx, v), h: Lg.Makes(vs, v, y, w)) -> {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}:
  (+ws, (+e, _)) = h
  Ca.home.size(g, fx, w, Ca.home.turn(g, fx, vs, v, ws, w, e, ho))

def home.code(+g: N.Prog, +fx: Ss.Fix, +v: Mm.Buffers, h: Ca.Home(g, fx, v)) -> B.Code.there(g, fx, v):
  (co, _) = h
  co

def land(kl: Lm.Keeps.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +x0: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +r: Ck.Rule, +more: Bool, +last: Bool, +gs: N.Halfs(), nv: V.Never(N.Prog.blocks(g), s), bd: Bo.Bound(g, fx, s), +fw: Ac.Fits(N.Prog.two(g)), +ho: Ca.Home(g, fx, v), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), sc: N.Scan.none(v, N.Prog.two(g)), +rn: B.Runs(vs, N.Prog.two(g), z, i),
  +run: Ran.to(g, s, c), +sp: Ca.Space(g, fx, m, x, w), +he: Mt.Here(g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), x0, u, B.One(m, x)), tr: Went(as, N.Prog.two(g), x0, u, y, w), +st: Tr.Step(T(), N.Prog.two(g), z, v, y, w, gs), +says: Sy.Step.says(T(), False{}, more, last, r, N.Prog.two(g), z, v, y, w), h: Lands(g, fx, s, m, x, y, w)) -> Did(g, fx, s, m, x, i, vs, z, v):
  (+d, (+m2, (+s2, (cd, ((li, sy), +q))))) = h
  did.land(g, fx, s, m, x, i, vs, z, v, y, w, r, more, last, gs, fw, pl, z0, sc, rn, st, says, d, m2, s2, lands(kl, g, fx, s, c, k, m, x, x0, u, as, d, m2, s2, v, y, w, nv, bd, run, Rd.prog(g, fx, v, home.code(g, fx, v, ho)), sp, he, tr, cd, li, sy, size.of(g, fx, i, vs, z, v, y, w, ho, Lg.step(N.Prog.two(g), i, vs, z, v, y, w, gs, rn, st)), q))

def places.told(g: N.Prog, +m: Words(), +x: S.Space, +v: Mm.Buffers, h: Ca.Places(g, m, x, v)) -> Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), v, B.One(m, x)):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, t}:
      t

def stays.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +m: Words(), +x: S.Space, +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +p: Bl.Where, sx: Sixes(g, s, w), told: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), v, B.One(m, x)), cp: {Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}, rs: N.Rests(g, y, w), t: St.Turned(N.Prog.two(g), i, vs, z, v, y, w, Kr.Rule(0n, Rd.R(fx), p))) -> Did(g, fx, s, m, x, i, vs, z, v):
  (+ws, (+q, ((+tn, +al), +may))) = t
  (+run, (_, (+c, _))) = tn
  (ws, (y, (w, (q, (((tn, al), six.of(g, s, w, q, c, sx)), Inl{(Kp.told(g, 0n, Rd.R(fx), p, m, x, vs, v, ws, w, run, may, told), (cp, rs))})))))

def says.status(+more: Bool, +last: Bool, +q: Ck.Rule, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, h: Sy.Step.says(T(), False{}, more, last, q, two, z, v, y, w)) -> Sy.Status(y, w, more):
  (a, _) = h
  a

# in the call, or at the end of its run
def stays(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +p: Bl.Where, +more: Bool, +last: Bool, +gs: N.Halfs(), +fw: Ac.Fits(N.Prog.two(g)), pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), sc: N.Scan.none(v, N.Prog.two(g)), +rn: B.Runs(vs, N.Prog.two(g), z, i), +eb: {N.Prog.blocks(g) == Ss.Fix.bs(Rd.R(fx)) : S.Blocks()},
  +run: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), l: Ca.Live(c), pc: Ca.Places(g, m, x, v), cp: {Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}, +st: Tr.Step(T(), N.Prog.two(g), z, v, y, w, gs), +says: Sy.Step.says(T(), False{}, more, last, Kr.Rule(0n, Rd.R(fx), p), N.Prog.two(g), z, v, y, w), h: Kp.Kept(more, g, Rd.R(fx), c, y, w)) -> Did(g, fx, s, m, x, i, vs, z, v):
  (en, (rs, wy)) = h
  stays.of(g, fx, s, m, x, i, vs, z, v, y, w, p, six.rest(g, Rd.R(fx), s, c, y, w, more, eb, says.status(more, last, Kr.Rule(0n, Rd.R(fx), p), N.Prog.two(g), z, v, y, w, says), run, l, wy), places.told(g, m, x, v, pc), cp, rs, St.turned(N.Prog.two(g), i, vs, z, v, y, w, gs, Kr.Rule(0n, Rd.R(fx), p), more, last, fw, rn, pl, z0, sc, st, says, en))

# The law
# -------

def stand.calls(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, h: Ca.Stand(g, fx, s, c, m, x, hs, z, v)) -> Ca.Calls(g, s, c):
  (a, _) = h
  a

def stand.space(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, h: Ca.Stand(g, fx, s, c, m, x, hs, z, v)) -> Gc.And(Ca.Space(g, fx, m, x, v), Ca.Places(g, m, x, v)):
  (_, (a, (b, _))) = h
  (a, b)

def live.of(+g: N.Prog, +s: Fl.Step, +c: Ss.Call, h: Ca.Calls(g, s, c)) -> Ca.Live(c):
  (_, (_, (_, l))) = h
  l

def runs.of(+g: N.Prog, +s: Fl.Step, +c: Ss.Call, h: Ca.Calls(g, s, c)) -> Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}):
  (r, _) = h
  r

def ran.of.calls(+g: N.Prog, +s: Fl.Step, +c: Ss.Call, h: Ca.Calls(g, s, c)) -> Ran.to(g, s, c):
  (r, ((_, m), _)) = h
  (r, m)

def space.of(+g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +v: Mm.Buffers, h: Gc.And(Ca.Space(g, fx, m, x, v), Ca.Places(g, m, x, v))) -> Ca.Space(g, fx, m, x, v):
  (a, _) = h
  a

def places.of(+g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +v: Mm.Buffers, h: Gc.And(Ca.Space(g, fx, m, x, v), Ca.Places(g, m, x, v))) -> Ca.Places(g, m, x, v):
  (_, b) = h
  b

def scan.of(+g: N.Prog, +s: Fl.Step, +c: Ss.Call, +v: Mm.Buffers, h: Gc.And(Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), N.Scan.none(v, N.Prog.two(g)))) -> N.Scan.none(v, N.Prog.two(g)):
  (_, b) = h
  b

# what the turn came to
def after.of(kl: Lm.Keeps.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +x0: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +p: Bl.Where, +more: Bool, +last: Bool, +gs: N.Halfs(), nv: V.Never(N.Prog.blocks(g), s), bd: Bo.Bound(g, fx, s), +fw: Ac.Fits(N.Prog.two(g)), +ho: Ca.Home(g, fx, v), +pl: S.Placed(z), +z0: S.Control.is(v, 0, 0), +sc: N.Scan.none(v, N.Prog.two(g)),
  +rn: B.Runs(vs, N.Prog.two(g), z, i), +eb: {N.Prog.blocks(g) == Ss.Fix.bs(Rd.R(fx)) : S.Blocks()}, +ca: Ca.Calls(g, s, c), +run: Ran.to(g, s, c), +sp: Ca.Space(g, fx, m, x, v), +pc: Ca.Places(g, m, x, v), +he: Mt.Here(g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), x0, u, B.One(m, x)), +ab: N.Above(z), +tr: Went(Tr.Join(as, [T()]), N.Prog.two(g), x0, u, y, w),
  +st: Tr.Step(T(), N.Prog.two(g), z, v, y, w, gs), +says: Sy.Step.says(T(), False{}, more, last, Kr.Rule(0n, Rd.R(fx), p), N.Prog.two(g), z, v, y, w), +cp: {Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}, +ra: Ran(vs, N.Prog.two(g), Kr.Rule(0n, Rd.R(fx), p), v, w), h: Ne.After(more, g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), B.One(m, x), y, w)) -> Did(g, fx, s, m, x, i, vs, z, v):
  match h:
    case Inl{a}:
      land(kl, g, fx, s, c, k, m, x, x0, u, Tr.Join(as, [T()]), i, vs, z, v, y, w, Kr.Rule(0n, Rd.R(fx), p), more, last, gs, nv, bd, fw, ho, pl, z0, sc, rn, run, space.turn(g, fx, m, x, vs, v, w, Kr.Rule(0n, Rd.R(fx), p), fw, cp, ra, sp), he, tr, st, says, again(g, fx, s, c, k, m, x, y, w, called.of(g, s, c, ca), a))
    case Inr{Inl{Tuple{+e, Tuple{+hs, Tuple{_, nx}}}}}:
      land(kl, g, fx, s, c, k, m, x, x0, u, Tr.Join(as, [T()]), i, vs, z, v, y, w, Kr.Rule(0n, Rd.R(fx), p), more, last, gs, nv, bd, fw, ho, pl, z0, sc, rn, run, space.turn(g, fx, m, x, vs, v, w, Kr.Rule(0n, Rd.R(fx), p), fw, cp, ra, sp), he, tr, st, says, comes(g, fx, s, c, k, m, x, y, w, eb, called.of(g, s, c, ca), e, hs, nx))
    case Inr{Inr{r}}:
      stays(g, fx, s, c, k, m, x, i, vs, z, v, y, w, p, more, last, gs, fw, pl, z0, sc, rn, eb, K.p2.fst(Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), Sm.Small(N.Prog.blocks(g), s, c), run), live.of(g, s, c, ca), pc, cp, st, says,
        Kp.rest(more, g, Rd.R(fx), Sb.Pose(c, k, m, x), i, vs, z, v, y, w, Kr.Rule(0n, Rd.R(fx), p), last, rn, z0, Lg.step(N.Prog.two(g), i, vs, z, v, y, w, gs, rn, st), says, ab, r))

def after(kl: Lm.Keeps.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +k: Nt.Wd, +m: Words(), +x: S.Space, +hs: N.Halfs(), +x0: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +p: Bl.Where, +more: Bool, +last: Bool, +gs: N.Halfs(), nv: V.Never(N.Prog.blocks(g), s), bd: Bo.Bound(g, fx, s), +fw: Ac.Fits(N.Prog.two(g)), +ho: Ca.Home(g, fx, v), +pl: S.Placed(z), +sd: Ca.Stand(g, fx, s, c, m, x, hs, z, v), +z0: S.Control.is(v, 0, 0),
  +rn: B.Runs(vs, N.Prog.two(g), z, i), +eb: {N.Prog.blocks(g) == Ss.Fix.bs(Rd.R(fx)) : S.Blocks()}, +he: Mt.Here(g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), x0, u, B.One(m, x)), +ab: N.Above(z), +wi: Bl.Where.is(0n, N.Prog.layout(g), B.One(m, x), x, p), +tr: Went(Tr.Join(as, [T()]), N.Prog.two(g), x0, u, y, w), +st: Tr.Step(T(), N.Prog.two(g), z, v, y, w, gs), +says: Sy.Step.says(T(), False{}, more, last, Kr.Rule(0n, Rd.R(fx), p), N.Prog.two(g), z, v, y, w),
  h: Ne.After(more, g, Rd.R(fx), 0n, Sb.Pose(c, k, m, x), B.One(m, x), y, w)) -> Did(g, fx, s, m, x, i, vs, z, v):
  +ca = {stand.calls(g, fx, s, c, m, x, hs, z, v, sd) : Ca.Calls(g, s, c)}
  +sp = {stand.space(g, fx, s, c, m, x, hs, z, v, sd) : Gc.And(Ca.Space(g, fx, m, x, v), Ca.Places(g, m, x, v))}
  +sc = {scan.of(g, s, c, v, Rd.stand.run(g, fx, s, c, m, x, hs, z, v, sd)) : N.Scan.none(v, N.Prog.two(g))}
  +ra = {ran.of(N.Prog.two(g), i, vs, z, v, y, w, Kr.Rule(0n, Rd.R(fx), p), more, last, rn, Lg.step(N.Prog.two(g), i, vs, z, v, y, w, gs, rn, st), says) : Ran(vs, N.Prog.two(g), Kr.Rule(0n, Rd.R(fx), p), v, w)}
  after.of(kl, g, fx, s, c, k, m, x, x0, u, as, i, vs, z, v, y, w, p, more, last, gs, nv, bd, fw, ho, pl, z0, sc, rn, eb, ca, ran.of.calls(g, s, c, ca), space.of(g, fx, m, x, v, sp), places.of(g, fx, m, x, v, sp), he, ab, tr, st, says, cap.of(g, fx, m, x, vs, v, w, p, Rd.prog(g, fx, v, home.code(g, fx, v, ho)), wi, parts.of(g, fx, m, x, v, space.of(g, fx, m, x, v, sp)), ra), ra, h)

def same.of(+g: N.Prog, +fx: Ss.Fix, +la: Bool, +x0: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +z: S.Cpu, +v: Mm.Buffers, +hs: N.Halfs(), h: Nx.Know(la, g, Rd.R(fx), 0n, x0, u, as, z, v, hs)) -> {N.Prog.blocks(g) == Ss.Fix.bs(Rd.R(fx)) : S.Blocks()}:
  (((eb, _), _), _) = h
  eb

def steps(kl: Lm.Keeps.law(), pa: Past.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, nv: V.Never(N.Prog.blocks(g), s), bd: Bo.Bound(g, fx, s), +fw: Ac.Fits(N.Prog.two(g)), +ho: Ca.Home(g, fx, v), +pl: S.Placed(z), +sd: Ca.Stand(g, fx, s, c, m, x, hs, z, v), +z0: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i), h: Gc.Alt(Rd.Wrongs(N.Prog.blocks(g), s), Rd.Steps(g, fx, c, m, x, hs, z, v))) -> Did(g, fx, s, m, x, i, vs, z, v):
  match h:
    case Inl{Tuple{+n, +w}}:
      Empty.absurd(Did(g, fx, s, m, x, i, vs, z, v), nv(n)(w))
    case Inr{Tuple{+k, Tuple{+x0, Tuple{+u, Tuple{+as, Tuple{+la, Tuple{_, Inl{p}}}}}}}}:
      pa(g)(fx)(s)(c)(k)(m)(x)(hs)(z)(v)(vs)(i)(nv)(fw)(ho)(pl)(sd)(z0)(rn)(p)
    case Inr{Tuple{+k, Tuple{+x0, Tuple{+u, Tuple{+as, Tuple{+la, Tuple{Tuple{+he, Tuple{_, Tuple{+inn, +kn}}}, Inr{Tuple{+p, Tuple{+y, Tuple{+w, Tuple{+gs, Tuple{Tuple{Tuple{+st, +ab}, +wi}, Tuple{+more, Tuple{+says, a}}}}}}}}}}}}}}}:
      after(kl, g, fx, s, c, k, m, x, hs, x0, u, as, i, vs, z, v, y, w, p, more, la, gs, nv, bd, fw, ho, pl, sd, z0, rn, same.of(g, fx, la, x0, u, as, z, v, hs, kn), he, ab, wi, ((Rd.track.snoc(as, N.Prog.two(g), x0, u, z, v, hs, y, w, gs, Tr.in.track(as, g, x0, u, z, v, hs, inn), st), (as, (z, (v, (gs, ({==}, (Ov.ups.in(as, g, x0, u, z, v, hs, inn), st))))))),
        Hg.snoc(as, False{}, 0n, N.Prog.two(g), x0, u, z, v, hs, y, w, gs, Tr.in.track(as, g, x0, u, z, v, hs, inn), st, Unit{}, Rd.hosted(la, g, Rd.R(fx), x0, u, as, z, v, hs, kn))), st, says, a)

# LAW. r1, r2: Road.law of ./lanes_road.bend, which ./lanes_road_law.bend proves from Turns.law
def next(r1: Rl.Road.law(), r2: Rl.Road.law(), kl: Lm.Keeps.law(), pa: Past.law()) -> Ca.Next.law():
  +g => +fx => +s => +c => +m => +x => +hs => +z => +v => +vs => +i => nv => bd => +fw => +ho => +pl => +sd => +z0 => +rn =>
    steps(kl, pa, g, fx, s, c, m, x, hs, z, v, vs, i, nv, bd, fw, ho, pl, sd, z0, rn,
      Rd.step.of(r1, r2, g, fx, s, c, m, x, hs, z, v, runs.of(g, s, c, stand.calls(g, fx, s, c, m, x, hs, z, v, sd)), scan.of(g, s, c, v, Rd.stand.run(g, fx, s, c, m, x, hs, z, v, sd)), Rd.stood(g, fx, s, c, m, x, hs, z, v, fw, home.code(g, fx, v, ho), z0, sd)))
