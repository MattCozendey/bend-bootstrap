# The first lane is in its call before each turn of the road
# ==========================================================
#
# The road (./lanes_road.bend) says of each turn that is not its last one that the machine stays in the call (Above of ./lanes_now.bend). The first lane alone makes no turn in bulk (Plain), and a word of the host leaves the machine as it is:
# so the machine is in the call before the next turn too, or the run was at its end there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_quits.bend as Qt
import ./lanes_meets.bend as Mt
import ./lanes_over_run.bend as Ov
import ./lanes_road.bend as Rl
import ./lanes_road_law.bend as Rw
import ./lanes_next_turn.bend as Nx
import ./lanes_since_flag.bend as Sf
import ./lanes_solo_near.bend as Ne
import ./lanes_big.bend as Bg
import ./lanes_solo_call.bend as Ca
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_boots.bend as B

def T() -> Tr.Act:
  Tr.Act.turn{}

# The steps of the first lane alone
# ---------------------------------

# no step is a turn in bulk
def Plain(as: Tr.Acts()) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{Tr.Act.bulk{_, _}, _}:
      Empty
    case Con{_, +rest}:
      Plain(rest)

def In(+as: Tr.Acts(), +a: Bool, +la: Bool, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Gc.And(Plain(as), Sf.In(as, a, la, 0n, g, d, v, d2, w, hs))

def con.turn(+la: Bool, +wt: Bool, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +ks: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +s: Tr.Step(T(), N.Prog.two(g), d, v, d1, u, gs), o: Tr.Out(T(), g, d1, u), e: {hs == Tr.Cat(gs, ks) : N.Halfs()}, +n: Ho.Next(T(), wt, False{}, 0n, N.Prog.two(g), d, v, d1, u),
  r: Hp.Ex(Tr.Acts(), as => In(as, False{}, la, g, d1, u, d2, w, ks))) -> Hp.Ex(Tr.Acts(), as => In(as, wt, la, g, d, v, d2, w, hs)):
  match r:
    case Tuple{+as, Tuple{p, Tuple{h, Tuple{k, f}}}}:
      (Con{T(), as}, (p, ((d1, (u, (gs, (ks, ((s, o), (e, h)))))), (Ho.con(T(), as, wt, False{}, 0n, N.Prog.two(g), d, v, d1, u, n, k), (d1, (u, (gs, (False{}, (s, (Sf.waits(T(), wt, False{}, 0n, N.Prog.two(g), d, v, d1, u, n), f))))))))))

def con.host(+la: Bool, +wt: Bool, +b: Bool, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +ks: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +s: Tr.Step(Tr.Act.host{u}, N.Prog.two(g), d, v, d, u, Nil{}), +n: Ho.Next(Tr.Act.host{u}, wt, b, 0n, N.Prog.two(g), d, v, d, u),
  r: Hp.Ex(Tr.Acts(), as => In(as, b, la, g, d, u, d2, w, ks))) -> Hp.Ex(Tr.Acts(), as => In(as, wt, la, g, d, v, d2, w, ks)):
  match r:
    case Tuple{+as, Tuple{p, Tuple{h, Tuple{k, f}}}}:
      (Con{Tr.Act.host{u}, as}, (p, ((d, (u, (Nil{}, (ks, ((s, Unit{}), ({==}, h)))))), (Ho.con(Tr.Act.host{u}, as, wt, b, 0n, N.Prog.two(g), d, v, d, u, n, k), (d, (u, (Nil{}, (b, (s, (Sf.waits(Tr.Act.host{u}, wt, b, 0n, N.Prog.two(g), d, v, d, u, n), f))))))))))

# LEMMA. vs: the variables from which the steps go
def goes(j: Nat, +a: Bool, +la: Bool, +g: N.Prog, +vs: B.Vars(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: Tr.From(N.Prog.two(g), vs, d), h: Ca.Goes.go(j, a, la, g, vs, v, d2, w, hs)) -> Hp.Ex(Tr.Acts(), as => In(as, a, la, g, d, v, d2, w, hs)):
  match j h:
    case 0n Tuple{e, Tuple{e2, Tuple{c, k}}}:
      (Nil{}, (Unit{}, (Tr.zero(g, vs, d, v, d2, w, hs, Tr.from.cpu(N.Prog.two(g), vs, d, f), e, e2, c), (Unit{}, k))))
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{_, Tuple{Tuple{+y, +r}, Tuple{po, Tuple{+d1, Tuple{+c, o}}}}}, Tuple{+e, rest}}}}}}:
      con.turn(la, a, g, d, v, d1, u, N.Turn.half(ws, u), gs, d2, w, hs, (vs, (ws, (f, ((y, r), (c, {==}))))), o, e, ({==}, (N.Turn.half(ws, u), ((vs, (ws, (f, ((y, r), (c, {==}))))), Tr.poor.of(0n, N.Prog.two(g), vs, v, ws, u, d, f, (y, r), po)))), goes(k, False{}, la, g, ws, d1, u, d2, w, gs, Tr.from.turn(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, r), rest))
    case 1n+(+k) Inr{Tuple{+u, Tuple{+a2, Tuple{Tuple{b, n}, rest}}}}:
      con.host(la, a, a2, g, d, v, u, hs, d2, w, (({==}, ({==}, {==})), b), (({==}, {==}), n), goes(k, a2, la, g, vs, d, u, d2, w, hs, f, rest))

# LEMMA
def way(+j: Nat, +la: Bool, +g: N.Prog, +x0: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +hs: N.Halfs(), h: Ca.Goes(j, g, x0, u, z, v, la, hs)) -> Hp.Ex(Tr.Acts(), as => In(as, False{}, la, g, x0, u, z, v, hs)):
  goes(j, False{}, la, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), x0, u, z, v, hs, Tr.from.start(N.Prog.two(g), x0), h)

# In the call
# -----------

# at a call the depth is 1
def call(g: N.Prog, +l: Nat, +c: Ss.Call, +k: Nt.Wd, z: S.Cpu, +u: Mm.Buffers, cs: S.Cells, +x: S.Space, h: N.Prog.calls(g, l, c, k, z, u, cs, x)) -> N.Above(z):
  match g z cs h:
    case N.Prog{_, _, _, _, _, _} S.Cpu{_, _, _, +sp, _} S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{e, _}, _}}}}:
      %Equal.sym(U32, sp, 1, e) : {U32.is_eq(_, 0) == False{} : Bool}
      {==}

def above.move(+d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: N.Above(d)) -> N.Above(d2):
  match o:
    case Tuple{+a, _}:
      %a : N.Above(_)
      h

def clear.move(+as: Tr.Acts(), +e: Rl.Mc(), +g: N.Prog, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Tu.Clear(as, e, g, d, u)) -> Tu.Clear(as, e, g, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Tu.Clear(as, e, g, _, u2)
      %b : Tu.Clear(as, e, g, d, _)
      h

def host(+two: Nat, +z: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +w: Mm.Buffers, ab: N.Above(z), s: Tr.Step(Tr.Act.host{w}, two, z, v, d1, u, gs)) -> N.Above(d1):
  match s:
    case Tuple{Tuple{+q, _}, _}:
      %Equal.sym(S.Cpu, d1, z, q) : N.Above(_)
      ab

def clear.more(rest: Tr.Acts(), +r: Tr.Acts(), +e: Rl.Mc(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, h: Tu.Clear.at(T(), Tr.Join(rest, Con{T(), r}), e, g, d, v, d1)) -> N.Above(d1):
  match rest h:
    case Nil{} Tuple{_, a}:
      a
    case Con{_, _} Tuple{_, a}:
      a

# LEMMA: before a turn of the road the machine is in the call, when no step was a turn in bulk
def cut(as: Tr.Acts(), +r: Tr.Acts(), +e: Rl.Mc(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), pl: Plain(as), +ab: N.Above(z), t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), c: Tu.Clear(Tr.Join(as, Con{T(), r}), e, g, z, v)) -> N.Above(zh):
  match as pl t c:
    case Nil{} _ Tuple{+a, _} _:
      %Equal.sym(S.Cpu, zh, z, a) : N.Above(_)
      ab
    case Con{Tr.Act.turn{}, +rest} pl Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+g1, Tuple{+s1, Tuple{ca, cr}}}}}:
      +o = {Tr.step.one(T(), N.Prog.two(g), z, v, e1, y1, g1, d1, u, gs, s1, s) : Tr.One(e1, y1, g1, d1, u, gs)}
      cut(rest, r, e, g, d1, u, zh, vh, ks, pl, above.move(e1, y1, g1, d1, u, gs, o, clear.more(rest, r, e, g, z, v, e1, ca)), t, clear.move(Tr.Join(rest, Con{T(), r}), e, g, e1, y1, g1, d1, u, gs, o, cr))
    case Con{Tr.Act.host{+w}, +rest} pl Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+g1, Tuple{+s1, Tuple{_, cr}}}}}:
      +o = {Tr.step.one(Tr.Act.host{w}, N.Prog.two(g), z, v, e1, y1, g1, d1, u, gs, s1, s) : Tr.One(e1, y1, g1, d1, u, gs)}
      cut(rest, r, e, g, d1, u, zh, vh, ks, pl, host(N.Prog.two(g), z, v, d1, u, gs, w, ab, s), t, clear.move(Tr.Join(rest, Con{T(), r}), e, g, e1, y1, g1, d1, u, gs, o, cr))
    case Con{Tr.Act.bulk{_, _}, +rest} pl _ _:
      Empty.absurd(N.Above(zh), pl)

# The road one turn on
# --------------------

# the road goes wrong, or the machine is in the call at zh, or the run was at its end there
def Road(+g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Gc.Alt(Mt.Near(x, c), Gc.Alt(N.Above(zh), Nx.Past(g, x, 0n, c, zh, vh)))

def of.cut(+as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +e: Rl.Mc(), +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), pl: Plain(as), +ab: N.Above(z), +i: Tr.In(as, g, z, v, zh, vh, hh), cl: Tu.Clear(bs, e, g, z, v), +j: {bs == Tr.Join(as, Con{T(), r}) : Tr.Acts()}) -> Road(g, x, c, zh, vh):
  Inr{Inl{cut(as, r, e, g, z, v, zh, vh, hh, pl, ab, Tr.in.track(as, g, z, v, zh, vh, hh, i), (%j : Tu.Clear(_, e, g, z, v); cl))}}

def call.past(+last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v),
  +nx: Gc.Alt(Mt.Next(1n, g, x, 0n, c, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)), pl: Plain(as), +ab: N.Above(z), +i: Tr.In(as, g, z, v, zh, vh, hh), kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), h: Mt.Snoc(as, bs, r)) -> Road(g, x, c, zh, vh):
  match kn h:
    case _ Inl{Tuple{_, +j}}:
      of.cut(as, bs, Nil{}, Some{Mt.Pose.call(d)}, g, x, c, z, v, zh, vh, hh, pl, ab, i, al, j)
    case Tuple{Tuple{Tuple{+e, _}, _}, _} Inr{Tuple{+p, Tuple{_, +j}}}:
      Inl{Ne.call.not(g, x, 0n, c, z, v, cs, as, zh, vh, hh, bs, p, d, z2, u, hs, e, j, lt, tr, i, nx)}

def end.past(f: Maybe<&2, Nt.Res>, +last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +r: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +e: Tu.Stops(g, 0n, z2, u, f), +al: Tu.Clear(bs, None{}, g, z, v), +why: Rl.Why(0n, x, Mt.Pose.call(c), f),
  pl: Plain(as), +ab: N.Above(z), +i: Tr.In(as, g, z, v, zh, vh, hh), +kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), h: Mt.Snoc(as, bs, r)) -> Road(g, x, c, zh, vh):
  match f e why kn h:
    case _ _ _ _ Inl{Tuple{_, +j}}:
      of.cut(as, bs, Nil{}, None{}, g, x, c, z, v, zh, vh, hh, pl, ab, i, al, j)
    case None{} _ why _ Inr{_}:
      K.ff(Road(g, x, c, zh, vh), why)
    case Some{+f} +e +why Tuple{Tuple{Tuple{_, +b}, +o}, Tuple{Tuple{+on, _}, _}} Inr{Tuple{+p, Tuple{_, +j}}}:
      Inr{Inr{Ne.past(f, p, g, x, 0n, c, z2, u, zh, vh, o, why, e, Bg.root(0n, bs, N.Prog.two(g), z, v, z2, u, hs, tr, b), Ov.ups.cut(bs, p, N.Prog.two(g), z, v, z2, u, hs, zh, vh, tr, (%j : Ov.Ups(_, N.Prog.two(g), z, v, zh, vh); Ov.ups.on(as, g, z, v, zh, vh, hh, on))))}}

# LEMMA
def road(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), pl: Plain(as), +ab: N.Above(z), +i: Tr.In(as, g, z, v, zh, vh, hh), +kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), h: Rl.Road(q, Nil{}, g, x, 0n, c, z, v, cs, Tr.Join(as, [T()]))) -> Road(g, x, c, zh, vh):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, Inl{+j}}, +lt}, Tuple{+tr, Tuple{+al, Tuple{Tuple{+nx, _}, _}}}}}}}}}}}:
      call.past(last, g, x, c, z, v, cs, as, zh, vh, hh, bs, r, d, z2, u, hs, lt, tr, al, nx, pl, ab, i, kn, Mt.snoc(as, bs, r, j))
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, Inr{+j}}, _}, Tuple{_, Tuple{+al, _}}}}}}}}}}:
      of.cut(as, bs, r, Some{Mt.Pose.call(d)}, g, x, c, z, v, zh, vh, hh, pl, ab, i, al, Ne.snoc.nil(as, bs, r, j))
    case Inr{Inr{Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+f, Tuple{Tuple{Tuple{+r, Inl{+j}}, _}, Tuple{+tr, Tuple{+e, Tuple{Tuple{+al, Tuple{_, +why}}, _}}}}}}}}}}}:
      end.past(f, last, g, x, c, z, v, as, zh, vh, hh, bs, r, z2, u, hs, tr, e, al, why, pl, ab, i, kn, Mt.snoc(as, bs, r, j))
    case Inr{Inr{Tuple{+bs, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+r, Inr{+j}}, _}, Tuple{_, Tuple{_, Tuple{Tuple{+al, _}, _}}}}}}}}}}}:
      of.cut(as, bs, r, None{}, g, x, c, z, v, zh, vh, hh, pl, ab, i, al, Ne.snoc.nil(as, bs, r, j))
