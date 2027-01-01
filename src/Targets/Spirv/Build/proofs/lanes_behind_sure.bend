# The jump of the lane is that of the walk
# ========================================
#
# The lane makes its turn on v, and the walk on w (./lanes_behind_sees.bend). LEMMA sure: when the lane's turn is a sure jump (Leaps), so is that of the walk. LEMMA sprung: the word of its instruction says it on both sides.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/run.bend as R
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_meets.bend as Mt
import ./lanes_road.bend as Rl
import ./lanes_next_turn.bend as Nx
import ./lanes_since_flag.bend as Sf
import ./lanes_over_run.bend as Ov
import ./lanes_sprung.bend as Sp
import ./lanes_enters.bend as En
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_holds.bend as H
import ./lanes_walk_turn.bend as Wt
import ./lanes_walk_more.bend as Wm
import ./lanes_walk_reads.bend as Wr
import ../../Machine/proofs/may_memory.bend as Mo
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_next_joined.bend as Jo
import ./lanes_own_view.bend as O
import ./lanes_behind_sees.bend as Be

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# the turn with ws and u behind it was a sure jump
def Leaps(+ws: Vs(), +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(R.Is(N.Sure(), ws, u, x), {U32.is_ne(x, 0) == True{} : Bool}))

# The same turn with other variables
# ----------------------------------

def moved(+us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xs: Vs(), +w: Mm.Buffers, +x: U32, +a: R.Is(N.Sure(), ws, u, x), +run: {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{xs, w}} : R.End()}, h: Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, us, v), Me.St{ws, u})) -> R.Is(N.Sure(), xs, w, x):
  match h:
    case Tuple{+ys, Tuple{+r, Tuple{+q1, _}}}:
      +e = {K.some.inj(Me.St, Me.St{ys, u}, Me.St{xs, w}, Equal.trans(R.End(), Some{Me.St{ys, u}}, R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{xs, w}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{ys, u}}, r), run)) : {Me.St{ys, u} == Me.St{xs, w} : Me.St}}
      +ey = {Equal.cong(Me.St, Vs(), s => Tr.St.vars(s), Me.St{ys, u}, Me.St{xs, w}, e) : {ys == xs : Vs()}}
      +eu = {Equal.cong(Me.St, Mm.Buffers, s => Tr.St.bufs(s), Me.St{ys, u}, Me.St{xs, w}, e) : {u == w : Mm.Buffers}}
      %eu : R.Is(N.Sure(), xs, _, x)
      %ey : R.Is(N.Sure(), _, u, x)
      Ts.value(N.Sure(), Tr.More(), ws, ys, u, x, {==}, q1, a)

def leaps(+two: Nat, +d: S.Cpu, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xs: Vs(), +w: Mm.Buffers, +f1: Tr.From(two, vs, d), +f2: Tr.From(two, us, d), +r1: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}, +r2: {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{xs, w}} : R.End()}, h: Leaps(ws, u)) -> Leaps(xs, w):
  match f1 f2 h:
    case Tuple{+a1, Tuple{+c1, +t1}} Tuple{+a2, Tuple{+c2, +t2}} Tuple{+x, Tuple{+a, +n}}:
      (x, (moved(us, v, ws, u, xs, w, x, a, r2, Tr.turn.all(vs, us, v, Me.St{ws, u}, Wm.agree(vs, us, d, Gr.U(two), a1, a2, c1, c2, t1, t2), a1, a2, r1)), n))

# The turn of the walk
# --------------------

def after(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +u1: Mm.Buffers, +vm: Vs(), +ws0: Vs(), +v0: Mm.Buffers, +vs: Vs(), +xs: Vs(), +fm: Tr.From(two, vm, zh), +fs: Tr.From(two, vs, zh), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws0, v0}} : Maybe<&2, Me.St>}, +lp: Leaps(ws0, v0),
  h: Wt.After(Ma.Turn(), l, y, ks, ys, n, s, two, vs, t, v, xs, w, u1)) -> Leaps(xs, u1):
  match h:
    case Tuple{+va, Tuple{_, Tuple{+e, _}}}:
      leaps(two, zh, vm, vs, v, ws0, v0, xs, va, fm, fs, run, e, lp)

def walked(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +vm: Vs(), +ws0: Vs(), +v0: Mm.Buffers, +vs: Vs(), +vs2: Vs(), +ws2: Vs(), +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +se: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v), +o: Wt.Touches.own(Be.Touched(vs, w), l, y, ks, ys, n, s, two, last, w),
  +fm: Tr.From(two, vm, zh), +fs: Tr.From(two, vs, zh), +f2: Tr.From(two, vs2, zh), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws0, v0}} : Maybe<&2, Me.St>}, +r2: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs2, w) == Some{Me.St{ws2, u1}} : Maybe<&2, Me.St>}, +lp: Leaps(ws0, v0), h: Be.Same.turn(vs, w, z1, u1)) -> Leaps(ws2, u1):
  match h:
    case Tuple{+xs, Tuple{+r, _}}:
      leaps(two, zh, vs, vs2, w, xs, u1, ws2, u1, fs, f2, r, r2, after(l, y, ks, ys, n, s, two, zh, w, t, v, u1, vm, ws0, v0, vs, xs, fm, fs, run, lp, Wt.code(Ma.Turn(), l, y, ks, ys, n, s, two, last, vs, t, v, xs, w, u1, r, z0, se, o)))

def jumps(+two: Nat, +zh: S.Cpu, +w: Mm.Buffers, +vs: Vs(), +ws: Vs(), +u: Mm.Buffers, +f: Tr.From(two, vs, zh), +t: N.Turned(two, vs, w, ws, u), h: Leaps(ws, u)) -> Tr.Jumps(True{}, two, zh, w):
  match h:
    case Tuple{+x, Tuple{+a, +n}}:
      (vs, (ws, (u, (x, (f, (t, (a, n)))))))

# LEMMA. What the lane sees behind its turn, and that it is a sure jump
def sure(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +more: Bool, +q: Ck.Rule, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +vm: Vs(), +ws0: Vs(), +v0: Mm.Buffers, +z0: {W.Size(v, 0) == W.Size(w, 0) : Mu()}, +se: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v), own: Be.Own(q, l, y, ks, ys, n, s, two, last, zh, w),
  +fm: Tr.From(two, vm, zh), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws0, v0}} : Maybe<&2, Me.St>}, +lp: Leaps(ws0, v0), h: Tr.Step(Tr.Act.turn{}, two, zh, w, z1, u1, gs), k: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, q, two, zh, w, z1, u1)) -> Gc.And(Be.Seen(l, y, ks, ys, n, s, two, zh, w, t, v, z1, u1, ws0, v0), Tr.Jumps(True{}, two, zh, w)):
  match h k:
    case Tuple{+vs2, Tuple{+ws2, Tuple{Tuple{+f2, Tuple{+c2, +t2}}, Tuple{Tuple{+ok, +r2}, Tuple{+cp, _}}}}} Tuple{_, Tuple{+vs, Tuple{Tuple{+f, Tuple{+c, +t0}}, Tuple{_, Tuple{+my, +rd}}}}}:
      +sm = {Wm.any(vs2, vs, w, ws2, u1, zh, z1, Gr.U(two), f2, f, c2, c, t2, t0, r2, cp) : Be.Same.turn(vs, w, z1, u1)}
      +o = {own(vs)((f, (c, t0)))(Be.ran(vs, w, z1, u1, sm))(my)(rd) : Wt.Touches.own(Be.Touched(vs, w), l, y, ks, ys, n, s, two, last, w)}
      (Be.both(l, y, ks, ys, n, s, two, last, zh, w, t, v, z1, u1, vm, ws0, v0, vs, z0, se, o, fm, (f, (c, t0)), run, sm), jumps(two, zh, w, vs2, ws2, u1, (f2, (c2, t2)), (ok, r2), walked(l, y, ks, ys, n, s, two, last, zh, w, t, v, z1, u1, vm, ws0, v0, vs, vs2, ws2, z0, se, o, fm, (f, (c, t0)), (f2, (c2, t2)), run, r2, lp, sm)))

# The word of the instruction
# ---------------------------

def third(+w: Mm.Buffers, +t: Mm.Buffers, +ys: N.Halfs(), +n: Nat, +s: S.Space, h: Hp.Ex(O.Ps(), ps => Gc.And(Wt.Kept(ys, n, s, ps), {O.Puts(ps, w) == Some{t} : O.Ms()}))) -> {Mm.Buffers.at(t, 3) == Mm.Buffers.at(w, 3) : Maybe<&2, Mm.Buffer>}:
  match h:
    case Tuple{+ps, Tuple{+k, +e}}:
      Jo.puts(ps, w, t, 3, {==}, e, Jo.ones.kept(ys, n, s, ps, k))

def code(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, h: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v)) -> {Mm.Buffers.at(v, 3) == Mm.Buffers.at(w, 3) : Maybe<&2, Mm.Buffer>}:
  match h:
    case Tuple{_, Tuple{+kp, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}, _}}}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 3), Mm.Buffers.at(t, 3), Mm.Buffers.at(w, 3), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t, 3), Mm.Buffers.at(v, 3), e), third(w, t, ys, n, s, Wt.kept.to(ys, n, s, w, t, kp)))

def sprung.to(d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +e: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(w, 3) : Maybe<&2, Mm.Buffer>}, h: Sp.Sprung(d, v)) -> Sp.Sprung(d, w):
  match d h:
    case S.Cpu{+pc, _, _, _, _} Tuple{+k, Tuple{+r, +s}}:
      (k, ((%e : {W.Read.at(_, pc) == Some{k} : Mu()}; r), s))

def sprung.on(d: S.Cpu, +two: Nat, +v: Mm.Buffers, +vm: Vs(), +ws: Vs(), +v2: Mm.Buffers, fm: Tr.From(two, vm, d), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}, h: Leaps(ws, v2)) -> Sp.Sprung(d, v):
  match d fm h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+f, Tuple{Tuple{+hp, _}, _}} Tuple{+x, Tuple{+a, +n}}:
      Sp.sprung.of(v, pc, fp, alt, sp, acc, ws, v2, x, a, n, Sp.turned(vm, v, pc, ws, v2, Ov.fits.full(vm, f), hp, run))

# LEMMA
def sprung(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +last: Bool, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +vm: Vs(), +ws: Vs(), +v2: Mm.Buffers, +se: Wt.Sees(l, y, ks, ys, n, s, two, last, w, t, v), +fm: Tr.From(two, vm, zh), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vm, v) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}, +lp: Leaps(ws, v2)) -> Sp.Sprung(zh, w):
  sprung.to(zh, v, w, code(l, y, ks, ys, n, s, two, last, w, t, v, se), sprung.on(zh, two, v, vm, ws, v2, fm, run, lp))
