# What the calls of Turn.out ask of others
# ========================================
#
# TWO LAWS, open. They are premises of the laws of ./lanes_done_parts.bend that go through a call of Rt.alloc.
#
#   Ways.quiet.law   Ways.hops.law of ./lanes_hops.bend with three clauses more. A turn inside a function begins with turns left (Hops): so it is no jump. And a run through functions of which none asks for more pages of the flat arrays (Quiet) keeps the count of these pages, the word 38, true at each step, and no answer of the host waits at its return. Ways.hops.law says it of the word 34 (Wy.Want.counts).
#                    In general it is false: behind an answer that made the arrays longer the program writes the word 38 some turns later (Grow.put of ../../Code/impl.bend), and in the first module nobody else does.
#   Alloc.law        Rt.alloc for an input, between two turns of the program: its run keeps a rule that lets no fork be made and shuts the two words Two of ./lanes_done_parts.bend; and with a free driver it gets its memory

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_grows.bend as Cg
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/own/last.bend as La
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Machine/proofs/host/model.bend as Md
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ./lane_done_way.bend as Dl
import ./lanes_block.bend as Bl
import ./lanes_done_parts.bend as Dp
import ./lanes_done_steps.bend as Dn
import ./lanes_hops.bend as Hs
import ./lanes_hops_kind.bend as Hk
import ./lanes_now.bend as N
import ./lanes_runs.bend as Kn
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

def Fns() -> Data:
  List<&2, Nt.Fn>

def Words() -> Data:
  List<&2, Nt.Wd>

# Functions that do not ask for pages of the arrays
# -------------------------------------------------

# The code c asks for no pages of the arrays, and calls only functions of ns. top: it may go on with any function; else with one of ns
def Mild(c: Nt.Ins, +top: Bool, +ns: Fns()) -> Bool:
  match c:
    case Nt.Ins.let{_, d}:
      Mild(d, top, ns)
    case Nt.Ins.if{_, _, _, a, b}:
      Mild(a, top, ns) && Mild(b, top, ns)
    case Nt.Ins.cell{_, _, d}:
      Mild(d, top, ns)
    case Nt.Ins.call{u, _, d}:
      Wy.Fns.has(ns, Nt.Fn.rt{u}) && Mild(d, top, ns)
    case Nt.Ins.fix{_, _, _, _, u, _, d}:
      Wy.Fns.has(ns, Nt.Fn.rt{u}) && Mild(d, top, ns)
    case Nt.Ins.store{_, _, _, d}:
      Mild(d, top, ns)
    case Nt.Ins.set{_, _, d}:
      Mild(d, top, ns)
    case Nt.Ins.put{_, _, _, d}:
      Mild(d, top, ns)
    case Nt.Ins.grow{_, d}:
      Mild(d, top, ns)
    case Nt.Ins.flat_get{_, d}:
      Mild(d, top, ns)
    case Nt.Ins.flat_set{_, _, d}:
      Mild(d, top, ns)
    case Nt.Ins.flat_grow{_, _}:
      False{}
    case Nt.Ins.jump{f, _}:
      top || Wy.Fns.has(ns, f)
    case Nt.Ins.goto{_, _}:
      top
    case Nt.Ins.ret{_}:
      True{}
    case Nt.Ins.trap{}:
      True{}

# the program fs has each function of gs, and its code is so
def Milds(gs: Fns(), +top: Bool, +ns: Fns(), +fs: List<&2, Nt.Fun>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{+g, rest}:
      Gc.And(Hp.Ex(Nat, n => Hp.Ex(Nt.Ins, c => Gc.And({Nt.Fun.find(fs, g) == Some{Nt.Fun{g, n, c}} : Maybe<&2, Nt.Fun>}, {Mild(c, top, ns) == True{} : Bool}))), Milds(rest, top, ns, fs))

# the function f with the words us goes on with others, m of them, and then comes to e at once. f and each of these is one of ts
def Within(m: Nat, +ts: Fns(), +fs: List<&2, Nt.Fun>, +n: Nat, +f: Nt.Fn, +us: Words(), +s: Nt.State, +e: Nt.Res) -> Data:
  match m:
    case 0n:
      Gc.And({Wy.Fns.has(ts, f) == True{} : Bool}, Hp.Ex(Nt.Ins, c => Gc.And({Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}, {Ho.run(n, c, us, s, fs) == e : Nt.Res})))
    case 1n+m0:
      Gc.And({Wy.Fns.has(ts, f) == True{} : Bool}, Hp.Ex(Nt.Ins, c => Hp.Ex(Nat, j => Hp.Ex(Nt.Fn, g => Hp.Ex(Words(), ws => Hp.Ex(Nt.State, t => Gc.And({Wk.Code(f, us, fs) == Some{c} : Maybe<&2, Nt.Ins>}, Gc.And({Ho.run(n, c, us, s, fs) == Ho.tail(j, g, ws, t) : Nt.Res}, Within(m0, ts, fs, j, g, ws, t, e)))))))))

# ts: the functions through which the run goes at the depth 1, ns: those that they call
type Quiet is Data:
  Quiet.any{}
  Quiet.some{ts: Fns(), ns: Fns()}

# what the user has to show. v: the buffers at the start
def Quiet.given(w: Quiet, +a: Wk.Aim, +ev: I.Env, +f: Nt.Fn, +us: Words(), +nf: Nat, +s: Nt.State, +v: Mm.Buffers) -> Data:
  match w:
    case Quiet.any{}:
      Unit
    case Quiet.some{+ts, +ns}:
      Gc.And(Gc.And(Milds(ts, True{}, ns, I.Env.fs(ev)), Milds(ns, False{}, ns, I.Env.fs(ev))), Gc.And(Hp.Ex(Nat, m => Within(m, ts, I.Env.fs(ev), nf, f, us, s, Wy.Aim.goal(a))), Wy.Count.true(v, 38, 2)))

# behind each step of as the word 38 says how many pages the arrays have
def Arrays(as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Gc.And(Wy.Count.true(u, 38, 2), Arrays(rest, two, d1, u))))))

# no answer of the host waits behind the steps as
def Heard(as: Tr.Acts(), +waits: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      {waits == False{} : Bool}
    case Con{+a, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Hp.Ex(Bool, b => Gc.And(Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Sy.Waits(a, waits, v, u, b)), Heard(rest, b, two, d1, u))))))

# before the return of the run the program has read the last answer. At the start of a function Ways.hops.law says it
def Quits(a: Wk.Aim, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +bs: Tr.Acts()) -> Data:
  match a:
    case Wk.Aim.last{_, _}:
      Heard(bs, False{}, two, z, v)
    case _:
      Unit

def Quiet.gets(w: Quiet, +a: Wk.Aim, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +bs: Tr.Acts()) -> Data:
  match w:
    case Quiet.any{}:
      Unit
    case Quiet.some{_, _}:
      Gc.And(Arrays(bs, two, z, v), Quits(a, two, z, v, bs))

# The way with this clause
# ------------------------

# Hops of ./lanes_hops.bend, but a turn inside a function begins with turns left (Inside of ./lanes_hops_kind.bend). Without that it may be a jump
def Hops(as: Tr.Acts(), +a: Wk.Aim, +q: Ck.Rule, +ev: I.Env, +two: Nat, +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Hs.Over(a, x, q, ev)
    case Con{Tr.Act.host{+w}, rest}:
      Hops(rest, a, q, ev, two, x, d, w)
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Hops(rest, a, q, ev, two, x, d1, u)
    case Con{Tr.Act.turn{}, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.Alt(Gc.And(Hk.Inside(q, two, d, v, d1, u), Hops(rest, a, q, ev, two, x, d1, u)),
        Hp.Ex(Isq.How, how => Hp.Ex(Hs.Spot, y => Hp.Ex(Nt.Ins, c => Gc.And(Gc.And(Hs.Spot.code(x, c, q, ev), Hs.Gone(how, y, ev, Hs.Spot.tags(x, c, q, ev))), Gc.And(Gc.And(Hs.Jump(how, q, I.Env.n(I.Env.at(ev, Hs.Spot.f(x))), two, d, v, d1, u), Hs.Spot.begins(y, ev, d1, u)), Hops(rest, a, q, ev, two, y, d1, u)))))))))

def Reaches(+o: Quiet, +w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +x: Hs.Spot, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Most(nf, ev)), Wy.Cells(List.length(&2, Tr.Act, as), bs, group, two, zh, vh))), Gc.And(Wy.Far(a, bs), Gc.And(Tr.Track(bs, two, z, v, z2, u, hs),
    Gc.And(Gc.And(Wy.Meets(a, ev, two, z2, u), Gc.And(Hops(bs, a, q, ev, two, x, z, v), Hs.Forked(Iq.Forks(q), hs))), Gc.And(Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, two, z, v), Gc.And(Wy.Want.gets(w, a, ev, two, z, v, bs), Quiet.gets(o, a, two, z, v, bs)))))))))))

def Aims.all(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>) -> Type:
  @+a: Wk.Aim -> @+w: Wy.Want -> @+o: Quiet -> Wy.Want.given(w, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as) -> Quiet.given(o, a, ev, f, us, nf, I.St.nt(st, ev, oks), v) -> Wr.To(q, a, Hr.HopRun(q, nf, c, us, st, ev, oks), I.Env.fs(ev)) ->
    Reaches(o, w, group, a, ev, q, ps, Nat.double(I.Env.top(ev)), Hs.Spot{nf, f, us, st, oks}, nf, z, v, as, zh, vh)

# LAW, open. It asks the same as Ways.hops.law
def Ways.quiet.law() -> Type:
  @+l: Nat -> @+group: Bool -> @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Words() -> @+c: Nt.Ins -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+nf: Nat -> @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    {I.Env.xs(ev) == Nil{} : Md.Bytes()} -> {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} ->
      Wy.Begins(ev, st, f, us, z, v) -> Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh) -> Sy.Hosted(as, False{}, l, Nat.double(I.Env.top(ev)), z, v) -> {Sy.Shut(ps, q) == True{} : Bool} ->
        Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ps, as, zh, vh, oks)>

# The checked run of Rt.alloc
# ---------------------------

# the steps of Dn.Takes.turns
def Fuel(+x: Dp.Bytes()) -> Nat:
  Nat.add(4n, Nat.add(Dp.Len(x), Gc.Steps(Dn.Max())))

# the rule q: a mark asks for a right heap, no fork is made, and the words Two stay
def Keeps(+q: Ck.Rule, +y: Rt.Layout) -> Data:
  Gc.And(Wy.Marked(q), Gc.And({Iq.Forks(q) == Some{Nil{}} : Maybe<&2, List<&2, U32>>}, {Sy.Shut(Dp.Two(y), q) == True{} : Bool}))

# with a driver that refuses only what it has no room for, the run does not end without memory
def Enough(+z: X.Fixed, +q: Ck.Rule, +n: Nat, +ev: I.Env, +st: I.St, +us: Words(), +c: Nt.Ins) -> Type:
  {Dp.Free(z) == True{} : Bool} -> @+oks: List<&2, Bool> -> @+t: Nt.State -> Cg.Fair(q, U32.to_nat(X.Fixed.most(z)), n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) -> {Nt.Ins.run(n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res} -> Empty

# LAW, open. The next turn is that of f on x
def Alloc.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+x: Dp.Bytes() -> @+xs: X.Bs() -> @+v: Mm.Buffers -> @+ds: List<&2, Nat> -> @+l: La.Lane() -> @+w: Nat -> @+us: Words() -> @+m: Words() -> @+r: Gc.Regs -> @+pg: Nat -> @+new: List<&2, Gc.Spot> -> @+old: List<&2, Gc.Spot> -> @+c: Nt.Ins ->
    L.Turn.at(z, X.Start(f, x), xs) -> {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool} -> Ss.T(Op.Next.is_good(f)) -> Dp.Room(z, Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), l, w, us, m, r, pg, new, old, v) -> Ow.Holds(La.own(l), Op.Next.tree(f), m, new, old, Gc.Regs.next(r)) ->
      {Wk.Code(Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{Dp.Len(x)}], I.Env.fs(Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds))) == Some{c} : Maybe<&2, Nt.Ins>} ->
        Sigma<&2, &1, Ck.Rule, q => Keeps(q, N.Prog.layout(X.Fixed.g(z))) & Kn.Kept(q, Fuel(x), Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), I.St{m, Dl.Regs(r, us), pg}, [Nt.Wd.num{Dp.Len(x)}], c) & Enough(z, q, Fuel(x), Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds), I.St{m, Dl.Regs(r, us), pg}, [Nt.Wd.num{Dp.Len(x)}], c)>
