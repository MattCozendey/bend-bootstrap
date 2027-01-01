# Turns.law as a whole
# =====================
#
# Turns.law of ./lanes_turns.bend in the form in which it is proven, and its proof from top to bottom. What is not shown yet is a named premise (a def that ends in .law). The text says less than the old one where the only user (Road.law, ./lanes_road_law.bend) reads less, and it asks for what that user has:
# - a way that ends says nothing of its memory, and nothing of the forks in between (Calm);
# - a helper that gives up says what the turn that it does not make would touch;
# - the next call is asked with the shown cells alone too, and the rule shuts what the other lanes have (N.Lane.others).
# Two parts are enough: for the first lane no helper gives up, and a helper may do so in both.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_walk.bend as Wkq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ./alone_more.bend as Mr
import ./lane_named.bend as Nd
import ./lanes_block.bend as Bl
import ./lanes_framed.bend as Fd
import ./lanes_hops.bend as Hs
import ./lanes_hops_flat.bend as Fa
import ./lanes_hops_more.bend as Hm
import ./lanes_last.bend as La
import ./lanes_now.bend as N
import ./lanes_quits.bend as Qt
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_turns.bend as Tu
import ./lanes_turns_begin.bend as Bg
import ./lanes_turns_bridge.bend as Br
import ./lanes_turns_env.bend as En
import ./lanes_turns_order.bend as Ot
import ./lanes_ways.bend as Wy
import ./lanes_wider_runs.bend as Wi
# The ends
# --------

# The next call
# -------------

# The law
# -------

# The way of the machine
# ----------------------

# all that is known at the call c. ds: the places of the program in the model of the link
def Ctx(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>) -> Data:
  Gc.And(Tu.More(q, ps, g, x, l, c, v, cs, p, zs), Gc.And(Gc.And(Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o), Gc.And(Tu.Fresh(g, c, v), Sy.Watch.holds(zs, S.Cells.mem(cs), S.Space.lay(s), Sy.Cells.shown(cs), S.Space.watch(s, 0n)))),
    Gc.And(Bg.Env.ok(l, Bg.Env(l, g, x, e, ds)), Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, z, v))))

# where the functions of the program start
def Starts.all(+ev: I.Env) -> Mo.Vs():
  Hm.Starts(I.Env.fs(ev), I.Env.ps(ev))

# what is asked of the turns beside the rule q: none is at the start of a function at the depth 1, but for the last one. Nothing is asked of the words, so the run Asked is no premise here
def Walks(+q: Ck.Rule, +ev: I.Env) -> Mo.Asks:
  Mo.Asks{q, False{}, None{}, Starts.all(ev), False{}}

# a way bs to the aim a, hop by hop that of Native, from Ways.order.law
def Steps(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +a: Wk.Aim, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Bound(x, n)), Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs))), Gc.And(Gc.And(Wy.Far(a, bs), Wy.Meets(a, Bg.Env(l, g, x, e, ds), N.Prog.two(g), z2, u)),
    Gc.And(Hs.Hops(bs, a, q, Walks(q, Bg.Env(l, g, x, e, ds)), Bg.Env(l, g, x, e, ds), N.Prog.two(g), Hs.Spot{n, Ss.Call.fn(c), ws, Bg.State(p, s, S.Cells.mem(cs), e), oks}, z, v), Gc.And(Gc.And(Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, N.Prog.two(g), z, v), Fa.Flat(l, a, Hs.Spot.st(Hs.Spot{n, Ss.Call.fn(c), ws, Bg.State(p, s, S.Cells.mem(cs), e), oks}), bs, N.Prog.two(g), z, v)), Wy.Clear(bs, Wy.Is.end(a), I.Env.n(Bg.Env(l, g, x, e, ds)), N.Fns(Ss.Fix.bs(x)), N.Prog.two(g), z, v)))))

# the aim for the end r
def End.aim(+a: Wk.Aim, r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{+w, +s}:
      {a == Wk.Aim.last{w, s} : Wk.Aim}
    case Nt.Res.trap{}:
      {a == Wk.Aim.trap{} : Wk.Aim}
    case _:
      Empty

# The premises
# ------------

# OTHER (X2): each function of the program is there, and no other one has its place
def Apart.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Gc.And({Wy.Known(N.Fns(Ss.Fix.bs(x)), I.Env.fs(Bg.Env(l, g, x, e, ds))) == True{} : Bool}, {Wy.Apart(I.Env.fs(Bg.Env(l, g, x, e, ds)), I.Env.n(Bg.Env(l, g, x, e, ds)), N.Fns(Ss.Fix.bs(x))) == True{} : Bool})

# OTHER (the linker): no function starts inside the code of another one
def Laid.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Hm.Apart(Bg.Env(l, g, x, e, ds), Starts.all(Bg.Env(l, g, x, e, ds)))

# OTHER (the frames of Native on the way to d, in order, all of them above those that wait at c)
def Frames.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Bl.Calls.at(x, Tu.Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Bl.Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, c, d, j, o2, vs, k) -> Hp.Ex(List<&2, Nat>, as0 => Gc.And(Fd.Asked(Some{as0}, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, Ps.Stop{n, Ss.Call.fn(c), ws, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks)}, I.Env.fs(Bg.Env(l, g, x, e, ds))), La.News(as0, d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c)))))

# MINE: where the machine is at the next call, from Begins
def Land.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Bl.Calls.at(x, Tu.Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k) -> Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs) ->
    Hp.Ex(S.Space, s2 => Tu.Landed(g, x, l, z2, u, cs, s, p, zs, i, d, vs, k, Bl.Here.mem(k), s2, N.Call.word(d, vs)))

# MINE: the forks in the order of the frames wait at d
def Forks.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> @+as0: List<&2, Nat> -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Bl.Calls.at(x, Tu.Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> La.News(as0, d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c))) -> Fd.Ordered(Some{as0}, I.Env.n(Bg.Env(l, g, x, e, ds)), hs) -> Bl.Forks.at(hs, N.Prog.nums(g), d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c)))

# MINE: what each turn is, for the next call (Aimed, Hopped, Unsure)
def Clear.next.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Bl.Calls.at(x, Tu.Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs) -> Tu.Clear(bs, Some{d}, g, z, v)

# MINE: the same for an end
def Clear.end.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+a: Wk.Aim -> @+r: Nt.Res -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> End.aim(a, r) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs) -> Tu.Clear(bs, None{}, g, z, v)

# OTHER and MINE: one collection or none, for the next call (../proofs/seen_law/again_law.bend for Native)
def Whole.next.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Bl.Calls.at(x, Tu.Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Bl.Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, c, d, j, o2, vs, k) -> Tu.Near.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k) -> Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs) -> Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs)

# the same for an end
def Whole.end.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+a: Wk.Aim -> @+r: Nt.Res -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> End.aim(a, r) -> Bl.Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r) -> Tu.Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r) -> Tu.Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs) -> Hp.Ex(Nat, i => Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs))

# MINE: the machine at an end
def Quit.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+a: Wk.Aim -> @+r: Nt.Res -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> End.aim(a, r) -> Qt.Is.end(r, 0n) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs) -> Qt.Quits(g, l, z2, u, r)

# MINE: a way of a helper to the next call d, with a turn at which it gives up: the helper comes to no call, and its end is the first such turn
def Cut.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+a: Wk.Aim -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> @+d: Ss.Call -> @+i: Nat -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Gc.Lt(0n, l) -> Tu.Clear(bs, Some{d}, g, z, v) -> Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs) -> Fa.Writes(bs, N.Prog.two(g), z, v) -> Tu.Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{})
