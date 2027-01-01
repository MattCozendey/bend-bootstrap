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

# the turn that comes next at z: what it touches, as Says has it for each turn of a way
def Ahead(+q: Ck.Rule, +two: Nat, +z: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u1 => Hp.Ex(N.Halfs(), gs => Hp.Ex(Bool, more => Hp.Ex(Bool, waits => Gc.And(Tr.Step(Tr.Act.turn{}, two, z, u, d1, u1, gs), Sy.Step.says(Tr.Act.turn{}, False{}, more, waits, q, two, z, u, d1, u1)))))))

def Stops(+q: Ck.Rule, +g: N.Prog, +l: Nat, +z: S.Cpu, +u: Mm.Buffers, r: Maybe<&2, Nt.Res>) -> Data:
  match r:
    case Some{+r0}:
      Qt.Quits(g, l, z, u, r0)
    case None{}:
      Gc.And(Gc.And(Tu.Gives.up(N.Prog.two(g), z, u), N.Above(z)), Ahead(q, N.Prog.two(g), z, u))
def Ends(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +zs: Gc.Tree, +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +r: Maybe<&2, Nt.Res>) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Bound(x, n)), Tu.Behind(r, as, bs))), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Stops(q, g, l, z2, u, r), Gc.And(Gc.And(Tu.Clear(bs, None{}, g, z, v), Hp.Ex(Nat, i => Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs))), Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, N.Prog.two(g), z, v)))))))))

# The next call
# -------------

# the lane with the cells that are shown, and no other ones
def Shown(p: Bl.Where, cs: S.Cells) -> Bl.Where:
  match p cs:
    case Bl.Where{q, us, _, w, x, far} S.Cells{_, shown, _, _}:
      Bl.Where{q, us, Bl.Some.words(shown), w, x, far}

# the machine is at the call d in the memory m, and what the lane may not touch is as at c
def Landed(+g: N.Prog, +x: Ss.Fix, +l: Nat, +z2: S.Cpu, +u: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +zs: Gc.Tree, +i: Nat, +d: Ss.Call, +vs: Bl.Words(), +k: Ss.Here, +m: Bl.Words(), +s2: S.Space, +w2: Nt.Wd) -> Data:
  Gc.And(Tu.Fresh(g, d, u), Gc.And(Gc.And(Gc.And(N.Prog.calls(g, l, d, w2, z2, u, S.Cells.with(cs, m), s2), Gc.And(Gc.And(Tu.Words.at(g, z2, u, vs), {w2 == N.Call.word(d, vs) : Nt.Wd}), Tu.Space.like(s, s2))), Gc.And(Gc.And({k == Bl.Space.here(s2, m, Bl.Here.eng(k)) : Ss.Here}, Sy.Watch.holds(Lc.take(i, zs), m, S.Space.lay(s2), Sy.Cells.shown(cs), S.Space.watch(s2, 0n))),
    Gc.And(Tu.Prog.has(g, x, u), Gc.And(Tu.Engine.is(l, p, u, Bl.Here.eng(k)), Tu.Fits(l, g, p, u, m))))), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs))))
def Arrives(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +zs: Gc.Tree, +i: Nat, +c: Ss.Call, +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +d: Ss.Call, +vs: Bl.Words(), +k: Ss.Here) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Hp.Ex(S.Space, s2 => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Bound(x, n)), {Tr.Ends.turn(bs) == True{} : Bool})), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), Gc.And(Landed(g, x, l, z2, u, cs, s, p, zs, i, d, vs, k, Bl.Here.mem(k), s2, N.Call.word(d, vs)),
    Gc.And(Gc.And(Bl.Forks.at(hs, N.Prog.nums(g), d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c))), Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs)), Gc.And(Tu.Clear(bs, Some{d}, g, z, v), Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, N.Prog.two(g), z, v)))))))))))

# The law
# -------

# what is asked of the run of Native: it comes to the nearest call d, or it ends with r before a call
type Ask is Data:
  Ask.call{d: Ss.Call, j: Nat, o2: Ss.Go, vs: Bl.Words(), k: Ss.Here, i: Nat}
  Ask.end{r: Nt.Res}

def Asks(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, t: Ask) -> Data:
  match t:
    case Ask.call{+d, +j, +o2, +vs, +k, +i}:
      Gc.And(Gc.Lt(j, n), Gc.And(Gc.And(Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws)), Gc.And(Bl.Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, d, j, o2, vs, k), Gc.And(Tu.Near.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k), Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k)))))
    case Ask.end{+r}:
      Gc.And({r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Bl.Lane.fs(x)) : Nt.Res}, Gc.And(Bl.Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r), Gc.And(Tu.Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r), Gc.And(Tu.Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r), Qt.Is.end(r, 0n)))))

# so does the machine, or a helper gives up before
def Gives(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, t: Ask) -> Data:
  match t:
    case Ask.call{+d, +j, +o2, +vs, +k, +i}:
      Gc.Alt(Arrives(q, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, n, as, d, vs, k), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{})))
    case Ask.end{+r}:
      Gc.Alt(Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, Some{r}), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{})))

# one function for all, as the answers oks are the same for all
def Turned(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts()) -> Type:
  Sigma<&2, &1, List<&2, Bool>, oks => @+t: Ask -> Asks(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t) -> Gives(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t)>

# what the law asks beside the state. the rule shuts the cells of the other lanes.
def More(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +v: Mm.Buffers, +cs: S.Cells, +p: Bl.Where, +zs: Gc.Tree) -> Data:
  Gc.And(Gc.And(Nd.Fix.fine(x), Bl.Fix.lanes(x)), Gc.And(Gc.And(Tu.Marked(q), {Sy.Shut(ps, q) == True{} : Bool}), Gc.And(Gc.And(Bl.Where.fine(p, zs), Ss.T(Rd.Call.goes(c))), Gc.And({Ss.Call.is_good(c) == True{} : Bool}, {Sy.Shut(N.Lane.others(l, N.Prog.layout(g), cs), q) == True{} : Bool}))))

# LAW: Turns.law with these parts
def Turns.new.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> More(q, ps, g, x, l, c, v, cs, p, zs) -> Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) -> Turned(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as)

# The way of the machine
# ----------------------

# all that is known at the call c. ds: the places of the program in the model of the link
def Ctx(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>) -> Data:
  Gc.And(More(q, ps, g, x, l, c, v, cs, p, zs), Gc.And(Gc.And(Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o), Gc.And(Tu.Fresh(g, c, v), Sy.Watch.holds(zs, S.Cells.mem(cs), S.Space.lay(s), Sy.Cells.shown(cs), S.Space.watch(s, 0n)))),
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
    Gc.And(Hs.Hops(bs, a, q, Walks(q, Bg.Env(l, g, x, e, ds)), Bg.Env(l, g, x, e, ds), N.Prog.two(g), Hs.Spot{n, Ss.Call.fn(c), ws, Bg.State(p, s, S.Cells.mem(cs), e), oks}, z, v), Gc.And(Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, N.Prog.two(g), z, v), Wy.Clear(bs, Wy.Is.end(a), I.Env.n(Bg.Env(l, g, x, e, ds)), N.Fns(Ss.Fix.bs(x)), N.Prog.two(g), z, v)))))

# no turn of the way is one at which a helper gives up
def Held(as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{Tr.Act.turn{}, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Gc.And(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), Tr.Poor(1n, two, d, v)), Held(rest, two, d1, u)))))
    case Con{Tr.Act.bulk{+d1, +u}, rest}:
      Held(rest, two, d1, u)
    case Con{Tr.Act.host{+w}, rest}:
      Held(rest, two, d, w)

# the aim for the end r
def End.aim(+a: Wk.Aim, r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{+w, +s}:
      {a == Wk.Aim.last{w, s} : Wk.Aim}
    case Nt.Res.trap{}:
      {a == Wk.Aim.trap{} : Wk.Aim}
    case _:
      Empty

# the clause that Ways.order.law needs (gap 6): where the run of Native comes to the next call, its arrays are those of the start, or a turn of the way writes the arrays or finds none there (Gives.out is not 0)
def Writes(bs: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match bs:
    case Nil{}:
      Empty
    case Con{+a, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Gc.Alt(Gc.And({a == Tr.Act.turn{} : Tr.Act}, Tu.Gives.up(two, d, v)), Writes(rest, two, d1, u))))))

def Flat(l: Nat, a: Wk.Aim, +st: I.St, +bs: Tr.Acts(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match l a:
    case 1n+_ Wk.Aim.stop{Ps.Stop{_, _, _, Nt.State{+m, _, _, _, _}}}:
      Gc.Alt({Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(I.St.ws(st), Nt.Flat.at()) : Nt.Wd}, Writes(bs, two, z, v))
    case _ _:
      Unit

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
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Bl.Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, d, j, o2, vs, k) -> Hp.Ex(List<&2, Nat>, as0 => Gc.And(Fd.Asked(Some{as0}, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, Ps.Stop{n, Ss.Call.fn(c), ws, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks)}, I.Env.fs(Bg.Env(l, g, x, e, ds))), La.News(as0, d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c)))))

# MINE: where the machine is at the next call, from Begins
def Land.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k) -> Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs) ->
    Hp.Ex(S.Space, s2 => Landed(g, x, l, z2, u, cs, s, p, zs, i, d, vs, k, Bl.Here.mem(k), s2, N.Call.word(d, vs)))

# MINE: the forks in the order of the frames wait at d
def Forks.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> @+as0: List<&2, Nat> -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> La.News(as0, d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c))) -> Fd.Ordered(Some{as0}, I.Env.n(Bg.Env(l, g, x, e, ds)), hs) -> Bl.Forks.at(hs, N.Prog.nums(g), d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c)))

# MINE: what each turn is, for the next call (Aimed, Hopped, Unsure)
def Clear.next.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs) -> Tu.Clear(bs, Some{d}, g, z, v)

# MINE: the same for an end
def Clear.end.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+a: Wk.Aim -> @+r: Nt.Res -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> End.aim(a, r) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs) -> Tu.Clear(bs, None{}, g, z, v)

# OTHER and MINE: one collection or none, for the next call (../proofs/seen_law/again_law.bend for Native)
def Whole.next.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Bl.Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, d, j, o2, vs, k) -> Tu.Near.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k) -> Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs) -> Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs)

# the same for an end
def Whole.end.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+a: Wk.Aim -> @+r: Nt.Res -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> End.aim(a, r) -> Bl.Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r) -> Tu.Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r) -> Tu.Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs) -> Hp.Ex(Nat, i => Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs))

# MINE: the machine at an end
def Quit.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+a: Wk.Aim -> @+r: Nt.Res -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> End.aim(a, r) -> Qt.Is.end(r, 0n) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs) -> Qt.Quits(g, l, z2, u, r)

# MINE: a way of a helper, up to the first turn at which it gives up. e: the next call, if one is there
def Cut.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+a: Wk.Aim -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> @+d: Maybe<&2, Ss.Call> -> @+i: Nat -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Gc.Lt(0n, l) -> Tu.Clear(bs, d, g, z, v) -> Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs) -> Gc.Alt(Held(bs, N.Prog.two(g), z, v), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))

# STATE (gap 6): without such a turn the arrays of Native stay. It follows from Flat below, when Ways.order.law has it
def Flat.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+d: Ss.Call -> @+j: Nat -> @+o2: Ss.Go -> @+vs: Bl.Words() -> @+k: Ss.Here -> @+i: Nat -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds) -> Gc.Lt(0n, l) -> Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws) -> Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs) -> Held(bs, N.Prog.two(g), z, v) -> Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k)

# The proof
# ---------
def named(+f: Nt.Fn, +g: Nt.Fn, +o: Ss.Go, a: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, b: {Ss.Go.fn(o) == Some{g} : Maybe<&2, Nt.Fn>}) -> {f == g : Nt.Fn}:
  K.some.inj(Nt.Fn, f, g, Equal.trans(Maybe<&2, Nt.Fn>, Some{f}, Ss.Go.fn(o), Some{g}, Equal.sym(Maybe<&2, Nt.Fn>, Ss.Go.fn(o), Some{f}, a), b))

def same.code(+f: Nt.Fn, +h: Nt.Fn, +ws: Bl.Words(), +fs: List<&2, Nt.Fun>, +c1: Nt.Ins, +c0: Nt.Ins, e: {f == h : Nt.Fn}, a: {Wk.Code(f, ws, fs) == Some{c1} : Maybe<&2, Nt.Ins>}, b: {Wk.Code(h, ws, fs) == Some{c0} : Maybe<&2, Nt.Ins>}) -> {c1 == c0 : Nt.Ins}:
  K.some.inj(Nt.Ins, c1, c0, Equal.trans(Maybe<&2, Nt.Ins>, Some{c1}, Wk.Code(f, ws, fs), Some{c0}, Equal.sym(Maybe<&2, Nt.Ins>, Wk.Code(f, ws, fs), Some{c1}, a), (%Equal.sym(Nt.Fn, f, h, e) : {Wk.Code(_, ws, fs) == Some{c0} : Maybe<&2, Nt.Ins>}; b)))
def to.call(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +c0: Nt.Ins, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +un: Unit, +cd: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +ed: {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>}, h: Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k)) ->
  Wkq.To(q, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, Hr.HopRun(q, n, c0, ws, Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), I.Env.fs(Bg.Env(l, g, x, e, ds))):
  match h:
    case Tuple{+f, Tuple{+c1, Tuple{+f2, Tuple{Tuple{+e1, +e2}, Tuple{+cf, +pa}}}}}:
      %Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : Hc.Goes(q, Hc.run(q, n, c0, ws, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), _), _, Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)})
      %es : Hc.Goes(q, Hc.run(q, n, c0, ws, _, Wy.New(x)), Wy.New(x), Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)})
      %same.code(f, Ss.Call.fn(c), ws, Wy.New(x), c1, c0, named(f, Ss.Call.fn(c), o, e1, su), Br.code(x, mo, f, ws, c1, cf), cd) : Hc.Goes(q, Hc.run(q, n, _, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Wy.New(x)), Wy.New(x), Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)})
      %named(f2, Ss.Call.fn(d), o2, e2, ed) : Hc.Goes(q, Hc.run(q, n, c1, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Wy.New(x)), Wy.New(x), Ps.Stop{j, _, vs, Bl.Lane.state(p, k)})
      Wi.stop(q, n, c1, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Bl.Lane.fs(x), Wy.New(x), mo, Ps.Stop{j, f2, vs, Bl.Lane.state(p, k)}, pa)

def alone.call(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +fine: Nd.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +ed: {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>}, +kn: Gc.And({Wy.Known(N.Fns(Ss.Fix.bs(x)), I.Env.fs(Bg.Env(l, g, x, e, ds))) == True{} : Bool}, {Wy.Apart(I.Env.fs(Bg.Env(l, g, x, e, ds)), I.Env.n(Bg.Env(l, g, x, e, ds)), N.Fns(Ss.Fix.bs(x))) == True{} : Bool}), h: Tu.Near.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k)) -> Wy.Want.given(Wy.Want{Some{N.Fns(Ss.Fix.bs(x))}, False{}}, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, l, Bg.Env(l, g, x, e, ds), Ss.Call.fn(c), ws, n, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), as):
  match h:
    case Tuple{+i, Tuple{+f, Tuple{+f2, Tuple{Tuple{+e1, +e2}, al}}}}:
      (((i, (%Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : Wy.Alone.run(i, N.Fns(Ss.Fix.bs(x)), _, n, Ss.Call.fn(c), ws, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), Ho.tail(j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)));
        %es : Wy.Alone.run(i, N.Fns(Ss.Fix.bs(x)), Wy.New(x), n, Ss.Call.fn(c), ws, _, Ho.tail(j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)));
        %named(f, Ss.Call.fn(c), o, e1, su) : Wy.Alone.run(i, N.Fns(Ss.Fix.bs(x)), Wy.New(x), n, _, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Ho.tail(j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)));
        %named(f2, Ss.Call.fn(d), o2, e2, ed) : Wy.Alone.run(i, N.Fns(Ss.Fix.bs(x)), Wy.New(x), n, f, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Ho.tail(j, _, vs, Bl.Lane.state(p, k)));
        Br.alone(i, x, mo, n, f, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Ho.tail(j, f2, vs, Bl.Lane.state(p, k)), fine, lanes, {==}, al))), kn), Unit{})

def aim.of(r: Nt.Res, ie: Qt.Is.end(r, 0n)) -> Gc.And(Hp.Ex(Wk.Aim, a => Gc.And(End.aim(a, r), {Wy.Aim.goal(a) == Bl.Last.is(r) : Nt.Res})), {Wi.Wrong(r) == False{} : Bool}):
  match r ie:
    case Nt.Res.ret{+w, +s} _:
      ((Wk.Aim.last{w, s}, ({==}, {==})), {==})
    case Nt.Res.trap{} _:
      ((Wk.Aim.trap{}, ({==}, {==})), {==})
    case Nt.Res.wrong{} ie:
      Empty.absurd(Gc.And(Hp.Ex(Wk.Aim, a => Gc.And(End.aim(a, Nt.Res.wrong{}), {Wy.Aim.goal(a) == Bl.Last.is(Nt.Res.wrong{}) : Nt.Res})), {Wi.Wrong(Nt.Res.wrong{}) == False{} : Bool}), ie)
    case Nt.Res.more{} ie:
      Empty.absurd(Gc.And(Hp.Ex(Wk.Aim, a => Gc.And(End.aim(a, Nt.Res.more{}), {Wy.Aim.goal(a) == Bl.Last.is(Nt.Res.more{}) : Nt.Res})), {Wi.Wrong(Nt.Res.more{}) == False{} : Bool}), ie)

def wrong.last(r: Nt.Res, h: {Wi.Wrong(r) == False{} : Bool}) -> {Wi.Wrong(Bl.Last.is(r)) == False{} : Bool}:
  match r h:
    case Nt.Res.ret{_, _} _:
      {==}
    case Nt.Res.trap{} _:
      {==}
    case Nt.Res.more{} _:
      {==}
    case Nt.Res.wrong{} h:
      h

# the aim has the end
def to.aim(+q: Ck.Rule, +a: Wk.Aim, r: Nt.Res, +t: Nt.Res, +fs: List<&2, Nt.Fun>, e: End.aim(a, r), h: {Hc.Last(q, t, fs) == r : Nt.Res}) -> Wkq.To(q, a, t, fs):
  match r e h:
    case Nt.Res.ret{+w, +s} e h:
      %Equal.sym(Wk.Aim, a, Wk.Aim.last{w, s}, e) : Wkq.To(q, _, t, fs)
      h
    case Nt.Res.trap{} e h:
      %Equal.sym(Wk.Aim, a, Wk.Aim.trap{}, e) : Wkq.To(q, _, t, fs)
      h
    case Nt.Res.wrong{} e _:
      Empty.absurd(Wkq.To(q, a, t, fs), e)
    case Nt.Res.more{} e _:
      Empty.absurd(Wkq.To(q, a, t, fs), e)

def to.last(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +c0: Nt.Ins, +a: Wk.Aim, +r: Nt.Res, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +nw: {Wi.Wrong(r) == False{} : Bool}, h: Tu.Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r)) -> {Hc.Last(q, Hc.run(q, n, c0, ws, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), I.Env.fs(Bg.Env(l, g, x, e, ds))), I.Env.fs(Bg.Env(l, g, x, e, ds))) == r : Nt.Res}:
  match h:
    case Tuple{+f, Tuple{+c1, Tuple{+e1, Tuple{+cf, +er}}}}:
      %Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : {Hc.Last(q, Hc.run(q, n, c0, ws, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), _), _) == r : Nt.Res}
      %es : {Hc.Last(q, Hc.run(q, n, c0, ws, _, Wy.New(x)), Wy.New(x)) == r : Nt.Res}
      %same.code(f, Ss.Call.fn(c), ws, Wy.New(x), c1, c0, named(f, Ss.Call.fn(c), o, e1, su), Br.code(x, mo, f, ws, c1, cf), cd) : {Hc.Last(q, Hc.run(q, n, _, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Wy.New(x)), Wy.New(x)) == r : Nt.Res}
      Wi.ends(q, n, c1, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Bl.Lane.fs(x), Wy.New(x), mo, r, nw, er)

def to.end(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +c0: Nt.Ins, +a: Wk.Aim, +r: Nt.Res, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +ea: End.aim(a, r), +nw: {Wi.Wrong(r) == False{} : Bool}, h: Tu.Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r)) -> Wkq.To(q, a, Hr.HopRun(q, n, c0, ws, Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), I.Env.fs(Bg.Env(l, g, x, e, ds))):
  to.aim(q, a, r, Hr.HopRun(q, n, c0, ws, Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), I.Env.fs(Bg.Env(l, g, x, e, ds)), ea, to.last(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, c0, a, r, mo, es, ef, su, cd, nw, h))

def alone.end(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +a: Wk.Aim, +r: Nt.Res, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +fine: Nd.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +eg: {Wy.Aim.goal(a) == Bl.Last.is(r) : Nt.Res}, +nw: {Wi.Wrong(r) == False{} : Bool}, +kn: Gc.And({Wy.Known(N.Fns(Ss.Fix.bs(x)), I.Env.fs(Bg.Env(l, g, x, e, ds))) == True{} : Bool}, {Wy.Apart(I.Env.fs(Bg.Env(l, g, x, e, ds)), I.Env.n(Bg.Env(l, g, x, e, ds)), N.Fns(Ss.Fix.bs(x))) == True{} : Bool}), h: Tu.Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r)) -> Wy.Want.given(Wy.Want{Some{N.Fns(Ss.Fix.bs(x))}, False{}}, a, l, Bg.Env(l, g, x, e, ds), Ss.Call.fn(c), ws, n, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), as):
  match h:
    case Tuple{+i, Tuple{+f, Tuple{+e1, al}}}:
      (((i, (%Equal.sym(Nt.Res, Wy.Aim.goal(a), Bl.Last.is(r), eg) : Wy.Alone.run(i, N.Fns(Ss.Fix.bs(x)), I.Env.fs(Bg.Env(l, g, x, e, ds)), n, Ss.Call.fn(c), ws, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), _);
        %Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : Wy.Alone.run(i, N.Fns(Ss.Fix.bs(x)), _, n, Ss.Call.fn(c), ws, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks), Bl.Last.is(r));
        %es : Wy.Alone.run(i, N.Fns(Ss.Fix.bs(x)), Wy.New(x), n, Ss.Call.fn(c), ws, _, Bl.Last.is(r));
        %named(f, Ss.Call.fn(c), o, e1, su) : Wy.Alone.run(i, N.Fns(Ss.Fix.bs(x)), Wy.New(x), n, _, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Bl.Last.is(r));
        Br.alone(i, x, mo, n, f, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))), Bl.Last.is(r), fine, lanes, wrong.last(r, nw), al))), kn), Unit{})

def way.at(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +a: Wk.Aim, +ao: Maybe<&2, List<&2, Nat>>, +zh: S.Cpu, +vh: Mm.Buffers, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, h: Ot.Reaches(ao, Wy.Want{Some{N.Fns(Ss.Fix.bs(x))}, False{}}, False{}, a, Bg.Env(l, g, x, e, ds), q, Walks(q, Bg.Env(l, g, x, e, ds)), ps, N.Prog.two(g), Hs.Spot{n, Ss.Call.fn(c), ws, Bg.State(p, s, S.Cells.mem(cs), e), oks}, n, z, v, as, zh, vh)) ->
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs), Fd.Ordered(ao, I.Env.n(Bg.Env(l, g, x, e, ds)), hs)))))):
  match h:
    case Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{+al, Tuple{+le, _}}, Tuple{+fa, Tuple{+tr, Tuple{Tuple{+me, Tuple{+ho, Tuple{_, +or}}}, Tuple{+sy, Tuple{+cl, _}}}}}}}}}}:
      (bs, (z2, (u, (hs, (((al, ((%ef : Gc.Le(Wy.Turns(bs), Wy.Most.of(Wy.Marked.most(_), n, _)); le), tr)), ((fa, me), (ho, (sy, cl)))), or)))))

def way(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +a: Wk.Aim, +ao: Maybe<&2, List<&2, Nat>>, +zh: S.Cpu, +vh: Mm.Buffers, +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, h: Ot.Reaches(ao, Wy.Want{Some{N.Fns(Ss.Fix.bs(x))}, False{}}, False{}, a, Bg.Env(l, g, x, e, ds), q, Walks(q, Bg.Env(l, g, x, e, ds)), ps, En.Two(l, g, x, e, ds), Hs.Spot{n, Ss.Call.fn(c), ws, Bg.State(p, s, S.Cells.mem(cs), e), oks}, n, z, v, as, zh, vh)) ->
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs), Fd.Ordered(ao, I.Env.n(Bg.Env(l, g, x, e, ds)), hs)))))):
  way.at(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, ao, zh, vh, ef, (%et : Ot.Reaches(ao, Wy.Want{Some{N.Fns(Ss.Fix.bs(x))}, False{}}, False{}, a, Bg.Env(l, g, x, e, ds), q, Walks(q, Bg.Env(l, g, x, e, ds)), ps, _, Hs.Spot{n, Ss.Call.fn(c), ws, Bg.State(p, s, S.Cells.mem(cs), e), oks}, n, z, v, as, zh, vh); h))

def arrive.at(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, +as0: List<&2, Nat>, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +fo: Bl.Forks.at(hs, N.Prog.nums(g), d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c))), +cl: Tu.Clear(bs, Some{d}, g, z, v), +wo: Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs), st: Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs), la: Hp.Ex(S.Space, s2 => Landed(g, x, l, z2, u, cs, s, p, zs, i, d, vs, k, Bl.Here.mem(k), s2, N.Call.word(d, vs)))) -> Arrives(q, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, n, as, d, vs, k):
  match st la:
    case Tuple{Tuple{+al, Tuple{+le, +tr}}, Tuple{Tuple{Tuple{_, +en}, _}, Tuple{_, Tuple{+sy, _}}}} Tuple{+s2, +la}:
      (bs, (z2, (u, (hs, (s2, ((al, (le, en)), (tr, (la, ((fo, wo), (cl, sy))))))))))

def arrive(land: Land.law(), forks: Forks.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, +as0: List<&2, Nat>, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +ctx: Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds), +ca: Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), +ca2: Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), +kp: Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k), +nw: La.News(as0, d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c))), +cl: Tu.Clear(bs, Some{d}, g, z, v), +wo: Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs), +or: Fd.Ordered(Some{as0}, I.Env.n(Bg.Env(l, g, x, e, ds)), hs), +sa: Bl.Same.arrays(l, Bl.Space.here(s, S.Cells.mem(cs), e), k), +st: Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs)) -> Arrives(q, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, n, as, d, vs, k):
  arrive.at(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, d, j, o2, vs, k, i, as0, bs, z2, u, hs, forks(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(d)(j)(o2)(vs)(k)(i)(as0)(hs)(ctx)(ca)(ca2)(nw)(or), cl, wo, st, land(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(d)(j)(o2)(vs)(k)(i)(bs)(z2)(u)(hs)(ctx)(ca)(ca2)(kp)(sa)(st))

def zero.same(h: Ss.Here, k: Ss.Here) -> Bl.Same.arrays(0n, h, k):
  match h k:
    case Ss.Here{_, _, _, _, _} Ss.Here{_, _, _, _, _}:
      Inl{{==}}

def zero.or(l: Nat) -> Gc.Alt({l == 0n : Nat}, Gc.Lt(0n, l)):
  match l:
    case 0n:
      Inl{{==}}
    case 1n+_:
      Inr{{==}}

def call.cut(land: Land.law(), forks: Forks.law(), flat: Flat.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, +as0: List<&2, Nat>, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +ctx: Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds), +ca: Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), +ca2: Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), +kp: Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k), +nw: La.News(as0, d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c))), +cl: Tu.Clear(bs, Some{d}, g, z, v), +wo: Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs), +or: Fd.Ordered(Some{as0}, I.Env.n(Bg.Env(l, g, x, e, ds)), hs), +st: Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs), +l1: Gc.Lt(0n, l), h: Gc.Alt(Held(bs, N.Prog.two(g), z, v), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))) -> Gc.Alt(Arrives(q, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, n, as, d, vs, k), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))):
  match h:
    case Inl{+h}:
      Inl{arrive(land, forks, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, d, j, o2, vs, k, i, as0, bs, z2, u, hs, ctx, ca, ca2, kp, nw, cl, wo, or, flat(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(d)(j)(o2)(vs)(k)(i)(bs)(z2)(u)(hs)(ctx)(l1)(ca)(ca2)(st)(h), st)}
    case Inr{+h}:
      Inr{(l1, h)}

def call.by(land: Land.law(), forks: Forks.law(), flat: Flat.law(), cut: Cut.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, +as0: List<&2, Nat>, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +ctx: Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds), +ca: Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), +ca2: Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), +kp: Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k), +nw: La.News(as0, d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c))), +cl: Tu.Clear(bs, Some{d}, g, z, v), +wo: Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs), +or: Fd.Ordered(Some{as0}, I.Env.n(Bg.Env(l, g, x, e, ds)), hs), +st: Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs), h: Gc.Alt({l == 0n : Nat}, Gc.Lt(0n, l))) -> Gc.Alt(Arrives(q, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, n, as, d, vs, k), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))):
  match h:
    case Inl{+e0}:
      Inl{arrive(land, forks, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, d, j, o2, vs, k, i, as0, bs, z2, u, hs, ctx, ca, ca2, kp, nw, cl, wo, or, (%Equal.sym(Nat, l, 0n, e0) : Bl.Same.arrays(_, Bl.Space.here(s, S.Cells.mem(cs), e), k); zero.same(Bl.Space.here(s, S.Cells.mem(cs), e), k)), st)}
    case Inr{+l1}:
      call.cut(land, forks, flat, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, d, j, o2, vs, k, i, as0, bs, z2, u, hs, ctx, ca, ca2, kp, nw, cl, wo, or, st, l1, cut(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}})(bs)(z2)(u)(hs)(Some{d})(i)(ctx)(l1)(cl)(wo)(st))

def call.way(land: Land.law(), forks: Forks.law(), flat: Flat.law(), cut: Cut.law(), clear: Clear.next.law(), whole: Whole.next.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, +as0: List<&2, Nat>, +ctx: Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds), +ca: Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), +ca2: Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), +kp: Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k), +nw: La.News(as0, d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c))), +nx: Bl.Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, d, j, o2, vs, k), +nr: Tu.Near.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k), h: Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, bs, z2, u, hs), Fd.Ordered(Some{as0}, I.Env.n(Bg.Env(l, g, x, e, ds)), hs))))))) -> Gc.Alt(Arrives(q, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, n, as, d, vs, k), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))):
  match h:
    case Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+st, +or}}}}}:
      call.by(land, forks, flat, cut, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, d, j, o2, vs, k, i, as0, bs, z2, u, hs, ctx, ca, ca2, kp, nw, clear(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(d)(j)(o2)(vs)(k)(i)(bs)(z2)(u)(hs)(ctx)(ca)(ca2)(st), whole(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(d)(j)(o2)(vs)(k)(i)(bs)(z2)(u)(hs)(ctx)(ca)(ca2)(nx)(nr)(kp)(st), or, st, zero.or(l))

def end.at(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +a: Wk.Aim, +r: Nt.Res, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +qu: Qt.Quits(g, l, z2, u, r), +cl: Tu.Clear(bs, None{}, g, z, v), +wo: Hp.Ex(Nat, i => Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs)), st: Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs)) -> Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, Some{r}):
  match st:
    case Tuple{Tuple{+al, Tuple{+le, +tr}}, Tuple{_, Tuple{_, Tuple{+sy, _}}}}:
      (bs, (z2, (u, (hs, ((al, (le, Unit{})), (tr, (qu, ((cl, wo), sy))))))))

def end.cut(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +a: Wk.Aim, +r: Nt.Res, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +qu: Qt.Quits(g, l, z2, u, r), +cl: Tu.Clear(bs, None{}, g, z, v), +wo: Hp.Ex(Nat, i => Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs)), +st: Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs), +l1: Gc.Lt(0n, l), h: Gc.Alt(Held(bs, N.Prog.two(g), z, v), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))) -> Gc.Alt(Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, Some{r}), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))):
  match h:
    case Inl{_}:
      Inl{end.at(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, r, bs, z2, u, hs, qu, cl, wo, st)}
    case Inr{+h}:
      Inr{(l1, h)}

def end.by(cut: Cut.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +a: Wk.Aim, +r: Nt.Res, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +ctx: Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds), +qu: Qt.Quits(g, l, z2, u, r), +cl: Tu.Clear(bs, None{}, g, z, v), +wo: Hp.Ex(Nat, i => Tu.Whole(g, x, l, c, z, v, cs, s, p, zs, i, o, bs)), +st: Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs), h: Gc.Alt({l == 0n : Nat}, Gc.Lt(0n, l))) -> Gc.Alt(Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, Some{r}), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))):
  match wo h:
    case Tuple{+i, +wi} Inl{_}:
      Inl{end.at(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, r, bs, z2, u, hs, qu, cl, (i, wi), st)}
    case Tuple{+i, +wi} Inr{+l1}:
      end.cut(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, r, bs, z2, u, hs, qu, cl, (i, wi), st, l1, cut(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(a)(bs)(z2)(u)(hs)(None{})(i)(ctx)(l1)(cl)(wi)(st))

def end.way(cut: Cut.law(), cend: Clear.end.law(), wend: Whole.end.law(), quit: Quit.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +a: Wk.Aim, +r: Nt.Res, +ctx: Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds), +ie: Qt.Is.end(r, 0n), +ea: End.aim(a, r), +ne: Bl.Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r), +nr: Tu.Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r), +ke: Tu.Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r), h: Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Steps(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, bs, z2, u, hs), Fd.Ordered(None{}, I.Env.n(Bg.Env(l, g, x, e, ds)), hs))))))) -> Gc.Alt(Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, Some{r}), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))):
  match h:
    case Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+st, _}}}}}:
      end.by(cut, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, r, bs, z2, u, hs, ctx, quit(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(a)(r)(bs)(z2)(u)(hs)(ctx)(ea)(ie)(st), cend(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(a)(r)(bs)(z2)(u)(hs)(ctx)(ea)(st), wend(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(a)(r)(bs)(z2)(u)(hs)(ctx)(ea)(ne)(nr)(ke)(st), st, zero.or(l))

def calls.fn(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +zs: Gc.Tree, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, +n: Nat, +o: Ss.Go, +ws: Bl.Words(), ca: Bl.Calls.at(x, p, h, zs, d, j, o2, vs, k, i, n, o, ws)) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>}:
  (_, ((+e, _), _)) = ca
  e

def call.aim(land: Land.law(), forks: Forks.law(), clear: Clear.next.law(), whole: Whole.next.law(), cut: Cut.law(), flat: Flat.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +c0: Nt.Ins, +d: Ss.Call, +j: Nat, +o2: Ss.Go, +vs: Bl.Words(), +k: Ss.Here, +i: Nat, +ctx: Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fine: Nd.Fix.fine(x), +lanes: Bl.Fix.lanes(x), aims: Ot.Aims.all(l, False{}, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, c0, z, v, n, q, Walks(q, Bg.Env(l, g, x, e, ds)), ps, as, zh, vh, oks), +ca: Bl.Calls.at(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), +ca2: Bl.Calls.at(x, Shown(p, cs), Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws), +nx: Bl.Next.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, d, j, o2, vs, k), +nr: Tu.Near.call(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k), +kp: Tu.Goes.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, j, o2, vs, k), h: Hp.Ex(List<&2, Nat>, as0 => Gc.And(Fd.Asked(Some{as0}, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, Ps.Stop{n, Ss.Call.fn(c), ws, I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks)}, I.Env.fs(Bg.Env(l, g, x, e, ds))), La.News(as0, d, Bl.Here.mem(k), N.Call.word(d, vs), Bl.Len(Bl.Call.below(c)))))) -> Gc.Alt(Arrives(q, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, n, as, d, vs, k), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))):
  match h:
    case Tuple{+as0, Tuple{+ask, +nw}}:
      +ed = {calls.fn(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), zs, d, j, o2, vs, k, i, n, o, ws, ca) : {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>}}
      call.way(land, forks, flat, cut, clear, whole, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, d, j, o2, vs, k, i, as0, ctx, ca, ca2, kp, nw, nx, nr, way(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}}, Some{as0}, zh, vh, et, ef, aims(Wk.Aim.stop{Ps.Stop{j, Ss.Call.fn(d), vs, Bl.Lane.state(p, k)}})(Wy.Want{Some{N.Fns(Ss.Fix.bs(x))}, False{}})(Some{as0})(ask)(alone.call(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, d, j, o2, vs, k, mo, es, ef, su, fine, lanes, ed, apart(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(ctx), nr))(to.call(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, c0, d, j, o2, vs, k, mo, es, ef, su, Unit{}, cd, ed, kp))))

def end.aim(cut: Cut.law(), cend: Clear.end.law(), wend: Whole.end.law(), quit: Quit.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +c0: Nt.Ins, +r: Nt.Res, +ctx: Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fine: Nd.Fix.fine(x), +lanes: Bl.Fix.lanes(x), aims: Ot.Aims.all(l, False{}, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, c0, z, v, n, q, Walks(q, Bg.Env(l, g, x, e, ds)), ps, as, zh, vh, oks), +ie: Qt.Is.end(r, 0n), +ne: Bl.Next.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r), +nr: Tu.Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r), +ke: Tu.Ends.kept(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, r), h: Gc.And(Hp.Ex(Wk.Aim, a => Gc.And(End.aim(a, r), {Wy.Aim.goal(a) == Bl.Last.is(r) : Nt.Res})), {Wi.Wrong(r) == False{} : Bool})) -> Gc.Alt(Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, Some{r}), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))):
  match h:
    case Tuple{Tuple{+a, Tuple{+ea, +eg}}, +nw}:
      end.way(cut, cend, wend, quit, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, r, ctx, ie, ea, ne, nr, ke, way(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, None{}, zh, vh, et, ef, aims(a)(Wy.Want{Some{N.Fns(Ss.Fix.bs(x))}, False{}})(None{})(Unit{})(alone.end(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, r, mo, es, ef, su, fine, lanes, eg, nw, apart(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(ctx), nr))(to.end(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, c0, a, r, mo, es, ef, su, cd, ea, nw, ke))))

# one question
def answer(frames: Frames.law(), land: Land.law(), forks: Forks.law(), clear: Clear.next.law(), cend: Clear.end.law(), whole: Whole.next.law(), wend: Whole.end.law(), quit: Quit.law(), cut: Cut.law(), flat: Flat.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +c0: Nt.Ins, +ctx: Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fine: Nd.Fix.fine(x), +lanes: Bl.Fix.lanes(x), aims: Ot.Aims.all(l, False{}, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, c0, z, v, n, q, Walks(q, Bg.Env(l, g, x, e, ds)), ps, as, zh, vh, oks), t: Ask, h: Asks(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t)) -> Gives(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t):
  match t h:
    case Ask.call{+d, +j, +o2, +vs, +k, +i} Tuple{_, Tuple{Tuple{+ca, +ca2}, Tuple{+nx, Tuple{+nr, +kp}}}}:
      call.aim(land, forks, clear, whole, cut, flat, apart, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, zh, vh, c0, d, j, o2, vs, k, i, ctx, et, mo, es, ef, su, cd, fine, lanes, aims, ca, ca2, nx, nr, kp, frames(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(d)(j)(o2)(vs)(k)(i)(ctx)(ca)(ca2)(nx))
    case Ask.end{+r} Tuple{_, Tuple{+ne, Tuple{+nr, Tuple{+ke, +ie}}}}:
      end.aim(cut, cend, wend, quit, apart, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, zh, vh, c0, r, ctx, et, mo, es, ef, su, cd, fine, lanes, aims, ie, ne, nr, ke, aim.of(r, ie))

def no.code(-X: Data, +x: Ss.Fix, +c: Ss.Call, +ws: Bl.Words(), +o: Ss.Go, +f: Nt.Fn, +c1: Nt.Ins, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +no: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == None{} : Maybe<&2, Nt.Ins>}, e1: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, cf: Tu.Code.is(x, f, ws, c1)) -> X:
  K.none.some(Nt.Ins, X, c1, Equal.trans(Maybe<&2, Nt.Ins>, None{}, Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)), Some{c1}, Equal.sym(Maybe<&2, Nt.Ins>, Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)), None{}, no),
    (%named(f, Ss.Call.fn(c), o, e1, su) : {Wk.Code(_, ws, Wy.New(x)) == Some{c1} : Maybe<&2, Nt.Ins>}; Br.code(x, mo, f, ws, c1, cf))))

def silent(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +no: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == None{} : Maybe<&2, Nt.Ins>}, t: Ask, h: Asks(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t)) -> Gives(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, t):
  match t h:
    case Ask.call{+d, +j, +o2, +vs, +k, +i} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+f, Tuple{+c1, Tuple{_, Tuple{Tuple{+e1, _}, Tuple{+cf, _}}}}}}}}}:
      no.code(Gc.Alt(Arrives(q, ps, g, x, l, z, v, cs, s, p, zs, i, c, o, n, as, d, vs, k), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))), x, c, ws, o, f, c1, mo, su, no, e1, cf)
    case Ask.end{+r} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+f, Tuple{+c1, Tuple{+e1, Tuple{+cf, _}}}}, _}}}}:
      no.code(Gc.Alt(Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, Some{r}), Gc.And(Gc.Lt(0n, l), Ends(q, ps, g, x, l, c, z, v, cs, s, p, zs, o, n, as, None{}))), x, c, ws, o, f, c1, mo, su, no, e1, cf)

def ctx.of(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), +mr: More(q, ps, g, x, l, c, v, cs, p, zs), +ok: Bg.Env.ok(l, Bg.Env(l, g, x, e, ds)), +bg: Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, z, v)) -> Ctx(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds):
  (+a1, _) = gi
  (mr, (a1, (ok, bg)))

def answers(frames: Frames.law(), land: Land.law(), forks: Forks.law(), clear: Clear.next.law(), cend: Clear.end.law(), whole: Whole.next.law(), wend: Whole.end.law(), quit: Quit.law(), cut: Cut.law(), flat: Flat.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +c0: Nt.Ins, +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), +mr: More(q, ps, g, x, l, c, v, cs, p, zs), +ok: Bg.Env.ok(l, Bg.Env(l, g, x, e, ds)), +bg: Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, z, v), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +en: Tu.Engine.is(l, p, v, e), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fine: Nd.Fix.fine(x), +lanes: Bl.Fix.lanes(x), h: Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), ws, c0, z, v, n, q, as, oks) & Ot.Aims.all(l, False{}, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, c0, z, v, n, q, Walks(q, Bg.Env(l, g, x, e, ds)), ps, as, zh, vh, oks)>) -> Turned(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as):
  match h:
    case Tuple{+oks, Tuple{_, aims}}:
      (oks, +t => h2 => answer(frames, land, forks, clear, cend, whole, wend, quit, cut, flat, apart, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, zh, vh, c0, ctx.of(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, zh, vh, hh, gi, mr, ok, bg), et, mo, En.state(l, g, x, v, e, ds, p, s, S.Cells.mem(cs), oks, en), ef, su, cd, fine, lanes, aims, t, h2))

def asked(order: Ot.Ways.order.law(), frames: Frames.law(), land: Land.law(), forks: Forks.law(), clear: Clear.next.law(), cend: Clear.end.law(), whole: Whole.next.law(), wend: Whole.end.law(), quit: Quit.law(), cut: Cut.law(), flat: Flat.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +c0: Nt.Ins, +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), +mr: More(q, ps, g, x, l, c, v, cs, p, zs), +ok: Bg.Env.ok(l, Bg.Env(l, g, x, e, ds)), +bg: Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, z, v), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +en: Tu.Engine.is(l, p, v, e), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fine: Nd.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +ru: Iq.Runs(Wy.New(x)), +mk: Tu.Marked(q), +sh: {Sy.Shut(ps, q) == True{} : Bool}, +tr: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +ho: Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), fa: Hm.Follows.any(Walks(q, Bg.Env(l, g, x, e, ds)), q, Bg.Env(l, g, x, e, ds))) -> Turned(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as):
  match ok:
    case Tuple{+o1, Tuple{+o3, Tuple{+o4, +o5}}}:
      answers(frames, land, forks, clear, cend, whole, wend, quit, cut, flat, apart, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, ds, zh, vh, hh, c0, gi, mr, (o1, (o3, (o4, o5))), bg, et, mo, ef, en, su, cd, fine, lanes,
        order(l)(False{})(Bg.Env(l, g, x, e, ds))(Bg.State(p, s, S.Cells.mem(cs), e))(Ss.Call.fn(c))(ws)(c0)(z)(v)(n)(q)(Walks(q, Bg.Env(l, g, x, e, ds)))(ps)(as)(zh)(vh)(hh)(o1)(o3)(o4)(o5)(mk)((%Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : Iq.Runs(_); ru))((%Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : {Wk.Code(Ss.Call.fn(c), ws, _) == Some{c0} : Maybe<&2, Nt.Ins>}; cd))(bg)((%Equal.sym(Nat, En.Two(l, g, x, e, ds), N.Prog.two(g), et) : Tr.Track(as, _, z, v, zh, vh, hh); tr))((%Equal.sym(Nat, En.Two(l, g, x, e, ds), N.Prog.two(g), et) : Sy.Hosted(as, False{}, l, _, z, v); ho))(sh)(fa))

def by.code(follows: Hm.Follows.law(), laid: Laid.law(), order: Ot.Ways.order.law(), frames: Frames.law(), land: Land.law(), forks: Forks.law(), clear: Clear.next.law(), cend: Clear.end.law(), whole: Whole.next.law(), wend: Whole.end.law(), quit: Quit.law(), cut: Cut.law(), flat: Flat.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +mc: Maybe<&2, Nt.Ins>, +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), +mr: More(q, ps, g, x, l, c, v, cs, p, zs), +ok: Bg.Env.ok(l, Bg.Env(l, g, x, e, ds)), +bg: Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(c), ws, z, v), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +en: Tu.Engine.is(l, p, v, e), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +fine: Nd.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +ru: Iq.Runs(Wy.New(x)), +mk: Tu.Marked(q), +sh: {Sy.Shut(ps, q) == True{} : Bool}, +tr: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +ho: Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), +hh4: {Md.Has.host(I.Env.most(Bg.Env(l, g, x, e, ds))) == Lr.Nums.has_host(I.Env.n(Bg.Env(l, g, x, e, ds))) : Bool}, cd: {Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)) == mc : Maybe<&2, Nt.Ins>}) -> Turned(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as):
  match mc cd:
    case None{} +cd:
      (Nil{}, +t => h2 => silent(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, Nil{}, mo, su, cd, t, h2))
    case Some{+c0} +cd:
      asked(order, frames, land, forks, clear, cend, whole, wend, quit, cut, flat, apart, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, ds, zh, vh, hh, c0, gi, mr, ok, bg, et, mo, ef, en, su, cd, fine, lanes, ru, mk, sh, tr, ho, follows(Bg.Env(l, g, x, e, ds))(q)(False{})(None{})(Starts.all(Bg.Env(l, g, x, e, ds)))(False{})(hh4)(mk)((%Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : Iq.Runs(_); ru))(laid(q)(ps)(g)(x)(l)(c)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(Nil{})(ds)(ctx.of(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, Nil{}, ds, zh, vh, hh, gi, mr, ok, bg))))

def begun(follows: Hm.Follows.law(), laid: Laid.law(), order: Ot.Ways.order.law(), frames: Frames.law(), land: Land.law(), forks: Forks.law(), clear: Clear.next.law(), cend: Clear.end.law(), whole: Whole.next.law(), wend: Whole.end.law(), quit: Quit.law(), cut: Cut.law(), flat: Flat.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), +mr: More(q, ps, g, x, l, c, v, cs, p, zs), h: Bg.Begin(l, g, x, Ss.Call.fn(c), z, v, S.Cells.mem(cs), s, p, e, ws)) -> Turned(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as):
  match gi mr h:
    case Tuple{Tuple{Tuple{+w0, Tuple{+bl, Tuple{Tuple{+ca, +wa}, Tuple{+wi, Tuple{+ti, Tuple{+al, Tuple{Tuple{+su, +sg}, Tuple{+ph, Tuple{+en, +ft}}}}}}}}}, +a2}, Tuple{+tr, +ho}} Tuple{Tuple{+fine, +lanes}, Tuple{Tuple{+mk, +sh}, +m3}} Tuple{+ds, Tuple{Tuple{+o1, Tuple{+o3, Tuple{+o4, +o5}}}, Tuple{+b1, Tuple{+b2, Tuple{Tuple{+pe, +b3}, +b4}}}}}:
      +on = {En.once(l, g, x, e, ds, v, pe) : Br.Once(x)}
      by.code(follows, laid, order, frames, land, forks, clear, cend, whole, wend, quit, cut, flat, apart, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, ds, zh, vh, hh, Wk.Code(Ss.Call.fn(c), ws, Wy.New(x)), (((w0, (bl, ((ca, wa), (wi, (ti, (al, ((su, sg), (ph, (en, ft))))))))), a2), (tr, ho)), ((fine, lanes), ((mk, sh), m3)), (o1, (o3, (o4, o5))), (b1, (b2, ((pe, b3), b4))), En.two(l, g, x, e, ds, v, ph), Br.more(x, on), En.funs(l, g, x, e, ds), en, su, fine, lanes, Br.runs(x, on), mk, sh, tr, ho, o4, {==})

def started(follows: Hm.Follows.law(), laid: Laid.law(), order: Ot.Ways.order.law(), frames: Frames.law(), land: Land.law(), forks: Forks.law(), clear: Clear.next.law(), cend: Clear.end.law(), whole: Whole.next.law(), wend: Whole.end.law(), quit: Quit.law(), cut: Cut.law(), flat: Flat.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +gi: Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), +mr: More(q, ps, g, x, l, c, v, cs, p, zs)) -> Turned(q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as):
  match gi mr:
    case Tuple{Tuple{+st, Tuple{+fr, +wh}}, +th} Tuple{Tuple{+fine, +lanes}, Tuple{+m3, Tuple{+m4, Tuple{+m5, +m6}}}}:
      begun(follows, laid, order, frames, land, forks, clear, cend, whole, wend, quit, cut, flat, apart, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, zh, vh, hh, ((st, (fr, wh)), th), ((fine, lanes), (m3, (m4, (m5, m6)))), Bg.start(l, g, x, c, z, v, cs, s, p, e, zs, ws, o, fine, lanes, st, fr))

# Turns.law from the premises
def turns(follows: Hm.Follows.law(), laid: Laid.law(), order: Ot.Ways.order.law(), frames: Frames.law(), land: Land.law(), forks: Forks.law(), clear: Clear.next.law(), cend: Clear.end.law(), whole: Whole.next.law(), wend: Whole.end.law(), quit: Quit.law(), cut: Cut.law(), flat: Flat.law(), apart: Apart.law()) -> Turns.new.law():
  +q => +ps => +g => +x => +l => +c => +z => +v => +cs => +s => +p => +e => +zs => +ws => +o => +n => +as => +zh => +vh => +hh => h => h2 =>
    started(follows, laid, order, frames, land, forks, clear, cend, whole, wend, quit, cut, flat, apart, q, ps, g, x, l, c, z, v, cs, s, p, e, zs, ws, o, n, as, zh, vh, hh, h2, h)
