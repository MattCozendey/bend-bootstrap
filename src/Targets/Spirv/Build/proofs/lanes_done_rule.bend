# The last call of a turn, for each rule
# =====================================
#
# ONE LAW in place of Done.law of ./lanes_road_law.bend and Done.behind.law of ./lanes_behind_road.bend: their texts are the same but for the rule. LEMMA any: for each rule q that the run of Rt.done keeps (Runs: it ends with a return, and it comes to no function of the program), the machine
# comes to this end, and its turns keep q. LEMMAs done and behind: both laws, from the same premises. What is not shown yet is a named premise (a def that ends in .law). Made from ./lanes_turns_whole.bend, whose way it has

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Machine/proofs/host/model.bend as Md
import ../../Model/shared/memory.bend as Mm
import ./alone_more.bend as Mr
import ./lane_named.bend as Nm
import ./lanes_behind_road.bend as Br9
import ./lanes_block.bend as Bl
import ./lanes_framed.bend as Fd
import ./lanes_hops_more.bend as Hm
import ./lanes_kept_behind.bend as Kb
import ./lanes_kept_rule.bend as Kr
import ./lanes_meets.bend as Mt
import ./lanes_now.bend as N
import ./lanes_quits.bend as Qt
import ./lanes_road.bend as Rl
import ./lanes_road_law.bend as Rw
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_turns.bend as Tu
import ./lanes_turns_begin.bend as Bg
import ./lanes_turns_bridge.bend as Br
import ./lanes_turns_env.bend as En
import ./lanes_turns_order.bend as Ot
import ./lanes_turns_whole.bend as Tw
import ./lanes_ways.bend as Wy

# The law
# -------

# the steps of Native that are enough
def Steps(+x: Ss.Fix) -> Nat:
  Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))

# the run of Rt.done with the value b, as o with the words ws in the heap h, returns. It keeps the rule q, and it comes to no function that a call of Flow goes to
def Runs(+q: Ck.Rule, +x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Bl.Words()) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Nt.State, t => Gc.And(Tu.Near.end(x, p, h, n, o, ws, Nt.Res.ret{w, t}), Tu.Ends.kept(q, x, p, h, n, o, ws, Nt.Res.ret{w, t}))))

# LAW: a rule with marks that the run keeps, whatever the engine answers
def Done.any.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool} ->
    Tu.Marked(q) -> {Sy.Shut(ps, q) == True{} : Bool} -> (@+oks: List<&2, Bool> -> Runs(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), Steps(x), o, ws)) -> Tu.Given(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) -> Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as)

# The premises
# ------------

# all that is known at the call done. ds: the places of the program in the model of the link
def Ctx(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +ds: List<&2, Nat>) -> Data:
  Gc.And(Gc.And(Gc.And(Nm.Fix.fine(x), Bl.Fix.lanes(x)), Gc.And(Gc.And(Bl.Where.fine(p, zs), {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool}), Gc.And(Tu.Marked(q), {Sy.Shut(ps, q) == True{} : Bool}))),
    Gc.And(Gc.And(Tu.Stands(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o), Gc.And(Tu.Fresh(g, Ss.Call.done{b}, v), Sy.Watch.holds(zs, S.Cells.mem(cs), S.Space.lay(s), Sy.Cells.shown(cs), S.Space.watch(s, 0n)))),
      Gc.And(Bg.Env.ok(l, Bg.Env(l, g, x, e, ds)), Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, z, v))))

# OTHER (the linker): as Laid.law of ./lanes_turns_whole.bend, at the call done
def Laid.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds) -> Hm.Apart(Bg.Env(l, g, x, e, ds), Tw.Starts.all(Bg.Env(l, g, x, e, ds)))

# OTHER (X2): as Apart.law there
def Apart.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds) -> Gc.And({Wy.Known(N.Fns(Ss.Fix.bs(x)), I.Env.fs(Bg.Env(l, g, x, e, ds))) == True{} : Bool}, {Wy.Apart(I.Env.fs(Bg.Env(l, g, x, e, ds)), I.Env.n(Bg.Env(l, g, x, e, ds)), N.Fns(Ss.Fix.bs(x))) == True{} : Bool})

# MINE: what each turn is. As Clear.end.law there
def Clear.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+w: Nt.Wd -> @+t: Nt.State -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds) -> Tw.Steps(q, ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.last{w, t}, bs, z2, u, hs) -> Tu.Clear(bs, None{}, g, z, v)

# MINE: no turn is a return from a collection, since Rt.done makes none
def Never.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+w: Nt.Wd -> @+t: Nt.State -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds) -> Tu.Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, Nt.Res.ret{w, t}) -> Tw.Steps(q, ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.last{w, t}, bs, z2, u, hs) -> Tu.Never(bs, N.Prog.two(g), z, v)

# MINE: the machine at the return
def Quit.law() -> Type:
  @+q: Ck.Rule -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+as: Tr.Acts() -> @+oks: List<&2, Bool> -> @+ds: List<&2, Nat> -> @+w: Nt.Wd -> @+t: Nt.State -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds) -> Tw.Steps(q, ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.last{w, t}, bs, z2, u, hs) -> Qt.Quits(g, l, z2, u, Nt.Res.ret{w, t})

# MINE: the run of Rt.done in Native keeps the rule of the lane, and the one that leaves the watched words too
def Native.law() -> Type:
  @+n9: Nat -> @+x: Ss.Fix -> @+p: Bl.Where -> @+h: Ss.Here -> @+zs: Gc.Tree -> @+b: Fl.Val -> @+ws: Bl.Words() -> @+o: Ss.Go -> Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool} ->
    Bl.Lane.tight(x, p, h, zs) -> Bl.Lane.all(p, h, Ss.Call.trees(Ss.Call.done{b}), ws) -> {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{b})} : Maybe<&2, Nt.Fn>} -> {Ss.Go.suits(o, Ss.Call.done{b}) == True{} : Bool} ->
      Gc.And(Runs(Kr.Rule(n9, x, p), x, p, h, Steps(x), o, ws), Runs(Kb.Rule(n9, x, p), x, p, h, Steps(x), o, ws))

# The proof
# ---------

def ended(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +w: Nt.Wd, +t: Nt.State, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +en: {n == Steps(x) : Nat}, +qu: Qt.Quits(g, l, z2, u, Nt.Res.ret{w, t}), +cl: Tu.Clear(bs, None{}, g, z, v), +ne: Tu.Never(bs, N.Prog.two(g), z, v), st: Tw.Steps(q, ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.last{w, t}, bs, z2, u, hs)) -> Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match st:
    case Tuple{Tuple{+al, Tuple{+le, +tr}}, Tuple{_, Tuple{_, Tuple{Tuple{+sy, _}, _}}}}:
      (bs, (z2, (u, (hs, (Some{Nt.Res.ret{w, t}}, ((al, ((%en : Gc.Le(Wy.Turns(bs), Wy.Bound(x, _)); le), Unit{})), (tr, (qu, ((cl, ((p, (Gc.Tree.count(zs), (o, Inl{(K.le.refl(Gc.Tree.count(zs)), ne)}))), Unit{})), sy)))))))))

def by.way(clear: Clear.law(), never: Never.law(), quit: Quit.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +w: Nt.Wd, +t: Nt.State, +en: {n == Steps(x) : Nat}, +ctx: Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds), +ne: Tu.Near.end(x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws, Nt.Res.ret{w, t}),
  h: Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Tw.Steps(q, ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, Wk.Aim.last{w, t}, bs, z2, u, hs), Fd.Ordered(None{}, I.Env.n(Bg.Env(l, g, x, e, ds)), hs))))))) -> Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+st, _}}}}}:
      ended(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, w, t, bs, z2, u, hs, en, quit(q)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(w)(t)(bs)(z2)(u)(hs)(ctx)(st), clear(q)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(w)(t)(bs)(z2)(u)(hs)(ctx)(st), never(q)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(w)(t)(bs)(z2)(u)(hs)(ctx)(ne)(st), st)

def by.run(clear: Clear.law(), never: Never.law(), quit: Quit.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +oks: List<&2, Bool>, +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +c0: Nt.Ins, +ctx: Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +en: Tu.Engine.is(l, p, v, e), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{b})} : Maybe<&2, Nt.Fn>}, +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +cd: {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +eq: {n == Steps(x) : Nat}, aims: Ot.Aims.all(l, False{}, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, c0, z, v, n, q, Tw.Walks(q, Bg.Env(l, g, x, e, ds)), ps, as, zh, vh, oks), h: Runs(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws)) -> Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+w, Tuple{+t, Tuple{+ne, +ke}}}:
      +a = {Wk.Aim.last{w, t} : Wk.Aim}
      +r = {Nt.Res.ret{w, t} : Nt.Res}
      by.way(clear, never, quit, q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, w, t, eq, ctx, ne, Tw.way(q, ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, None{}, zh, vh, et, ef, aims(a)(Wy.Want{Some{N.Fns(Ss.Fix.bs(x))}, False{}})(None{})(Unit{})(Tw.alone.end(q, ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, a, r, mo, es, ef, su, fine, lanes, {==}, {==}, apart(q)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(oks)(ds)(ctx), ne))(Tw.to.end(q, ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, c0, a, r, mo, es, ef, su, cd, {==}, {==}, ke))({==})))

def answers(clear: Clear.law(), never: Never.law(), quit: Quit.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +c0: Nt.Ins, +ctx: Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +en: Tu.Engine.is(l, p, v, e), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{b})} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +eq: {n == Steps(x) : Nat}, runs: @+oks: List<&2, Bool> -> Runs(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws),
  h: Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), ws, c0, z, v, n, q, as, oks) & Ot.Aims.all(l, False{}, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, c0, z, v, n, q, Tw.Walks(q, Bg.Env(l, g, x, e, ds)), ps, as, zh, vh, oks)>) -> Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+oks, Tuple{_, aims}}:
      by.run(clear, never, quit, apart, q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, n, as, oks, ds, zh, vh, c0, ctx, et, mo, ef, en, su, En.state(l, g, x, v, e, ds, p, s, S.Cells.mem(cs), oks, en), cd, fine, lanes, eq, aims, runs(oks))

def asked(order: Ot.Ways.order.law(), clear: Clear.law(), never: Never.law(), quit: Quit.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +c0: Nt.Ins, +ctx: Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +en: Tu.Engine.is(l, p, v, e), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{b})} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +eq: {n == Steps(x) : Nat}, runs: @+oks: List<&2, Bool> -> Runs(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws),
  ok: Bg.Env.ok(l, Bg.Env(l, g, x, e, ds)), +bg: Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, z, v), +ru: Iq.Runs(Wy.New(x)), +mk: Tu.Marked(q), +sh: {Sy.Shut(ps, q) == True{} : Bool}, +tr: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +ho: Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), fa: Hm.Follows.any(Tw.Walks(q, Bg.Env(l, g, x, e, ds)), q, Bg.Env(l, g, x, e, ds))) -> Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match ok:
    case Tuple{+o1, Tuple{+o3, Tuple{+o4, +o5}}}:
      answers(clear, never, quit, apart, q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, n, as, ds, zh, vh, c0, ctx, et, mo, ef, en, su, cd, fine, lanes, eq, runs,
        order(l)(False{})(Bg.Env(l, g, x, e, ds))(Bg.State(p, s, S.Cells.mem(cs), e))(Ss.Call.fn(Ss.Call.done{b}))(ws)(c0)(z)(v)(n)(q)(Tw.Walks(q, Bg.Env(l, g, x, e, ds)))(ps)(as)(zh)(vh)(hh)(o1)(o3)(o4)(o5)(mk)((%Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : Iq.Runs(_); ru))((%Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, _) == Some{c0} : Maybe<&2, Nt.Ins>}; cd))(bg)((%Equal.sym(Nat, En.Two(l, g, x, e, ds), N.Prog.two(g), et) : Tr.Track(as, _, z, v, zh, vh, hh); tr))((%Equal.sym(Nat, En.Two(l, g, x, e, ds), N.Prog.two(g), et) : Sy.Hosted(as, False{}, l, _, z, v); ho))(sh)(fa)({==}))

def silent(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{b})} : Maybe<&2, Nt.Fn>}, +no: {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, Wy.New(x)) == None{} : Maybe<&2, Nt.Ins>}, h: Runs(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, Nil{})), n, o, ws)) -> Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+f, Tuple{+c1, Tuple{+e1, Tuple{+cf, _}}}}}}}:
      Tw.no.code(Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as), x, Ss.Call.done{b}, ws, o, f, c1, mo, su, no, e1, cf)

def by.code(follows: Hm.Follows.law(), laid: Laid.law(), order: Ot.Ways.order.law(), clear: Clear.law(), never: Never.law(), quit: Quit.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +ds: List<&2, Nat>, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +mc: Maybe<&2, Nt.Ins>, +ctx: Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +en: Tu.Engine.is(l, p, v, e), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{b})} : Maybe<&2, Nt.Fn>}, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +eq: {n == Steps(x) : Nat}, runs: @+oks: List<&2, Bool> -> Runs(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws),
  +ok: Bg.Env.ok(l, Bg.Env(l, g, x, e, ds)), +bg: Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, z, v), +ru: Iq.Runs(Wy.New(x)), +mk: Tu.Marked(q), +sh: {Sy.Shut(ps, q) == True{} : Bool}, +tr: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +ho: Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), +hh4: {Md.Has.host(I.Env.most(Bg.Env(l, g, x, e, ds))) == Lr.Nums.has_host(I.Env.n(Bg.Env(l, g, x, e, ds))) : Bool}, cd: {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, Wy.New(x)) == mc : Maybe<&2, Nt.Ins>}) -> Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match mc cd:
    case None{} +cd:
      silent(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, n, as, mo, su, cd, runs(Nil{}))
    case Some{+c0} +cd:
      asked(order, clear, never, quit, apart, q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, n, as, ds, zh, vh, hh, c0, ctx, et, mo, ef, en, su, cd, fine, lanes, eq, runs, ok, bg, ru, mk, sh, tr, ho, follows(Bg.Env(l, g, x, e, ds))(q)(False{})(None{})(Tw.Starts.all(Bg.Env(l, g, x, e, ds)))(False{})(hh4)(mk)((%Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : Iq.Runs(_); ru))(laid(q)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(n)(as)(Nil{})(ds)(ctx))({==}))

def ctx.of(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +ds: List<&2, Nat>, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +good: {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool}, +mk: Tu.Marked(q), +sh: {Sy.Shut(ps, q) == True{} : Bool},
  +st: Gc.And(Tu.Stands(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o), Gc.And(Tu.Fresh(g, Ss.Call.done{b}, v), Sy.Watch.holds(zs, S.Cells.mem(cs), S.Space.lay(s), Sy.Cells.shown(cs), S.Space.watch(s, 0n)))), +ok: Bg.Env.ok(l, Bg.Env(l, g, x, e, ds)), +bg: Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, z, v)) -> Ctx(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, ds):
  (((fine, lanes), ((wf, good), (mk, sh))), (st, (ok, bg)))

def begun(follows: Hm.Follows.law(), laid: Laid.law(), order: Ot.Ways.order.law(), clear: Clear.law(), never: Never.law(), quit: Quit.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +good: {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool}, +mk: Tu.Marked(q), +sh: {Sy.Shut(ps, q) == True{} : Bool}, +eq: {n == Steps(x) : Nat}, runs: @+oks: List<&2, Bool> -> Runs(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws),
  gi: Tu.Given(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), h: Bg.Begin(l, g, x, Ss.Call.fn(Ss.Call.done{b}), z, v, S.Cells.mem(cs), s, p, e, ws)) -> Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match gi h:
    case Tuple{Tuple{Tuple{+w0, Tuple{+bl, Tuple{Tuple{+ca, +wa}, Tuple{+wi, Tuple{+ti, Tuple{+al, Tuple{Tuple{+su, +sg}, Tuple{+ph, Tuple{+en, +ft}}}}}}}}}, +a2}, Tuple{+tr, +ho}} Tuple{+ds, Tuple{Tuple{+o1, Tuple{+o3, Tuple{+o4, +o5}}}, Tuple{+b1, Tuple{+b2, Tuple{Tuple{+pe, +b3}, +b4}}}}}:
      +on = {En.once(l, g, x, e, ds, v, pe) : Br.Once(x)}
      by.code(follows, laid, order, clear, never, quit, apart, q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, n, as, ds, zh, vh, hh, Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, Wy.New(x)), ctx.of(q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, n, as, ds, fine, lanes, wf, good, mk, sh, ((w0, (bl, ((ca, wa), (wi, (ti, (al, ((su, sg), (ph, (en, ft))))))))), a2), (o1, (o3, (o4, o5))), (b1, (b2, ((pe, b3), b4)))), En.two(l, g, x, e, ds, v, ph), Br.more(x, on), En.funs(l, g, x, e, ds), en, su, fine, lanes, eq, runs, (o1, (o3, (o4, o5))), (b1, (b2, ((pe, b3), b4))), Br.runs(x, on), mk, sh, tr, ho, o4, {==})

def started(follows: Hm.Follows.law(), laid: Laid.law(), order: Ot.Ways.order.law(), clear: Clear.law(), never: Never.law(), quit: Quit.law(), apart: Apart.law(), +q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +n: Nat, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +good: {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool}, +mk: Tu.Marked(q), +sh: {Sy.Shut(ps, q) == True{} : Bool}, +eq: {n == Steps(x) : Nat}, runs: @+oks: List<&2, Bool> -> Runs(q, x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), n, o, ws), gi: Tu.Given(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh)) -> Rl.End(q, ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match gi:
    case Tuple{Tuple{+st, Tuple{+fr, +wh}}, +th}:
      begun(follows, laid, order, clear, never, quit, apart, q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, n, as, zh, vh, hh, fine, lanes, wf, good, mk, sh, eq, runs, ((st, (fr, wh)), th), Bg.start(l, g, x, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, fine, lanes, st, fr))

# LEMMA any
def any(follows: Hm.Follows.law(), laid: Laid.law(), order: Ot.Ways.order.law(), clear: Clear.law(), never: Never.law(), quit: Quit.law(), apart: Apart.law()) -> Done.any.law():
  +q => +ps => +g => +x => +l => +b => +z => +v => +cs => +s => +p => +e => +zs => +ws => +o => +as => +zh => +vh => +hh => +fine => +lanes => +wf => +good => +mk => +sh => runs => gi =>
    started(follows, laid, order, clear, never, quit, apart, q, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, Steps(x), as, zh, vh, hh, fine, lanes, wf, good, mk, sh, {==}, runs, gi)

# the run of Native, whatever the engine answers
def native(native.law: Native.law(), +n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +oks: List<&2, Bool>, +fine: Nm.Fix.fine(x), +lanes: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +good: {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool},
  st: Tu.Stands(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o)) -> Gc.And(Runs(Kr.Rule(n9, x, p), x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), Steps(x), o, ws), Runs(Kb.Rule(n9, x, p), x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), Steps(x), o, ws)):
  match st:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ti, Tuple{+al, Tuple{Tuple{+su, +sg}, _}}}}}}}:
      native.law(n9)(x)(p)(Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)))(zs)(b)(ws)(o)(fine)(lanes)(wf)(good)(Rw.tight.with(x, p, s, S.Cells.mem(cs), e, oks, zs, lanes, ti))(Rw.all.with(p, s, S.Cells.mem(cs), e, oks, Ss.Call.trees(Ss.Call.done{b}), ws, al))(su)(sg)

def stands(-A: Data, -B: Data, -C: Data, h: Gc.And(Gc.And(A, B), C)) -> A:
  ((a, _), _) = h
  a

# LEMMA done
def done(follows: Hm.Follows.law(), laid: Laid.law(), order: Ot.Ways.order.law(), clear: Clear.law(), never: Never.law(), quit: Quit.law(), apart: Apart.law(), native.law: Native.law()) -> Rw.Done.law():
  +n9 => +ps => +g => +x => +l => +b => +z => +v => +cs => +s => +p => +e => +zs => +ws => +o => +as => +zh => +vh => +hh => +fine => +lanes => +wf => +good => +sh => +gi =>
    any(follows, laid, order, clear, never, quit, apart)(Kr.Rule(n9, x, p))(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fine)(lanes)(wf)(good)({==})(sh)(+oks => K.p2.fst(Runs(Kr.Rule(n9, x, p), x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), Steps(x), o, ws), Runs(Kb.Rule(n9, x, p), x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), Steps(x), o, ws), native(native.law, n9, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, oks, fine, lanes, wf, good, stands(Tu.Stands(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o), Gc.And(Tu.Fresh(g, Ss.Call.done{b}, v), Sy.Watch.holds(zs, S.Cells.mem(cs), S.Space.lay(s), Sy.Cells.shown(cs), S.Space.watch(s, 0n))), Gc.And(Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v)), gi))))(gi)

# LEMMA behind
def behind(follows: Hm.Follows.law(), laid: Laid.law(), order: Ot.Ways.order.law(), clear: Clear.law(), never: Never.law(), quit: Quit.law(), apart: Apart.law(), native.law: Native.law()) -> Br9.Done.behind.law():
  +n9 => +ps => +g => +x => +l => +b => +z => +v => +cs => +s => +p => +e => +zs => +ws => +o => +as => +zh => +vh => +hh => +fine => +lanes => +wf => +good => +sh => +gi =>
    any(follows, laid, order, clear, never, quit, apart)(Kb.Rule(n9, x, p))(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fine)(lanes)(wf)(good)({==})(sh)(+oks => K.p2.snd(Runs(Kr.Rule(n9, x, p), x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), Steps(x), o, ws), Runs(Kb.Rule(n9, x, p), x, p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks)), Steps(x), o, ws), native(native.law, n9, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, oks, fine, lanes, wf, good, stands(Tu.Stands(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o), Gc.And(Tu.Fresh(g, Ss.Call.done{b}, v), Sy.Watch.holds(zs, S.Cells.mem(cs), S.Space.lay(s), Sy.Cells.shown(cs), S.Space.watch(s, 0n))), Gc.And(Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v)), gi))))(gi)
