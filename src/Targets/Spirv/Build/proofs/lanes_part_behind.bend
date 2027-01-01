# The end of a turn for a lane that leaves the watched words, whole
# =================================================================
#
# LEMMA behind: Done.behind.law of ./lanes_behind_road.bend from Ways.order.law and the laws that are named here. Steps, its way and its aims are those of ./lanes_turns_whole.bend, which ends before the call done.
# Rt.done goes through Rt.output, and these call Rt.strict, Rt.byte and Rt.ensure: no collection, no function of the program. The bytes go behind the last cell of the old space, up to the end of the piece, so to no word that the rule forbids.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ./alone_more.bend as Mr
import ./lane_named.bend as Nm
import ./lanes_behind_road.bend as Bh
import ./lanes_block.bend as Bl
import ./lanes_hops_more.bend as Hm
import ./lanes_kept_behind.bend as Kb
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
import ./lanes_framed.bend as Fd
import ./lanes_turns_whole.bend as Wh
import ./lanes_ways.bend as Wy
import ./lanes_wider_runs.bend as Wi

# What is known
# -------------

# an end that a way can aim at
def Ends.of(r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{_, _}:
      Unit
    case Nt.Res.trap{}:
      Unit
    case _:
      Empty

def aim.of(r: Nt.Res, h: Ends.of(r)) -> Gc.And(Hp.Ex(Wk.Aim, a => Gc.And(Wh.End.aim(a, r), {Wy.Aim.goal(a) == Bl.Last.is(r) : Nt.Res})), {Wi.Wrong(r) == False{} : Bool}):
  match r h:
    case Nt.Res.ret{+w, +s} _:
      ((Wk.Aim.last{w, s}, ({==}, {==})), {==})
    case Nt.Res.trap{} _:
      ((Wk.Aim.trap{}, ({==}, {==})), {==})
    case Nt.Res.wrong{} h:
      Empty.absurd(Gc.And(Hp.Ex(Wk.Aim, a => Gc.And(Wh.End.aim(a, Nt.Res.wrong{}), {Wy.Aim.goal(a) == Bl.Last.is(Nt.Res.wrong{}) : Nt.Res})), {Wi.Wrong(Nt.Res.wrong{}) == False{} : Bool}), h)
    case Nt.Res.more{} h:
      Empty.absurd(Gc.And(Hp.Ex(Wk.Aim, a => Gc.And(Wh.End.aim(a, Nt.Res.more{}), {Wy.Aim.goal(a) == Bl.Last.is(Nt.Res.more{}) : Nt.Res})), {Wi.Wrong(Nt.Res.more{}) == False{} : Bool}), h)

# as many steps as End of ./lanes_road.bend counts
def Fuel(+x: Ss.Fix) -> Nat:
  Nat.add(3n, Gc.Steps(Ss.Fix.max(x)))

# Rt.done takes two words, so it has a code
def Coded(+x: Ss.Fix, +b: Fl.Val, +ws: Bl.Words()) -> Data:
  Hp.Ex(Nt.Ins, c => {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, Wy.New(x)) == Some{c} : Maybe<&2, Nt.Ins>})

# the run of Rt.done with these steps ends, whatever the engine answers, and it keeps the rule. On the way it starts no function of the program
def Runs(+n9: Nat, +x: Ss.Fix, +p: Bl.Where, +s: S.Space, +cs: S.Cells, +e: Hp.Eng, +ws: Bl.Words(), +o: Ss.Go) -> Type:
  @+oks: List<&2, Bool> -> Hp.Ex(Nt.Res, r => Gc.And(Ends.of(r), Gc.And(Tu.Ends.kept(Kb.Rule(n9, x, p), x, p, Rw.Now(s, cs, e, oks), Fuel(x), o, ws, r), Tu.Near.end(x, p, Rw.Now(s, cs, e, oks), Fuel(x), o, ws, r))))

# all that is known at the call done. ds: the places of the program in the model of the link
def Ctx(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +ds: List<&2, Nat>) -> Data:
  Gc.And(Gc.And(Nm.Fix.fine(x), Bl.Fix.lanes(x)), Gc.And(Gc.And(Bl.Where.fine(p, zs), Gc.And({Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool}, {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool})), Gc.And(Tu.Given(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), Gc.And(Bg.Env.ok(l, Bg.Env(l, g, x, e, ds)), Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, z, v)))))

# The premises
# ------------

# MINE, of Native alone: with these steps the run of Rt.done ends and keeps the rule
def Done.kept.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool} -> Tu.Given(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) ->
    Coded(x, b, ws) & Runs(n9, x, p, s, cs, e, ws, o)

# OTHER, one with Laid.law of ./lanes_turns_whole.bend (the linker): no function starts inside the code of another one
def Done.laid.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> @+ds: List<&2, Nat> -> Ctx(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds) -> Hm.Apart(Bg.Env(l, g, x, e, ds), Wh.Starts.all(Bg.Env(l, g, x, e, ds)))

# MINE, one with Apart.law of ./lanes_turns_whole.bend: the functions of the program have places, and no other function has one of these
def Done.apart.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> @+ds: List<&2, Nat> -> Ctx(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds) -> Gc.And({Wy.Known(N.Fns(Ss.Fix.bs(x)), I.Env.fs(Bg.Env(l, g, x, e, ds))) == True{} : Bool}, {Wy.Apart(I.Env.fs(Bg.Env(l, g, x, e, ds)), I.Env.n(Bg.Env(l, g, x, e, ds)), N.Fns(Ss.Fix.bs(x))) == True{} : Bool})

# MINE: the machine at the end r, for each word that the run gives
def Done.quit.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> @+ds: List<&2, Nat> -> @+oks: List<&2, Bool> -> @+a: Wk.Aim -> @+r: Nt.Res -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds) -> Wh.End.aim(a, r) -> Wh.Steps(Kb.Rule(n9, x, p), ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, Fuel(x), as, oks, ds, a, bs, z2, u, hs) -> Qt.Quits(g, l, z2, u, r)

# MINE: no start of a function of the program is on the way, and no jump that is sure
def Done.clear.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> @+ds: List<&2, Nat> -> @+oks: List<&2, Bool> -> @+a: Wk.Aim -> @+r: Nt.Res -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds) -> Wh.End.aim(a, r) -> Wh.Steps(Kb.Rule(n9, x, p), ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, Fuel(x), as, oks, ds, a, bs, z2, u, hs) -> Tu.Clear(bs, None{}, g, z, v)

# MINE: no collection is on the way, as no function that Rt.done goes through asks Rt.collect
def Done.whole.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+b: Fl.Val -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> @+ds: List<&2, Nat> -> @+oks: List<&2, Bool> -> @+a: Wk.Aim -> @+r: Nt.Res -> @+bs: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Ctx(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds) -> Wh.End.aim(a, r) -> Wh.Steps(Kb.Rule(n9, x, p), ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, Fuel(x), as, oks, ds, a, bs, z2, u, hs) -> Hp.Ex(Nat, i => Tu.Whole(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, zs, i, o, bs))

# The proof
# ---------

def ends.at(+n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +ds: List<&2, Nat>, +oks: List<&2, Bool>, +a: Wk.Aim, +r: Nt.Res, +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +qu: Qt.Quits(g, l, z2, u, r), +cl: Tu.Clear(bs, None{}, g, z, v), wo: Hp.Ex(Nat, i => Tu.Whole(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, zs, i, o, bs)), st: Wh.Steps(Kb.Rule(n9, x, p), ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, Fuel(x), as, oks, ds, a, bs, z2, u, hs)) -> Rl.End(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match wo st:
    case Tuple{+i, +wi} Tuple{Tuple{+al, Tuple{+le, +tr}}, Tuple{_, Tuple{_, Tuple{Tuple{+sy, _}, _}}}}:
      (bs, (z2, (u, (hs, (Some{r}, ((al, (le, Unit{})), (tr, (qu, ((cl, ((p, (i, (o, wi))), Unit{})), sy)))))))))

def ends.way(quits: Done.quit.law(), clears: Done.clear.law(), wholes: Done.whole.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +ds: List<&2, Nat>, +oks: List<&2, Bool>, +a: Wk.Aim, +r: Nt.Res, +ctx: Ctx(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds), +ea: Wh.End.aim(a, r), h: Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Wh.Steps(Kb.Rule(n9, x, p), ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, Fuel(x), as, oks, ds, a, bs, z2, u, hs), Fd.Ordered(None{}, I.Env.n(Bg.Env(l, g, x, e, ds)), hs))))))) -> Rl.End(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+st, _}}}}}:
      ends.at(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds, oks, a, r, bs, z2, u, hs, quits(n9)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(ds)(oks)(a)(r)(bs)(z2)(u)(hs)(ctx)(ea)(st), clears(n9)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(ds)(oks)(a)(r)(bs)(z2)(u)(hs)(ctx)(ea)(st), wholes(n9)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(ds)(oks)(a)(r)(bs)(z2)(u)(hs)(ctx)(ea)(st), st)

def ends.aim(aparts: Done.apart.law(), quits: Done.quit.law(), clears: Done.clear.law(), wholes: Done.whole.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +ds: List<&2, Nat>, +oks: List<&2, Bool>, +c0: Nt.Ins, +r: Nt.Res, +ctx: Ctx(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{b})} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), aims: Ot.Aims.all(l, False{}, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, c0, z, v, Fuel(x), Kb.Rule(n9, x, p), Wh.Walks(Kb.Rule(n9, x, p), Bg.Env(l, g, x, e, ds)), ps, as, zh, vh, oks), +ke: Tu.Ends.kept(Kb.Rule(n9, x, p), x, p, Rw.Now(s, cs, e, oks), Fuel(x), o, ws, r), +nr: Tu.Near.end(x, p, Rw.Now(s, cs, e, oks), Fuel(x), o, ws, r), h: Gc.And(Hp.Ex(Wk.Aim, a => Gc.And(Wh.End.aim(a, r), {Wy.Aim.goal(a) == Bl.Last.is(r) : Nt.Res})), {Wi.Wrong(r) == False{} : Bool})) -> Rl.End(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{Tuple{+a, Tuple{+ea, +eg}}, +nw}:
      ends.way(quits, clears, wholes, n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds, oks, a, r, ctx, ea, Wh.way(Kb.Rule(n9, x, p), ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, Fuel(x), as, oks, ds, a, None{}, zh, vh, et, ef,
        aims(a)(Wy.Want{Some{N.Fns(Ss.Fix.bs(x))}, False{}})(None{})(Unit{})(Wh.alone.end(Kb.Rule(n9, x, p), ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, Fuel(x), as, oks, ds, a, r, mo, es, ef, su, fi, la, eg, nw, aparts(n9)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(ds)(ctx), nr))(Wh.to.end(Kb.Rule(n9, x, p), ps, g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, Fuel(x), as, oks, ds, c0, a, r, mo, es, ef, su, cd, ea, nw, ke))({==})))

def ends.run(aparts: Done.apart.law(), quits: Done.quit.law(), clears: Done.clear.law(), wholes: Done.whole.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +ds: List<&2, Nat>, +oks: List<&2, Bool>, +c0: Nt.Ins, +ctx: Ctx(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +es: {Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), Tu.Eng.with(e, oks))) == I.St.nt(Bg.State(p, s, S.Cells.mem(cs), e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}, +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{b})} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), aims: Ot.Aims.all(l, False{}, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, c0, z, v, Fuel(x), Kb.Rule(n9, x, p), Wh.Walks(Kb.Rule(n9, x, p), Bg.Env(l, g, x, e, ds)), ps, as, zh, vh, oks), h: Hp.Ex(Nt.Res, r => Gc.And(Ends.of(r), Gc.And(Tu.Ends.kept(Kb.Rule(n9, x, p), x, p, Rw.Now(s, cs, e, oks), Fuel(x), o, ws, r), Tu.Near.end(x, p, Rw.Now(s, cs, e, oks), Fuel(x), o, ws, r))))) -> Rl.End(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+r, Tuple{+ie, Tuple{+ke, +nr}}}:
      ends.aim(aparts, quits, clears, wholes, n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds, oks, c0, r, ctx, et, mo, es, ef, su, cd, fi, la, aims, ke, nr, aim.of(r, ie))

def ordered(aparts: Done.apart.law(), quits: Done.quit.law(), clears: Done.clear.law(), wholes: Done.whole.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +ds: List<&2, Nat>, +c0: Nt.Ins, +ctx: Ctx(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +en: Tu.Engine.is(l, p, v, e), +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{b})} : Maybe<&2, Nt.Fn>}, +cd: {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, Wy.New(x)) == Some{c0} : Maybe<&2, Nt.Ins>}, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), kept: Runs(n9, x, p, s, cs, e, ws, o), h: Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), ws, c0, z, v, Fuel(x), Kb.Rule(n9, x, p), as, oks) & Ot.Aims.all(l, False{}, Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, c0, z, v, Fuel(x), Kb.Rule(n9, x, p), Wh.Walks(Kb.Rule(n9, x, p), Bg.Env(l, g, x, e, ds)), ps, as, zh, vh, oks)>) -> Rl.End(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+oks, Tuple{_, aims}}:
      ends.run(aparts, quits, clears, wholes, n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds, oks, c0, ctx, et, mo, En.state(l, g, x, v, e, ds, p, s, S.Cells.mem(cs), oks, en), ef, su, cd, fi, la, aims, kept(oks))

def asked(follows: Hm.Follows.law(), laid: Done.laid.law(), order: Ot.Ways.order.law(), aparts: Done.apart.law(), quits: Done.quit.law(), clears: Done.clear.law(), wholes: Done.whole.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +ds: List<&2, Nat>, +ctx: Ctx(n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds), +o1: {I.Env.xs(Bg.Env(l, g, x, e, ds)) == Nil{} : Md.Bytes()}, +o3: {Md.Plain(I.Env.most(Bg.Env(l, g, x, e, ds))) == False{} : Bool}, +o4: {Md.Has.host(I.Env.most(Bg.Env(l, g, x, e, ds))) == Lr.Nums.has_host(I.Env.n(Bg.Env(l, g, x, e, ds))) : Bool}, +o5: {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(Bg.Env(l, g, x, e, ds))) : Bool}, +bg: Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, z, v), +et: {En.Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}, +mo: Mr.More(Bl.Lane.fs(x), Wy.New(x)), +ef: {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Wy.New(x) : List<&2, Nt.Fun>}, +en: Tu.Engine.is(l, p, v, e), +su: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{b})} : Maybe<&2, Nt.Fn>}, +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +ru: Iq.Runs(Wy.New(x)), +mk: Tu.Marked(Kb.Rule(n9, x, p)), +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, +tr: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +ho: Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), kept: Runs(n9, x, p, s, cs, e, ws, o), h: Coded(x, b, ws)) -> Rl.End(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match h:
    case Tuple{+c0, +cd}:
      +ru2 = {(%Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : Iq.Runs(_); ru) : Iq.Runs(I.Env.fs(Bg.Env(l, g, x, e, ds)))}
      ordered(aparts, quits, clears, wholes, n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds, c0, ctx, et, mo, en, ef, su, cd, fi, la, kept,
        order(l)(False{})(Bg.Env(l, g, x, e, ds))(Bg.State(p, s, S.Cells.mem(cs), e))(Ss.Call.fn(Ss.Call.done{b}))(ws)(c0)(z)(v)(Fuel(x))(Kb.Rule(n9, x, p))(Wh.Walks(Kb.Rule(n9, x, p), Bg.Env(l, g, x, e, ds)))(ps)(as)(zh)(vh)(hh)(o1)(o3)(o4)(o5)(mk)(ru2)((%Equal.sym(List<&2, Nt.Fun>, I.Env.fs(Bg.Env(l, g, x, e, ds)), Wy.New(x), ef) : {Wk.Code(Ss.Call.fn(Ss.Call.done{b}), ws, _) == Some{c0} : Maybe<&2, Nt.Ins>}; cd))(bg)((%Equal.sym(Nat, En.Two(l, g, x, e, ds), N.Prog.two(g), et) : Tr.Track(as, _, z, v, zh, vh, hh); tr))((%Equal.sym(Nat, En.Two(l, g, x, e, ds), N.Prog.two(g), et) : Sy.Hosted(as, False{}, l, _, z, v); ho))(sh)(follows(Bg.Env(l, g, x, e, ds))(Kb.Rule(n9, x, p))(False{})(None{})(Wh.Starts.all(Bg.Env(l, g, x, e, ds)))(False{})(o4)(mk)(ru2)(laid(n9)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(ds)(ctx))({==}))({==}))

def marked(+n9: Nat, x: Ss.Fix, p: Bl.Where) -> Tu.Marked(Kb.Rule(n9, x, p)):
  match x p:
    case Ss.Fix{_, _, _, _, _} Bl.Where{_, _, _, _, _, _}:
      {==}

def begun(follows: Hm.Follows.law(), laid: Done.laid.law(), order: Ot.Ways.order.law(), aparts: Done.apart.law(), quits: Done.quit.law(), clears: Done.clear.law(), wholes: Done.whole.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +gd: {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool}, +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, +gi: Tu.Given(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), kept: Coded(x, b, ws) & Runs(n9, x, p, s, cs, e, ws, o), h: Bg.Begin(l, g, x, Ss.Call.fn(Ss.Call.done{b}), z, v, S.Cells.mem(cs), s, p, e, ws)) -> Rl.End(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match gi kept h:
    case Tuple{Tuple{Tuple{+w0, Tuple{+bl, Tuple{Tuple{+ca, +wa}, Tuple{+wi, Tuple{+ti, Tuple{+al, Tuple{Tuple{+su, +sg}, Tuple{+ph, Tuple{+en, +ft}}}}}}}}}, +a2}, Tuple{+tr, +ho}} Tuple{cd, kept} Tuple{+ds, Tuple{Tuple{+o1, Tuple{+o3, Tuple{+o4, +o5}}}, Tuple{+b1, Tuple{+b2, Tuple{Tuple{+pe, +b3}, +b4}}}}}:
      +on = {En.once(l, g, x, e, ds, v, pe) : Br.Once(x)}
      +bg = {(b1, (b2, ((pe, b3), b4))) : Wy.Begins(Bg.Env(l, g, x, e, ds), Bg.State(p, s, S.Cells.mem(cs), e), Ss.Call.fn(Ss.Call.done{b}), ws, z, v)}
      asked(follows, laid, order, aparts, quits, clears, wholes, n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, ds, ((fi, la), ((wf, (gd, sh)), ((((w0, (bl, ((ca, wa), (wi, (ti, (al, ((su, sg), (ph, (en, ft))))))))), a2), (tr, ho)), ((o1, (o3, (o4, o5))), bg)))), o1, o3, o4, o5, bg, En.two(l, g, x, e, ds, v, ph), Br.more(x, on), En.funs(l, g, x, e, ds), en, su, fi, la, Br.runs(x, on), marked(n9, x, p), sh, tr, ho, kept, cd)

def started(follows: Hm.Follows.law(), laid: Done.laid.law(), order: Ot.Ways.order.law(), aparts: Done.apart.law(), quits: Done.quit.law(), clears: Done.clear.law(), wholes: Done.whole.law(), +n9: Nat, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Fl.Val, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p, zs), +gd: {Ss.Call.is_good(Ss.Call.done{b}) == True{} : Bool}, +sh: {Sy.Shut(ps, Kb.Rule(n9, x, p)) == True{} : Bool}, +gi: Tu.Given(g, x, l, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh), kept: Coded(x, b, ws) & Runs(n9, x, p, s, cs, e, ws, o)) -> Rl.End(Kb.Rule(n9, x, p), ps, g, x, l, Mt.Pose{Ss.Call.done{b}, N.Call.word(Ss.Call.done{b}, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as):
  match gi:
    case Tuple{Tuple{+st, Tuple{+fr, +wh}}, +th}:
      begun(follows, laid, order, aparts, quits, clears, wholes, n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, gd, sh, ((st, (fr, wh)), th), kept, Bg.start(l, g, x, Ss.Call.done{b}, z, v, cs, s, p, e, zs, ws, o, fi, la, st, fr))

# LAW Done.behind.law of ./lanes_behind_road.bend
def behind(kept: Done.kept.law(), follows: Hm.Follows.law(), laid: Done.laid.law(), order: Ot.Ways.order.law(), aparts: Done.apart.law(), quits: Done.quit.law(), clears: Done.clear.law(), wholes: Done.whole.law()) -> Bh.Done.behind.law():
  +n9 => +ps => +g => +x => +l => +b => +z => +v => +cs => +s => +p => +e => +zs => +ws => +o => +as => +zh => +vh => +hh => +fi => +la => +wf => +gd => +sh => +gi =>
    started(follows, laid, order, aparts, quits, clears, wholes, n9, ps, g, x, l, b, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, gd, sh, gi, kept(n9)(ps)(g)(x)(l)(b)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fi)(la)(wf)(gd)(gi))
