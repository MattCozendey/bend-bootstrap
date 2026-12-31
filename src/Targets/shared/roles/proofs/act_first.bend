# A main starts a turn after its row: Act.law of steps.bend for the first input and for a response
# ================================================================================================
#
# Fun.act finds no offer that waits, so it calls Rt.turn with the input (act.run), and that comes to the first call of the turn (Turn.is_right).
# LEMMA first: this is what Act.law says of a main that is new, or that asked. Steady: what Main.acts does not say of a main that asked.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_more.bend as Mo
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../Compiler/Select/proofs/run_open.bend as Ro9
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../target.bend as T
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../../Pair/tuning.bend as Tu
import ../../../Wasm/tuning.bend as Tune
import ../../../Spirv/tuning.bend as Tus
import ../block.bend as Bl
import ../codec.bend as Cd
import ../collect.bend as Co
import ../commands.bend as Cm2
import ../cut.bend as Cu
import ../main.bend as Ma
import ../names.bend as Nm
import ../pays.bend as Py
import ../slots.bend as Sl
import ./closed.bend as Cl
import ./collect_start.bend as Cs
import ./end_keeps.bend as Ek
import ./enter_ends.bend as Ee
import ./enter_funs.bend as Eu
import ./enter_helper.bend as Eh
import ./main_end_spec.bend as Es
import ./main_row_spec.bend as Ms
import ./role_fine.bend as Rf
import ./state.bend as Sa
import ./steps.bend as Sp
import ./talk_held.bend as Th
import ./turn_open.bend as Op

def Ws() -> Data:
  List<&2, Nt.Wd>

# The code of Fun.act
# -------------------

def no.offer(-x: Maybe<&2, Nt.Wd>, +i: Nat, +ne: {Nat.is_eq(0n, i) == False{} : Bool}, e: {x == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.test.run(Nt.Test.eq{}, x, Some{Nt.Wd.num{i}}) == Some{False{}} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.num{0n}}, e) : {Nt.Exp.test.run(Nt.Test.eq{}, _, Some{Nt.Wd.num{i}}) == Some{False{}} : Maybe<&2, Bool>}
  Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b}, Nat.is_eq(0n, i), False{}, ne)

def low.get(+m: Ws(), r: Gc.Regs, g: Hp.Eng, +end: Nat, +a: Nat, +ls: Ws(), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(1n+a, end)) -> {Nt.State.exp(Hp.State.of(m, r, g), Ma.Low.get(a), ls) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}:
  match r g pg:
    case Gc.Regs{_, _, _, _, _, _, _, _} Hp.Eng{+pages, _, _} +pg:
      O.load(m, pages, end, a, 0n, pg, le)

def Call() -> Nt.Ins:
  Rt.Go(Rt.Rt.turn(), [Ma.Low.get(Ma.Word.at())])

def Body(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}:
      c

def Then(c: Nt.Ins) -> Nt.Ins:
  match c:
    case Nt.Ins.if{_, _, _, h, _}:
      h
    case c:
      c

def Else(c: Nt.Ins) -> Nt.Ins:
  match c:
    case Nt.Ins.if{_, _, _, _, m}:
      m
    case Nt.Ins.let{_, d}:
      d
    case c:
      c

# FACT: with no offer that waits it is the call of Rt.turn
def act.run(+n: Nat, +b: Nat, +gs: Cl.Funs(), +found: {Nt.Fun.find(gs, Nt.Fn.rt{Ma.Code.act(b)}) == Some{Ma.Fun.act(b)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +end: Nat,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(39n, end), +zero: {Nt.Mem.get(m, 30n) == Nt.Wd.num{0n} : Nt.Wd}) ->
  {Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Hp.State.of(m, r, g), gs) == Nt.Ins.run(n, Call(), [Ro9.Here.next(Ss.Here{m, r, g, new, old})], Hp.State.of(m, r, g), gs) : Nt.Res}:
  +h = {Ss.Here{m, r, g, new, old} : Ss.Here}
  +s = Hp.State.of(m, r, g)
  +ls = {[Ro9.Here.next(h)] : Ws()}
  +c0 = Body(Ma.Fun.act(b))
  +c1 = Else(c0)
  +c2 = Else(c1)
  +z = Nt.Ins.run(n, Call(), ls, s, gs)
  +get = {Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(s, Ma.Low.get(30n), ls), Some{Nt.Mem.get(m, 30n)}, Some{Nt.Wd.num{0n}}, low.get(m, r, g, end, 30n, ls, pg, K.le.trans(31n, 39n, end, {==}, le)), Equal.cong(Nt.Wd, Maybe<&2, Nt.Wd>, w => Some{w}, Nt.Mem.get(m, 30n), Nt.Wd.num{0n}, zero)) :
    {Nt.State.exp(s, Ma.Low.get(30n), ls) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}}
  Equal.trans(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, s, gs), Nt.Ins.run(n, c0, Nil{}, s, gs), z, Rk.fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, 0n, c0, Nil{}, s, gs, found, {==}),
    Equal.trans(Nt.Res, Nt.Ins.run(n, c0, Nil{}, s, gs), Nt.Ins.run(n, c1, ls, s, gs), z, Sr.run.let(n, Rt.Reg(Nt.Reg.next()), c1, Nil{}, s, gs, Ro9.Here.next(h), Ro9.reg.next(h, Nil{})),
      Equal.trans(Nt.Res, Nt.Ins.run(n, c1, ls, s, gs), Nt.Ins.run(n, c2, ls, s, gs), z,
        Sr.run.if(n, False{}, Nt.Test.eq{}, Ma.Low.get(30n), Rt.N(1n), Then(c1), c2, ls, s, gs, no.offer(Nt.State.exp(s, Ma.Low.get(30n), ls), 1n, {==}, get)),
        Sr.run.if(n, False{}, Nt.Test.eq{}, Ma.Low.get(30n), Rt.N(2n), Then(c2), Call(), ls, s, gs, no.offer(Nt.State.exp(s, Ma.Low.get(30n), ls), 2n, {==}, get)))))

# What it comes to
# ----------------

def few(-names: B.Names, -r: Sa.Role, -run: Ro.Run, -t: Ro.Talk, -a: Sp.Far, -big: Nat, -n: Nat, -e: Nt.Res, w: {e == Nt.Res.more{} : Nt.Res}, lt: Gc.Lt(n, big)) -> Sp.Main.next(names, r, run, t, a, big, n, e):
  Inl{Inl{Inr{(w, lt)}}}

# the turn has j steps of the n
def next.of(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +big: Nat, +p1: Sa.Place, +n: Nat, +j: Nat, +e: Nt.Res, fuel: Sp.Fuel(big, n, j), far: Sp.Far.less(a, Sp.Cuts.far(p1)),
  g: Es.Turn.goes(Sa.Role{x, gs, b, sl, cs, q}, run, t, p1, j, e)) -> Sp.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, t, a, big, n, e):
  match p1 g:
    case +p2 Inl{none}:
      Inl{Inr{Inl{Inr{Inl{none}}}}}
    case Sa.Place{+tt, +m, +k, +i, +us, +asked} Inr{Tuple{+c, Tuple{+o, Tuple{+ws, Tuple{+h, Tuple{er, runs}}}}}}:
      Inr{Inl{(Sa.Place{tt, m, k, i, us, asked}, (Sa.Now.call{c}, (Nil{}, (o, (ws, (h, (j, (er, (fuel, (far, (runs, Unit{})))))))))))}}

def next.one(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +a: Sp.Far, +big: Nat, +some: Gc.Le(2n, big), +p1: Sa.Place, +e: Nt.Res, +e2: Nt.Res, same: Mo.Same(e, e2), far: Sp.Far.less(a, Sp.Cuts.far(p1)),
  g: Es.Turn.goes(Sa.Role{x, gs, b, sl, cs, q}, run, t, p1, 0n, e2)) -> Sp.Main.next(names, Sa.Role{x, gs, b, sl, cs, q}, run, t, a, big, 1n, e):
  match same:
    case Inl{w}:
      few(names, Sa.Role{x, gs, b, sl, cs, q}, run, t, a, big, 1n, e, w, K.le.lt(1n, big, some))
    case Inr{w}:
      next.of(names, x, gs, b, sl, cs, q, run, t, a, big, p1, 1n, 0n, e, ({==}, (%Equal.sym(Nat, Nat.add(big, 0n), big, K.add.zero(big)) : Gc.Le(1n, _); K.le.trans(1n, 2n, big, {==}, some))), far, (%w : Es.Turn.goes(Sa.Role{x, gs, b, sl, cs, q}, run, t, p1, 0n, _); g))

def fuel.two(+big: Nat, +some: Gc.Le(2n, big), +j: Nat) -> Sp.Fuel(big, 2n+j, j):
  (K.le.lt(j, 2n+j, L.le.up(1n, 1n+j)), L.lin([big, j], L.P{L.C{2n}, L.V{1n}}, L.P{L.V{0n}, L.V{1n}}, [L.F{L.C{2n}, L.V{0n}}], (some, Unit{}), {==}))

def Input.of(k: Ss.Here) -> Nt.Wd:
  match k:
    case Ss.Here{m, _, _, _, _}:
      Nt.Mem.get(m, Ma.Word.at())

# the memory has the low words
def end.of(+y: Rt.Layout, +far: Gc.Le(39n, Rt.Layout.start(y)), +r: Gc.Regs, h: Cs.Around(y, r)) -> Gc.Le(39n, Gc.Regs.end(r)):
  (+st, (+he, _)) = h
  K.le.trans(39n, Gc.Regs.hp(r), Gc.Regs.end(r), K.le.trans(39n, Rt.Layout.start(y), Gc.Regs.hp(r), far, st), he)

def end.low(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +far: Gc.Le(39n, Rt.Layout.start(y)), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(39n, Gc.Regs.end(r)):
  end.of(y, far, r, Cs.around.of(y, fine, r, new, old, fit))

# with no step it comes short, and with 1 + p it is Rt.turn with the input
def act.zero(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +fine: Gc.Layout.fine(y), +low: Gc.Le(39n, Rt.Layout.start(y)), +found: {Nt.Fun.find(gs, Nt.Fn.rt{Ma.Code.act(b)}) == Some{Ma.Fun.act(b)} : Maybe<&2, Nt.Fun>},
  k: Ss.Here, live: Ss.Here.live(Ss.Fix{y, lq, max, st, ps}, k), zero: Sa.Low.at(k, Ma.Rest.at(), 0n)) -> {Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Nt.Res.more{} : Nt.Res}:
  match k live zero:
    case Ss.Here{+m, +r, +g, +new, +old} +live +zero:
      +hl = {Sh.live.out(y, lq, max, st, ps, m, r, g, new, old, live) : Hp.Live(y, lq, max, r, g, new, old)}
      act.run(0n, b, gs, found, m, r, g, new, old, Gc.Regs.end(r), Ee.live.pages(y, lq, max, r, g, new, old, hl), end.low(y, fine, low, r, new, old, Ee.live.fit(y, lq, max, r, g, new, old, hl)), zero)

def one.word(m: Ws(), r: Gc.Regs, g: Hp.Eng, +e: Nt.Exp, +ls: Ws(), +w: Nt.Wd, h: {Nt.State.exp(Hp.State.of(m, r, g), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exps(Hp.State.of(m, r, g), [e], ls) == Some{[w]} : Maybe<&2, Ws()>}:
  match r g:
    case Gc.Regs{_, _, _, _, _, _, _, _} Hp.Eng{_, _, _}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Ws()>, x => Nt.Wds.cons(x, Some{Nil{}}), Nt.State.exp(Hp.State.of(m, r, g), e, ls), Some{w}, h)

def act.next(+p: Nat, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +fine: Gc.Layout.fine(y), +low: Gc.Le(39n, Rt.Layout.start(y)), +found: {Nt.Fun.find(gs, Nt.Fn.rt{Ma.Code.act(b)}) == Some{Ma.Fun.act(b)} : Maybe<&2, Nt.Fun>},
  k: Ss.Here, live: Ss.Here.live(Ss.Fix{y, lq, max, st, ps}, k), zero: Sa.Low.at(k, Ma.Rest.at(), 0n)) -> {Gc.Fn.run(1n+p, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) == Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.turn()}, [Input.of(k)], Ss.Here.state(k), gs) : Nt.Res}:
  match k live zero:
    case Ss.Here{+m, +r, +g, +new, +old} +live +zero:
      +hl = {Sh.live.out(y, lq, max, st, ps, m, r, g, new, old, live) : Hp.Live(y, lq, max, r, g, new, old)}
      +end = Gc.Regs.end(r)
      +pg = {Ee.live.pages(y, lq, max, r, g, new, old, hl) : {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
      +le = {end.low(y, fine, low, r, new, old, Ee.live.fit(y, lq, max, r, g, new, old, hl)) : Gc.Le(39n, end)}
      +s = Hp.State.of(m, r, g)
      +ls = {[Ro9.Here.next(Ss.Here{m, r, g, new, old})] : Ws()}
      +w = Nt.Mem.get(m, 27n)
      Equal.trans(Nt.Res, Gc.Fn.run(1n+p, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, s, gs), Nt.Ins.run(1n+p, Call(), ls, s, gs), Gc.Fn.run(p, Nt.Fn.rt{Rt.Rt.turn()}, [w], s, gs),
        act.run(1n+p, b, gs, found, m, r, g, new, old, end, pg, le, zero),
        Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.turn()}, [Ma.Low.get(27n)], ls, s, gs, [w], one.word(m, r, g, Ma.Low.get(27n), ls, w, low.get(m, r, g, end, 27n, ls, pg, K.le.trans(28n, 39n, end, {==}, le)))))

def fn.more(+n: Nat, +j: Nat, +f: Nt.Fn, +ws: Ws(), +s: Nt.State, +fs: Cl.Funs()) -> Mo.Same(Gc.Fn.run(n, f, ws, s, fs), Gc.Fn.run(Nat.add(n, j), f, ws, s, fs)):
  Eh.fn.more(n, j, f, ws, s, fs)

# with two steps and i more: Turn.is_right
def turn.goes(+i: Nat, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run,
  +fits: Es.Main.fits(Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, Tu.pays()), +fine: Gc.Layout.fine(y), +low: Gc.Le(39n, Rt.Layout.start(y)), +found: {Nt.Fun.find(gs, Nt.Fn.rt{Ma.Code.act(b)}) == Some{Ma.Fun.act(b)} : Maybe<&2, Nt.Fun>},
  +t: Ro.Talk, +s: Sa.Rest, +p: Sa.Place, +p1: Sa.Place, +j: T.Bytes(), op: Es.Rest.opens(s, run, p, j, p1), +talks: Sa.Main.talks(t, p1), +k: Ss.Here, live: Ss.Here.live(Ss.Fix{y, lq, max, st, ps}, k), zero: Sa.Low.at(k, Ma.Rest.at(), 0n), mo: Es.Main.opens(Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, t, s, j, Input.of(k), k)) ->
  Es.Turn.goes(Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, t, p1, i, Gc.Fn.run(2n+i, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  +r = {Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q} : Sa.Role}
  %Equal.sym(Nt.Res, Gc.Fn.run(2n+i, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), Gc.Fn.run(1n+i, Nt.Fn.rt{Rt.Rt.turn()}, [Input.of(k)], Ss.Here.state(k), gs), act.next(1n+i, y, lq, max, st, ps, gs, b, fine, low, found, k, live, zero)) : Es.Turn.goes(r, run, t, p1, i, _)
  Op.turn.goes(s, r, run, Tu.pays(), fits, t, p, p1, j, op, talks, Input.of(k), k, mo, i)

# n steps of Fun.act, where Main.opens holds
def turn.next(n: Nat, +names: B.Names, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run,
  +fits: Es.Main.fits(Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, Tu.pays()), +fine: Gc.Layout.fine(y), +low: Gc.Le(39n, Rt.Layout.start(y)), +found: {Nt.Fun.find(gs, Nt.Fn.rt{Ma.Code.act(b)}) == Some{Ma.Fun.act(b)} : Maybe<&2, Nt.Fun>},
  +t: Ro.Talk, +s: Sa.Rest, +p: Sa.Place, +p1: Sa.Place, +j: T.Bytes(), +op: Es.Rest.opens(s, run, p, j, p1), +talks: Sa.Main.talks(t, p1), +k: Ss.Here, +live: Ss.Here.live(Ss.Fix{y, lq, max, st, ps}, k), +zero: Sa.Low.at(k, Ma.Rest.at(), 0n), +mo: Es.Main.opens(Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, t, s, j, Input.of(k), k),
  +a: Sp.Far, +big: Nat, +some: Gc.Le(2n, big), +far: Sp.Far.less(a, Sp.Cuts.far(p1))) ->
  Sp.Main.next(names, Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, t, a, big, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match n:
    case 0n:
      few(names, Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, t, a, big, 0n, Gc.Fn.run(0n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), act.zero(y, lq, max, st, ps, gs, b, fine, low, found, k, live, zero), K.le.lt(0n, big, K.le.trans(1n, 2n, big, {==}, some)))
    case 1n:
      next.one(names, Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q, run, t, a, big, some, p1, Gc.Fn.run(1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), Gc.Fn.run(2n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), fn.more(1n, 1n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), far,
        turn.goes(0n, y, lq, max, st, ps, gs, b, sl, cs, q, run, fits, fine, low, found, t, s, p, p1, j, op, talks, k, live, zero, mo))
    case 2n+(+i):
      next.of(names, Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q, run, t, a, big, p1, 2n+i, i, Gc.Fn.run(2n+i, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs), fuel.two(big, some, i), far,
        turn.goes(i, y, lq, max, st, ps, gs, b, sl, cs, q, run, fits, fine, low, found, t, s, p, p1, j, op, talks, k, live, zero, mo))

# From the row
# ------------

# the program is at the start of a turn
def Starts(s: Sa.Rest) -> Data:
  match s:
    case Sa.Rest.new{}:
      Unit
    case Sa.Rest.asked{_}:
      Unit
    case _:
      Empty

# the numbers that steer main are small. The first command sets them. Main.acts does not say it of a main that asked
def Steady(s: Sa.Rest, +k: Ss.Here) -> Data:
  match s:
    case Sa.Rest.new{}:
      Unit
    case _:
      Sa.Free.at(k)

def Steered(+k: Ss.Here) -> Data:
  Hp.Ex(Nat, d => Hp.Ex(Nat, o => Gc.And(Gc.And(Sa.Low.at(k, Ma.Dist.at(), d), Sa.Low.at(k, Ma.Most.at(), o)), Gc.And(Sa.Small(d), Gc.Le(o, Ma.Offer.words())))))

def steered.free(+k: Ss.Here, f: Sa.Free.at(k)) -> Steered(k):
  (+d, (+c, (+m, ((a, (_, e)), (sd, (_, lm)))))) = f
  (d, (m, ((a, e), (sd, lm))))

def steered(s: Sa.Rest, +y: Rt.Layout, +ns: Nm.Names, +h: Ss.Here, +k: Ss.Here, starts: Starts(s), steady: Steady(s, k), g: Ms.Steers(s, Ms.Built{y, ns, Tu.pays()}, h, k)) -> Steered(k):
  match s starts steady g:
    case Sa.Rest.new{} _ _ Tuple{a, e}:
      (Py.Pays.work(Tu.pays()), (Py.Pays.least(Tu.pays()), ((a, e), ({==}, {==}))))
    case Sa.Rest.asked{_} _ steady _:
      steered.free(k, steady)
    case Sa.Rest.offered{_} no _ _:
      Empty.absurd(Steered(k), no)
    case Sa.Rest.waits{_} no _ _:
      Empty.absurd(Steered(k), no)

def number.zero(s: Sa.Rest, starts: Starts(s)) -> {Sa.Rest.number(s) == 0n : Nat}:
  match s starts:
    case Sa.Rest.new{} _:
      {==}
    case Sa.Rest.asked{_} _:
      {==}
    case Sa.Rest.offered{_} no:
      Empty.absurd({1n == 0n : Nat}, no)
    case Sa.Rest.waits{_} no:
      Empty.absurd({2n == 0n : Nat}, no)

def no.rows(s: Sa.Rest, run: Ro.Run, p: Sa.Place, -rs: List<&2, Sa.Row>, starts: Starts(s), at: Sa.Rest.is_at(s, run, p, rs)) -> {rs == Nil{} : List<&2, Sa.Row>}:
  match s run p starts at:
    case Sa.Rest.new{} Ro.Run{_, _, _, _} Sa.Place{_, _, _, _, _, _} _ Tuple{e, _}:
      e
    case Sa.Rest.asked{_} Ro.Run{_, _, _, _} Sa.Place{_, _, _, _, _, _} _ Tuple{e, _}:
      e
    case Sa.Rest.offered{_} _ _ no _:
      Empty.absurd({rs == Nil{} : List<&2, Sa.Row>}, no)
    case Sa.Rest.waits{_} _ _ no _:
      Empty.absurd({rs == Nil{} : List<&2, Sa.Row>}, no)

# where the turn is: its input j and its place p1
def Begins(+run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +i: Maybe<&2, T.Bytes()>) -> Data:
  Hp.Ex(T.Bytes(), j => Hp.Ex(Sa.Place, p1 => Gc.And({i == Some{j} : Maybe<&2, T.Bytes()>}, Gc.And(Es.Rest.opens(s, run, p, j, p1), Gc.And(Sa.Main.talks(t, p1), Sp.Far.less(Sp.Rests.far(p, s), Sp.Cuts.far(p1)))))))

def Place.turn(p: Sa.Place) -> Nat:
  match p:
    case Sa.Place{t, _, _, _, _, _}:
      t

def Place.asked(p: Sa.Place) -> List<&2, T.Bytes()>:
  match p:
    case Sa.Place{_, _, _, _, _, asked}:
      asked

def begins(s: Sa.Rest, run: Ro.Run, t: Ro.Talk, p: Sa.Place, +i: Maybe<&2, T.Bytes()>, starts: Starts(s), over: Ms.Talk.over(t, p), takes: Ms.Rest.takes(s, i, p, Ms.Talk.rest(t)), at: Sa.Rest.is_at(s, run, p, Nil{})) -> Begins(run, t, p, s, i):
  match s run t p starts over takes at:
    case Sa.Rest.new{} Ro.Run{+q, +y, +i0, +rs} Ro.Talk{+got, +sent, +lent, +w, +open, +work, +rest, +as} Sa.Place{+tt, +m, +f, +j, +us, +before} _ Tuple{ew, ea} Tuple{ei, eu} Tuple{er, +ep}:
      +p2 = {Sa.Place{tt, m, f, j, us, before} : Sa.Place}
      +p0 = {Sa.Place{0n, 0n, None{}, i0, rs, Nil{}} : Sa.Place}
      (j, (Sa.Place{0n, 1n, None{}, j, us, Nil{}}, (ei, (((er, ep), ({==}, {==})), ((Equal.sym(List<&2, T.Bytes()>, us, rest, eu), (Equal.trans(List<&2, T.Bytes()>, as, before, Nil{}, ea, Equal.cong(Sa.Place, List<&2, T.Bytes()>, z => Place.asked(z), p2, p0, ep)), ew)),
        Inr{(Equal.cong(Sa.Place, Nat, z => Place.turn(z), p2, p0, ep), Inl{{==}})})))))
    case Sa.Rest.asked{+k} Ro.Run{+q, +y, +i0, +rs} Ro.Talk{+got, +sent, +lent, +w, +open, +work, +rest, +as} Sa.Place{+tt, +m, +f, +j, +vs, +before} _ Tuple{ew, ea} Tuple{+a, Tuple{ei, ev}} at:
      (a, (Sa.Place{1n+tt, 1n, Some{k}, a, rest, before}, (ei, ((at, (rest, (ev, {==}))), (({==}, (ea, ew)), Inr{({==}, Inl{{==}})})))))
    case Sa.Rest.offered{+c} +run1 +t1 +p2 no _ _ _:
      Empty.absurd(Begins(run1, t1, p2, Sa.Rest.offered{c}, i), no)
    case Sa.Rest.waits{+v} +run1 +t1 +p2 no _ _ _:
      Empty.absurd(Begins(run1, t1, p2, Sa.Rest.waits{v}, i), no)

def room.less(h: Ss.Here, a: Ss.Here.room(h, 3n)) -> Ss.Here.room(h, 0n):
  match h a:
    case Ss.Here{_, Gc.Regs{+hp, +lim, _, _, _, _, _, _}, _, _, _} a:
      K.le.trans(hp, 3n+hp, lim, L.le.up(3n, hp), a)

# all that Rt.turn gets
def opens(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +s: Sa.Rest, +j: T.Bytes(), k: Ss.Here, fine: Sa.Rest.fine(b, s, Nil{}), next: Sa.Next.holds(k, Sa.Rest.tree(b, s, Nil{})), live: Ss.Here.live(x, k), room: Ss.Here.room(k, 0n), input: Ms.Input.at(Some{j}, k), floor: Sa.Floor.at(k),
  steer: Steered(k), slots: Ms.Main.slots(Sa.Role{x, gs, b, sl, cs, q}, Nil{}, t, k), zero: Sa.Low.at(k, Ma.Rest.at(), 0n)) -> Es.Main.opens(Sa.Role{x, gs, b, sl, cs, q}, t, s, j, Input.of(k), k):
  match k floor slots:
    case Ss.Here{_, _, _, _, _} Tuple{bottom, spans} slots:
      (fine, (next, (((live, room), (input, (bottom, Unit{}))), ((steer, slots), (zero, spans)))))

def some.input(i: Maybe<&2, T.Bytes()>, +j: T.Bytes(), +k: Ss.Here, e: {i == Some{j} : Maybe<&2, T.Bytes()>}, h: Ms.Input.at(i, k)) -> Ms.Input.at(Some{j}, k):
  %e : Ms.Input.at(_, k)
  h

def row.at(+n: Nat, +names: B.Names, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run,
  +fits: Es.Main.fits(Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, Tu.pays()), +fine: Gc.Layout.fine(y), +low: Gc.Le(39n, Rt.Layout.start(y)), +found: {Nt.Fun.find(gs, Nt.Fn.rt{Ma.Code.act(b)}) == Some{Ma.Fun.act(b)} : Maybe<&2, Nt.Fun>},
  +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +i: Maybe<&2, T.Bytes()>, +k: Ss.Here, at: Begins(run, t, p, s, i), rf: Sa.Rest.fine(b, s, Nil{}), next: Sa.Next.holds(k, Sa.Rest.tree(b, s, Nil{})), +live: Ss.Here.live(Ss.Fix{y, lq, max, st, ps}, k), room: Ss.Here.room(k, 0n), input: Ms.Input.at(i, k), floor: Sa.Floor.at(k),
  steer: Steered(k), slots: Ms.Main.slots(Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, Nil{}, t, k), +zero: Sa.Low.at(k, Ma.Rest.at(), 0n), +big: Nat, +some: Gc.Le(2n, big)) ->
  Sp.Main.next(names, Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, t, Sp.Rests.far(p, s), big, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  (+j, (+p1, (ei, (+op, (+talks, +far))))) = at
  turn.next(n, names, y, lq, max, st, ps, gs, b, sl, cs, q, run, fits, fine, low, found, t, s, p, p1, j, op, talks, k, live, zero,
    opens(Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q, t, s, j, k, rf, next, live, room, some.input(i, j, k, ei, input), floor, steer, slots, zero), Sp.Rests.far(p, s), big, some, far)

# LEMMA: from what the row leaves, for a role with the layout y
def row.next(+n: Nat, +names: B.Names, +y0: Rt.Layout, +ns: Nm.Names, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run,
  +fits: Es.Main.fits(Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, Tu.pays()), +fine: Gc.Layout.fine(y), +low: Gc.Le(39n, Rt.Layout.start(y)), +found: {Nt.Fun.find(gs, Nt.Fn.rt{Ma.Code.act(b)}) == Some{Ma.Fun.act(b)} : Maybe<&2, Nt.Fun>},
  +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +i: Maybe<&2, T.Bytes()>, +h: Ss.Here, +k: Ss.Here, +starts: Starts(s), steady: Steady(s, k), a: Ms.Main.acts(Ms.Built{y0, ns, Tu.pays()}, Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, t, p, s, Nil{}, i, h, k), +big: Nat, +some: Gc.Le(2n, big)) ->
  Sp.Main.next(names, Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, t, Sp.Rests.far(p, s), big, n, Gc.Fn.run(n, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs)):
  match a:
    case Tuple{Tuple{over, Tuple{takes, _}}, Tuple{Tuple{at, Tuple{rf, _}}, Tuple{Tuple{slots, Tuple{steers, Tuple{+zero, input}}}, Tuple{+live, Tuple{room, Tuple{next, floor}}}}}}:
      row.at(n, names, y, lq, max, st, ps, gs, b, sl, cs, q, run, fits, fine, low, found, t, p, s, i, k, begins(s, run, t, p, i, starts, over, takes, at), rf, next, live, room.less(k, room), input, floor, steered(s, y0, ns, h, k, starts, steady, steers), slots,
        (%number.zero(s, starts) : Sa.Low.at(k, Ma.Rest.at(), _); zero), big, some)

# The law
# -------

def acts(+b: Nat, +y: Rt.Layout, +s: Sl.Slots, +collect: Cl.Funs(), +blocks: Cl.Funs(), +fs: Cl.Funs(), h: Gc.Funs.in(Ma.Role.funs(b, y, Tu.pays(), s, collect, blocks), fs)) -> {Nt.Fun.find(fs, Nt.Fn.rt{Ma.Code.act(b)}) == Some{Ma.Fun.act(b)} : Maybe<&2, Nt.Fun>}:
  match h:
    case Tuple{_, Tuple{e, _}}:
      e

def acts.at(+w: Ms.Built, r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +i: Maybe<&2, T.Bytes()>, +h: Ss.Here, +k: Ss.Here, a: Ms.Main.acts(w, r, run, t, p, s, rs, i, h, k)) -> Sa.Rest.is_at(s, run, p, rs):
  match r a:
    case Sa.Role{_, _, _, _, _, _} Tuple{_, Tuple{Tuple{at, _}, _}}:
      at

def fits.fine(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, run: Ro.Run, h: Es.Main.fits(Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, Tu.pays())) -> Gc.Layout.fine(y):
  match run h:
    case Ro.Run{_, _, _, _} Tuple{Tuple{Tuple{lay, _}, _}, _}:
      lay

def fits.low(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +sl: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, run: Ro.Run, h: Es.Main.fits(Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q}, run, Tu.pays())) -> Gc.Le(39n, Rt.Layout.start(y)):
  match run h:
    case Ro.Run{_, _, _, _} Tuple{_, Tuple{Tuple{_, below}, _}}:
      Ek.far.of(sl, y, below)

def role.next(r: Sa.Role, +names: B.Names, +y0: Rt.Layout, +ns: Nm.Names, +run: Ro.Run, built: Ms.Main.built(Ms.Built{y0, ns, Tu.pays()}, names, r), fits: Es.Main.fits(r, run, Tu.pays()),
  +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +i: Maybe<&2, T.Bytes()>, +h: Ss.Here, +k: Ss.Here, +starts: Starts(s), steady: Steady(s, k), +a: Ms.Main.acts(Ms.Built{y0, ns, Tu.pays()}, r, run, t, p, s, rs, i, h, k), +big: Nat, +some: Gc.Le(2n, big), +n: Nat) ->
  Sp.Main.next(names, r, run, t, Sp.Rests.far(p, s), big, n, Sp.Role.call(r, z => Ma.Code.act(z), n, Nil{}, k)):
  match r run built fits a:
    case Sa.Role{Ss.Fix{+y, +lq, +max, +st, +ps}, +gs, +b, +sl, +cs, +q} Ro.Run{+q2, +yp, +i0, +us} Tuple{_, Tuple{_, Tuple{_, Tuple{_, own}}}} +fits +a:
      +r1 = {Sa.Role{Ss.Fix{y, lq, max, st, ps}, gs, b, sl, cs, q} : Sa.Role}
      +run1 = {Ro.Run{q2, yp, i0, us} : Ro.Run}
      +w = {Ms.Built{y0, ns, Tu.pays()} : Ms.Built}
      row.next(n, names, y0, ns, y, lq, max, st, ps, gs, b, sl, cs, q, run1, fits, fits.fine(y, lq, max, st, ps, gs, b, sl, cs, q, run1, fits), fits.low(y, lq, max, st, ps, gs, b, sl, cs, q, run1, fits), acts(b, Sl.Layout.role(y0), sl, Co.Collect.funs(Ma.Code.collect(b), y0), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No()), gs, own), t, p, s, i, h, k, starts, steady,
        (%no.rows(s, run1, p, rs, starts, acts.at(w, r1, run1, t, p, s, rs, i, h, k, a)) : Ms.Main.acts(w, r1, run1, t, p, s, _, i, h, k); a), big, some)

# LEMMA: Act.law where a turn starts
def first(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, is_of: Sp.Main.is_of(~memory, ~limits, src, max, names, r, run),
  +t: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +i: Maybe<&2, T.Bytes()>, +h: Ss.Here, +k: Ss.Here, +starts: Starts(s), steady: Steady(s, k), a: Ms.Main.acts(Sp.Main.made(~memory, Sp.Run.prog(run)), r, run, t, p, s, rs, i, h, k), +big: Nat, +some: Gc.Le(2n, big), +n: Nat) ->
  Sp.Main.next(names, r, run, t, Sp.Rests.far(p, s), big, n, Sp.Role.call(r, z => Ma.Code.act(z), n, Nil{}, k)):
  match run is_of a:
    case Ro.Run{+q, +y, +i0, +us} Tuple{_, Tuple{_, Tuple{_, Tuple{built, fits}}}} a:
      role.next(r, names, memory, Nm.Prog.names(q), Ro.Run{q, y, i0, us}, built, fits, t, p, s, rs, i, h, k, starts, steady, a, big, some, n)

# For the targets
# ---------------

# what Act.law says, for a main that is new or that asked, and with Steady
def First.law(~memory: Rt.Layout, ~limits: Cfg.Limits) -> Type:
  @+src: Rup.Source -> @+max: Nat -> @+names: B.Names -> @+r: Sa.Role -> @+run: Ro.Run -> Sp.Main.is_of(~memory, ~limits, src, max, names, r, run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> @+s: Sa.Rest -> @+rs: List<&2, Sa.Row> -> @+i: Maybe<&2, T.Bytes()> -> @+h: Ss.Here -> @+k: Ss.Here -> @+starts: Starts(s) -> Steady(s, k) ->
  Ms.Main.acts(Sp.Main.made(~memory, Sp.Run.prog(run)), r, run, t, p, s, rs, i, h, k) -> @+big: Nat -> @+some: Gc.Le(2n, big) ->
  @+n: Nat -> Sp.Main.next(names, r, run, t, Sp.Rests.far(p, s), big, n, Sp.Role.call(r, b => Ma.Code.act(b), n, Nil{}, k))

def wasm() -> First.law(~Tune.layout(), ~Tune.limits()):
  +src => +max => +names => +r => +run => is_of => +t => +p => +s => +rs => +i => +h => +k => +starts => steady => a => +big => +some => +n => first(~Tune.layout(), ~Tune.limits(), src, max, names, r, run, is_of, t, p, s, rs, i, h, k, starts, steady, a, big, some, n)

def spirv() -> First.law(~Tus.layout(), ~Tus.limits()):
  +src => +max => +names => +r => +run => is_of => +t => +p => +s => +rs => +i => +h => +k => +starts => steady => a => +big => +some => +n => first(~Tus.layout(), ~Tus.limits(), src, max, names, r, run, is_of, t, p, s, rs, i, h, k, starts, steady, a, big, some, n)
