# The end of the cut of a frame: from the hook to the next call of the program
# ============================================================================
#
# The cut of a frame has pushed the frame g of the source program and calls the hook. The source program gives the value w to g after 1 + m steps more
# (hook_source.bend), and the hook gives the word of the value y, which is like w (main_answer.bend). LEMMA hooked: the program goes on there. This is the
# last part of Cut.law of steps.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../../shared/target.bend as Tg
import ../cut.bend as Cu
import ../slots.bend as Sl
import ./closed.bend as Cl
import ./main_answer.bend as An
import ./main_mark.bend as Mm
import ./main_rests.bend as Mr
import ./main_settle.bend as Se
import ./push_place.bend as Pu
import ./state.bend as St
import ./steps.bend as Sb
import ./talk_held.bend as Th
import ./value_main.bend as Vm

def Ws() -> Data:
  List<&2, Nt.Wd>

def Bs() -> Data:
  List<&2, Fl.Block>

def Fms() -> Data:
  List<&2, Fl.Frame>

# The source program
# ------------------

def Nexts(+s: Fl.Step) -> Data:
  Hp.Ex(Fl.State, u => {s == Fl.Step.next{u} : Fl.Step})

def next.not(-G: Data, -s: Fl.Step, -u: Fl.State, no: {Rf.is_next(s) == False{} : Bool}, e: {s == Fl.Step.next{u} : Fl.Step}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Rf.is_next(s), False{}, Equal.sym(Bool, Rf.is_next(s), True{}, Equal.cong(Fl.Step, Bool, x => Rf.is_next(x), s, Fl.Step.next{u}, e)), no))

# when a run is at a next step, it was at one before
def before(m: Nat, +bs: Bs(), s: Fl.Step, +t: Fl.State, e: {Fl.State.run(1n+m, bs, s) == Fl.Step.next{t} : Fl.Step}) -> Nexts(Fl.State.run(m, bs, s)):
  match m s e:
    case 0n Fl.Step.next{+u} _:
      (u, {==})
    case 1n+(+p) Fl.Step.next{+u} e:
      before(p, bs, Fl.State.step(bs, u), t, e)
    case +p Fl.Step.done{+v} e:
      next.not(Nexts(Fl.State.run(p, bs, Fl.Step.done{v})), Fl.Step.done{v}, t, {==}, e)
    case +p Fl.Step.stuck{} e:
      next.not(Nexts(Fl.State.run(p, bs, Fl.Step.stuck{})), Fl.Step.stuck{}, t, {==}, e)
    case +p Fl.Step.wrong{} e:
      next.not(Nexts(Fl.State.run(p, bs, Fl.Step.wrong{})), Fl.Step.wrong{}, t, {==}, e)

def start.next(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: Fms(), no: {Fl.Step.start(ok, c, vs, fs) == Fl.Step.wrong{} : Fl.Step} -> Empty) -> Nexts(Fl.Step.start(ok, c, vs, fs)):
  match ok:
    case True{}:
      (Fl.State{c, vs, fs}, {==})
    case False{}:
      Empty.absurd(Nexts(Fl.Step.start(False{}, c, vs, fs)), no({==}))

def enter.next(b: Maybe<&2, Fl.Block>, +vs: Fl.Val, +fs: Fms(), no: {Fl.Step.enter(b, Fl.Way.frame{}, vs, fs) == Fl.Step.wrong{} : Fl.Step} -> Empty) -> Nexts(Fl.Step.enter(b, Fl.Way.frame{}, vs, fs)):
  match b:
    case Some{Fl.Block{+f, +w, +n, +c}}:
      start.next(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs, no)
    case None{}:
      Empty.absurd(Nexts(Fl.Step.enter(None{}, Fl.Way.frame{}, vs, fs)), no({==}))

# a value that comes to a frame is a next step or wrong
def ret.next(+bs: Bs(), +w: Fl.Val, g: Fl.Frame, +fs: Fms(), no: {Fl.Step.ret(bs, w, Con{g, fs}) == Fl.Step.wrong{} : Fl.Step} -> Empty) -> Nexts(Fl.Step.ret(bs, w, Con{g, fs})):
  match g:
    case Fl.Frame{+f, +vs}:
      enter.next(Fl.Block.find(bs, f), Fl.Val.con{w, vs}, fs, no)

def ret.call(+bs: Bs(), +w: Fl.Val, g: Fl.Frame, +fs: Fms()) -> {Fl.Step.ret(bs, w, Con{g, fs}) == Ss.Call.step(bs, Ss.Give.call(w, Con{g, fs})) : Fl.Step}:
  match g:
    case Fl.Frame{+f, +vs}:
      {==}

def right.after(+bs: Bs(), +s: Fl.Step, +k: Nat, +u: Fl.Step, +e: {Fl.State.run(k, bs, s) == u : Fl.Step}, right: Vm.Right(bs, s)) -> {u == Fl.Step.wrong{} : Fl.Step} -> Empty:
  h => right(k, Equal.trans(Fl.Step, Fl.State.run(k, bs, s), u, Fl.Step.wrong{}, e, h))

def at.next(+r: Ro.Run, +p: St.Place, +s: Fl.Step, +m: Nat, +v: Fl.Step, +t: Fl.State, +et: {v == Fl.Step.next{t} : Fl.Step}, +at: St.Run.at(r, p, s), +e: {Fl.State.run(1n+m, Pu.Blocks(r), s) == v : Fl.Step}, b: Nexts(Fl.State.run(m, Pu.Blocks(r), s))) -> St.Run.at(r, Pu.Place.more(p, 1n+m), v):
  (+u, +eu) = b
  +a = {Pu.is.at(r, p, s, at) : Pu.Is.at(r, p, s)}
  Pu.run.step(r, p, m, u, v, Pu.run.on(r, p, s, m, Fl.Step.next{u}, a, eu), Pu.run.on(r, p, s, 1n+m, v, a, e))

def at.known(+r: Ro.Run, +p: St.Place, +s: Fl.Step, +m: Nat, +v: Fl.Step, +at: St.Run.at(r, p, s), +e: {Fl.State.run(1n+m, Pu.Blocks(r), s) == v : Fl.Step}, n: Nexts(v)) -> St.Run.at(r, Pu.Place.more(p, 1n+m), v):
  (+t, +et) = n
  at.next(r, p, s, m, v, t, et, at, e, before(m, Pu.Blocks(r), s, t, Equal.trans(Fl.Step, Fl.State.run(1n+m, Pu.Blocks(r), s), v, Fl.Step.next{t}, e, et)))

# FACT: the source program is where it gives w to g, 1 + m steps further
def at.give(+r: Ro.Run, +p: St.Place, +s: Fl.Step, +m: Nat, +w: Fl.Val, +g: Fl.Frame, +fs: Fms(), +at: St.Run.at(r, p, s), +e: {Fl.State.run(1n+m, Pu.Blocks(r), s) == Fl.Step.ret(Pu.Blocks(r), w, Con{g, fs}) : Fl.Step}, right: Vm.Right(Pu.Blocks(r), s)) ->
  St.Run.at(r, Pu.Place.more(p, 1n+m), Ss.Call.step(Pu.Blocks(r), Ss.Give.call(w, Con{g, fs}))):
  +bs = Pu.Blocks(r)
  %ret.call(bs, w, g, fs) : St.Run.at(r, Pu.Place.more(p, 1n+m), _)
  at.known(r, p, s, m, Fl.Step.ret(bs, w, Con{g, fs}), at, e, ret.next(bs, w, g, fs, right.after(bs, s, 1n+m, Fl.Step.ret(bs, w, Con{g, fs}), e, right)))

# The role
# --------

def talks.more(t: Ro.Talk, p: St.Place, +n: Nat, h: St.Main.talks(t, p)) -> St.Main.talks(t, Pu.Place.more(p, n)):
  match t p h:
    case Ro.Talk{_, _, _, _, _, _, _, _} St.Place{_, _, _, _, _, _} h:
      h

def hook.more(r: St.Role, +run: Ro.Run, +p: St.Place, +n: Nat, +y: Fl.Val, +g: Fl.Frame, +rs: List<&2, St.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: Ws(), +h: Ss.Here, k: An.Hook.runs(r, run, p, y, g, rs, t, o, ws, h)) -> An.Hook.runs(r, run, Pu.Place.more(p, n), y, g, rs, t, o, ws, h):
  match r k:
    case St.Role{_, _, _, _, _, _} Tuple{rf, Tuple{ck, Tuple{Tuple{mk, Tuple{z, tk}}, c}}}:
      (rf, (ck, ((mk, (z, talks.more(t, p, n, tk))), c)))

# the numbers that steer main, as main_mark.bend has them
def loose.of(h: Ss.Here, f: St.Free.at(h)) -> Mm.Loose(Mr.Here.mem(h)):
  match h f:
    case Ss.Here{+m, _, _, _, _} Tuple{+d, Tuple{+c, Tuple{+k, Tuple{Tuple{e1, Tuple{e2, e3}}, Tuple{h1, Tuple{h2, h3}}}}}}:
      (d, (c, (k, ((e1, h1), ((e2, h2), (e3, h3))))))

def cut.loose(r: St.Role, +rs: List<&2, St.Row>, +y: Fl.Val, +t: Ro.Talk, h: Ss.Here, k: St.Cut.keeps(r, rs, y, t, h)) -> Mm.Loose(Mr.Here.mem(h)):
  match r h k:
    case St.Role{_, _, _, _, _, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{f, _}:
      loose.of(Ss.Here{m, r, g, new, old}, f)

def hook.loose(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +p: St.Place, +y: Fl.Val, +g: Fl.Frame, +rs: List<&2, St.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: Ws(), +h: Ss.Here,
  k: An.Hook.runs(St.Role{x, gs, b, s, cs, q}, run, p, y, g, rs, t, o, ws, h)) -> Mm.Loose(Mr.Here.mem(h)):
  (_, (ck, _)) = k
  cut.loose(St.Role{x, gs, b, s, cs, q}, rs, y, t, h, ck)

# The steps
# ---------

# u steps are left of n, and at most k are gone
def Left(+k: Nat, +n: Nat, +u: Nat) -> Data:
  Gc.And(Gc.Le(u, n), Gc.Le(n, Nat.add(k, u)))

def left.fuel(+k: Nat, +c: Nat, +big: Nat, +n: Nat, +u: Nat, +le: Gc.Le(Nat.add(k, 3n+c), big), l: Left(k, n, 1n+u)) -> Sb.Fuel(big, n, u):
  (lt, +up) = l
  (K.le.lt(u, n, lt), L.lin([k, c, big, n, u], L.V{3n}, L.P{L.V{2n}, L.V{4n}}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{3n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{4n}}}}], (le, (up, Unit{})), {==}))

def left.few(+k: Nat, +c: Nat, +big: Nat, +n: Nat, +u: Nat, +le: Gc.Le(Nat.add(k, 3n+c), big), +sh: Gc.Lt(u, 2n+c), l: Left(k, n, 1n+u)) -> Gc.Lt(n, big):
  (_, +up) = l
  K.le.lt(n, big, L.lin([k, c, big, n, u], L.P{L.C{1n}, L.V{3n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{3n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{4n}}}}, L.F{L.P{L.C{1n}, L.V{4n}}, L.P{L.C{2n}, L.V{1n}}}], (le, (up, (K.lt.le(u, 2n+c, sh), Unit{}))), {==}))

def left.none(+k: Nat, +c: Nat, +big: Nat, +n: Nat, +le: Gc.Le(Nat.add(k, 3n+c), big), l: Left(k, n, 0n)) -> Gc.Lt(n, big):
  (_, +up) = l
  K.le.lt(n, big, L.lin([k, c, big, n], L.P{L.C{1n}, L.V{3n}}, L.V{2n}, [L.F{L.P{L.V{0n}, L.P{L.C{3n}, L.V{1n}}}, L.V{2n}}, L.F{L.V{3n}, L.P{L.V{0n}, L.C{0n}}}], (le, (up, Unit{})), {==}))

# The program goes on
# -------------------

def far.more(p: St.Place, +m: Nat, +w: Fl.Val, +g: Fl.Frame, +rs: List<&2, St.Row>) -> Sb.Far.less(Sb.Cuts.far(p), Sb.Runs.far(Pu.Place.more(p, 1n+m), St.Now.give{w}, Con{St.Row{g, None{}}, rs})):
  match p:
    case St.Place{+t1, +m1, _, _, _, _}:
      Inr{({==}, Inl{K.le.lt(m1, Nat.add(m1, 1n+m), (%K.add.comm(1n+m, m1) : Gc.Le(1n+m1, _); L.le.up(m, m1)))})}

def goes.of(+x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +m: Nat, +w: Fl.Val, +g: Fl.Frame, +rs: List<&2, St.Row>, +u: Nat, +big: Nat, +n: Nat, +z: Nt.Res, +fu: Sb.Fuel(big, n, u),
  h: Mr.Main.goes(St.Role{x, gs, b, s, cs, q}, run, Pu.Place.more(p, 1n+m), St.Now.give{w}, Con{St.Row{g, None{}}, rs}, t, u, z), mr: Th.Mines.right(run, St.Rows.mines(rs))) -> Sb.Main.goes(St.Role{x, gs, b, s, cs, q}, run, t, Sb.Cuts.far(p), big, n, z):
  (+o, (+ws, (+k, (+e, (+runs, _))))) = h
  (Pu.Place.more(p, 1n+m), (St.Now.give{w}, (Con{St.Row{g, None{}}, rs}, (o, (ws, (k, (u, (e, (fu, (far.more(p, m, w, g, rs), (runs, (Unit{}, mr))))))))))))

def next.few(+names: B.Names, +r: St.Role, +run: Ro.Run, +t: Ro.Talk, +a: Sb.Far, +big: Nat, +n: Nat, +z: Nt.Res, +e: {z == Nt.Res.more{} : Nt.Res}, +lt: Gc.Lt(n, big)) -> Sb.Main.next(names, r, run, t, a, big, n, z):
  Inl{Inl{Inr{(e, lt)}}}

def next.on(+v: Nat, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +m: Nat, +w: Fl.Val, +g: Fl.Frame, +rs: List<&2, St.Row>, +k: Nat, +big: Nat, +n: Nat, +le: Gc.Le(Nat.add(k, 3n+Sl.Slots.most(s)), big), +left: Left(k, n, 1n+v), +z: Nt.Res,
  a: Gc.Alt(Se.Short(v, Sl.Slots.most(s), z), Mr.Main.goes(St.Role{x, gs, b, s, cs, q}, run, Pu.Place.more(p, 1n+m), St.Now.give{w}, Con{St.Row{g, None{}}, rs}, t, v, z)), mr: Th.Mines.right(run, St.Rows.mines(rs))) -> Sb.Main.next(names, St.Role{x, gs, b, s, cs, q}, run, t, Sb.Cuts.far(p), big, n, z):
  match a:
    case Inl{Tuple{+e, +sh}}:
      next.few(names, St.Role{x, gs, b, s, cs, q}, run, t, Sb.Cuts.far(p), big, n, z, e, left.few(k, Sl.Slots.most(s), big, n, v, le, sh, left))
    case Inr{goes}:
      Inr{Inl{goes.of(x, gs, b, s, cs, q, run, t, p, m, w, g, rs, v, big, n, z, left.fuel(k, Sl.Slots.most(s), big, n, v, le, left), goes, mr)}}

def next.of(u: Nat, +names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +t: Ro.Talk, +p: St.Place, +m: Nat, +w: Fl.Val, +g: Fl.Frame, +rs: List<&2, St.Row>, +o: Ss.Go, +ws: Ws(), +h: Ss.Here, +k: Nat, +big: Nat, +n: Nat, +le: Gc.Le(Nat.add(k, 3n+Sl.Slots.most(s)), big), +left: Left(k, n, u),
  ans: @+v: Nat -> Gc.And({Ss.Go.run(0n, o, ws, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res}, Gc.Alt(Se.Short(v, Sl.Slots.most(s), Ss.Go.run(1n+v, o, ws, Ss.Here.state(h), gs)), Mr.Main.goes(St.Role{x, gs, b, s, cs, q}, run, Pu.Place.more(p, 1n+m), St.Now.give{w}, Con{St.Row{g, None{}}, rs}, t, v, Ss.Go.run(1n+v, o, ws, Ss.Here.state(h), gs)))),
  mr: Th.Mines.right(run, St.Rows.mines(rs))) -> Sb.Main.next(names, St.Role{x, gs, b, s, cs, q}, run, t, Sb.Cuts.far(p), big, n, Ss.Go.run(u, o, ws, Ss.Here.state(h), gs)):
  match u left:
    case 0n +left:
      next.few(names, St.Role{x, gs, b, s, cs, q}, run, t, Sb.Cuts.far(p), big, n, Ss.Go.run(0n, o, ws, Ss.Here.state(h), gs), L.fst({Ss.Go.run(0n, o, ws, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res},
        Gc.Alt(Se.Short(0n, Sl.Slots.most(s), Ss.Go.run(1n, o, ws, Ss.Here.state(h), gs)), Mr.Main.goes(St.Role{x, gs, b, s, cs, q}, run, Pu.Place.more(p, 1n+m), St.Now.give{w}, Con{St.Row{g, None{}}, rs}, t, 0n, Ss.Go.run(1n, o, ws, Ss.Here.state(h), gs))), ans(0n)), left.none(k, Sl.Slots.most(s), big, n, le, left))
    case 1n+(+v) +left:
      next.on(v, names, x, gs, b, s, cs, q, run, t, p, m, w, g, rs, k, big, n, le, left, Ss.Go.run(1n+v, o, ws, Ss.Here.state(h), gs), L.snd({Ss.Go.run(0n, o, ws, Ss.Here.state(h), gs) == Nt.Res.more{} : Nt.Res},
        Gc.Alt(Se.Short(v, Sl.Slots.most(s), Ss.Go.run(1n+v, o, ws, Ss.Here.state(h), gs)), Mr.Main.goes(St.Role{x, gs, b, s, cs, q}, run, Pu.Place.more(p, 1n+m), St.Now.give{w}, Con{St.Row{g, None{}}, rs}, t, v, Ss.Go.run(1n+v, o, ws, Ss.Here.state(h), gs))), ans(v)), mr)

# LEMMA: k steps are gone before the hook, and u are left
def hooked(+names: B.Names, +x: Ss.Fix, +gs: Cl.Funs(), +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +c: Tg.Bytes(), +i: Tg.Bytes(), +us: List<&2, Tg.Bytes()>, +t: Ro.Talk, +p: St.Place, +y: Fl.Val, +w: Fl.Val, +term: Ss.T(Fl.Val.is_term(y)), +same: St.Level.same(y, w), +g: Fl.Frame, +rs: List<&2, St.Row>, +o: Ss.Go, +ws: Ws(), +h: Ss.Here,
  +linked: An.Hook.linked(b, s, gs), +fine: Ss.Fix.fine(x), +in: Mr.Slots.fine(x, s), +hook: An.Hook.runs(St.Role{x, gs, b, s, cs, q}, Ro.Run{q, c, i, us}, p, y, g, rs, t, o, ws, h), +z: Fl.Step, +at: St.Run.at(Ro.Run{q, c, i, us}, p, z), +m: Nat, +e: {Fl.State.run(1n+m, Fs.Prog.blocks(q), z) == Fl.Step.ret(Fs.Prog.blocks(q), w, Con{g, St.Rows.real(rs)}) : Fl.Step},
  right: Vm.Right(Fs.Prog.blocks(q), z), mr: Th.Mines.right(Ro.Run{q, c, i, us}, St.Rows.mines(rs)), +k: Nat, +u: Nat, +n: Nat, +big: Nat, +le: Gc.Le(Nat.add(k, 3n+Sl.Slots.most(s)), big), +left: Left(k, n, u)) ->
  Sb.Main.next(names, St.Role{x, gs, b, s, cs, q}, Ro.Run{q, c, i, us}, t, Sb.Cuts.far(p), big, n, Ss.Go.run(u, o, ws, Ss.Here.state(h), gs)):
  +run = {Ro.Run{q, c, i, us} : Ro.Run}
  +r = {St.Role{x, gs, b, s, cs, q} : St.Role}
  +p2 = Pu.Place.more(p, 1n+m)
  +at2 = {at.give(run, p, z, m, w, g, St.Rows.real(rs), at, e, right) : St.Run.at(run, p2, Ss.Call.step(Fs.Prog.blocks(q), Ss.Give.call(w, Con{g, St.Rows.real(rs)})))}
  next.of(u, names, x, gs, b, s, cs, q, run, t, p, m, w, g, rs, o, ws, h, k, big, n, le, left,
    +v => An.answer(x, gs, b, s, cs, q, run, t, p2, y, w, term, same, g, rs, o, ws, h, linked, fine, in, hook.more(r, run, p, 1n+m, y, g, rs, t, o, ws, h, hook), at2, hook.loose(x, gs, b, s, cs, q, run, p, y, g, rs, t, o, ws, h, hook), v), mr)
