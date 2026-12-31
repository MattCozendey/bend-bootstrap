# roles: how a turn of a main starts, and how it ends
# ===================================================
#
# TURN: Rt.turn of a main gets the list of an input, and comes to the first call of the turn, with the mark in Reg.next.
# END: when the last value of a turn comes to the empty stack, Rt.done of a main ends the step. With the bytes of a result it halts. With a
# request it gives the message Last.ask, whose bytes are the request, and keeps the function that takes the response: Main.rests holds again.
# Both say how many steps they take. What the session of the book gives for such an end is Told, a fact on Flow only.

import Base
import ../../target.bend as T
import ../../outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../Pair/role.bend as Ro
import ../codec.bend as Cd
import ../slots.bend as Sl2
import ../pays.bend as Py
import ../main.bend as Ma
import ./closed.bend as Cl
import ./talk_held.bend as Th
import ./state.bend as Sa

# The functions
# -------------

# the numbers of the functions of the runtime that the end of a turn calls: Rt.ensure, Rt.byte, Rt.bits, Rt.bit, Rt.strict, and
# what these call. A role has them as the program does
def Us() -> Cl.Us():
  [2n, 8n, 19n, 20n, 28n, 29n, 30n, 31n, 72n, 73n, 74n, 84n, 85n]

def Fun.off(f: Nt.Fun) -> Nt.Fun:
  match f:
    case Nt.Fun{u, n, c}:
      Nt.Fun{u, n, Ma.Mark.off(c)}

def Is.fun(+gs: Cl.Funs(), +u: Nat, +f: Nt.Fun) -> Data:
  {Nt.Fun.find(gs, Nt.Fn.rt{u}) == Some{f} : Maybe<&2, Nt.Fun>}

# the functions gs of a main with the layout y, whose own ones start at b
def Funs.end(+x: Ss.Fix, +y: Rt.Layout, +gs: Cl.Funs(), +b: Nat, +pays: Py.Pays) -> Data:
  Gc.And(Gc.And(Cl.Agree(Us(), Us(), Ss.Fix.fs(x), gs), Gc.Le(Rt.Rt.start(), b)), Gc.And(Is.fun(gs, Sl.Rt.done(), Fun.off(Rt.Fun.done(y))), Gc.And(Is.fun(gs, Rt.Rt.output(), Ma.Fun.output(b, y)),
    Gc.And(Is.fun(gs, Rt.Rt.turn(), Ma.Fun.turn(pays)), Is.fun(gs, Cd.Code.field.write(Ma.Code.codec(b)), Cd.Fun.field.write(Ma.Code.codec(b)))))))

def Fix.y(x: Ss.Fix) -> Rt.Layout:
  match x:
    case Ss.Fix{y, _, _, _, _}:
      y

# the slots are below the cells, and past the low words of the runtime
def Slots.below(s: Sl2.Slots, +y: Rt.Layout) -> Data:
  match s:
    case Sl2.Slots{+a, +c}:
      Gc.And(Gc.Le(32n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)), Gc.Le(39n, Rt.Layout.start(y))))

# a main whose memory can end: nothing is known of what the engine gives
def Main.fits(r: Sa.Role, +run: Ro.Run, +pays: Py.Pays) -> Data:
  match r run:
    case Sa.Role{+x, +gs, +b, +s, _, +q} Ro.Run{+q2, _, _, _}:
      Gc.And(Gc.And(Ss.Fix.fine(x), {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}), Gc.And(Gc.And(Funs.end(x, Fix.y(x), gs, b, pays), Slots.below(s, Fix.y(x))),
        Gc.And(Sa.Small(Py.Pays.first(pays)), {q == q2 : Fs.Prog})))

def Role.funs(r: Sa.Role) -> List<&2, Nt.Fun>:
  match r:
    case Sa.Role{_, gs, _, _, _, _}:
      gs

def Role.max(r: Sa.Role) -> Nat:
  match r:
    case Sa.Role{x, _, _, _, _, _}:
      Ss.Fix.max(x)

# The session
# -----------

def Tells(+p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +tr: Sn.Session.Trace) -> Type:
  Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

# how the turn t says that the session goes, after the requests asked
def Turn.told(t: Fs.Turn, +p: T.Bytes(), +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +asked: List<&2, T.Bytes()>) -> Type:
  match t:
    case Fs.Turn.halt{out}:
      Tells(p, i, rs, Sn.Session.Trace.halt{asked, out})
    case Fs.Turn.ask{a, _}:
      Tells(p, i, List.take(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), Sn.Session.Trace.yield{List.append(&2, T.Bytes(), asked, [a])})
    case _:
      Unit

# THE PROGRAM q IS THE BOOK p: the turns of its run are the session of p (lemma 7)
def Told(r: Ro.Run) -> Type:
  match r:
    case Ro.Run{+q, +p, +i, +rs}:
      @+t: Nat -> @+n: Nat -> @+m: Nat -> @+k: Maybe<&2, Fl.Val> -> @+j: T.Bytes() -> @+us: List<&2, T.Bytes()> -> @+asked: List<&2, T.Bytes()> ->
      Sa.Turns.at(t, n, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j) -> Turn.told(Fs.Flow.turn(m, Fs.Prog.blocks(q), k, j), p, i, rs, asked)

# WHILE THE PROGRAM RUNS, Reg.next is the mark, so the word at Rest.at is 0. Main.runs of state.bend does not say it
def Main.goes(+r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +n: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here) -> Data:
  Gc.And(Sa.Main.runs(r, run, p, n, rs, t, o, ws, h), Sa.Low.at(h, Ma.Rest.at(), 0n))

# How a turn starts
# -----------------

# the turn that the program waits in, and the input j for it: the first one, or the one after the request that it made last
def Rest.opens(s: Sa.Rest, +run: Ro.Run, +p: Sa.Place, +j: T.Bytes(), +p1: Sa.Place) -> Data:
  match s p:
    case Sa.Rest.new{} Sa.Place{_, _, _, +i, +us, _}:
      Gc.And(Sa.Rest.is_at(Sa.Rest.new{}, run, p, Nil{}), Gc.And({i == j : T.Bytes()}, {p1 == Sa.Place{0n, 1n, None{}, j, us, Nil{}} : Sa.Place}))
    case Sa.Rest.asked{+k} Sa.Place{+t, +m, +f, +i, +vs, +asked}:
      Gc.And(Sa.Rest.is_at(Sa.Rest.asked{k}, run, Sa.Place{t, m, f, i, vs, asked}, Nil{}), Hp.Ex(List<&2, T.Bytes()>, us => Gc.And({vs == Con{j, us} : List<&2, T.Bytes()>}, {p1 == Sa.Place{1n+t, 1n, Some{k}, j, us, asked} : Sa.Place})))
    case _ _:
      Empty

# the steers but for the carry, which Rt.turn sets, and the slots with no offer
def Main.steers(r: Sa.Role, +t: Ro.Talk, +h: Ss.Here) -> Data:
  match r h:
    case Sa.Role{_, _, _, +s, _, _} Ss.Here{+m, +g, +e, +new, +old}:
      Gc.And(Hp.Ex(Nat, d => Hp.Ex(Nat, o => Gc.And(Gc.And(Sa.Low.at(Ss.Here{m, g, e, new, old}, Ma.Dist.at(), d), Sa.Low.at(Ss.Here{m, g, e, new, old}, Ma.Most.at(), o)), Gc.And(Sa.Small(d), {Nt.Nat.fits(o) == True{} : Bool})))),
        Hp.Ex(Th.Seens(), ss => Gc.And(Sa.Table.at(s, ss, Ss.Here{m, g, e, new, old}), Th.Main.has(t, Nil{}, ss, m))))

# what Rt.turn gets in the heap h, with the word w of the input. No offer waits
def Main.opens(r: Sa.Role, +t: Ro.Talk, +s: Sa.Rest, +j: T.Bytes(), +w: Nt.Wd, +h: Ss.Here) -> Data:
  match r:
    case Sa.Role{+x, +gs, +b, +sl, +cs, +q}:
      Gc.And(Sa.Rest.fine(b, s, Nil{}), Gc.And(Sa.Next.holds(h, Sa.Rest.tree(b, s, Nil{})), Gc.And(Gc.And(Ss.Here.tight(x, h), Ss.Here.all(h, Re.Pair.trees(Re.Tree.of(Fs.Bytes.val(j)), Re.Frames.tree(Nil{})), [w, Ts.Turn.frame()])),
        Gc.And(Main.steers(Sa.Role{x, gs, b, sl, cs, q}, t, h), Sa.Low.at(h, Ma.Rest.at(), 0n)))))

# the run e of 1 + n steps: the function that waits is none, and the step ends with no result. Or the first call has n steps
def Turn.goes(r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +n: Nat, +e: Nt.Res) -> Data:
  match r:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.Alt(Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.none(), z} : Nt.Res}),
        Hp.Ex(Ss.Call, c => Hp.Ex(Ss.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Ss.Here, h => Gc.And({e == Ss.Go.run(n, o, ws, Ss.Here.state(h), gs) : Nt.Res},
          Main.goes(Sa.Role{x, gs, b, s, cs, q}, run, p, Sa.Now.call{c}, Nil{}, t, o, ws, h)))))))

# HOW A TURN STARTS: Rt.turn of a main takes one step to the first call, where all of Main.goes is true
def Turn.is_right() -> Type:
  @+r: Sa.Role -> @+run: Ro.Run -> @+pays: Py.Pays -> Main.fits(r, run, pays) ->
  @+t: Ro.Talk -> @+s: Sa.Rest -> @+p: Sa.Place -> @+p1: Sa.Place -> @+j: T.Bytes() -> Rest.opens(s, run, p, j, p1) ->
  @+w: Nt.Wd -> @+h: Ss.Here -> Main.opens(r, t, s, j, w, h) ->
  @+n: Nat -> Turn.goes(r, run, t, p1, n, Gc.Fn.run(1n+n, Nt.Fn.rt{Rt.Rt.turn()}, [w], Ss.Here.state(h), Role.funs(r)))

# How it ends
# -----------

# enough steps for the last value v: one for each part of it, those of a memory that grows two times, and those of the message
def End.steps(+max: Nat, +v: Fl.Val) -> Nat:
  Nat.add(16n, Nat.add(Ds.Done.steps(max, v), Gc.Steps(max)))

def Tell.ask(+a: Nat, +n: Nat) -> Ro.Tell:
  Ro.Tell{Nil{}, Nil{}, Ro.Last.ask{Ro.Spot{a, n}}}

# the state after the request: nothing was offered, and the program waits for the response
def Main.asked(+r: Sa.Role, +run: Ro.Run, +p: Sa.Place, +f: Fl.Val, +h: Ss.Here) -> Ro.Talk -> Type:
  u => Sigma<Sa.Place, p1 => Sa.Main.rests(r, run, u, p1, Sa.Rest.asked{f}, Nil{}, h)>

# the run e with n steps ends the step of a main at the talk t:
def End.goes(+r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +v: Fl.Val, +n: Nat, +e: Nt.Res) -> Type:
  # n is too small,
  Either<Ss.Ends.more(End.steps(Role.max(r), v), n, e),
    # there is no memory, or no result
    Either<Gc.Alt(Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.memory(), z} : Nt.Res}), Hp.Ex(Nt.State, z => {e == Nt.Res.ret{Nt.Status.none(), z} : Nt.Res})),
      # it halts with the output of the session,
      Either<Sigma<Nt.State, z => Sigma<T.Bytes(), out => {e == Nt.Res.ret{Nt.Status.ok(), z} : Nt.Res} & {Nt.State.read(z) == Some{out} : Maybe<&2, T.Bytes()>} &
          (@+due: Bool -> Ro.End.is_right(Oc.Outcome.halt{Nil{}, out}, run, True{}, due, t))>>,
        # or it asks, and the bytes at the spot of its message are the next request of the session. a: the address of the first byte
        Sigma<Ss.Here, h => Sigma<Nat, a => Sigma<Nat, k => Sigma<Fl.Val, f => {e == Nt.Res.ret{Nt.Status.more(), Ss.Here.state(h)} : Nt.Res} &
          {Nt.State.read(Ss.Here.state(h)) == Some{Ro.Tell.bytes(Tell.ask(a, k))} : Maybe<&2, T.Bytes()>} &
          (@+g: Nt.Program -> Ro.Last.is_right(~Sa.Cell, ~Sa.Cell.read, Ro.Last.ask{Ro.Spot{a, k}}, run, True{}, Sa.Cell.at(Ss.Here.state(h), g), t, Main.asked(r, run, p, f, h)))>>>>>>>

# the talk while the program runs: the responses to come, and the requests so far
def Talk.runs(t: Ro.Talk, p: Sa.Place) -> Data:
  match t p:
    case Ro.Talk{_, _, _, _, _, _, +rest, +asked} Sa.Place{_, _, _, _, +us, +before}:
      Gc.And({rest == us : List<&2, T.Bytes()>}, {asked == before : List<&2, T.Bytes()>})

# HOW A TURN ENDS: from the last call of the program, where it gives v to the empty stack
def End.is_right() -> Type:
  @+r: Sa.Role -> @+run: Ro.Run -> @+pays: Py.Pays -> Main.fits(r, run, pays) -> Told(run) ->
  @+t: Ro.Talk -> @+p: Sa.Place -> Talk.runs(t, p) -> @+c: Sa.Now -> @+v: Fl.Val -> {Sa.Now.on(c, Nil{}) == Ss.Call.done{v} : Ss.Call} ->
  @+o: Ss.Go -> @+ws: List<&2, Nt.Wd> -> @+h: Ss.Here -> Main.goes(r, run, p, c, Nil{}, t, o, ws, h) ->
  @+n: Nat -> End.goes(r, run, t, p, v, n, Ss.Go.run(n, o, ws, Ss.Here.state(h), Role.funs(r)))
