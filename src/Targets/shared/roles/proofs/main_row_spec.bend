# roles: what a main does with one row of commands
# ================================================
#
# The step of a main starts at Rt.run with the row (Ro.Says.bytes) in the memory, and what it did not ask for changed since the
# last step: only a collection can have moved the cells (state.bend, Main.rests). The commands of the row change the slots as the
# talk changes, and the list of the input goes to a low word. Then Fun.act goes on: Main.acts is what it gets.

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../names.bend as Nm
import ../block.bend as Bl
import ../slots.bend as Sl
import ../collect.bend as Co
import ../pays.bend as Py
import ../main.bend as Ma
import ./names_spec.bend as Ns
import ./talk_held.bend as Th
import ./state.bend as Sa

# The program
# -----------

# y: the layout of the target. ns: the names of the program
type Built is Data:
  Built{y: Rt.Layout, ns: Nm.Names, pays: Py.Pays}

# the slots are past the low words of main, and end where the cells of the role start
def Slots.fit(+y: Rt.Layout) -> Data:
  +c = U32.to_nat(Sl.Slots.count())
  Gc.And(Gc.Le(1n+Ma.Most.at(), Rt.Layout.start(y)), {Rt.Layout.start(Sl.Layout.role(y)) == Nat.add(c, Nat.add(Rt.Layout.start(y), c)) : Nat})

def Pays.fit(p: Py.Pays) -> Data:
  match p:
    case Py.Pays{_, +work, _, +least, _, _}:
      Gc.And(Sa.Small(work), {Nt.Nat.fits(least) == True{} : Bool})

def Role.y(r: Sa.Role) -> Rt.Layout:
  match r:
    case Sa.Role{Ss.Fix{y, _, _, _, _}, _, _, _, _, _}:
      y

# r is the role that Ma.Main.of makes
def Main.built(w: Built, +names: B.Names, r: Sa.Role) -> Data:
  match w r:
    case Built{+y, +ns, +pays} Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Gc.And({Role.y(Sa.Role{x, gs, b, s, cs, q}) == Sl.Layout.role(y) : Rt.Layout}, Gc.And({s == Sl.Slots.of(y) : Sl.Slots}, Slots.fit(y))), Gc.And(Gc.And(Pays.fit(pays), Gc.And(Ns.Names.fine(ns), Hp.Ex(List<&2, B.Func>, us => {names == Ns.Names.of(ns, us) : B.Names}))),
        Gc.And(Ss.Fix.fine(x), Gc.And({Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.run()}) == Some{Ma.Fun.run(b)} : Maybe<&2, Nt.Fun>},
          Gc.Funs.in(Ma.Role.funs(b, Sl.Layout.role(y), pays, s, Co.Collect.funs(Ma.Code.collect(b), y), Bl.Block.funs(Ma.Code.block(b), ns, Bl.No())), gs)))))

# Before
# ------

# the n bytes of the row ss are at the address a, past all slots and below the cells to come. There is room for two words for each byte, and for
# three: Rt.alloc asks for the former, and the latter counts for the row of no command. For it a collection of a role leaves an empty nursery
def Row.there(+y: Rt.Layout, +ss: List<&2, Ro.Say<T.Bytes()>>, +a: Nat, h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +r, _, _, _}:
      +bs = Ro.Says.bytes(ss)
      +n = By.len(bs)
      Gc.And(By.words(bs, m, a), Gc.And(Gc.And({Nt.Nat.fits(n) == True{} : Bool}, Gc.Le(Rt.Layout.start(y), a)), Gc.And(Gc.Le(Nat.add(Nt.Byte.words(n), a), Gc.Regs.hp(r)),
        Gc.And(Gc.Regs.room(r, Nat.add(n, n)), Gc.Regs.room(r, 3n)))))

# the frame below all others
def Bottom.at(h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame())

# before the first row no low word is known, and the talk is new
def New.keeps(r: Sa.Role, t: Ro.Talk, +h: Ss.Here) -> Data:
  match r t:
    case Sa.Role{_, _, _, +s, _, _} Ro.Talk{+got, _, _, _, +open, +work, _, _}:
      Gc.And(Hp.Ex(Th.Seens(), ss => Sa.Table.at(s, ss, h)), Gc.And({got == Nil{} : Ro.Blocks()}, Gc.And({open == Nil{} : Ro.Table(Ro.Open)}, {work == Nil{} : Ro.Table(Pa.Offer)})))

def Main.new(r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, +rs: List<&2, Sa.Row>, +h: Ss.Here) -> Data:
  match r:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Sa.Main.talk(t, Sa.Rest.new{}, p, rs), Gc.And(Sa.Rest.is_at(Sa.Rest.new{}, run, p, rs), Gc.And(New.keeps(Sa.Role{x, gs, b, s, cs, q}, t, h), Gc.And(Ss.Here.live(x, h), Sa.Next.holds(h, Gc.Tree.leaf{Nt.Wd.nil{}})))))

# WHAT A MAIN HAS WHEN ITS STEP STARTS
def Main.steps(r: Sa.Role, +run: Ro.Run, +t: Ro.Talk, +p: Sa.Place, s: Sa.Rest, +rs: List<&2, Sa.Row>, +h: Ss.Here) -> Data:
  match s:
    case Sa.Rest.new{}:
      Main.new(r, run, t, p, rs, h)
    case Sa.Rest.offered{+c}:
      Gc.And(Sa.Main.rests(r, run, t, p, Sa.Rest.offered{c}, rs, h), Bottom.at(h))
    case Sa.Rest.waits{+v}:
      Gc.And(Sa.Main.rests(r, run, t, p, Sa.Rest.waits{v}, rs, h), Bottom.at(h))
    case Sa.Rest.asked{+k}:
      Gc.And(Sa.Main.rests(r, run, t, p, Sa.Rest.asked{k}, rs, h), Bottom.at(h))

# After
# -----

def Say.input(s: Ro.Say<T.Bytes()>, more: Maybe<&2, T.Bytes()>) -> Maybe<&2, T.Bytes()>:
  match s:
    case Ro.Say.begin{i}:
      Some{i}
    case Ro.Say.response{i}:
      Some{i}
    case _:
      more

# the bytes that the row gives to the program
def Says.input(ss: List<&2, Ro.Say<T.Bytes()>>) -> Maybe<&2, T.Bytes()>:
  match ss:
    case Nil{}:
      None{}
    case Con{s, rest}:
      Say.input(s, Says.input(rest))

# the low word has the list of these bytes
def Input.at(i: Maybe<&2, T.Bytes()>, h: Ss.Here) -> Data:
  match i h:
    case Some{+j} Ss.Here{+m, _, _, +new, +old}:
      Ah.Holds(Re.Tree.of(Fs.Bytes.val(j)), m, new, old, Nt.Mem.get(m, Ma.Word.at()))
    case None{} _:
      Unit

# what the program takes from them. us: the responses that are left
def Rest.takes(s: Sa.Rest, +i: Maybe<&2, T.Bytes()>, p: Sa.Place, +us: List<&2, T.Bytes()>) -> Data:
  match s p:
    case Sa.Rest.new{} Sa.Place{_, _, _, +j, +vs, _}:
      Gc.And({i == Some{j} : Maybe<&2, T.Bytes()>}, {vs == us : List<&2, T.Bytes()>})
    case Sa.Rest.asked{_} Sa.Place{_, _, _, _, +vs, _}:
      Hp.Ex(T.Bytes(), a => Gc.And({i == Some{a} : Maybe<&2, T.Bytes()>}, {vs == Con{a, us} : List<&2, T.Bytes()>}))
    case Sa.Rest.offered{_} Sa.Place{_, _, _, _, +vs, _}:
      Gc.And({i == None{} : Maybe<&2, T.Bytes()>}, {vs == us : List<&2, T.Bytes()>})
    case Sa.Rest.waits{_} Sa.Place{_, _, _, _, +vs, _}:
      Gc.And({i == None{} : Maybe<&2, T.Bytes()>}, {vs == us : List<&2, T.Bytes()>})

def Now.ended(n: Th.Now) -> Data:
  match n:
    case Th.Now.open{}:
      Empty
    case Th.Now.local{}:
      Unit
    case Th.Now.value{_}:
      Unit

# the offer on top has its answer when the program waits for it
def Rest.ended(s: Sa.Rest, rs: List<&2, Sa.Row>) -> Data:
  match s rs:
    case Sa.Rest.waits{_} Con{Sa.Row{_, Some{Sa.Held{_, _, _, _, Th.Mine{_, n}}}}, _}:
      Now.ended(n)
    case Sa.Rest.waits{_} Con{Sa.Row{_, None{}}, _}:
      Empty
    case Sa.Rest.waits{_} Nil{}:
      Empty
    case Sa.Rest.new{} _:
      Unit
    case Sa.Rest.offered{_} _:
      Unit
    case Sa.Rest.asked{_} _:
      Unit

# the word a is in k as it was in h
def Low.stays(h: Ss.Here, k: Ss.Here, +a: Nat) -> Data:
  match h k:
    case Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _}:
      {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}

def Steers.stay(+h: Ss.Here, +k: Ss.Here) -> Data:
  Gc.And(Low.stays(h, k, Ma.Dist.at()), Gc.And(Low.stays(h, k, Ma.Carry.at()), Low.stays(h, k, Ma.Most.at())))

# the numbers that steer main. The first command sets two of them, and Rt.turn the third one
def Steers(s: Sa.Rest, w: Built, +h: Ss.Here, +k: Ss.Here) -> Data:
  match s w:
    case Sa.Rest.new{} Built{_, _, +pays}:
      Gc.And(Sa.Low.at(k, Ma.Dist.at(), Py.Pays.work(pays)), Sa.Low.at(k, Ma.Most.at(), Py.Pays.least(pays)))
    case Sa.Rest.offered{_} _:
      Steers.stay(h, k)
    case Sa.Rest.waits{_} _:
      Steers.stay(h, k)
    case Sa.Rest.asked{_} _:
      Steers.stay(h, k)

# the slots, as in Main.keeps
def Main.slots(r: Sa.Role, +rs: List<&2, Sa.Row>, +t: Ro.Talk, h: Ss.Here) -> Data:
  match r h:
    case Sa.Role{_, _, _, +s, _, _} Ss.Here{+m, +g, +e, +new, +old}:
      Hp.Ex(Th.Seens(), ss => Gc.And(Sa.Table.at(s, ss, Ss.Here{m, g, e, new, old}), Th.Main.has(t, Sa.Rows.mines(rs), ss, m)))

# the talk at the end of a row
def Talk.over(t: Ro.Talk, p: Sa.Place) -> Data:
  match t p:
    case Ro.Talk{_, _, _, +wait, _, _, _, +asked} Sa.Place{_, _, _, _, _, +before}:
      Gc.And({wait == Ro.Wait.none{} : Ro.Wait}, {asked == before : List<&2, T.Bytes()>})

def Talk.rest(t: Ro.Talk) -> List<&2, T.Bytes()>:
  match t:
    case Ro.Talk{_, _, _, _, _, _, rest, _}:
      rest

# WHAT Fun.act GETS, in the heap k: the state between two steps for the new talk u, with the answers in the rows rs, the input i in its
# low word, and room for the cell of a frame of the join. h: the heap at the start of the step
def Main.acts(w: Built, r: Sa.Role, +run: Ro.Run, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +i: Maybe<&2, T.Bytes()>, +h: Ss.Here, +k: Ss.Here) -> Data:
  match r:
    case Sa.Role{+x, +gs, +b, +sl, +cs, +q}:
      Gc.And(Gc.And(Talk.over(u, p), Gc.And(Rest.takes(s, i, p, Talk.rest(u)), Rest.ended(s, rs))), Gc.And(Gc.And(Sa.Rest.is_at(s, run, p, rs), Gc.And(Sa.Rest.fine(b, s, rs), Sa.Rows.fine(cs, run, rs))),
        Gc.And(Gc.And(Main.slots(Sa.Role{x, gs, b, sl, cs, q}, rs, u, k), Gc.And(Steers(s, w, h, k), Gc.And(Sa.Low.at(k, Ma.Rest.at(), Sa.Rest.number(s)), Input.at(i, k)))),
          Gc.And(Ss.Here.live(x, k), Gc.And(Ss.Here.room(k, 3n), Gc.And(Sa.Next.holds(k, Sa.Rest.tree(b, s, rs)), Bottom.at(k)))))))

# rs and qs differ only by the answers of the offers
def Rows.same(rs: List<&2, Sa.Row>, qs: List<&2, Sa.Row>) -> Data:
  match rs qs:
    case Nil{} Nil{}:
      Unit
    case Con{Sa.Row{+f, None{}}, rest} Con{Sa.Row{+g, None{}}, more}:
      Gc.And({f == g : Fl.Frame}, Rows.same(rest, more))
    case Con{Sa.Row{+f, Some{Sa.Held{+c, +path, +k, +real, Th.Mine{+o, _}}}}, rest} Con{Sa.Row{+g, Some{+h}}, more}:
      Gc.And({f == g : Fl.Frame}, Gc.And(Hp.Ex(Th.Now, n => {h == Sa.Held{c, path, k, real, Th.Mine{o, n}} : Sa.Held}), Rows.same(rest, more)))
    case _ _:
      Empty

# Runs
# ----

# steps for a row of n bytes, with c slots. No loop of the code is longer than the row and the slots
def Row.steps(+n: Nat, +c: Nat) -> Nat:
  Nat.add(Nat.mul(16n, n), 64n+c)

def Role.slots(r: Sa.Role) -> Nat:
  match r:
    case Sa.Role{_, _, _, s, _, _}:
      Sl.Slots.most(s)

# what the run e comes to, with q steps: the step ends with no result, which a role always may. Or Fun.act goes on after one step for
# each command and two more
def Row.goes(+w: Built, +r: Sa.Role, +run: Ro.Run, +u: Ro.Talk, +p: Sa.Place, +s: Sa.Rest, +rs: List<&2, Sa.Row>, +ss: List<&2, Ro.Say<T.Bytes()>>, +h: Ss.Here, +q: Nat, +e: Nt.Res) -> Type:
  match r:
    case Sa.Role{+x, +gs, +b, +sl, +cs, +qr}:
      Either<Sigma<Nt.State, t => {e == Nt.Res.ret{Nt.Status.none(), t} : Nt.Res}>,
        Sigma<List<&2, Sa.Row>, qs => Sigma<Ss.Here, k => Sigma<Nat, f =>
          {q == Nat.add(2n+List.length(&2, Ro.Say<T.Bytes()>, ss), f) : Nat} & {e == Gc.Fn.run(f, Nt.Fn.rt{Ma.Code.act(b)}, Nil{}, Ss.Here.state(k), gs) : Nt.Res} &
          Rows.same(rs, qs) & Main.acts(w, Sa.Role{x, gs, b, sl, cs, qr}, run, u, p, s, qs, Says.input(ss), h, k) & Th.Mines.right(run, Sa.Rows.mines(qs))>>>>

def Role.funs(r: Sa.Role) -> List<&2, Nt.Fun>:
  match r:
    case Sa.Role{_, gs, _, _, _, _}:
      gs

# THE ROW OF A MAIN: for each right row ss, with true claims, the step of a main comes to Fun.act with the new talk, or gives no result
def Row.is_right() -> Type:
  @+w: Built -> @+names: B.Names -> @+r: Sa.Role -> Main.built(w, names, r) ->
  @+run: Ro.Run -> @+t: Ro.Talk -> @+p: Sa.Place -> @+s: Sa.Rest -> @+rs: List<&2, Sa.Row> -> @+h: Ss.Here -> Main.steps(r, run, t, p, s, rs, h) -> Th.Mines.right(run, Sa.Rows.mines(rs)) ->
  @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+u: Ro.Talk -> @+cs: List<&2, Ro.Claim> -> {Ro.Says.hear(ss, True{}, names, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>} -> Ro.Claims.hold(run, cs) ->
  @+a: Nat -> Row.there(Role.y(r), ss, a, h) ->
  @+q: Nat -> Gc.Le(Row.steps(By.len(Ro.Says.bytes(ss)), Role.slots(r)), q) ->
  Row.goes(w, r, run, u, p, s, rs, ss, h, q, Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Role.funs(r)))
