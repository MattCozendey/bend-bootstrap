# The premises of the steps hold together: one small program, whose offer is taken
# ===============================================================================
#
# The program calls A, whose value 5 goes to the frame F. The block of F pushes the frame G with this value and calls H, whose value 7 goes to G. So
# H is the call beside: the first lane offers F while it is in A, and the lane 1 runs H. Each def below applies one of the steps to this program.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_small.bend as Sm
import ./lanes_state.bend as T
import ./lanes_tasks.bend as Tk
import ./lanes_tasks_entries.bend as Te
import ./lanes_tasks_steps.bend as Ts
import ./lanes_tasks_waits.bend as Tw
import ./lanes_tasks_gets.bend as Tg
import ./lanes_tasks_said.bend as Td
import ./lanes_all.bend as S
import ./lanes_all_proof.bend as P
import ./lanes_all_more.bend as M
import ./lanes_far.bend as Fa
import ./lanes_offer_real.bend as R
import ./lanes_end.bend as E
import ./lanes_end_proof.bend as Ep

# The program
# -----------

def Five() -> Fl.Val:
  Fl.Val.nat{5n}

def Seven() -> Fl.Val:
  Fl.Val.nat{7n}

def A() -> Nt.Fn:
  Nt.Fn.rt{100n}

def F() -> Nt.Fn:
  Nt.Fn.rt{101n}

def H() -> Nt.Fn:
  Nt.Fn.rt{102n}

def G() -> Nt.Fn:
  Nt.Fn.rt{103n}

def Bs() -> T.Blocks():
  [Fl.Block{A(), Fl.Way.run{}, 0n, Fl.Code.ret{Fl.Atom.imm{Five()}}}, Fl.Block{F(), Fl.Way.frame{}, 1n, Fl.Code.push{G(), [Fl.Atom.loc{0n}], Fl.Code.jump{H(), Nil{}}}},
    Fl.Block{H(), Fl.Way.run{}, 0n, Fl.Code.ret{Fl.Atom.imm{Seven()}}}, Fl.Block{G(), Fl.Way.frame{}, 2n, Fl.Code.ret{Fl.Atom.loc{0n}}}]

def One(v: Fl.Val) -> Fl.Val:
  Fl.Val.con{v, Fl.Val.nil{}}

def Fr() -> Fl.Frame:
  Fl.Frame{F(), Fl.Val.nil{}}

# the call beside, with the value v in G
def Bes(+v: Fl.Val) -> Nc.Beside:
  Nc.Beside{Fl.Code.jump{H(), Nil{}}, One(v), [0n], Fl.Frame{G(), One(v)}, [0n, 1n], Nil{}}

def Off() -> T.Offer:
  T.Offer{Fr(), Bes(Fl.Val.opq{})}

# the calls of the program, one after another
def Call.a() -> Ss.Call:
  Ss.Call.block{A(), Fl.Way.run{}, Fl.Val.nil{}, [Fr()]}

def Call.f() -> Ss.Call:
  Ss.Give.call(Five(), [Fr()])

def Call.h(+v: Fl.Val) -> Ss.Call:
  Ss.Call.block{H(), Fl.Way.run{}, Fl.Val.nil{}, [Fl.Frame{G(), One(v)}]}

def Call.g(+v: Fl.Val) -> Ss.Call:
  Ss.Give.call(Seven(), [Fl.Frame{G(), One(v)}])

def Start() -> Fl.Step:
  Ss.Call.step(Bs(), Call.a())

def comes.off() -> T.Offer.comes(Bs(), Off()):
  (1n, {==})

def fine.off() -> T.Offer.fine(Bs(), Off()):
  Inl{comes.off()}

# One task after another
# ----------------------

def Ent(p: T.Phase) -> List<&2, T.Entry>:
  [T.Entry{1n, Off(), p, Nil{}}]

def Task.a(es: List<&2, T.Entry>) -> T.Task:
  T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Call.a()}, es}

def Helper() -> T.Task:
  T.Task.new(1n, Off(), Nil{}, 1n)

def Parked() -> T.Task:
  T.Task{None{}, T.Hand.parks{}, T.Point.waits{1n, Off(), Bes(Five()), Nil{}}, Nil{}}

def offers(+p: T.Phase, q: {Tk.Phase.is_self(p) == False{} : Bool}) -> T.Task.fine(Bs(), Start(), Task.a(Ent(p))):
  match p:
    case T.Phase.open{}:
      ((0n, {==}), (({==}, {==}), ({==}, ((fine.off(), (Nil{}, {==})), Unit{}))))
    case T.Phase.given{}:
      ((0n, {==}), (({==}, {==}), ({==}, ((fine.off(), (Nil{}, {==})), Unit{}))))
    case T.Phase.self{_}:
      K.ft(T.Task.fine(Bs(), Start(), Task.a(Ent(p))), q)

# a new task for the offer
def shown.new() -> T.Task.fine(Bs(), Start(), Helper()):
  Ts.new()(Bs(), Start(), None{}, T.Hand.runs{0n}, T.Point.call{Call.a()}, Nil{}, Nil{}, 1n, Off(), T.Phase.given{}, Nil{}, 1n, {==}, offers(T.Phase.given{}, {==}))

# A gave 5: the first lane is at F, with its offer
def shown.goes() -> T.Task.fine(Bs(), Start(), T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Call.f()}, Ent(T.Phase.given{})}):
  Ts.goes()(Bs(), Start(), None{}, 0n, Call.a(), Call.f(), Ent(T.Phase.given{}), 0n, Fl.State{Fl.Code.ret{Fl.Atom.imm{Five()}}, Fl.Val.nil{}, [Fr()]}, offers(T.Phase.given{}, {==}), ({==}, (Inl{{==}}, {==})), ({==}, {==}), Unit{}, ((Nil{}, {==}), Unit{}))

# the helper came from F to H
def shown.helper() -> T.Task.fine(Bs(), Start(), T.Task{Some{T.Own{1n, Off(), Nil{}}}, T.Hand.runs{1n}, T.Point.call{Call.h(Fl.Val.opq{})}, Nil{}}):
  Ts.goes()(Bs(), Start(), Some{T.Own{1n, Off(), Nil{}}}, 1n, T.Offer.enter(Off(), Nil{}), Call.h(Fl.Val.opq{}), Nil{}, 1n, Fl.State{Fl.Code.jump{H(), Nil{}}, One(Fl.Val.opq{}), [Fl.Frame{G(), One(Fl.Val.opq{})}]}, shown.new(), ({==}, (Inl{{==}}, {==})), ({==}, {==}), Inl{(comes.off(), {==})}, Unit{})

# F got 5, and somebody else has H
def shown.waits() -> Either<Tk.Task.wrong(Bs(), Start(), None{}), Sigma<Nc.Beside, r => T.Task.fine(Bs(), Start(), T.Task{None{}, T.Hand.parks{}, T.Point.waits{1n, Off(), r, Nil{}}, Nil{}}) &
  T.Comes.above(Bs(), T.Beside.go(r, Nil{}), Ss.Call.step(Bs(), Call.h(Five())), Nc.Beside.frames(r, Nil{})) & T.On(T.Call.frames(Call.h(Five())), Nc.Beside.frames(r, Nil{})) &
    Sigma<Nat, k => {Nc.Frame.beside(k, Bs(), [0n], Fr(), Five()) == Some{r} : Maybe<&2, Nc.Beside>}>>>:
  Tw.waits()(Bs(), Start(), None{}, 0n, Five(), Nil{}, Nil{}, 1n, Off(), T.Phase.given{}, 1n, Fl.State{Fl.Code.jump{H(), Nil{}}, One(Five()), [Fl.Frame{G(), One(Five())}]}, Call.h(Five()), T.Hand.parks{}, {==}, {==}, comes.off(), shown.goes(), ({==}, (Inl{{==}}, {==})), ({==}, {==}))

def frame.at(i: Nat, h: {Nc.Holes.has([0n, 1n], i) == False{} : Bool}) -> {Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, One(Fl.Val.opq{})}, i) == Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, One(Five())}, i) : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      {==}
    case 1n:
      K.ft({Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, One(Fl.Val.opq{})}, 1n) == Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, One(Five())}, 1n) : Maybe<&2, Fl.Val>}, h)
    case 2n+_:
      {==}

def like() -> Nc.Beside.is_like(T.Offer.beside(Off()), Bes(Five())):
  ({==}, ({==}, ({==}, ({==}, (({==}, +i => h => Tw.hole.at(i, Fl.Val.nil{}, Fl.Val.opq{}, Five(), h)), ({==}, +i => h => frame.at(i, h)))))))

# the same with this r: it is the case that the program is in
def parked() -> T.Task.fine(Bs(), Start(), Parked()):
  ((2n, {==}), ((comes.off(), (like(), {==})), Unit{}))

# the value of H, on all frames
def said() -> T.Said.one(Bs(), Off(), Seven()):
  (comes.off(), ((Nil{}, (Fl.Code.ret{Fl.Atom.loc{0n}}, ({==}, (2n, ({==}, ((Nil{}, {==}), (Nil{}, {==}))))))), {==}))

def shown.said() -> Either<Tk.Task.wrong(Bs(), Start(), Some{T.Own{1n, Off(), Nil{}}}), T.Said.one(Bs(), Off(), Seven())>:
  Td.said()(Bs(), Start(), 1n, Off(), Nil{}, 1n, Seven(), Nil{}, (2n, ({==}, ((Nil{}, {==}), (Nil{}, {==})))), (Inr{(comes.off(), Inr{((2n, ({==}, ((Nil{}, {==}), (Nil{}, {==})))), (Nil{}, {==}))})}, (({==}, {==}), Unit{})))

def shown.gets() -> Either<Tk.Task.wrong(Bs(), Start(), None{}), T.Task.fine(Bs(), Start(), T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Call.g(Five())}, Nil{}})>:
  Td.gets()(Bs(), Start(), None{}, T.Hand.parks{}, 1n, Off(), Bes(Five()), Nil{}, Nil{}, 0n, Seven(), parked(), said())

def shown.alone() -> T.Task.fine(Bs(), Start(), T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Call.h(Five())}, [T.Entry{1n, Off(), T.Phase.self{Bes(Five())}, Nil{}}]}):
  Tg.alone()(Bs(), Start(), None{}, T.Hand.parks{}, 1n, Off(), Bes(Five()), Nil{}, Nil{}, Call.h(Five()), parked(), ({==}, {==}), (1n, ({==}, (Nil{}, {==}))), (Nil{}, {==}))

def shown.less() -> T.Entries.fine(Nil{}, Bs(), Start(), T.Point.call{Call.f()}, 0n):
  Te.fewer()(Bs(), Start(), T.Point.call{Call.f()}, 0n, Ent(T.Phase.given{}), 1n, ({==}, ((fine.off(), (Nil{}, {==})), Unit{})))

def shown.low() -> Tk.Entries.low(Nil{}, Nil{}):
  Te.first()(Bs(), Start(), 0n, Five(), Fr(), Nil{}, Nil{}, T.Entry{1n, Off(), T.Phase.given{}, Nil{}}, ({==}, ((fine.off(), (Nil{}, {==})), Unit{})))

# All tasks together
# ------------------

def All.of(ts: S.Tasks(), ss: List<&2, T.Said>, ck: Maybe<&2, Ss.Call>) -> Type:
  T.All.fine(Bs(), Start(), T.All{ts, ss, ck})

def begin() -> All.of([Task.a(Nil{})], Nil{}, None{}):
  P.back.of(Bs(), Start(), Call.a(), ((0n, {==}), ({==}, {==})))

def shown.check() -> All.of([Task.a(Nil{})], Nil{}, Some{Call.a()}):
  P.check()(Bs(), Start(), 0n, Call.a(), Nil{}, Nil{}, Nil{}, None{}, begin())

def shown.offer() -> All.of([Task.a(Ent(T.Phase.open{}))], Nil{}, Some{Call.a()}):
  M.offer()(Bs(), Start(), Nil{}, None{}, T.Hand.runs{0n}, T.Point.call{Call.a()}, Nil{}, Nil{}, Nil{}, Some{Call.a()}, 1n, Off(), T.Phase.open{}, Nil{}, shown.check(), {==}, offers(T.Phase.open{}, {==}))

# the offer is given to the lane 1
def shown.swap() -> All.of([Task.a(Ent(T.Phase.given{}))], Nil{}, Some{Call.a()}):
  P.swap()(Bs(), Start(), Nil{}, Task.a(Ent(T.Phase.open{})), Task.a(Ent(T.Phase.given{})), Nil{}, Nil{}, Some{Call.a()}, shown.offer(), (({==}, ({==}, ({==}, (Inl{{==}}, Unit{})))), {==}), offers(T.Phase.given{}, {==}))

# THE OFFER IS TAKEN: two lanes are at work
def shown.add() -> All.of([Task.a(Ent(T.Phase.given{})), Helper()], Nil{}, Some{Call.a()}):
  M.add()(Bs(), Start(), Task.a(Ent(T.Phase.given{})), Nil{}, Nil{}, Some{Call.a()}, 1n, Off(), Nil{}, 1n, shown.swap(), Inl{{==}}, shown.new(), {==}, {==})

# the first lane parks at H, as the lane 1 has it
def shown.park() -> All.of([Parked(), Helper()], Nil{}, Some{Call.a()}):
  P.swap()(Bs(), Start(), Nil{}, Task.a(Ent(T.Phase.given{})), Parked(), [Helper()], Nil{}, Some{Call.a()}, shown.add(), (({==}, (Unit{}, ({==}, (Inl{{==}}, Unit{})))), {==}), parked())

# the lane 1 has the value
def shown.end() -> All.of([Parked()], [T.Said{1n, Off(), Seven()}], Some{Call.a()}):
  M.end()(Bs(), Start(), Parked(), Nil{}, Nil{}, Nil{}, Some{Call.a()}, 1n, Off(), Nil{}, T.Hand.runs{1n}, T.Point.call{T.Offer.enter(Off(), Nil{})}, Nil{}, Seven(), shown.park(), said())

def shown.same() -> {Off() == Off() : T.Offer}:
  P.same()(Bs(), Start(), Nil{}, None{}, T.Hand.parks{}, 1n, Off(), Bes(Five()), Nil{}, Nil{}, Nil{}, [T.Said{1n, Off(), Seven()}], Some{Call.a()}, Off(), shown.end(), Inl{{==}})

# the first lane is back, with this value for G
def shown.take() -> All.of([T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Call.g(Five())}, Nil{}}], [T.Said{1n, Off(), Seven()}], Some{Call.a()}):
  P.take()(Bs(), Start(), Nil{}, Parked(), T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Call.g(Five())}, Nil{}}, Nil{}, [T.Said{1n, Off(), Seven()}], Some{Call.a()}, 0n, shown.end(), ({==}, ({==}, ({==}, Unit{}))), {==}, {==}, ((4n, {==}), (({==}, {==}), Unit{})))

def shown.drop() -> All.of([Task.a(Ent(T.Phase.given{}))], Nil{}, Some{Call.a()}):
  M.drop()(Bs(), Start(), Task.a(Ent(T.Phase.given{})), Nil{}, Helper(), Nil{}, Nil{}, Some{Call.a()}, shown.add())

def shown.stop() -> All.of([Task.a(Nil{})], Nil{}, None{}):
  P.stop()(Bs(), Start(), T.All{[Task.a(Ent(T.Phase.given{})), Helper()], Nil{}, Some{Call.a()}}, shown.add())

def shown.back() -> All.of([Task.a(Nil{})], Nil{}, None{}):
  P.back()(Bs(), Start(), T.All{[Parked(), Helper()], Nil{}, Some{Call.a()}}, shown.park())

# The program ends with 7 while the lane 1 still works for the offer
def Last() -> T.Task:
  T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Ss.Call.done{Seven()}}, Nil{}}

def last() -> All.of([Last(), Helper()], Nil{}, Some{Call.a()}):
  ((((5n, {==}), (({==}, Unit{}), Unit{})), (shown.new(), Unit{})), (Unit{}, (({==}, (Unit{}, ({==}, ({==}, {==})))), ((Unit{}, Unit{}), ((0n, {==}), ({==}, {==}))))))

def shown.turn() -> Ep.Ended(Bs(), Start(), Seven(), Last(), [Helper()], Nil{}, Some{Call.a()}, Nil{}):
  Ep.end()(Bs(), Start(), Nil{}, None{}, T.Hand.runs{0n}, Seven(), Nil{}, [Helper()], Nil{}, Some{Call.a()}, last())

def shown.next() -> T.All.fine(Bs(), Start(), E.Alone(Call.a())):
  Ep.start()(Bs(), Call.a(), ({==}, {==}))

# Another program, whose only block gets stuck
def Stuck.bs() -> T.Blocks():
  [Fl.Block{A(), Fl.Way.run{}, 0n, Fl.Code.stuck{}}]

def Stuck.call() -> Ss.Call:
  Ss.Call.block{A(), Fl.Way.run{}, Fl.Val.nil{}, Nil{}}

def Stuck.start() -> Fl.Step:
  Ss.Call.step(Stuck.bs(), Stuck.call())

def shown.over() -> T.Comes(Stuck.bs(), Stuck.start(), Fl.Step.stuck{}) &
  (@+n: Nat -> @+e: Fl.Step -> {Fl.State.run(n, Stuck.bs(), Stuck.start()) == e : Fl.Step} -> {E.Step.is_over(e) == True{} : Bool} -> {e == Fl.Step.stuck{} : Fl.Step}):
  Ep.over()(Stuck.bs(), Stuck.start(), Nil{}, T.Hand.runs{0n}, Stuck.call(), Nil{}, Nil{}, Nil{}, None{}, 0n, Fl.State{Fl.Code.stuck{}, Fl.Val.nil{}, Nil{}}, Ep.start()(Stuck.bs(), Stuck.call(), ({==}, {==})), {==}, {==})

# The frame of the program waits where the block of A ends
def held.a() -> R.Held([Fr()], None{}, Bs(), Start()):
  (Inr{Inr{(0n, (Fl.State{Fl.Code.ret{Fl.Atom.imm{Five()}}, Fl.Val.nil{}, [Fr()]}, (Call.f(), (Nil{}, (Nil{}, ({==}, ({==}, {==})))))))}}, Unit{})

# The offer that the lane 1 takes is one of the program, and so is its task
def shown.real(+id: Nat) -> R.Task.real(Bs(), Start(), T.Task.new(id, Off(), Nil{}, 1n)):
  R.new()(Bs(), Start(), 1n, id, Off(), Nil{}, R.entry()(Bs(), Start(), None{}, T.Hand.runs{0n}, T.Point.call{Call.a()}, Nil{}, Nil{}, 1n, Off(), T.Phase.given{}, Nil{}, {==}, offers(T.Phase.given{}, {==}), (Unit{}, (held.a(), Sm.few(Bs(), Start(), Call.a(), {==})))))

# The first call of the program, with what the law block says of it
def shown.far() -> T.Task.fine(Bs(), Start(), T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Call.f()}, Ent(T.Phase.given{})}):
  Fa.far()(Bs(), Start(), None{}, 0n, Call.a(), Call.f(), Ent(T.Phase.given{}), 0n, Fl.State{Fl.Code.ret{Fl.Atom.imm{Five()}}, Fl.Val.nil{}, [Fr()]}, offers(T.Phase.given{}, {==}), (({==}, (Nil{}, {==})), ({==}, Inl{{==}})), ({==}, {==}), Unit{}, ((Nil{}, {==}), Unit{}))
