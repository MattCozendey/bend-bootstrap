# roles: what a helper does with one row of commands
# ==================================================
#
# The step of a helper starts at Rt.run with the row (Ro.Says.bytes) in the memory. The commands change the slots and the queue as the
# talk changes. Then Ins.go goes on with the call that did not come to its end, or with Fun.next: Work.goes is what they get.

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../names.bend as Nm
import ../slots.bend as Sl
import ../cut.bend as Cu
import ../worker.bend as Wo
import ./names_spec.bend as Ns
import ./slots_table.bend as St
import ./field_spec.bend as S
import ./call_spec.bend as C
import ./talk_held.bend as Th
import ./queue_spec.bend as Q
import ./queue_laws.bend as Ql
import ./mark.bend as Mk
import ./state.bend as Sa
import ./main_row_spec.bend as Ms

# The program
# -----------

# the slots end where the cells of the role start, and start after all words that a helper has
def Slots.fit(+y: Rt.Layout) -> Data:
  Gc.And(Gc.Le(40n, Rt.Layout.start(y)), Ms.Slots.fit(y))

# r is the role that Wo.Worker.of makes. y: the layout of the target; ns: the names of the program
def Work.built(+y: Rt.Layout, +ns: Nm.Names, +names: B.Names, r: Sa.Role) -> Data:
  match r:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Gc.And({Ms.Role.y(Sa.Role{x, gs, b, s, cs, q}) == Sl.Layout.role(y) : Rt.Layout}, Gc.And({s == Sl.Slots.of(y) : Sl.Slots}, Slots.fit(y))),
        Gc.And(Gc.And(Ns.Names.fine(ns), Hp.Ex(List<&2, B.Func>, us => Gc.And({names == Ns.Names.of(ns, us) : B.Names}, C.Cuts.named(cs, ns, us)))),
          Gc.And(Ss.Fix.fine(x), Gc.And({Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.run()}) == Some{Wo.Fun.run(b)} : Maybe<&2, Nt.Fun>}, Gc.Funs.in(Wo.Role.funs(b, y, ns, Wo.Cuts.parts(cs, ns)), gs)))))

# Before
# ------

# before the first row: both sides know nothing, no slot was used and no call is there
def Work.new(r: Sa.Role, t: Ro.Talk, +h: Ss.Here) -> Data:
  match r t h:
    case Sa.Role{+x, _, _, +s, _, _} Ro.Talk{+got, _, _, _, +open, +work, _, _} Ss.Here{+m, +g, +e, +new, +old}:
      Gc.And(Gc.And({got == Nil{} : Ro.Blocks()}, Gc.And({open == Nil{} : Ro.Table(Ro.Open)}, {work == Nil{} : Ro.Table(Pa.Offer)})),
        Gc.And(Gc.And(Th.Table(Nil{}, Nil{}, m, new, old, Sl.Slots.states(s), Sl.Slots.most(s)), Gc.And({Nt.Mem.get(m, Wo.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, {Nt.Mem.get(m, Wo.First.at()) == Nt.Wd.num{0n} : Nt.Wd})),
          Gc.And(Ss.Here.live(x, Ss.Here{m, g, e, new, old}), Gc.And({Mk.Regs.next(g) == Nt.Wd.nil{} : Nt.Wd}, Sa.Spans.at(Ss.Here{m, g, e, new, old})))))

# WHAT A HELPER HAS WHEN ITS STEP STARTS
def Work.steps(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here) -> Data:
  Gc.And(Sa.Work.talk(t), Gc.Alt(Gc.And(Sa.Work.rests(r, t, us, run, c, qs, h), Sa.Bottom.at(h)),
    Gc.And({run == Nil{} : List<&2, Th.Call>}, Gc.And({c == Sa.Stop.none{} : Sa.Stop}, Work.new(r, t, h)))))

# After
# -----

# the slots, as in Sa.Work.keeps
def Work.slots(r: Sa.Role, +t: Ro.Talk, +run: List<&2, Th.Call>, +qs: Th.Nexts(), h: Ss.Here) -> Data:
  match r h:
    case Sa.Role{_, _, _, +s, +cs, _} Ss.Here{+m, +g, +e, +new, +old}:
      Hp.Ex(Th.Seens(), ss => Gc.And(Sa.Table.at(s, ss, Ss.Here{m, g, e, new, old}), Th.Worker.has(t, cs, run, Nil{}, qs, ss, m)))

def Next.nil(h: Ss.Here) -> Data:
  match h:
    case Ss.Here{_, +r, _, _, _}:
      {Mk.Regs.next(r) == Nt.Wd.nil{} : Nt.Wd}

# the call that runs is the one that did, or nobody needs it any more
def Run.stays(+run: List<&2, Th.Call>, +c: Sa.Stop, +run2: List<&2, Th.Call>, +c2: Sa.Stop) -> Data:
  Gc.Alt(Gc.And({run2 == run : List<&2, Th.Call>}, {c2 == c : Sa.Stop}), Gc.And({run2 == Nil{} : List<&2, Th.Call>}, {c2 == Sa.Stop.none{} : Sa.Stop}))

# WHAT GOES ON GETS, in the heap k, for the new talk u. No call is done, and Reg.next is nil. The calls us are those of the old talk: the call that
# still runs is in both. The word Made.at is as it was, since nothing sets it before a call or a collection does
def Work.goes(r: Sa.Role, +u: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here, +k: Ss.Here) -> Data:
  match r:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      Gc.And(Gc.And(Sa.Work.talk(u), Gc.And(Work.slots(Sa.Role{x, gs, b, s, cs, q}, u, run, qs, k), Sa.Stop.fine(run, c, cs, Ss.Fix.bs(x), us))),
        Gc.And(Gc.And(Sa.Low.at(k, Wo.Done.at(), 0n), Gc.And(Sa.Low.at(k, Wo.Turns.at(), 0n), Gc.And(Ms.Low.stays(h, k, Wo.Made.at()), Sa.Made.at(run, k)))), Gc.And(Ss.Here.tight(x, k), Gc.And(Next.nil(k), Sa.Floor.at(k)))))

# a stop with a cell goes on
def Resumes(r: Sa.Role, +c: Sa.Stop, k: Ss.Here, +f: Nat, +e: Nt.Res) -> Data:
  match r k:
    case Sa.Role{_, +gs, +b, _, _, _} Ss.Here{+m, +g, +i, +new, +old}:
      Gc.And({Nt.Mem.get(m, Wo.Base.at()) == Nt.Wd.adr{Gc.Regs.hp(g)} : Nt.Wd}, Hp.Ex(Nt.Wd, w => Gc.And(Ah.Holds(Sa.Stop.tree(b, c), m, new, old, w),
        {e == Gc.Fn.run(f, Nt.Fn.rt{Wo.Code.resume(b, Sa.Stop.words(c))}, [w], Ss.Here.state(Ss.Here{m, g, i, new, old}), gs) : Nt.Res})))

# the function that goes on. The count of the words of a call starts at Reg.hp
def Starts(r: Sa.Role, c: Sa.Stop, +k: Ss.Here, +f: Nat, +e: Nt.Res) -> Data:
  match r c:
    case Sa.Role{_, +gs, +b, _, _, _} Sa.Stop.none{}:
      {e == Gc.Fn.run(f, Nt.Fn.rt{Wo.Code.next(b)}, Nil{}, Ss.Here.state(k), gs) : Nt.Res}
    case r1 Sa.Stop.next{}:
      Resumes(r1, Sa.Stop.next{}, k, f, e)
    case r1 Sa.Stop.refused{}:
      Resumes(r1, Sa.Stop.refused{}, k, f, e)
    case r1 Sa.Stop.at{+d}:
      Resumes(r1, Sa.Stop.at{d}, k, f, e)

# Runs
# ----

# steps for a row of n bytes, with c slots: a command goes through the row and the slots, and a put, a free and a trim of the queue
# take four for each slot (Ql.Steps)
def Row.steps(+n: Nat, +c: Nat) -> Nat:
  Nat.add(Nat.mul(16n, n), Nat.add(64n, Nat.mul(4n, c)))

# what the run e comes to, with q steps: the step ends with no result, which a role always may. Or a function goes on after one step for each
# command and two more
def Row.goes(+r: Sa.Role, +u: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +ss: List<&2, Ro.Say<T.Bytes()>>, +h: Ss.Here, +q: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Hp.Ex(Nt.State, t => {e == Nt.Res.ret{Nt.Status.none(), t} : Nt.Res}),
    Hp.Ex(List<&2, Th.Call>, run2 => Hp.Ex(Sa.Stop, c2 => Hp.Ex(Th.Nexts(), qs2 => Hp.Ex(Ss.Here, k => Hp.Ex(Nat, f =>
      Gc.And({q == Nat.add(2n+List.length(&2, Ro.Say<T.Bytes()>, ss), f) : Nat}, Gc.And(Run.stays(run, c, run2, c2), Gc.And(Work.goes(r, u, us, run2, c2, qs2, h, k), Starts(r, c2, k, f, e))))))))))

# The calls that wait
# -------------------
#
# The laws of queue_laws.bend, as the row needs them: with the call that runs after them, and with the words that stay as they were.

# the words of a reader (0 to 30), Made.at and the j words from the address e on are in n as in m
def Stays(+m: St.Mem(), +n: St.Mem(), +e: Nat, +j: Nat) -> Data:
  Gc.And({Hp.Mem.words(31n, n, 0n) == Hp.Mem.words(31n, m, 0n) : St.Mem()}, Gc.And({Nt.Mem.get(n, Wo.Made.at()) == Nt.Mem.get(m, Wo.Made.at()) : Nt.Wd}, {Hp.Mem.words(j, n, e) == Hp.Mem.words(j, m, e) : St.Mem()}))

# e is past the slots
def Place.past(p: Q.Place, +e: Nat) -> Data:
  match p:
    case Q.Place{_, +a, _, _, _, _, _, _, _}:
      +c = U32.to_nat(Sl.Slots.count())
      Gc.And(Gc.Le(40n, a), Gc.Le(Nat.add(c, Nat.add(a, c)), e))

def Submitted(+p: Q.Place, +u: Ro.Talk, +run: List<&2, Th.Call>, +m: St.Mem(), +e: Nat, +j: Nat, +r: Nt.Res) -> Data:
  Gc.Alt({r == Nt.Res.ret{Nt.Wd.none{}, Q.Place.state(p, m)} : Nt.Res},
    Hp.Ex(St.Mem(), n => Hp.Ex(Th.Nexts(), qs => Gc.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Q.Place.state(p, n)} : Nt.Res}, Gc.And(Q.Knows(p, u, run, qs, n), Gc.And(Q.Keeps(p, m, n), Stays(m, n, e, j)))))))

def Canceled(+p: Q.Place, +u: Ro.Talk, +run: List<&2, Th.Call>, +m: St.Mem(), +e: Nat, +j: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(St.Mem(), n => Hp.Ex(Th.Nexts(), qs => Gc.And(Gc.Alt(Gc.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Q.Place.state(p, n)} : Nt.Res}, Q.Knows(p, u, run, qs, n)),
    Gc.And({r == Nt.Res.ret{Nt.Wd.num{0n}, Nt.State.set(Q.Place.state(p, n), Nt.Reg.next(), Nt.Wd.nil{})} : Nt.Res}, Q.Knows(p, u, Nil{}, qs, n))), Gc.And(Q.Keeps(p, m, n), Stays(m, n, e, j)))))

# helper.submit
def Submits() -> Type:
  @+p: Q.Place -> @+fine: Q.Place.fine(p) -> @+t: Ro.Talk -> @+run: List<&2, Th.Call> -> @+qs: Th.Nexts() -> @+m: St.Mem() -> @+knows: Q.Knows(p, t, run, qs, m) -> @+k: U32 -> @+o: Pa.Offer -> @+u: Ro.Talk -> @+cl: List<&2, Ro.Claim> ->
  @+said: {Ro.Talk.submit(t, k, Some{Ro.Landed{Ro.Talk.got(t), Some{B.Item.call{o}}}}) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>} -> @+w: Nt.Wd -> @+held: Q.Call.held(p, o, m, w) ->
  @+e: Nat -> @+j: Nat -> @+past: Place.past(p, e) -> @+q: Nat -> @+steps: Gc.Le(Q.Steps(), q) -> Submitted(p, u, run, m, e, j, Q.Place.run(p, q, b => Wo.Code.submit(b), [S.Wd.u32(k), w], m))

# helper.cancel
def Cancels() -> Type:
  @+p: Q.Place -> @+fine: Q.Place.fine(p) -> @+t: Ro.Talk -> @+run: List<&2, Th.Call> -> @+qs: Th.Nexts() -> @+m: St.Mem() -> @+knows: Q.Knows(p, t, run, qs, m) -> @+k: U32 -> @+u: Ro.Talk -> @+cl: List<&2, Ro.Claim> ->
  @+said: {Ro.Talk.cancel(t, k) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>} ->
  @+e: Nat -> @+j: Nat -> @+past: Place.past(p, e) -> @+q: Nat -> @+steps: Gc.Le(Q.Steps(), q) -> Canceled(p, u, run, m, e, j, Q.Place.run(p, q, b => Wo.Code.cancel(b), [S.Wd.u32(k)], m))

# THE ROW OF A HELPER: for each right row ss, the step of a helper comes to the call that did not end or to Fun.next, with the new talk; or it
# gives no result
def Row.is_right() -> Type:
  @+y: Rt.Layout -> @+ns: Nm.Names -> @+names: B.Names -> @+r: Sa.Role -> Work.built(y, ns, names, r) ->
  @+t: Ro.Talk -> @+us: Ro.Table(Pa.Offer) -> @+run: List<&2, Th.Call> -> @+c: Sa.Stop -> @+qs: Th.Nexts() -> @+h: Ss.Here -> Work.steps(r, t, us, run, c, qs, h) ->
  @+ss: List<&2, Ro.Say<T.Bytes()>> -> @+u: Ro.Talk -> @+cl: List<&2, Ro.Claim> -> {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>} ->
  @+a: Nat -> Ms.Row.there(Ms.Role.y(r), ss, a, h) ->
  @+q: Nat -> Gc.Le(Row.steps(By.len(Ro.Says.bytes(ss)), Ms.Role.slots(r)), q) ->
  Row.goes(r, u, us, run, c, ss, h, q, Gc.Fn.run(q, Nt.Fn.rt{Rt.Rt.run()}, [Nt.Wd.adr{a}, Nt.Wd.num{By.len(Ro.Says.bytes(ss))}], Ss.Here.state(h), Ms.Role.funs(r)))
