# roles: a value of a helper is right for each real call
# ======================================================
#
# A note that a call is ready asks for Offer.gives of role.bend: the value is right for each real call that the sent one can stand for. FACT gives: for
# such a call t take a list of real calls with t at the ticket. The helper is right for this list too, and its message is the same one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Np
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../target.bend as T
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ../cut.bend as Cu
import ./talk_held.bend as Th
import ./role_fine.bend as Rf
import ./never.bend as Nv
import ./state.bend as Sa
import ./steps.bend as Sp
import ./go_spec.bend as Gs
import ./main_row_spec.bend as Ms
import ./work_row_spec.bend as Ws
import ./work_chain.bend as Ch
import ./work_real.bend as Re
import ./work_lists.bend as Li
import ./work_pull.bend as Pu
import ./work_one.bend as On
import ./work_report.bend as Rp

# Real calls
# ----------

# each call of the list is one that the run has itself
def Real(+run: Ro.Run, ws: Li.Tab()) -> Data:
  match ws:
    case Nil{}: Unit
    case Con{Ro.Row{_, +o}, rest}: Gc.And(Li.Own(run, o), Real(run, rest))

# a list for work with only such calls
def Reals(+run: Ro.Run, +work: Li.Tab()) -> Data:
  Hp.Ex(Li.Tab(), ws => Gc.And(Sa.Works.same(work, ws), Real(run, ws)))

def reals.con(+run: Ro.Run, +k: U32, +o: Pa.Offer, +rest: Li.Tab(), a: Re.Stands(run, o), b: Reals(run, rest)) -> Reals(run, Con{Ro.Row{k, o}, rest}):
  match a b:
    case Tuple{+u, +s} Tuple{+ws, Tuple{sm, rl}}: (Con{Ro.Row{k, u}, ws}, (({==}, (Re.stands.like(run, o, u, s), sm)), ((o, s), rl)))

# FACT: the claims give one
def reals(work: Li.Tab(), +run: Ro.Run, h: Sa.Works.stand(run, work)) -> Reals(run, work):
  match work h:
    case Nil{} _: (Nil{}, (Unit{}, Unit{}))
    case Con{Ro.Row{+k, +o}, +rest} Tuple{a, b}: reals.con(run, k, o, rest, a, reals(rest, run, b))

def real.if(b: Bool, +run: Ro.Run, +o: Pa.Offer, +m: Maybe<&2, Pa.Offer>, a: Li.Own(run, o), h: Li.Got(run, m, None{})) -> Li.Got(run, Bool.pick(Maybe<&2, Pa.Offer>, b, Some{o}, m), None{}):
  match b:
    case True{}: Inr{a}
    case False{}: h

def real.at(ws: Li.Tab(), +run: Ro.Run, +k: U32, h: Real(run, ws)) -> Li.Got(run, Li.Get(ws, k), None{}):
  match ws h:
    case Nil{} _: Unit{}
    case Con{Ro.Row{+j, +o}, +rest} Tuple{a, b}: real.if(U32.is_eq(j, k), run, o, Li.Get(rest, k), a, real.at(rest, run, k, b))

def real.from(rows: Li.Tab(), +run: Ro.Run, +ws: Li.Tab(), +h: Real(run, ws)) -> Li.From.on(rows, run, ws, Nil{}):
  match rows:
    case Nil{}: Unit{}
    case Con{Ro.Row{+k, _}, +rest}: (real.at(ws, run, k, h), real.from(rest, run, ws, h))

def nil.wrong(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, h: On.Wrongs(cs, bs, Nil{})) -> Empty:
  (_, (+o, (e, _))) = h
  K.none.some(Pa.Offer, Empty, o, e)

# FACT: no call of such a list is wrong
def real.fine(~memory: Rt.Layout, ~limits: Cfg.Limits, nv: Nv.Never(~limits), kd: Sp.Kinds.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +ws: Li.Tab(), +h: Real(run, ws), w: Sa.Works.wrong(r, ws)) -> Empty:
  nil.wrong(Sa.Role.cuts(r), Ch.Role.bs(r), On.wrong.open(r, Nil{}, On.wrong.back(~memory, ~limits, nv, kd, src, max, names, r, run, of, ws, Nil{}, real.from(ws, run, ws, h), w)))

# Another call for a ticket
# -------------------------

def Sub(ws: Li.Tab(), +k: U32, +t: Pa.Offer) -> Li.Tab():
  match ws:
    case Nil{}: Nil{}
    case Con{Ro.Row{+j, x}, +rest}: Bool.pick(Li.Tab(), U32.is_eq(j, k), Con{Ro.Row{j, t}, rest}, Con{Ro.Row{j, x}, Sub(rest, k, t)})

def sub.real.if(b: Bool, +run: Ro.Run, +j: U32, +x: Pa.Offer, +rest: Li.Tab(), +k: U32, +t: Pa.Offer, a: Li.Own(run, x), +m: Real(run, rest), +h: Li.Own(run, t), g: Real(run, Sub(rest, k, t))) -> Real(run, Bool.pick(Li.Tab(), b, Con{Ro.Row{j, t}, rest}, Con{Ro.Row{j, x}, Sub(rest, k, t)})):
  match b:
    case True{}: (h, m)
    case False{}: (a, g)

def sub.real(ws: Li.Tab(), +run: Ro.Run, +k: U32, +t: Pa.Offer, h: Real(run, ws), +g: Li.Own(run, t)) -> Real(run, Sub(ws, k, t)):
  match ws h:
    case Nil{} _: Unit{}
    case Con{Ro.Row{+j, +x}, +rest} Tuple{a, +m}: sub.real.if(U32.is_eq(j, k), run, j, x, rest, k, t, a, m, g, sub.real(rest, run, k, t, m, g))

# the list with t at k is one for work, and has t there
def Subbed(+work: Li.Tab(), +ws: Li.Tab(), +k: U32, +t: Pa.Offer) -> Data:
  Gc.And(Sa.Works.same(work, ws), {Li.Get(ws, k) == Some{t} : Maybe<&2, Pa.Offer>})

def sub.later(+i: U32, +o1: Pa.Offer, +x: Pa.Offer, +rest: Li.Tab(), +more: Li.Tab(), +k: U32, +t: Pa.Offer, +e: {U32.is_eq(i, k) == False{} : Bool}, a: Sa.Offer.same(o1, x), h: Subbed(rest, Sub(more, k, t), k, t)) -> Subbed(Con{Ro.Row{i, o1}, rest}, Con{Ro.Row{i, x}, Sub(more, k, t)}, k, t):
  (b, g) = h
  (({==}, (a, b)), (%Equal.sym(Bool, U32.is_eq(i, k), False{}, e) : {Bool.pick(Maybe<&2, Pa.Offer>, _, Some{x}, Li.Get(Sub(more, k, t), k)) == Some{t} : Maybe<&2, Pa.Offer>}; g))

def sub.if(b: Bool, +i: U32, +o1: Pa.Offer, +x: Pa.Offer, +rest: Li.Tab(), +more: Li.Tab(), +k: U32, +o: Pa.Offer, +t: Pa.Offer, +e: {U32.is_eq(i, k) == b : Bool}, +l: Sa.Offer.same(o, t), +a: Sa.Offer.same(o1, x), +s: Sa.Works.same(rest, more), +q: {Bool.pick(Maybe<&2, Pa.Offer>, b, Some{o1}, Li.Get(rest, k)) == Some{o} : Maybe<&2, Pa.Offer>},
  next: {Li.Get(rest, k) == Some{o} : Maybe<&2, Pa.Offer>} -> Subbed(rest, Sub(more, k, t), k, t)) -> Subbed(Con{Ro.Row{i, o1}, rest}, Bool.pick(Li.Tab(), b, Con{Ro.Row{i, t}, more}, Con{Ro.Row{i, x}, Sub(more, k, t)}), k, t):
  match b e q:
    case True{} +e1 +q1: (({==}, ((%Equal.sym(Pa.Offer, o1, o, K.some.inj(Pa.Offer, o1, o, q1)) : Sa.Offer.same(_, t); l), s)), (%Equal.sym(Bool, U32.is_eq(i, k), True{}, e1) : {Bool.pick(Maybe<&2, Pa.Offer>, _, Some{t}, Li.Get(more, k)) == Some{t} : Maybe<&2, Pa.Offer>}; {==}))
    case False{} +e1 q1: sub.later(i, o1, x, rest, more, k, t, e1, a, next(q1))

def sub.at(work: Li.Tab(), ws: Li.Tab(), +k: U32, +o: Pa.Offer, +t: Pa.Offer, +l: Sa.Offer.same(o, t), h: Sa.Works.same(work, ws), +q: {Li.Get(work, k) == Some{o} : Maybe<&2, Pa.Offer>}) -> Subbed(work, Sub(ws, k, t), k, t):
  match work ws h q:
    case Nil{} +ws1 _ q1: K.none.some(Pa.Offer, Subbed(Nil{}, Sub(ws1, k, t), k, t), o, q1)
    case Con{Ro.Row{+i, +o1}, +rest} Con{Ro.Row{+j, +x}, +more} Tuple{+e, Tuple{+a, +s}} +q1:
      %e : Subbed(Con{Ro.Row{i, o1}, rest}, Sub(Con{Ro.Row{_, x}, more}, k, t), k, t)
      sub.if(U32.is_eq(i, k), i, o1, x, rest, more, k, o, t, {==}, l, a, s, q1, q2 => sub.at(rest, more, k, o, t, l, s, q2))
    case Con{+x, +rest} Nil{} h1 _: Empty.absurd(Subbed(Con{x, rest}, Nil{}, k, t), h1)

# The step, in one value
# ----------------------

# a step of a helper: the program, the talk t before and the talk u after the row ss, the state before it, and the steps
type Step is Data:
  Step{src: Rup.Source, max: Nat, names: B.Names, r: Sa.Role, run: Ro.Run, t: Ro.Talk, u: Ro.Talk, st: Nt.State, ss: List<&2, Ro.Say<T.Bytes()>>, cl: List<&2, Ro.Claim>, f: Nat}

def Step.src(c: Step) -> Rup.Source:
  match c:
    case Step{src, _, _, _, _, _, _, _, _, _, _}: src

def Step.max(c: Step) -> Nat:
  match c:
    case Step{_, max, _, _, _, _, _, _, _, _, _}: max

def Step.names(c: Step) -> B.Names:
  match c:
    case Step{_, _, names, _, _, _, _, _, _, _, _}: names

def Step.r(c: Step) -> Sa.Role:
  match c:
    case Step{_, _, _, r, _, _, _, _, _, _, _}: r

def Step.run(c: Step) -> Ro.Run:
  match c:
    case Step{_, _, _, _, run, _, _, _, _, _, _}: run

def Step.t(c: Step) -> Ro.Talk:
  match c:
    case Step{_, _, _, _, _, t, _, _, _, _, _}: t

def Step.u(c: Step) -> Ro.Talk:
  match c:
    case Step{_, _, _, _, _, _, u, _, _, _, _}: u

def Step.st(c: Step) -> Nt.State:
  match c:
    case Step{_, _, _, _, _, _, _, st, _, _, _}: st

def Step.ss(c: Step) -> List<&2, Ro.Say<T.Bytes()>>:
  match c:
    case Step{_, _, _, _, _, _, _, _, ss, _, _}: ss

def Step.cl(c: Step) -> List<&2, Ro.Claim>:
  match c:
    case Step{_, _, _, _, _, _, _, _, _, cl, _}: cl

def Step.f(c: Step) -> Nat:
  match c:
    case Step{_, _, _, _, _, _, _, _, _, _, f}: f

# what is known of it
def Fine(~memory: Rt.Layout, ~limits: Cfg.Limits, +c: Step) -> Data:
  Gc.And(Sp.Work.is_of(~memory, ~limits, Step.src(c), Step.max(c), Step.names(c), Step.r(c), Step.run(c)), Gc.And(On.State(memory, Step.r(c), Step.run(c), Step.t(c), Step.st(c)), Gc.And(On.Few(Step.r(c), Step.ss(c)),
    Gc.And({Ro.Says.hear(Step.ss(c), False{}, Step.names(c), Step.t(c)) == Some{Ro.Heard{Step.u(c), Step.cl(c)}} : Maybe<&2, Ro.Heard>}, Pu.Owns(Step.run(c), Step.cl(c))))))

def fine.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +c: Step, h: Fine(~memory, ~limits, c)) -> Sp.Work.is_of(~memory, ~limits, Step.src(c), Step.max(c), Step.names(c), Step.r(c), Step.run(c)):
  (a, _) = h
  a

def Prog(~memory: Rt.Layout, +c: Step) -> Nt.Program:
  Ch.Prog(~memory, Step.src(c))

def Turn(~memory: Rt.Layout, +c: Step) -> Nt.Turn:
  Nt.Program.turn(Step.f(c), Prog(~memory, c), Ro.Says.bytes(Step.ss(c)), Step.st(c))

def Rounds(+c: Step) -> Nat:
  Nat.add(Ws.Row.steps(On.Length(Step.ss(c)), Ms.Role.slots(Step.r(c))), Step.f(c))

# the laws for one list, and once more those that say that a real call is not wrong
def Laws(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +n: Nat) -> Type:
  Sp.Never.law(~limits) & Sp.Kinds.law(~limits) & Sp.Never.law(~limits) & Sp.Kinds.law(~limits) & Sp.Work.enter.law(~memory, ~limits, ~enter) & Ch.Many(~memory, ~limits, ~steps, 1n+n) & Sp.Rest.law(~memory, ~limits) & Gs.Go.law(~memory, ~limits, ~steps) & Ws.Row.is_right() & Sp.Answer.law(~limits)

def Shown(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Step, +ws: Li.Tab(), +y: Maybe<&2, Nat>) -> Data:
  On.Shown(Step.names(c), Prog(~memory, c), Step.r(c), Step.u(c), ws, y, Step.f(c), On.Most(Step.r(c), Step.ss(c), enter(Step.r(c))(On.Length(Step.ss(c))), y, steps(Step.r(c))), Turn(~memory, c))

# FACT: one list, with a step in one value
def one(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, nv: Sp.Never.law(~limits), kd: Sp.Kinds.law(~limits), en: Sp.Work.enter.law(~memory, ~limits, ~enter), +c: Step, laws: Ch.Many(~memory, ~limits, ~steps, 1n+Rounds(c)), rest: Sp.Rest.law(~memory, ~limits), go: Gs.Go.law(~memory, ~limits, ~steps), rw: Ws.Row.is_right(),
  h: Fine(~memory, ~limits, c), +ws: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(Step.u(c)), ws), +y: Maybe<&2, Nat>, +kn: Ch.Known(y, Step.r(c), ws)) -> Shown(~memory, ~limits, ~steps, ~enter, c, ws, y):
  match h:
    case Tuple{+of, Tuple{+state, Tuple{+few, Tuple{+hear, +own}}}}:
      On.one(~memory, ~limits, ~steps, ~enter, nv, kd, en, rest, go, rw, Step.src(c), Step.max(c), Step.names(c), Step.r(c), Step.run(c), of, Step.t(c), Step.u(c), Step.st(c), state, ws, same, y, kn, Step.ss(c), few, Step.cl(c), hear, own, Step.f(c), laws)

# the message that a list gave
def Told(~memory: Rt.Layout, +c: Step, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State) -> Data:
  Gc.And({Turn(~memory, c) == Rp.Asks(es, ns, z) : Nt.Turn}, Rp.Reads(Step.names(c), Prog(~memory, c), Step.u(c), es, s, z))

def Report(+c: Step, +ws: Li.Tab(), +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State) -> Data:
  Rp.Report(Step.r(c), Step.u(c), ws, ns, s, z)

def report.if(~memory: Rt.Layout, ~limits: Cfg.Limits, nv: Sp.Never.law(~limits), kd: Sp.Kinds.law(~limits), +c: Step, +of: Sp.Work.is_of(~memory, ~limits, Step.src(c), Step.max(c), Step.names(c), Step.r(c), Step.run(c)), +ws: Li.Tab(), +rl: Real(Step.run(c), ws), +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, h: Gc.Alt(Sa.Works.wrong(Step.r(c), ws), Report(c, ws, ns, s, z))) -> Report(c, ws, ns, s, z):
  match h:
    case Inl{a}: Empty.absurd(Report(c, ws, ns, s, z), real.fine(~memory, ~limits, nv, kd, Step.src(c), Step.max(c), Step.names(c), Step.r(c), Step.run(c), of, ws, rl, a))
    case Inr{b}: b

# The note of a call
# ------------------

def In(+n: Ro.Note, ns: List<&2, Ro.Note>) -> Data:
  match ns:
    case Nil{}: Empty
    case Con{m, rest}: Gc.Alt({m == n : Ro.Note}, In(n, rest))

def Jobs(+c: Step, +ws: Li.Tab(), +k: U32, +v: Fl.Val) -> Data:
  Hp.Ex(Nat, n => Sa.Jobs.at(Sa.Role.cuts(Step.r(c)), Ch.Role.bs(Step.r(c)), ws, k, n, Ss.Give.call(v, [Sa.Hook.frame()])))

# the call k gave v, and w is what the message has of it
def Value(+c: Step, +ws: Li.Tab(), +k: U32, +at: U32, s: Ro.Sent) -> Data:
  match s:
    case Ro.Sent{+sent, _}: Hp.Ex(Fl.Val, v => Hp.Ex(Fl.Val, w => Gc.And({Ro.Item.value(Ro.Table.get(~B.Item, sent, at)) == Some{w} : Maybe<&2, Fl.Val>}, Gc.And(Ss.T(Fl.Val.is_term(w)), Gc.And(Sa.Level.same(w, v), Jobs(c, ws, k, v))))))

def Dones(+c: Step, +ws: Li.Tab(), +ds: Rp.Calls(), +vs: Rp.Vals()) -> Data:
  Sa.Dones.fine(ds, vs, Sa.Role.cuts(Step.r(c)), Ch.Role.bs(Step.r(c)), ws)

def dones.con(+c: Step, +ws: Li.Tab(), +d: Th.Call, v: Maybe<&2, Fl.Val>, +ds: Rp.Calls(), +vs: Rp.Vals(), +es: Rp.Calls(), +us: Rp.Vals(), h: Dones(c, ws, Con{d, ds}, Con{v, vs}), g: Dones(c, ws, es, us)) -> Gc.And(Dones(c, ws, ds, vs), Dones(c, ws, Con{d, es}, Con{v, us})):
  match d v h:
    case +d1 None{} h1: (h1, g)
    case Th.Call{+t, +o} Some{+x} Tuple{a, b}: (b, (a, g))

def dones.nil(+c: Step, +ws: Li.Tab(), d: Th.Call, +rest: Rp.Calls(), h: Dones(c, ws, Con{d, rest}, Nil{})) -> Empty:
  match d h:
    case Th.Call{_, _} h1: h1

def dones.next(+c: Step, +ws: Li.Tab(), +d: Th.Call, +v: Maybe<&2, Fl.Val>, +rest: Rp.Calls(), +more: Rp.Vals(), +es: Rp.Calls(), +us: Rp.Vals(), h: Gc.And(Dones(c, ws, rest, more), Dones(c, ws, Con{d, es}, Con{v, us})),
  next: Dones(c, ws, rest, more) -> Dones(c, ws, Con{d, es}, Con{v, us}) -> Dones(c, ws, List.reverse.go(&2, Th.Call, rest, Con{d, es}), List.reverse.go(&2, Maybe<&2, Fl.Val>, more, Con{v, us}))) -> Dones(c, ws, List.reverse.go(&2, Th.Call, rest, Con{d, es}), List.reverse.go(&2, Maybe<&2, Fl.Val>, more, Con{v, us})):
  (a, b) = h
  next(a)(b)

def call.ticket(d: Th.Call) -> U32:
  match d:
    case Th.Call{k, _}: k

def dones.back(+c: Step, +ws: Li.Tab(), ds: Rp.Calls(), vs: Rp.Vals(), +es: Rp.Calls(), +us: Rp.Vals(), h: Dones(c, ws, ds, vs), g: Dones(c, ws, es, us)) -> Dones(c, ws, List.reverse.go(&2, Th.Call, ds, es), List.reverse.go(&2, Maybe<&2, Fl.Val>, vs, us)):
  match ds vs h:
    case Nil{} Nil{} _: g
    case Con{+d, +rest} Con{+v, +more} h1: dones.next(c, ws, d, v, rest, more, es, us, dones.con(c, ws, d, v, rest, more, es, us, h1, g), a => b => dones.back(c, ws, rest, more, Con{d, es}, Con{v, us}, a, b))
    case Nil{} Con{+v, +more} h1: Empty.absurd(Dones(c, ws, es, List.reverse.go(&2, Maybe<&2, Fl.Val>, Con{v, more}, us)), h1)
    case Con{+d, +rest} Nil{} h1: Empty.absurd(Dones(c, ws, List.reverse.go(&2, Th.Call, Con{d, rest}, es), us), dones.nil(c, ws, d, rest, h1))

def value.of(+c: Step, +ws: Li.Tab(), +k: U32, +at: U32, +d: Th.Call, +rest: Rp.Calls(), +more: Rp.Vals(), v: Maybe<&2, Fl.Val>, s: Ro.Sent, h: Sp.Note.tells(Ro.Note.ready{k, at}, call.ticket(d), v, s), g: Dones(c, ws, Con{d, rest}, Con{v, more})) -> Value(c, ws, k, at, s):
  match d v s h g:
    case Th.Call{+t, +o} None{} Ro.Sent{+sent, +lent} h1 _: Empty.absurd(Value(c, ws, k, at, Ro.Sent{sent, lent}), h1)
    case Th.Call{+t, +o} Some{+x} Ro.Sent{+sent, _} Tuple{+e, Tuple{+w, Tuple{+q, Tuple{+tm, +l}}}} Tuple{Tuple{_, +j}, _}: (x, (w, (q, (tm, (l, (%Equal.sym(U32, k, t, e) : Jobs(c, ws, _, x); j))))))

def value.at(ns: List<&2, Ro.Note>, ds: Rp.Calls(), vs: Rp.Vals(), +c: Step, +ws: Li.Tab(), +k: U32, +at: U32, +s: Ro.Sent, i: In(Ro.Note.ready{k, at}, ns), h: Sp.Notes.tell(ns, ds, vs, s), +g: Dones(c, ws, ds, vs)) -> Value(c, ws, k, at, s):
  match ns ds vs i h g:
    case Nil{} +ds1 +vs1 i1 _ _: Empty.absurd(Value(c, ws, k, at, s), i1)
    case Con{+n, +more} Con{Th.Call{+t, +o}, +rest} Con{+v, +us} Inl{+e} Tuple{a, _} +g1: value.of(c, ws, k, at, Th.Call{t, o}, rest, us, v, s, (%e : Sp.Note.tells(_, t, v, s); a), g1)
    case Con{+n, +more} Con{Th.Call{+t, +o}, +rest} Con{+v, +us} Inr{i1} Tuple{_, b} +g1: value.at(more, rest, us, c, ws, k, at, s, i1, b, K.p2.fst(Dones(c, ws, rest, us), Dones(c, ws, [Th.Call{t, o}], [v]), dones.con(c, ws, Th.Call{t, o}, v, rest, us, Nil{}, Nil{}, g1, Unit{})))
    case Con{+n, +more} Nil{} +vs1 _ h1 _: Empty.absurd(Value(c, ws, k, at, s), h1)
    case Con{+n, +more} Con{Th.Call{+t, +o}, +rest} Nil{} _ h1 _: Empty.absurd(Value(c, ws, k, at, s), h1)

# FACT: a report has the value of each call that is ready
def report.value(+c: Step, +ws: Li.Tab(), +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +k: U32, +at: U32, i: In(Ro.Note.ready{k, at}, ns), h: Report(c, ws, ns, s, z)) -> Value(c, ws, k, at, s):
  match h:
    case Tuple{+ds, Tuple{+vs, Tuple{_, Tuple{f, Tuple{n, _}}}}}: value.at(ns, Rp.Rev(ds), List.reverse(&2, Maybe<&2, Fl.Val>, vs), c, ws, k, at, s, i, n, dones.back(c, ws, ds, vs, Nil{}, Nil{}, f, Unit{}))

# For a real call
# ---------------

# what Offer.gives wants for the call t
def Right(+q: Fs.Prog, +k: Nat, +t: Pa.Offer, +w: Fl.Val) -> Type:
  Sigma<Nc.Beside, b => {Pa.Offer.beside(k, Fs.Prog.blocks(q), t) == Some{b} : Maybe<&2, Nc.Beside>} &
    (@+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(Fs.Prog.blocks(q), b, f, fs) -> Sigma<Fl.Val, u => Ro.Level.is_like(w, u) & Nc.Beside.gives(Fs.Prog.blocks(q), b, u)>)>

def level.like(+w: Fl.Val, +u: Fl.Val, h: Sa.Level.same(w, u)) -> Ro.Level.is_like(w, u):
  match h:
    case Inl{e}: Inl{e}
    case Inr{e}: Inr{e}

def right.of(+q: Fs.Prog, +k: Nat, +t: Pa.Offer, +w: Fl.Val, +v: Fl.Val, +l: Sa.Level.same(w, v), h: Sigma<Nc.Beside, b => {Pa.Offer.beside(k, Fs.Prog.blocks(q), t) == Some{b} : Maybe<&2, Nc.Beside>} & (@+f: Fl.Frame -> @+fs: List<&2, Fl.Frame> -> Ro.Beside.is_safe(Fs.Prog.blocks(q), b, f, fs) -> Nc.Beside.gives(Fs.Prog.blocks(q), b, v))>) -> Right(q, k, t, w):
  (+b, (e, g)) = h
  (b, (e, +f => +fs => safe => (v, (level.like(w, v, l), g(f)(fs)(safe)))))

def answer(~limits: Cfg.Limits, an: Sp.Answer.law(~limits), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}), +path: Pa.Path, +k: Nat, t: Pa.Offer, +e: {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), x => Pa.Place.offer(k, Fs.Prog.blocks(q), x)) == Some{t} : Maybe<&2, Pa.Offer>}, +w: Fl.Val, +v: Fl.Val, +l: Sa.Level.same(w, v), +m: Nat,
  h: Sa.Job.at(Nv.Prog.cuts(q), Re.Bs(~limits, q), t, m, Ss.Give.call(v, [Sa.Hook.frame()]))) -> Right(q, k, t, w):
  match t e h:
    case Pa.Offer{+f, +vs, +hs} +e1 Tuple{+g, Tuple{+has, +r}}: right.of(q, k, Pa.Offer{f, vs, hs}, w, v, l, an(q, p, i, rs, good, path, k, Pa.Offer{f, vs, hs}, e1, g, has, m, v, r))

def own.of(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +o: Pa.Offer, +path: Pa.Path, +k: Nat, +t: Pa.Offer, +l: Sa.Offer.same(o, t), h: Hp.Ex(Pa.Place, x => Gc.And({Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs) == Some{x} : Maybe<&2, Pa.Place>}, {Pa.Place.offer(k, Fs.Prog.blocks(q), x) == Some{t} : Maybe<&2, Pa.Offer>}))) -> Li.Own(Ro.Run{q, p, i, rs}, t):
  (+x, (+e, +a)) = h
  (o, (path, (x, (k, (e, (Re.has.needed(Fs.Prog.blocks(q), x, k, t, a), l))))))

def job.same(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +ws: Li.Tab(), +k: U32, +t: Pa.Offer, +d: Ss.Call, +g: {Li.Get(ws, k) == Some{t} : Maybe<&2, Pa.Offer>}, h: Hp.Ex(Nat, n => Sa.Jobs.at(cs, bs, ws, k, n, d))) -> Hp.Ex(Nat, n => Sa.Job.at(cs, bs, t, n, d)):
  (+n, (+o, (+e, (j, _)))) = h
  (n, (%K.some.inj(Pa.Offer, o, t, Equal.trans(Maybe<&2, Pa.Offer>, Some{o}, Li.Get(ws, k), Some{t}, Equal.sym(Maybe<&2, Pa.Offer>, Li.Get(ws, k), Some{o}, e), g)) : Sa.Job.at(cs, bs, _, n, d); j))

# the same for a run that is not open
def Fork(run: Ro.Run, +path: Pa.Path, +k: Nat, +t: Pa.Offer) -> Data:
  match run:
    case Ro.Run{+q, _, +i, +rs}: {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), x => Pa.Place.offer(k, Fs.Prog.blocks(q), x)) == Some{t} : Maybe<&2, Pa.Offer>}

def Rights(run: Ro.Run, +k: Nat, +t: Pa.Offer, +w: Fl.Val) -> Type:
  match run:
    case Ro.Run{+q, _, _, _}: Right(q, k, t, w)

def fork.use(+q: Fs.Prog, +i: T.Bytes(), +rs: Nv.Bs(), +path: Pa.Path, +k: Nat, +t: Pa.Offer, +o: Pa.Offer, +w: Fl.Val, fork: Pa.Fork.at(q, i, rs, path, k, t), like: Ro.Offer.is_like(o, t),
  h: {Maybe.bind(&2, Pa.Place, Pa.Offer, Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), x => Pa.Place.offer(k, Fs.Prog.blocks(q), x)) == Some{t} : Maybe<&2, Pa.Offer>} -> Ro.Offer.is_like(o, t) -> Right(q, k, t, w)) -> Right(q, k, t, w):
  (_, (_, e)) = fork
  h(e)(like)

def gives.open(run: Ro.Run, +o: Pa.Offer, +w: Fl.Val, +tm: Ss.T(Fl.Val.is_term(w)), h: @+path: Pa.Path -> @+k: Nat -> @+t: Pa.Offer -> Fork(run, path, k, t) -> Ro.Offer.is_like(o, t) -> Rights(run, k, t, w)) -> Ro.Offer.gives(run, o, w):
  match run h:
    case Ro.Run{+q, +p, +i, +rs} h1: (tm, +path => +k => +t => fork => like => fork.use(q, i, rs, path, k, t, o, w, fork, like, h1(path)(k)(t)))

def own.run(run: Ro.Run, +o: Pa.Offer, +path: Pa.Path, +k: Nat, +t: Pa.Offer, +l: Sa.Offer.same(o, t), e: Fork(run, path, k, t)) -> Li.Own(run, t):
  match run e:
    case Ro.Run{+q, +p, +i, +rs} e1: own.of(q, p, i, rs, o, path, k, t, l, Re.bind.inv(Pa.Path.fork(Fs.Prog.blocks(q), path, i, rs), k, Fs.Prog.blocks(q), t, e1))

def answer.parts(~limits: Cfg.Limits, an: Sp.Answer.law(~limits), +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: Nv.Bs(), +good: Sp.Run.good(~limits, Ro.Run{q, p, i, rs}), +r: Sa.Role, pa: On.Parts(~limits, q, r), +path: Pa.Path, +k: Nat, +t: Pa.Offer, +e: Fork(Ro.Run{q, p, i, rs}, path, k, t), +w: Fl.Val, +v: Fl.Val, +l: Sa.Level.same(w, v),
  j: Hp.Ex(Nat, n => Sa.Job.at(Sa.Role.cuts(r), Ch.Role.bs(r), t, n, Ss.Give.call(v, [Sa.Hook.frame()])))) -> Right(q, k, t, w):
  match pa j:
    case Tuple{+ec, +eb} Tuple{+m, h}: answer(~limits, an, q, p, i, rs, good, path, k, t, e, w, v, l, m, (%ec : Sa.Job.at(_, Re.Bs(~limits, q), t, m, Ss.Give.call(v, [Sa.Hook.frame()])); %eb : Sa.Job.at(Sa.Role.cuts(r), _, t, m, Ss.Give.call(v, [Sa.Hook.frame()])); h))

def answer.run(~memory: Rt.Layout, ~limits: Cfg.Limits, an: Sp.Answer.law(~limits), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, run: Ro.Run, of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +path: Pa.Path, +k: Nat, +t: Pa.Offer, +e: Fork(run, path, k, t), +w: Fl.Val, +v: Fl.Val, +l: Sa.Level.same(w, v),
  j: Hp.Ex(Nat, n => Sa.Job.at(Sa.Role.cuts(r), Ch.Role.bs(r), t, n, Ss.Give.call(v, [Sa.Hook.frame()])))) -> Rights(run, k, t, w):
  match run of e:
    case Ro.Run{+q, +p, +i, +rs} Tuple{Tuple{+good, _}, Tuple{+er, _}} +e1: answer.parts(~limits, an, q, p, i, rs, good, r, On.role.parts(~memory, ~limits, q, src, max, r, er), path, k, t, e1, w, v, l, j)

# w is what the message has at at
def Item(s: Ro.Sent, +at: U32, +w: Fl.Val) -> Data:
  match s:
    case Ro.Sent{+sent, _}: {Ro.Item.value(Ro.Table.get(~B.Item, sent, at)) == Some{w} : Maybe<&2, Fl.Val>}

def right.value(~memory: Rt.Layout, ~limits: Cfg.Limits, an: Sp.Answer.law(~limits), +c: Step, +of: Sp.Work.is_of(~memory, ~limits, Step.src(c), Step.max(c), Step.names(c), Step.r(c), Step.run(c)), +ws: Li.Tab(), +j: U32, +at: U32, s: Ro.Sent, +path: Pa.Path, +k: Nat, +t: Pa.Offer, +e: Fork(Step.run(c), path, k, t), +g: {Li.Get(ws, j) == Some{t} : Maybe<&2, Pa.Offer>}, +w: Fl.Val, +i: Item(s, at, w), h: Value(c, ws, j, at, s)) -> Rights(Step.run(c), k, t, w):
  match s i h:
    case Ro.Sent{+sent, _} +i1 Tuple{+v, Tuple{+w2, Tuple{+q, Tuple{_, Tuple{+l, +n}}}}}:
      +ew = {K.some.inj(Fl.Val, w2, w, Equal.trans(Maybe<&2, Fl.Val>, Some{w2}, Ro.Item.value(Ro.Table.get(~B.Item, sent, at)), Some{w}, Equal.sym(Maybe<&2, Fl.Val>, Ro.Item.value(Ro.Table.get(~B.Item, sent, at)), Some{w2}, q), i1)) : {w2 == w : Fl.Val}}
      answer.run(~memory, ~limits, an, Step.src(c), Step.max(c), Step.names(c), Step.r(c), Step.run(c), of, path, k, t, e, w, v, (%ew : Sa.Level.same(_, v); l), job.same(Sa.Role.cuts(Step.r(c)), Ch.Role.bs(Step.r(c)), ws, j, t, Ss.Give.call(v, [Sa.Hook.frame()]), g, n))

# FACT: a list of real calls has a report
def reported(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, nv: Sp.Never.law(~limits), kd: Sp.Kinds.law(~limits), n2: Sp.Never.law(~limits), k2: Sp.Kinds.law(~limits), en: Sp.Work.enter.law(~memory, ~limits, ~enter), +c: Step, laws: Ch.Many(~memory, ~limits, ~steps, 1n+Rounds(c)), rest: Sp.Rest.law(~memory, ~limits), go: Gs.Go.law(~memory, ~limits, ~steps), rw: Ws.Row.is_right(),
  +h: Fine(~memory, ~limits, c), +ws: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(Step.u(c)), ws), +rl: Real(Step.run(c), ws), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +told: Told(~memory, c, es, ns, s, z)) -> Report(c, ws, ns, s, z):
  report.if(~memory, ~limits, n2, k2, c, fine.of(~memory, ~limits, c, h), ws, rl, ns, s, z,
    Rp.later(Step.names(c), Prog(~memory, c), Step.r(c), Step.u(c), ws, None{}, Step.f(c), On.Most(Step.r(c), Step.ss(c), enter(Step.r(c))(On.Length(Step.ss(c))), None{}, steps(Step.r(c))), Turn(~memory, c), es, ns, s, z, K.p2.fst({Turn(~memory, c) == Rp.Asks(es, ns, z) : Nt.Turn}, Rp.Reads(Step.names(c), Prog(~memory, c), Step.u(c), es, s, z), told), K.p2.snd({Turn(~memory, c) == Rp.Asks(es, ns, z) : Nt.Turn}, Rp.Reads(Step.names(c), Prog(~memory, c), Step.u(c), es, s, z), told),
      one(~memory, ~limits, ~steps, ~enter, nv, kd, en, c, laws, rest, go, rw, h, ws, same, None{}, Unit{})))

def stand.of(~memory: Rt.Layout, ~limits: Cfg.Limits, +c: Step, h: Fine(~memory, ~limits, c)) -> Sa.Works.stand(Step.run(c), Sa.Talk.work(Step.u(c))):
  match h:
    case Tuple{+of, Tuple{+state, Tuple{_, Tuple{+hear, +own}}}}: Pu.stand(Step.ss(c), Step.run(c), Step.names(c), Step.t(c), Step.u(c), Step.cl(c), hear, On.state.stand(memory, Step.r(c), Step.run(c), Step.t(c), Step.st(c), state), own)

# the note says that the call k is ready with the value w
def Ready(+c: Step, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +k: U32, +at: U32, +o: Pa.Offer, +w: Fl.Val) -> Data:
  Gc.And(In(Ro.Note.ready{k, at}, ns), Gc.And({Li.Get(Sa.Talk.work(Step.u(c)), k) == Some{o} : Maybe<&2, Pa.Offer>}, Gc.And(Item(s, at, w), Ss.T(Fl.Val.is_term(w)))))

def gives.list(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Step, laws: Laws(~memory, ~limits, ~steps, ~enter, Rounds(c)), +h: Fine(~memory, ~limits, c), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +told: Told(~memory, c, es, ns, s, z), +j: U32, +at: U32, +o: Pa.Offer, +w: Fl.Val, +rd: Ready(c, ns, s, j, at, o, w), +path: Pa.Path, +k: Nat, +t: Pa.Offer, +e: Fork(Step.run(c), path, k, t), +l: Sa.Offer.same(o, t), +ws: Li.Tab(), +rl: Real(Step.run(c), ws), sb: Subbed(Sa.Talk.work(Step.u(c)), ws, j, t)) -> Rights(Step.run(c), k, t, w):
  match laws rd sb:
    case Tuple{nv, Tuple{kd, Tuple{n2, Tuple{k2, Tuple{en, Tuple{lw, Tuple{rest, Tuple{go, Tuple{rw, an}}}}}}}}} Tuple{+i, Tuple{_, Tuple{+it, _}}} Tuple{+same, +g}:
      right.value(~memory, ~limits, an, c, fine.of(~memory, ~limits, c, h), ws, j, at, s, path, k, t, e, g, w, it, report.value(c, ws, ns, s, z, j, at, i, reported(~memory, ~limits, ~steps, ~enter, nv, kd, n2, k2, en, c, lw, rest, go, rw, h, ws, same, rl, es, ns, s, z, told)))

def gives.reals(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Step, laws: Laws(~memory, ~limits, ~steps, ~enter, Rounds(c)), +h: Fine(~memory, ~limits, c), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +told: Told(~memory, c, es, ns, s, z), +j: U32, +at: U32, +o: Pa.Offer, +w: Fl.Val, +rd: Ready(c, ns, s, j, at, o, w), +path: Pa.Path, +k: Nat, +t: Pa.Offer, +e: Fork(Step.run(c), path, k, t), +l: Sa.Offer.same(o, t), +get: {Li.Get(Sa.Talk.work(Step.u(c)), j) == Some{o} : Maybe<&2, Pa.Offer>}, x: Reals(Step.run(c), Sa.Talk.work(Step.u(c)))) -> Rights(Step.run(c), k, t, w):
  match x:
    case Tuple{+ws, Tuple{+same, +rl}}: gives.list(~memory, ~limits, ~steps, ~enter, c, laws, h, es, ns, s, z, told, j, at, o, w, rd, path, k, t, e, l, Sub(ws, j, t), sub.real(ws, Step.run(c), j, t, rl, own.run(Step.run(c), o, path, k, t, l, e)), sub.at(Sa.Talk.work(Step.u(c)), ws, j, o, t, l, same, get))

def ready.term(+c: Step, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +k: U32, +at: U32, +o: Pa.Offer, +w: Fl.Val, h: Ready(c, ns, s, k, at, o, w)) -> Ss.T(Fl.Val.is_term(w)):
  (_, (_, (_, a))) = h
  a

def ready.get(+c: Step, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +k: U32, +at: U32, +o: Pa.Offer, +w: Fl.Val, h: Ready(c, ns, s, k, at, o, w)) -> {Li.Get(Sa.Talk.work(Step.u(c)), k) == Some{o} : Maybe<&2, Pa.Offer>}:
  (_, (a, _)) = h
  a

def gives.like(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Step, laws: Laws(~memory, ~limits, ~steps, ~enter, Rounds(c)), +h: Fine(~memory, ~limits, c), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +told: Told(~memory, c, es, ns, s, z), +j: U32, +at: U32, +o: Pa.Offer, +w: Fl.Val, +rd: Ready(c, ns, s, j, at, o, w), +path: Pa.Path, +k: Nat, +t: Pa.Offer, +e: Fork(Step.run(c), path, k, t), like: Ro.Offer.is_like(o, t)) -> Rights(Step.run(c), k, t, w):
  +l = {Re.offer.of(o, t, like) : Sa.Offer.same(o, t)}
  gives.reals(~memory, ~limits, ~steps, ~enter, c, laws, h, es, ns, s, z, told, j, at, o, w, rd, path, k, t, e, l, ready.get(c, ns, s, j, at, o, w, rd), reals(Sa.Talk.work(Step.u(c)), Step.run(c), stand.of(~memory, ~limits, c, h)))

# LAW: the value of a note is right for each real call
def gives(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Step, laws: Laws(~memory, ~limits, ~steps, ~enter, Rounds(c)), +h: Fine(~memory, ~limits, c), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +told: Told(~memory, c, es, ns, s, z), +j: U32, +at: U32, +o: Pa.Offer, +w: Fl.Val, +rd: Ready(c, ns, s, j, at, o, w)) -> Ro.Offer.gives(Step.run(c), o, w):
  gives.open(Step.run(c), o, w, ready.term(c, ns, s, j, at, o, w, rd), +path => +k => +t => e => like => gives.like(~memory, ~limits, ~steps, ~enter, c, laws, h, es, ns, s, z, told, j, at, o, w, rd, path, k, t, e, like))

# In the memory of the WASM target
# --------------------------------

def Wasm.gives(+c: Step, laws: Laws(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, Rounds(c)), +h: Fine(~Tune.layout(), ~Tune.limits(), c), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +told: Told(~Tune.layout(), c, es, ns, s, z), +j: U32, +at: U32, +o: Pa.Offer, +w: Fl.Val, +rd: Ready(c, ns, s, j, at, o, w)) -> Ro.Offer.gives(Step.run(c), o, w):
  gives(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, c, laws, h, es, ns, s, z, told, j, at, o, w, rd)
