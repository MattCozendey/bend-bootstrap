# roles: the state of a helper after its message
# ==============================================
#
# FACT after: the state stands for the talk without the calls that are done, for each list of calls that those left can stand for. Such a list comes from one
# for the talk before the message, and the step of the helper for that one has the same message.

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
import ./main_row_spec.bend as Ms
import ./work_row_spec.bend as Ws
import ./work_chain.bend as Ch
import ./work_real.bend as Re
import ./work_lists.bend as Li
import ./work_pull.bend as Pu
import ./work_one.bend as On
import ./work_report.bend as Rp
import ./work_gives.bend as Gi
import ./queue_facts.bend as Qf
import ./queue_calls.bend as Qa
import ./queue_ends.bend as Qe
import ./work_notes.bend as No

# The calls that are left
# -----------------------

def with.work(u: Ro.Talk, s: Ro.Sent) -> {Sa.Talk.work(Sp.Talk.with(u, s)) == Sa.Talk.work(u) : Li.Tab()}:
  match u s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}: {==}

def with.sent(u: Ro.Talk, s: Ro.Sent) -> {Ro.Talk.sent(Sp.Talk.with(u, s)) == s : Ro.Sent}:
  match u s:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _}: {==}

def with.talk(u: Ro.Talk, s: Ro.Sent, h: Sa.Work.talk(u)) -> Sa.Work.talk(Sp.Talk.with(u, s)):
  match u s h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Ro.Sent{_, _} h1: h1

def ended.talk(t: Ro.Talk, +k: U32, h: Sa.Work.talk(t)) -> Sa.Work.talk(Sp.Talk.ended(t, k)):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} h1: h1

def ends.talk(ks: Qa.Us(), +t: Ro.Talk, h: Sa.Work.talk(t)) -> Sa.Work.talk(Sp.Talk.ends(ks, t)):
  match ks:
    case Nil{}: h
    case Con{+k, +rest}: ends.talk(rest, Sp.Talk.ended(t, k), ended.talk(t, k, h))

def ends.work(ks: Qa.Us(), +t: Ro.Talk) -> {Sa.Talk.work(Sp.Talk.ends(ks, t)) == Qe.Ended(ks, Sa.Talk.work(t)) : Li.Tab()}:
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}:
      %No.ended.work(t, k) : {Sa.Talk.work(Sp.Talk.ends(rest, Sp.Talk.ended(t, k))) == Qe.Ended(rest, _) : Li.Tab()}
      ends.work(rest, Sp.Talk.ended(t, k))

def stand.ended(ks: Qa.Us(), +run: Ro.Run, +work: Li.Tab(), h: Sa.Works.stand(run, work)) -> Sa.Works.stand(run, Qe.Ended(ks, work)):
  match ks:
    case Nil{}: h
    case Con{+k, +rest}: stand.ended(rest, run, Li.Del(work, k), Pu.stand.del(work, run, k, h))

# Two tickets that go
# -------------------

def swap.if(b: Bool, c: Bool, +i: U32, +x: Pa.Offer, +j: U32, +k: U32, +a: Li.Tab(), +d: Li.Tab(), +eb: {U32.is_eq(i, j) == b : Bool}, +ec: {U32.is_eq(i, k) == c : Bool}, +h: {Li.Del(a, k) == Li.Del(d, j) : Li.Tab()}) ->
  {Li.Del(Ro.Row.unless(Pa.Offer, b, Ro.Row{i, x}, a), k) == Li.Del(Ro.Row.unless(Pa.Offer, c, Ro.Row{i, x}, d), j) : Li.Tab()}:
  match b c eb ec:
    case True{} True{} _ _: h
    case True{} False{} +e1 _:
      %Equal.sym(Bool, U32.is_eq(i, j), True{}, e1) : {Li.Del(a, k) == Ro.Row.unless(Pa.Offer, _, Ro.Row{i, x}, Li.Del(d, j)) : Li.Tab()}
      h
    case False{} True{} _ +e2:
      %Equal.sym(Bool, U32.is_eq(i, k), True{}, e2) : {Ro.Row.unless(Pa.Offer, _, Ro.Row{i, x}, Li.Del(a, k)) == Li.Del(d, j) : Li.Tab()}
      h
    case False{} False{} +e1 +e2:
      %Equal.sym(Bool, U32.is_eq(i, j), False{}, e1) : {Ro.Row.unless(Pa.Offer, U32.is_eq(i, k), Ro.Row{i, x}, Li.Del(a, k)) == Ro.Row.unless(Pa.Offer, _, Ro.Row{i, x}, Li.Del(d, j)) : Li.Tab()}
      %Equal.sym(Bool, U32.is_eq(i, k), False{}, e2) : {Ro.Row.unless(Pa.Offer, _, Ro.Row{i, x}, Li.Del(a, k)) == Con{Ro.Row{i, x}, Li.Del(d, j)} : Li.Tab()}
      Equal.cong(Li.Tab(), Li.Tab(), z => Con{Ro.Row{i, x}, z}, Li.Del(a, k), Li.Del(d, j), h)

def del.swap(t: Li.Tab(), +j: U32, +k: U32) -> {Li.Del(Li.Del(t, j), k) == Li.Del(Li.Del(t, k), j) : Li.Tab()}:
  match t:
    case Nil{}: {==}
    case Con{Ro.Row{+i, +x}, +rest}: swap.if(U32.is_eq(i, j), U32.is_eq(i, k), i, x, j, k, Li.Del(rest, j), Li.Del(rest, k), {==}, {==}, del.swap(rest, j, k))

def ended.del(ks: Qa.Us(), +t: Li.Tab(), +k: U32) -> {Qe.Ended(ks, Li.Del(t, k)) == Li.Del(Qe.Ended(ks, t), k) : Li.Tab()}:
  match ks:
    case Nil{}: {==}
    case Con{+j, +rest}:
      %del.swap(t, j, k) : {Qe.Ended(rest, _) == Li.Del(Qe.Ended(rest, Li.Del(t, j)), k) : Li.Tab()}
      ended.del(rest, Li.Del(t, j), k)

def cut.ended(ks: Qa.Us(), +t: Li.Tab()) -> {Ro.Table.cut(~Pa.Offer, ks, t) == Qe.Ended(ks, t) : Li.Tab()}:
  match ks:
    case Nil{}: {==}
    case Con{+k, +rest}:
      %Equal.sym(Li.Tab(), Qe.Ended(rest, Li.Del(t, k)), Li.Del(Qe.Ended(rest, t), k), ended.del(rest, t, k)) : {Li.Del(Ro.Table.cut(~Pa.Offer, rest, t), k) == _ : Li.Tab()}
      Equal.cong(Li.Tab(), Li.Tab(), z => Li.Del(z, k), Ro.Table.cut(~Pa.Offer, rest, t), Qe.Ended(rest, t), cut.ended(rest, t))

# A list for the talk before
# --------------------------

def Backs(+run: Ro.Run, +work: Li.Tab(), +ks: Qa.Us(), +us: Li.Tab()) -> Data:
  Hp.Ex(Li.Tab(), ws => Gc.And(Sa.Works.same(work, ws), Gc.And({Qe.Ended(ks, ws) == us : Li.Tab()}, Li.From(run, ws, us))))

def backs.one(+run: Ro.Run, +work: Li.Tab(), +k: U32, +rest: Qa.Us(), +us: Li.Tab(), +v: Li.Tab(), +e: {Qe.Ended(rest, v) == us : Li.Tab()}, +f: Li.From(run, v, us), h: Li.Back(run, work, k, v)) -> Backs(run, work, Con{k, rest}, us):
  (+w, (+a, (+d, +m))) = h
  (w, (a, ((%Equal.sym(Li.Tab(), Li.Del(w, k), v, d) : {Qe.Ended(rest, _) == us : Li.Tab()}; e), Pu.from.del(w, run, w, v, us, k, d, m, f))))

def backs.con(+run: Ro.Run, +work: Li.Tab(), +k: U32, +rest: Qa.Us(), +us: Li.Tab(), +st: Sa.Works.stand(run, work), h: Backs(run, Li.Del(work, k), rest, us)) -> Backs(run, work, Con{k, rest}, us):
  (+v, (+a, (+e, +f))) = h
  backs.one(run, work, k, rest, us, v, e, f, Li.back(work, run, k, v, st, a))

def backs(ks: Qa.Us(), +run: Ro.Run, +work: Li.Tab(), +us: Li.Tab(), +st: Sa.Works.stand(run, work), +h: Sa.Works.same(Qe.Ended(ks, work), us)) -> Backs(run, work, ks, us):
  match ks h:
    case Nil{} +h1: (us, (h1, ({==}, Li.from.refl(us, run, us))))
    case Con{+k, +rest} +h1: backs.con(run, work, k, rest, us, st, backs(rest, run, Li.Del(work, k), us, Pu.stand.del(work, run, k, st), h1))

# The same tickets
# ----------------

def tickets.back(ds: Rp.Calls(), +es: Rp.Calls()) -> {Sp.Calls.tickets(List.reverse.go(&2, Th.Call, ds, es)) == List.reverse.go(&2, U32, Sp.Calls.tickets(ds), Sp.Calls.tickets(es)) : Qa.Us()}:
  match ds:
    case Nil{}: {==}
    case Con{Th.Call{+k, +o}, +rest}: tickets.back(rest, Con{Th.Call{k, o}, es})

def note.ticket(n: Ro.Note) -> U32:
  match n:
    case Ro.Note.ready{k, _}: k
    case Ro.Note.none{k}: k
    case _: 0

def tells.ticket(n: Ro.Note, +k: U32, x: Maybe<&2, Fl.Val>, s: Ro.Sent, h: Sp.Note.tells(n, k, x, s)) -> {note.ticket(n) == k : U32}:
  match n x s h:
    case Ro.Note.ready{+j, +at} Some{+u} Ro.Sent{_, _} Tuple{+q, _}: q
    case Ro.Note.none{+j} _ _ +q: q
    case Ro.Note.ready{+j, +at} None{} Ro.Sent{_, _} h1: Empty.absurd({j == k : U32}, h1)
    case Ro.Note.fork{_, _, _} _ _ h1: Empty.absurd({0 == k : U32}, h1)
    case Ro.Note.drop{_} _ _ h1: Empty.absurd({0 == k : U32}, h1)

def note.tickets(ns: List<&2, Ro.Note>) -> Qa.Us():
  match ns:
    case Nil{}: Nil{}
    case Con{n, rest}: Con{note.ticket(n), note.tickets(rest)}

def tell.tickets(ns: List<&2, Ro.Note>, xs: Rp.Calls(), vs: Rp.Vals(), +s: Ro.Sent, h: Sp.Notes.tell(ns, xs, vs, s)) -> {note.tickets(ns) == Sp.Calls.tickets(xs) : Qa.Us()}:
  match ns xs vs h:
    case Nil{} Nil{} Nil{} _: {==}
    case Con{+n, +more} Con{Th.Call{+k, _}, +rest} Con{+x, +us} Tuple{a, b}:
      %tells.ticket(n, k, x, s, a) : {Con{note.ticket(n), note.tickets(more)} == Con{_, Sp.Calls.tickets(rest)} : Qa.Us()}
      Equal.cong(Qa.Us(), Qa.Us(), z => Con{note.ticket(n), z}, note.tickets(more), Sp.Calls.tickets(rest), tell.tickets(more, rest, us, s, b))
    case Nil{} Nil{} Con{_, _} h1: Empty.absurd({Nil{} == Nil{} : Qa.Us()}, h1)
    case Nil{} Con{+d, +rest} _ h1: Empty.absurd({Nil{} == Sp.Calls.tickets(Con{d, rest}) : Qa.Us()}, h1)
    case Con{+n, +more} Nil{} _ h1: Empty.absurd({note.tickets(Con{n, more}) == Nil{} : Qa.Us()}, h1)
    case Con{+n, +more} Con{Th.Call{+k, +o}, +rest} Nil{} h1: Empty.absurd({note.tickets(Con{n, more}) == Sp.Calls.tickets(Con{Th.Call{k, o}, rest}) : Qa.Us()}, h1)

# FACT: a report names the calls of the notes
def ticks.of(+ns: List<&2, Ro.Note>, +ds: Rp.Calls(), +vs: Rp.Vals(), +s: Ro.Sent, h: Sp.Notes.tell(ns, Rp.Rev(ds), vs, s)) -> {Rp.Ticks(ds) == note.tickets(ns) : Qa.Us()}:
  Equal.trans(Qa.Us(), Rp.Ticks(ds), Sp.Calls.tickets(Rp.Rev(ds)), note.tickets(ns), Equal.sym(Qa.Us(), Sp.Calls.tickets(Rp.Rev(ds)), Rp.Ticks(ds), tickets.back(ds, Nil{})), Equal.sym(Qa.Us(), note.tickets(ns), Sp.Calls.tickets(Rp.Rev(ds)), tell.tickets(ns, Rp.Rev(ds), vs, s, h)))

# For one list
# ------------

# the talk after the notes ns
def Then(+u: Ro.Talk, +s: Ro.Sent, +ns: List<&2, Ro.Note>) -> Ro.Talk:
  Sp.Talk.ends(note.tickets(ns), Sp.Talk.with(u, s))

def then.work(+u: Ro.Talk, +s: Ro.Sent, +ns: List<&2, Ro.Note>) -> {Sa.Talk.work(Then(u, s, ns)) == Qe.Ended(note.tickets(ns), Sa.Talk.work(u)) : Li.Tab()}:
  %with.work(u, s) : {Sa.Talk.work(Then(u, s, ns)) == Qe.Ended(note.tickets(ns), _) : Li.Tab()}
  ends.work(note.tickets(ns), Sp.Talk.with(u, s))

def report.at(+c: Gi.Step, +ws: Li.Tab(), +us: Li.Tab(), +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +e: {Qe.Ended(note.tickets(ns), ws) == us : Li.Tab()}, h: Gi.Report(c, ws, ns, s, z)) -> Sa.Work.is_at(Gi.Step.r(c), Then(Gi.Step.u(c), s, ns), z, us):
  match h:
    case Tuple{+ds, Tuple{+vs, Tuple{_, Tuple{_, Tuple{n, a}}}}}:
      %e : Sa.Work.is_at(Gi.Step.r(c), Then(Gi.Step.u(c), s, ns), z, _)
      %cut.ended(note.tickets(ns), ws) : Sa.Work.is_at(Gi.Step.r(c), Then(Gi.Step.u(c), s, ns), z, _)
      %ticks.of(ns, ds, List.reverse(&2, Maybe<&2, Fl.Val>, vs), s, n) : Sa.Work.is_at(Gi.Step.r(c), Sp.Talk.ends(_, Sp.Talk.with(Gi.Step.u(c), s)), z, Ro.Table.cut(~Pa.Offer, _, ws))
      a

def Is(+c: Gi.Step, +us: Li.Tab(), +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State) -> Data:
  Gc.Alt(Sa.Works.wrong(Gi.Step.r(c), us), Sa.Work.is_at(Gi.Step.r(c), Then(Gi.Step.u(c), s, ns), z, us))

def one.of(~memory: Rt.Layout, ~limits: Cfg.Limits, nv: Sp.Never.law(~limits), kd: Sp.Kinds.law(~limits), +c: Gi.Step, +of: Sp.Work.is_of(~memory, ~limits, Gi.Step.src(c), Gi.Step.max(c), Gi.Step.names(c), Gi.Step.r(c), Gi.Step.run(c)), +ws: Li.Tab(), +us: Li.Tab(), +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State,
  +e: {Qe.Ended(note.tickets(ns), ws) == us : Li.Tab()}, +f: Li.From(Gi.Step.run(c), ws, us), h: Gc.Alt(Sa.Works.wrong(Gi.Step.r(c), ws), Gi.Report(c, ws, ns, s, z))) -> Is(c, us, ns, s, z):
  match h:
    case Inl{a}: Inl{On.wrong.back(~memory, ~limits, nv, kd, Gi.Step.src(c), Gi.Step.max(c), Gi.Step.names(c), Gi.Step.r(c), Gi.Step.run(c), of, ws, us, f, a)}
    case Inr{b}: Inr{report.at(c, ws, us, ns, s, z, e, b)}

def one.back(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Gi.Step, laws: Gi.Laws(~memory, ~limits, ~steps, ~enter, Gi.Rounds(c)), +h: Gi.Fine(~memory, ~limits, c), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +told: Gi.Told(~memory, c, es, ns, s, z), +us: Li.Tab(), b: Backs(Gi.Step.run(c), Sa.Talk.work(Gi.Step.u(c)), note.tickets(ns), us)) -> Is(c, us, ns, s, z):
  match laws b:
    case Tuple{nv, Tuple{kd, Tuple{n2, Tuple{k2, Tuple{en, Tuple{lw, Tuple{rest, Tuple{go, Tuple{rw, _}}}}}}}}} Tuple{+ws, Tuple{+same, Tuple{+e, +f}}}:
      one.of(~memory, ~limits, n2, k2, c, Gi.fine.of(~memory, ~limits, c, h), ws, us, ns, s, z, e, f,
        Rp.later(Gi.Step.names(c), Gi.Prog(~memory, c), Gi.Step.r(c), Gi.Step.u(c), ws, None{}, Gi.Step.f(c), On.Most(Gi.Step.r(c), Gi.Step.ss(c), enter(Gi.Step.r(c))(On.Length(Gi.Step.ss(c))), None{}, steps(Gi.Step.r(c))), Gi.Turn(~memory, c), es, ns, s, z, K.p2.fst({Gi.Turn(~memory, c) == Rp.Asks(es, ns, z) : Nt.Turn}, Rp.Reads(Gi.Step.names(c), Gi.Prog(~memory, c), Gi.Step.u(c), es, s, z), told), K.p2.snd({Gi.Turn(~memory, c) == Rp.Asks(es, ns, z) : Nt.Turn}, Rp.Reads(Gi.Step.names(c), Gi.Prog(~memory, c), Gi.Step.u(c), es, s, z), told),
          Gi.one(~memory, ~limits, ~steps, ~enter, nv, kd, en, c, lw, rest, go, rw, h, ws, same, None{}, Unit{})))

# FACT: the state is right for each list for the calls that are left
def one(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Gi.Step, laws: Gi.Laws(~memory, ~limits, ~steps, ~enter, Gi.Rounds(c)), +h: Gi.Fine(~memory, ~limits, c), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +told: Gi.Told(~memory, c, es, ns, s, z), +us: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(Then(Gi.Step.u(c), s, ns)), us)) -> Is(c, us, ns, s, z):
  one.back(~memory, ~limits, ~steps, ~enter, c, laws, h, es, ns, s, z, told, us, backs(note.tickets(ns), Gi.Step.run(c), Sa.Talk.work(Gi.Step.u(c)), us, Gi.stand.of(~memory, ~limits, c, h), (%then.work(Gi.Step.u(c), s, ns) : Sa.Works.same(_, us); same)))

def all(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, uss: List<&2, Li.Tab()>, +c: Gi.Step, laws: No.Copies(~memory, ~limits, ~steps, ~enter, List.length(&2, Li.Tab(), uss), Gi.Rounds(c)), +h: Gi.Fine(~memory, ~limits, c), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +told: Gi.Told(~memory, c, es, ns, s, z), sm: Li.Sames(Sa.Talk.work(Then(Gi.Step.u(c), s, ns)), uss)) -> Sa.Work.all(uss, Gi.Step.r(c), Then(Gi.Step.u(c), s, ns), z):
  match uss laws sm:
    case Nil{} _ _: Unit{}
    case Con{+us, +rest} Tuple{l, more} Tuple{a, b}: (one(~memory, ~limits, ~steps, ~enter, c, l, h, es, ns, s, z, told, us, a), all(~memory, ~limits, ~steps, ~enter, rest, c, more, h, es, ns, s, z, told, b))

# THE LISTS FOR THE CALLS THAT ARE LEFT
def Lists(+c: Gi.Step, +ns: List<&2, Ro.Note>, +s: Ro.Sent) -> List<&2, Li.Tab()>:
  Sa.Works.likes(Sa.Talk.work(Then(Gi.Step.u(c), s, ns)))

# LAW: the state after the message stands for the talk after it
def after(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Gi.Step, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, laws: No.Copies(~memory, ~limits, ~steps, ~enter, List.length(&2, Li.Tab(), Lists(c, ns, s)), Gi.Rounds(c)), +h: Gi.Fine(~memory, ~limits, c), +told: Gi.Told(~memory, c, es, ns, s, z), +tk: Sa.Work.talk(Gi.Step.u(c))) -> Sa.Work.state(memory, Gi.Step.r(c), Gi.Step.run(c), Then(Gi.Step.u(c), s, ns), z):
  Inr{(ends.talk(note.tickets(ns), Sp.Talk.with(Gi.Step.u(c), s), with.talk(Gi.Step.u(c), s, tk)),
    ((%Equal.sym(Li.Tab(), Sa.Talk.work(Then(Gi.Step.u(c), s, ns)), Qe.Ended(note.tickets(ns), Sa.Talk.work(Gi.Step.u(c))), then.work(Gi.Step.u(c), s, ns)) : Sa.Works.stand(Gi.Step.run(c), _); stand.ended(note.tickets(ns), Gi.Step.run(c), Sa.Talk.work(Gi.Step.u(c)), Gi.stand.of(~memory, ~limits, c, h))),
      all(~memory, ~limits, ~steps, ~enter, Lists(c, ns, s), c, laws, h, es, ns, s, z, told, Li.likes.same(Sa.Talk.work(Then(Gi.Step.u(c), s, ns))))))}

# In the memory of the WASM target
# --------------------------------

def Wasm.after(+c: Gi.Step, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, laws: No.Copies(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, List.length(&2, Li.Tab(), Lists(c, ns, s)), Gi.Rounds(c)), +h: Gi.Fine(~Tune.layout(), ~Tune.limits(), c), +told: Gi.Told(~Tune.layout(), c, es, ns, s, z), +tk: Sa.Work.talk(Gi.Step.u(c))) -> Sa.Work.state(Tune.layout(), Gi.Step.r(c), Gi.Step.run(c), Then(Gi.Step.u(c), s, ns), z):
  after(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, c, es, ns, s, z, laws, h, told, tk)
