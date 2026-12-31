# roles: a step of a helper
# =========================
#
# LAW step: for each right row the pulse of a helper is right, and it stands for the new talk. This is Work.step.law of steps.bend, from the laws of the
# stretches. One list of real calls gives the message (work_one.bend). Each note for a value, and each list of calls that are left, takes the laws once more
# (work_notes.bend, work_ended.bend).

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
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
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
import ./work_ended.bend as Af
import ./work_ends.bend as En
import ./work_size.bend as Si
import ../../../Pair/proofs/link/commands.bend as Cm

# What it comes to
# ----------------

def Stays(~memory: Rt.Layout, +c: Gi.Step) -> Sa.Cell -> Ro.Talk -> Type:
  Sp.Work.stays(~memory, Gi.Step.r(c), Gi.Step.run(c), Gi.Prog(~memory, c))

# the pulse of the turn w is right
def Right(~memory: Rt.Layout, +c: Gi.Step, +due: Ro.Due, w: Nt.Turn) -> Type:
  Ro.Pulse.is_right(~Sa.Cell, ~Sa.Cell.read, Sa.Turn.pulse(w, Sa.Cell.at(Gi.Step.st(c), Gi.Prog(~memory, c))), Gi.Step.run(c), False{}, due, Gi.Step.names(c), Gi.Step.u(c), Stays(~memory, c))

# the step need not come to its end, or its message can have so many bytes
def Room(+max: Nat, +due: Ro.Due) -> Data:
  match due:
    case Ro.Due{d, _, _, +m}: Gc.Alt({d == False{} : Bool}, Gc.Le(Si.Big(max), m))

def room.kept(+max: Nat, due: Ro.Due, +n: Nat, +l: Gc.Le(n, Si.Big(max)), h: Room(max, due)) -> {Ro.Due.is_kept(due, n) == True{} : Bool}:
  match due h:
    case Ro.Due{+d, _, _, +m} Inl{+e}:
      %Equal.sym(Bool, d, False{}, e) : {Bool.not(_) || Nat.is_le(n, m) == True{} : Bool}
      {==}
    case Ro.Due{True{}, _, _, +m} Inr{+g}: K.le.trans(n, Si.Big(max), m, l, g)
    case Ro.Due{False{}, _, _, +m} Inr{_}: {==}

# Without a message
# -----------------

def stop.right(~memory: Rt.Layout, +c: Gi.Step, +due: Ro.Due, w: Nt.Turn, h: On.Stopped(w)) -> Right(~memory, c, due, w):
  match h:
    case Inl{+e}:
      %Equal.sym(Nt.Turn, w, Nt.Turn.memory{}, e) : Right(~memory, c, due, _)
      Unit{}
    case Inr{Inl{+e}}:
      %Equal.sym(Nt.Turn, w, Nt.Turn.none{}, e) : Right(~memory, c, due, _)
      Unit{}
    case Inr{Inr{+e}}:
      %Equal.sym(Nt.Turn, w, Nt.Turn.trap{}, e) : Right(~memory, c, due, _)
      Unit{}

def more.right(~memory: Rt.Layout, +c: Gi.Step, +due: Ro.Due, +w: Nt.Turn, +e: {w == Nt.Turn.more{} : Nt.Turn}, +d: {Ro.Due.is_due(due) == False{} : Bool}) -> Right(~memory, c, due, w):
  %Equal.sym(Nt.Turn, w, Nt.Turn.more{}, e) : Right(~memory, c, due, _)
  d

# The message
# -----------

def sent.next(t: Ro.Talk, s: Ro.Sent, -next: Ro.Talk -> Type, a: next(Sp.Talk.with(t, s))) -> Ro.Sent.next(t, s, next):
  match t s a:
    case Ro.Talk{+got, _, _, +wait, +open, +work, +rest, +asked} Ro.Sent{+sent, +lent} a1: a1

# the calls that are done are left before the first note
def left.first(+c: Gi.Step, +ds: Rp.Calls(), +ns: List<&2, Ro.Note>, +s: Ro.Sent, +ts: Qa.Us(), +a: Th.Calls.seen(ds, Sa.Talk.work(Gi.Step.u(c))), +d: Qa.Differ(Th.Calls.names(ds, ts))) -> No.Left(c, Rp.Rev(ds), ts, ns, ns, s, Sp.Talk.with(Gi.Step.u(c), s)):
  +b = {No.seen.back(ds, Nil{}, Sa.Talk.work(Gi.Step.u(c)), a, Unit{}) : Th.Calls.seen(Rp.Rev(ds), Sa.Talk.work(Gi.Step.u(c)))}
  (No.subs.all(ns), (Af.with.sent(Gi.Step.u(c), s), (b, ((%Equal.sym(Li.Tab(), Sa.Talk.work(Sp.Talk.with(Gi.Step.u(c), s)), Sa.Talk.work(Gi.Step.u(c)), Af.with.work(Gi.Step.u(c), s)) : Th.Calls.seen(Rp.Rev(ds), _); b), No.differ.back(ds, Nil{}, ts, d)))))

def stays.of(~memory: Rt.Layout, +c: Gi.Step, +ns: List<&2, Ro.Note>, +xs: Rp.Calls(), +s: Ro.Sent, +z: Nt.State, +e: {Af.note.tickets(ns) == Sp.Calls.tickets(xs) : Qa.Us()}, h: Sa.Work.state(memory, Gi.Step.r(c), Gi.Step.run(c), Af.Then(Gi.Step.u(c), s, ns), z)) -> Stays(~memory, c)(Sa.Cell.at(z, Gi.Prog(~memory, c)))(Sp.Talk.ends(Sp.Calls.tickets(xs), Sp.Talk.with(Gi.Step.u(c), s))):
  (z, ({==}, (%e : Sa.Work.state(memory, Gi.Step.r(c), Gi.Step.run(c), Sp.Talk.ends(_, Sp.Talk.with(Gi.Step.u(c), s)), z); h)))

def notes.right(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Gi.Step, +h: Gi.Fine(~memory, ~limits, c), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +told: Gi.Told(~memory, c, es, ns, s, z), +ds: Rp.Calls(), +vs: Rp.Vals(), +ts: Qa.Us(), +a: Th.Calls.seen(ds, Sa.Talk.work(Gi.Step.u(c))), +d: Qa.Differ(Th.Calls.names(ds, ts)), +tk: Sa.Work.talk(Gi.Step.u(c)), +nt: Sp.Notes.tell(ns, Rp.Rev(ds), List.reverse(&2, Maybe<&2, Fl.Val>, vs), s),
  laws: No.Copies(~memory, ~limits, ~steps, ~enter, List.length(&2, Ro.Note, ns), Gi.Rounds(c)) & No.Copies(~memory, ~limits, ~steps, ~enter, List.length(&2, Li.Tab(), Af.Lists(c, ns, s)), Gi.Rounds(c))) -> Ro.Notes.are_right(ns, Gi.Step.run(c), False{}, Sp.Talk.with(Gi.Step.u(c), s), Stays(~memory, c)(Sa.Cell.at(z, Gi.Prog(~memory, c)))):
  (l1, l2) = laws
  No.walk(~memory, ~limits, ~steps, ~enter, ns, Rp.Rev(ds), List.reverse(&2, Maybe<&2, Fl.Val>, vs), c, l1, es, ns, s, z, (h, told), ts, Stays(~memory, c)(Sa.Cell.at(z, Gi.Prog(~memory, c))), Sp.Talk.with(Gi.Step.u(c), s), left.first(c, ds, ns, s, ts, a, d), nt,
    stays.of(~memory, c, ns, Rp.Rev(ds), s, z, Af.tell.tickets(ns, Rp.Rev(ds), List.reverse(&2, Maybe<&2, Fl.Val>, vs), s, nt), Af.after(~memory, ~limits, ~steps, ~enter, c, es, ns, s, z, l2, h, told, tk)))

# the message is one that the host can read, and its talk goes on
def says.right(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Gi.Step, more: @+n: Nat -> No.Copies(~memory, ~limits, ~steps, ~enter, n, Gi.Rounds(c)), +h: Gi.Fine(~memory, ~limits, c), +due: Ro.Due, +room: Room(Si.Max(Gi.Step.r(c)), due), +ws: Li.Tab(), x: Rp.Says(Gi.Step.names(c), Gi.Prog(~memory, c), Gi.Step.r(c), Gi.Step.u(c), ws, Gi.Turn(~memory, c))) -> Right(~memory, c, due, Gi.Turn(~memory, c)):
  match x:
    case Tuple{+es, Tuple{+ns, Tuple{+s, Tuple{+z, Tuple{+ew, Tuple{+sm, Tuple{+rd, Tuple{+en, Tuple{+ds, Tuple{+vs, Tuple{Tuple{Tuple{+a, Tuple{+ts, +d}}, +tk}, Tuple{_, Tuple{+nt, +at}}}}}}}}}}}}}:
      +nn = {List.length(&2, Ro.Note, ns) : Nat}
      +nl = {List.length(&2, Li.Tab(), Af.Lists(c, ns, s)) : Nat}
      %Equal.sym(Nt.Turn, Gi.Turn(~memory, c), Rp.Asks(es, ns, z), ew) : Right(~memory, c, due, _)
      (Rp.Tell(es, ns), ({==}, (room.kept(Si.Max(Gi.Step.r(c)), due, Nat.add(Ro.size(Ro.Tell.bytes(Rp.Tell(es, ns))), Ro.Tell.size(Rp.Tell(es, ns))), Si.kept(es, ns, Gi.Step.names(c), Gi.Prog(~memory, c), Gi.Step.u(c), s, z, Si.Max(Gi.Step.r(c)), Si.is.pages(Gi.Step.r(c), Sp.Talk.ends(Rp.Ticks(ds), Sp.Talk.with(Gi.Step.u(c), s)), z, Ro.Table.cut(~Pa.Offer, Rp.Ticks(ds), ws), at), rd, sm, en), room),
        (s, (en, sent.next(Gi.Step.u(c), s, v => Ro.Notes.are_right(ns, Gi.Step.run(c), False{}, v, Stays(~memory, c)(Sa.Cell.at(z, Gi.Prog(~memory, c)))),
          notes.right(~memory, ~limits, ~steps, ~enter, c, h, es, ns, s, z, (ew, en), ds, vs, ts, a, d, tk, nt, No.copies.split(~memory, ~limits, ~steps, ~enter, nn, nl, Gi.Rounds(c), more(Nat.add(nn, nl))))))))))

# All ends
# --------

def Cost(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Gi.Step, +y: Maybe<&2, Nat>) -> Nat:
  On.Most(Gi.Step.r(c), Gi.Step.ss(c), enter(Gi.Step.r(c))(On.Length(Gi.Step.ss(c))), y, steps(Gi.Step.r(c)))

def shown.right(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, nv: Sp.Never.law(~limits), kd: Sp.Kinds.law(~limits), +c: Gi.Step, more: @+n: Nat -> No.Copies(~memory, ~limits, ~steps, ~enter, n, Gi.Rounds(c)), +h: Gi.Fine(~memory, ~limits, c), +due: Ro.Due, +room: Room(Si.Max(Gi.Step.r(c)), due), +y: Maybe<&2, Nat>, no: On.Late(y, Gi.Step.f(c), Cost(~memory, ~limits, ~steps, ~enter, c, y)) -> {Ro.Due.is_due(due) == False{} : Bool}, +ws: Li.Tab(), +rl: Gi.Real(Gi.Step.run(c), ws),
  x: Gi.Shown(~memory, ~limits, ~steps, ~enter, c, ws, y)) -> Right(~memory, c, due, Gi.Turn(~memory, c)):
  match x:
    case Inl{a}: Empty.absurd(Right(~memory, c, due, Gi.Turn(~memory, c)), Gi.real.fine(~memory, ~limits, nv, kd, Gi.Step.src(c), Gi.Step.max(c), Gi.Step.names(c), Gi.Step.r(c), Gi.Step.run(c), Gi.fine.of(~memory, ~limits, c, h), ws, rl, a))
    case Inr{Inl{a}}: stop.right(~memory, c, due, Gi.Turn(~memory, c), a)
    case Inr{Inr{Inl{Tuple{+e, l}}}}: more.right(~memory, c, due, Gi.Turn(~memory, c), e, no(l))
    case Inr{Inr{Inr{Tuple{+e, Tuple{+q, a}}}}}: says.right(~memory, ~limits, ~steps, ~enter, c, more, h, due, room, ws, Rp.told.says(Gi.Step.names(c), Gi.Prog(~memory, c), Gi.Step.r(c), Gi.Step.u(c), ws, Gi.Turn(~memory, c), e, q, a))

# FACT: a step with a list of real calls. y: with how many steps each one ends
def real.right(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Gi.Step, laws: Gi.Laws(~memory, ~limits, ~steps, ~enter, Gi.Rounds(c)), more: @+n: Nat -> No.Copies(~memory, ~limits, ~steps, ~enter, n, Gi.Rounds(c)), +h: Gi.Fine(~memory, ~limits, c), +due: Ro.Due, +room: Room(Si.Max(Gi.Step.r(c)), due), +y: Maybe<&2, Nat>, no: On.Late(y, Gi.Step.f(c), Cost(~memory, ~limits, ~steps, ~enter, c, y)) -> {Ro.Due.is_due(due) == False{} : Bool},
  +ws: Li.Tab(), +same: Sa.Works.same(Sa.Talk.work(Gi.Step.u(c)), ws), +rl: Gi.Real(Gi.Step.run(c), ws), +kn: Ch.Known(y, Gi.Step.r(c), ws)) -> Right(~memory, c, due, Gi.Turn(~memory, c)):
  match laws:
    case Tuple{nv, Tuple{kd, Tuple{n2, Tuple{k2, Tuple{en, Tuple{lw, Tuple{rest, Tuple{go, Tuple{rw, _}}}}}}}}}:
      shown.right(~memory, ~limits, ~steps, ~enter, n2, k2, c, more, h, due, room, y, no, ws, rl, Gi.one(~memory, ~limits, ~steps, ~enter, nv, kd, en, c, lw, rest, go, rw, h, ws, same, y, kn))

# HOW MANY STEPS ARE ENOUGH for a row of long bytes, when each call ends in n steps of Flow
def Steps(~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +r: Sa.Role, +n: Nat, +long: Nat) -> Nat:
  On.Whole(enter(r)(long), Ws.Row.steps(long, Ms.Role.slots(r)), On.Chain(Some{1n+n}, steps(r)))

# Work.paid of steps.bend, with what Ends.law says of this run
def Paid(~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, due: Ro.Due, +r: Sa.Role, +run: Ro.Run, +long: Nat, +f: Nat) -> Type:
  match due:
    case Ro.Due{False{}, _, _, _}: Unit
    case Ro.Due{True{}, _, _, +m}: Gc.Le(Si.Big(Si.Max(r)), m) & Sigma<Nat, n => Gc.Le(Steps(~steps, ~enter, r, n, long), f) & En.Enough(~limits, run, n)>

def late.no(-G: Type, +f: Nat, +n: Nat, +l: Gc.Lt(f, n), +h: Gc.Le(n, f)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(f, f), False{}, Equal.sym(Bool, Nat.is_eq(f, f), True{}, K.eq.refl(f)), K.lt.ne(f, f, K.lt.le.lt(f, n, f, l, h))))

def due.right(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, +c: Gi.Step, laws: Gi.Laws(~memory, ~limits, ~steps, ~enter, Gi.Rounds(c)), more: @+n: Nat -> No.Copies(~memory, ~limits, ~steps, ~enter, n, Gi.Rounds(c)), +h: Gi.Fine(~memory, ~limits, c), due: Ro.Due, paid: Paid(~limits, ~steps, ~enter, due, Gi.Step.r(c), Gi.Step.run(c), On.Length(Gi.Step.ss(c)), Gi.Step.f(c)), x: Gi.Reals(Gi.Step.run(c), Sa.Talk.work(Gi.Step.u(c)))) -> Right(~memory, c, due, Gi.Turn(~memory, c)):
  match due paid x:
    case Ro.Due{False{}, +fu, +lo, +m} _ Tuple{+ws, Tuple{+same, +rl}}: real.right(~memory, ~limits, ~steps, ~enter, c, laws, more, h, Ro.Due{False{}, fu, lo, m}, Inl{{==}}, None{}, _ => {==}, ws, same, rl, Unit{})
    case Ro.Due{True{}, +fu, +lo, +m} Tuple{+big, Tuple{+n, Tuple{+le, en}}} Tuple{+ws, Tuple{+same, +rl}}:
      real.right(~memory, ~limits, ~steps, ~enter, c, laws, more, h, Ro.Due{True{}, fu, lo, m}, Inr{big}, Some{1n+n}, +l => late.no({True{} == False{} : Bool}, Gi.Step.f(c), Cost(~memory, ~limits, ~steps, ~enter, c, Some{1n+n}), l, le), ws, same, rl, En.ends(~memory, ~limits, Gi.Step.src(c), Gi.Step.max(c), Gi.Step.names(c), Gi.Step.r(c), Gi.Step.run(c), Gi.fine.of(~memory, ~limits, c, h), n, en, ws, rl))

# The row
# -------

# FACT: a row has fewer commands than bytes
def few(+r: Sa.Role, +ss: List<&2, Ro.Say<T.Bytes()>>) -> On.Few(r, ss):
  +n = {On.Length(ss) : Nat}
  +m = {Ms.Role.slots(r) : Nat}
  K.le.trans(2n+On.Count(ss), 1n+n, Ws.Row.steps(n, m), Cm.says.size(ss), L.lin([n, Nat.mul(16n, n), Nat.mul(4n, m)], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{64n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{1n}}], (K.le.add(n, Nat.mul(15n, n)), Unit{}), {==}))

# LAW: a step of a helper is right. first, more: the laws of the stretches, as often as the step needs them
def step(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, ~enter: Sa.Role -> Nat -> Nat, first: @+q: Nat -> Gi.Laws(~memory, ~limits, ~steps, ~enter, q), more: @+q: Nat -> @+n: Nat -> No.Copies(~memory, ~limits, ~steps, ~enter, n, q), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run),
  +t: Ro.Talk, +st: Nt.State, state: Sa.Work.state(memory, r, run, t, st), +ss: List<&2, Ro.Say<T.Bytes()>>, +u: Ro.Talk, +cs: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cs),
  +due: Ro.Due, +f: Nat, paid: Paid(~limits, ~steps, ~enter, due, r, run, Ro.size(Ro.Says.bytes(ss)), f)) ->
  Ro.Pulse.is_right(~Sa.Cell, ~Sa.Cell.read, Sa.Turn.pulse(Nt.Program.turn(f, Rup.Source.program(~memory, src), Ro.Says.bytes(ss), st), Sa.Cell.at(st, Rup.Source.program(~memory, src))), run, False{}, due, names, u, Sp.Work.stays(~memory, r, run, Rup.Source.program(~memory, src))):
  +c = {Gi.Step{src, max, names, r, run, t, u, st, ss, cs, f} : Gi.Step}
  +h = {(of, (On.state.data(memory, r, run, t, st, state), (few(r, ss), (hear, Pu.owns.of(run, cs, hold))))) : Gi.Fine(~memory, ~limits, c)}
  due.right(~memory, ~limits, ~steps, ~enter, c, first(Gi.Rounds(c)), more(Gi.Rounds(c)), h, due, paid, Gi.reals(Sa.Talk.work(u), run, Gi.stand.of(~memory, ~limits, c, h)))

# In the memory of the WASM target
# --------------------------------

def Wasm.step(first: @+q: Nat -> Gi.Laws(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, q), more: @+q: Nat -> @+n: Nat -> No.Copies(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, n, q), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run),
  +t: Ro.Talk, +st: Nt.State, state: Sa.Work.state(Tune.layout(), r, run, t, st), +ss: List<&2, Ro.Say<T.Bytes()>>, +u: Ro.Talk, +cs: List<&2, Ro.Claim>, +hear: {Ro.Says.hear(ss, False{}, names, t) == Some{Ro.Heard{u, cs}} : Maybe<&2, Ro.Heard>}, hold: Ro.Claims.hold(run, cs),
  +due: Ro.Due, +f: Nat, paid: Paid(~Tune.limits(), ~Sp.One, ~Sp.Two, due, r, run, Ro.size(Ro.Says.bytes(ss)), f)) ->
  Ro.Pulse.is_right(~Sa.Cell, ~Sa.Cell.read, Sa.Turn.pulse(Nt.Program.turn(f, Rup.Source.program(~Tune.layout(), src), Ro.Says.bytes(ss), st), Sa.Cell.at(st, Rup.Source.program(~Tune.layout(), src))), run, False{}, due, names, u, Sp.Work.stays(~Tune.layout(), r, run, Rup.Source.program(~Tune.layout(), src))):
  step(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, first, more, src, max, names, r, run, of, t, st, state, ss, u, cs, hear, hold, due, f, paid)

# The words of steps.bend
# -----------------------
#
# Ends.law has its number as a template, so this can only be said for one number (handover/helper-step-needs.txt, IV). Here it is that of steps.bend. The
# same lines give Work.step.law with the number of the proven Ends.law

def Wasm.Steps(+r: Sa.Role) -> Nat -> Nat -> Nat:
  n => long => Steps(~Sp.One, ~Sp.Two, r, n, long)

def Wasm.Most(+r: Sa.Role) -> Nat:
  Si.Big(Si.Max(r))

def Wasm.paid(due: Ro.Due, +r: Sa.Role, run: Ro.Run, +long: Nat, +f: Nat, en: Sp.Ends.law(~Tune.limits(), ~Sp.None.bound()), h: Sp.Work.paid(~Tune.limits(), ~Sp.None.bound(), ~(r => Wasm.Steps(r)), ~(r => Wasm.Most(r)), due, r, run, long, f)) -> Paid(~Tune.limits(), ~Sp.One, ~Sp.Two, due, r, run, long, f):
  match due run h:
    case Ro.Due{False{}, _, _, _} _ _: Unit{}
    case Ro.Due{True{}, _, _, +m} Ro.Run{+q, +p, +i, +rs} Tuple{+big, Tuple{+good, Tuple{+ns, Tuple{+tr, Tuple{+e, +le}}}}}: (big, (Sp.None.bound()(q)(p)(i)(rs)(good)(ns)(tr)(e), (le, en(q)(p)(i)(rs)(good)(ns)(tr)(e))))

def Wasm.law(first: @+q: Nat -> Gi.Laws(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, q), more: @+q: Nat -> @+n: Nat -> No.Copies(~Tune.layout(), ~Tune.limits(), ~Sp.One, ~Sp.Two, n, q), en: Sp.Ends.law(~Tune.limits(), ~Sp.None.bound())) -> Sp.Work.step.law(~Tune.layout(), ~Tune.limits(), ~Sp.None.bound(), ~(r => Wasm.Steps(r)), ~(r => Wasm.Most(r))):
  +src => +max => +names => +r => +run => +of => +t => +st => state => +ss => +u => +cs => +hear => hold => +due => +f => paid =>
    Wasm.step(first, more, src, max, names, r, run, of, t, st, state, ss, u, cs, hear, hold, due, f, Wasm.paid(due, r, run, Ro.size(Ro.Says.bytes(ss)), f, en, paid))
