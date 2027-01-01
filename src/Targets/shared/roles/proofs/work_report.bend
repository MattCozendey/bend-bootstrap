# roles: one message for all lists of calls
# =========================================
#
# work_one.bend says for each list of calls how a step of a helper ends. The step is one run, so its message is the same for all lists: the same entries,
# the same notes, the same state. FACT later: then each list that is not wrong has a report on this message.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/run_input.bend as Ri
import ../../target.bend as T
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/read.bend as Rd
import ../../../Pair/role.bend as Ro
import ../../../Pair/proofs/link/message.bend as Lm
import ../cut.bend as Cu
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./steps.bend as Sp
import ./work_chain.bend as Ch
import ./work_lists.bend as Li
import ./work_one.bend as On

def Us() -> Data:
  List<&2, U32>

# the message
def Tell(+es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>) -> Ro.Tell:
  Ro.Tell{es, ns, Ro.Last.go{}}

def Calls() -> Data:
  List<&2, Th.Call>

def Vals() -> Data:
  List<&2, Maybe<&2, Fl.Val>>

def Rev(+ds: Calls()) -> Calls():
  List.reverse(&2, Th.Call, ds)

def Ticks(+ds: Calls()) -> Us():
  List.reverse(&2, U32, Sp.Calls.tickets(ds))

# the calls ds are calls of the talk, each with a ticket of its own, beside others
def Told.fine(+u: Ro.Talk, +ds: Calls()) -> Data:
  Gc.And(Th.Calls.seen(ds, Sa.Talk.work(u)), Hp.Ex(Us(), more => {Th.Names.differ(Th.Calls.names(ds, more)) == True{} : Bool}))

# WHAT THE MESSAGE IS FOR THE LIST ws: the calls ds are done, with the values vs
def Report(+r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State) -> Data:
  Hp.Ex(Calls(), ds => Hp.Ex(Vals(), vs => Gc.And(Gc.And(Told.fine(u, ds), Sa.Work.talk(u)), Gc.And(Sa.Dones.fine(ds, vs, Sa.Role.cuts(r), Ch.Role.bs(r), ws),
    Gc.And(Sp.Notes.tell(ns, Rev(ds), List.reverse(&2, Maybe<&2, Fl.Val>, vs), s), Sa.Work.is_at(r, Sp.Talk.ends(Ticks(ds), Sp.Talk.with(u, s)), z, Ro.Table.cut(~Pa.Offer, Ticks(ds), ws)))))))

# the host reads the message in the state z
def Asks(+es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +z: Nt.State) -> Nt.Turn:
  Nt.Turn.ask{Ro.Tell.bytes(Tell(es, ns)), z}

def Reads(+names: B.Names, +prog: Nt.Program, +u: Ro.Talk, +es: List<&2, Ro.Entry>, +s: Ro.Sent, +z: Nt.State) -> Data:
  {Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, names, Sa.Cell.at(z, prog), Some{Ro.Talk.sent(u)}) == Some{s} : Maybe<&2, Ro.Sent>}

# the turn w is a message with a report for ws
def Says(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +w: Nt.Turn) -> Data:
  Hp.Ex(List<&2, Ro.Entry>, es => Hp.Ex(List<&2, Ro.Note>, ns => Hp.Ex(Ro.Sent, s => Hp.Ex(Nt.State, z => Gc.And({w == Asks(es, ns, z) : Nt.Turn}, Gc.And(Sp.Tell.is_small(Tell(es, ns)), Gc.And({Nt.State.read(z) == Some{Ro.Tell.bytes(Tell(es, ns))} : Maybe<&2, T.Bytes()>}, Gc.And(Reads(names, prog, u, es, s, z), Report(r, u, ws, ns, s, z)))))))))

# The calls that are done
# -----------------------

def differ.rest(run: Calls(), +ts: Us(), h: {Th.Names.differ(Th.Calls.names(run, ts)) == True{} : Bool}) -> {Th.Names.differ(ts) == True{} : Bool}:
  match run h:
    case Nil{} h1: h1
    case Con{Th.Call{+t, _}, +rest} h1: differ.rest(rest, ts, K.and.r(Th.Names.miss(Th.Calls.names(rest, ts), t), Th.Names.differ(Th.Calls.names(rest, ts)), h1))

def fine.has(u: Ro.Talk, +cs: List<&2, Cu.Cut>, +js: Calls(), +ds: Calls(), +qs: Th.Nexts(), +ss: Th.Seens(), +m: List<&2, Nt.Wd>, h: Th.Worker.has(u, cs, js, ds, qs, ss, m)) -> Told.fine(u, ds):
  match u h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{_, Tuple{Tuple{_, d}, Tuple{_, Tuple{Tuple{_, a}, _}}}}: (a, (Th.Nexts.names(qs), differ.rest(js, Th.Calls.names(ds, Th.Nexts.names(qs)), d)))

def fine.keeps(r: Sa.Role, +u: Ro.Talk, +js: Calls(), +ds: Calls(), +qs: Th.Nexts(), h: Ss.Here, g: Sa.Work.keeps(r, u, js, ds, qs, h)) -> Told.fine(u, ds):
  match r h g:
    case Sa.Role{_, _, _, +s, +cs, _} Ss.Here{+m, +g, +e, +new, +old} Tuple{_, Tuple{+ss, Tuple{_, Tuple{a, _}}}}: fine.has(u, cs, js, ds, qs, ss, m, a)

def last.fine(r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +js: Calls(), +c: Sa.Stop, +ds: Calls(), +vs: Vals(), +qs: Th.Nexts(), +w: Nt.Wd, +h: Ss.Here, g: Sp.Work.last(r, u, ws, js, c, ds, vs, qs, w, h)) -> Gc.And(Gc.And(Told.fine(u, ds), Sa.Work.talk(u)), Sa.Dones.fine(ds, vs, Sa.Role.cuts(r), Ch.Role.bs(r), ws)):
  match r g:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q} Tuple{Tuple{a, _}, Tuple{f, Tuple{_, Tuple{_, Tuple{_, t}}}}}: ((fine.keeps(Sa.Role{x, gs, b, s, cs, q}, u, js, ds, qs, h, a), t), f)

def status.asks(+es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +z: Nt.State, +e: Nt.Res, +ee: {e == Nt.Res.ret{Nt.Status.more(), z} : Nt.Res}, +rd: {Nt.State.read(z) == Some{Ro.Tell.bytes(Tell(es, ns))} : Maybe<&2, T.Bytes()>}) -> {Ri.Status(e) == Asks(es, ns, z) : Nt.Turn}:
  %Equal.sym(Nt.Res, e, Nt.Res.ret{Nt.Status.more(), z}, ee) : {Ri.Status(_) == Asks(es, ns, z) : Nt.Turn}
  %Equal.sym(Maybe<&2, T.Bytes()>, Nt.State.read(z), Some{Ro.Tell.bytes(Tell(es, ns))}, rd) : {Nt.Turn.read(_, bs => Nt.Turn.ask{bs, z}) == Asks(es, ns, z) : Nt.Turn}
  {==}

def says.of(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +w: Nt.Turn, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +ds: Calls(), +vs: Vals(), +ew: {w == Asks(es, ns, z) : Nt.Turn}, +sm: Sp.Tell.is_small(Tell(es, ns)), +rd: {Nt.State.read(z) == Some{Ro.Tell.bytes(Tell(es, ns))} : Maybe<&2, T.Bytes()>}, +en: Reads(names, prog, u, es, s, z),
  +nt: Sp.Notes.tell(ns, Rev(ds), List.reverse(&2, Maybe<&2, Fl.Val>, vs), s), +at: Sa.Work.is_at(r, Sp.Talk.ends(Ticks(ds), Sp.Talk.with(u, s)), z, Ro.Table.cut(~Pa.Offer, Ticks(ds), ws)), h: Gc.And(Gc.And(Told.fine(u, ds), Sa.Work.talk(u)), Sa.Dones.fine(ds, vs, Sa.Role.cuts(r), Ch.Role.bs(r), ws))) -> Says(names, prog, r, u, ws, w):
  (a, b) = h
  (es, (ns, (s, (z, (ew, (sm, (rd, (en, (ds, (vs, (a, (b, (nt, at)))))))))))))

# FACT: the end of the chain is a message
def told.says(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +w: Nt.Turn, +e: Nt.Res, +ew: {w == Ri.Status(e) : Nt.Turn}, h: Ch.Told(names, prog, r, u, ws, e)) -> Says(names, prog, r, u, ws, w):
  match h:
    case Tuple{+js, Tuple{+c, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+v, Tuple{+h1, Tuple{+l, Tuple{+es, Tuple{+ns, Tuple{+s, Tuple{+z, Tuple{Tuple{Tuple{+ee, Tuple{+rd, +sm}}, _}, Tuple{+en, Tuple{+nt, +at}}}}}}}}}}}}}}}:
      says.of(names, prog, r, u, ws, w, es, ns, s, z, ds, vs, Equal.trans(Nt.Turn, w, Ri.Status(e), Asks(es, ns, z), ew, status.asks(es, ns, z, e, ee, rd)), sm, rd, en, nt, at, last.fine(r, u, ws, js, c, ds, vs, qs, v, h1, l))

# Another list
# ------------

def ask.bytes(w: Nt.Turn) -> T.Bytes():
  match w:
    case Nt.Turn.ask{bs, _}: bs
    case _: Nil{}

def ask.state(+d: Nt.State, w: Nt.Turn) -> Nt.State:
  match w:
    case Nt.Turn.ask{_, s}: s
    case _: d

def tell.entries(w: Ro.Tell) -> List<&2, Ro.Entry>:
  match w:
    case Ro.Tell{es, _, _}: es

def tell.notes(w: Ro.Tell) -> List<&2, Ro.Note>:
  match w:
    case Ro.Tell{_, ns, _}: ns

# FACT: a message is known by its bytes
def tell.same(+a: Ro.Tell, +b: Ro.Tell, +e: {Ro.Tell.bytes(a) == Ro.Tell.bytes(b) : T.Bytes()}) -> {a == b : Ro.Tell}:
  K.some.inj(Ro.Tell, a, b, Equal.trans(Maybe<&2, Ro.Tell>, Some{a}, Rd.Tell.read(Ro.Tell.bytes(a)), Some{b}, Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(Ro.Tell.bytes(a)), Some{a}, Lm.tell.back(a)),
    (%Equal.sym(T.Bytes(), Ro.Tell.bytes(a), Ro.Tell.bytes(b), e) : {Rd.Tell.read(_) == Some{b} : Maybe<&2, Ro.Tell>}; Lm.tell.back(b))))

def report.to(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +e2: List<&2, Ro.Entry>, +n2: List<&2, Ro.Note>, +s2: Ro.Sent, +z2: Nt.State,
  +ee: {e2 == es : List<&2, Ro.Entry>}, +en: {n2 == ns : List<&2, Ro.Note>}, +ez: {z2 == z : Nt.State}, +rd: Reads(names, prog, u, es, s, z), +r2: Reads(names, prog, u, e2, s2, z2), h: Report(r, u, ws, n2, s2, z2)) -> Report(r, u, ws, ns, s, z):
  +r3 = {(%ee : Reads(names, prog, u, _, s2, z2); r2) : Reads(names, prog, u, es, s2, z2)}
  +r4 = {(%ez : Reads(names, prog, u, es, s2, _); r3) : Reads(names, prog, u, es, s2, z)}
  +es2 = {K.some.inj(Ro.Sent, s2, s, Equal.trans(Maybe<&2, Ro.Sent>, Some{s2}, Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, names, Sa.Cell.at(z, prog), Some{Ro.Talk.sent(u)}), Some{s}, Equal.sym(Maybe<&2, Ro.Sent>, Ro.Entries.read(~Sa.Cell, ~Sa.Cell.read, es, names, Sa.Cell.at(z, prog), Some{Ro.Talk.sent(u)}), Some{s2}, r4), rd)) : {s2 == s : Ro.Sent}}
  %en : Report(r, u, ws, _, s, z)
  %es2 : Report(r, u, ws, n2, _, z)
  %ez : Report(r, u, ws, n2, s2, _)
  h

def says.report(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +w: Nt.Turn, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +ew: {w == Asks(es, ns, z) : Nt.Turn}, +rd: Reads(names, prog, u, es, s, z), h: Says(names, prog, r, u, ws, w)) -> Report(r, u, ws, ns, s, z):
  match h:
    case Tuple{+e2, Tuple{+n2, Tuple{+s2, Tuple{+z2, Tuple{+e, Tuple{_, Tuple{_, Tuple{+r2, a}}}}}}}}:
      +q = {Equal.trans(Nt.Turn, Asks(e2, n2, z2), w, Asks(es, ns, z), Equal.sym(Nt.Turn, w, Asks(e2, n2, z2), e), ew) : {Asks(e2, n2, z2) == Asks(es, ns, z) : Nt.Turn}}
      +tt = {tell.same(Tell(e2, n2), Tell(es, ns), Equal.cong(Nt.Turn, T.Bytes(), x => ask.bytes(x), Asks(e2, n2, z2), Asks(es, ns, z), q)) : {Tell(e2, n2) == Tell(es, ns) : Ro.Tell}}
      report.to(names, prog, r, u, ws, es, ns, s, z, e2, n2, s2, z2, Equal.cong(Ro.Tell, List<&2, Ro.Entry>, x => tell.entries(x), Tell(e2, n2), Tell(es, ns), tt), Equal.cong(Ro.Tell, List<&2, Ro.Note>, x => tell.notes(x), Tell(e2, n2), Tell(es, ns), tt),
        Equal.cong(Nt.Turn, Nt.State, x => ask.state(z, x), Asks(e2, n2, z2), Asks(es, ns, z), q), rd, r2, a)

def Is.ask(w: Nt.Turn) -> Bool:
  match w:
    case Nt.Turn.ask{_, _}: True{}
    case _: False{}

def ask.no(-G: Type, +w: Nt.Turn, +v: Nt.Turn, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +z: Nt.State, +ew: {w == Asks(es, ns, z) : Nt.Turn}, +e: {w == v : Nt.Turn}, +no: {Is.ask(v) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Is.ask(v), False{}, Equal.cong(Nt.Turn, Bool, x => Is.ask(x), Asks(es, ns, z), v, Equal.trans(Nt.Turn, Asks(es, ns, z), w, v, Equal.sym(Nt.Turn, w, Asks(es, ns, z), ew), e)), no))

# FACT: the message that one list gave has a report for each list that is not wrong
def later(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +u: Ro.Talk, +ws: Li.Tab(), +y: Maybe<&2, Nat>, +f: Nat, +most: Nat, +w: Nt.Turn, +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +s: Ro.Sent, +z: Nt.State, +ew: {w == Asks(es, ns, z) : Nt.Turn}, +rd: Reads(names, prog, u, es, s, z),
  h: On.Shown(names, prog, r, u, ws, y, f, most, w)) -> Gc.Alt(Sa.Works.wrong(r, ws), Report(r, u, ws, ns, s, z)):
  match h:
    case Inl{a}: Inl{a}
    case Inr{Inl{Inl{+e}}}: ask.no(Gc.Alt(Sa.Works.wrong(r, ws), Report(r, u, ws, ns, s, z)), w, Nt.Turn.memory{}, es, ns, z, ew, e, {==})
    case Inr{Inl{Inr{Inl{+e}}}}: ask.no(Gc.Alt(Sa.Works.wrong(r, ws), Report(r, u, ws, ns, s, z)), w, Nt.Turn.none{}, es, ns, z, ew, e, {==})
    case Inr{Inl{Inr{Inr{+e}}}}: ask.no(Gc.Alt(Sa.Works.wrong(r, ws), Report(r, u, ws, ns, s, z)), w, Nt.Turn.trap{}, es, ns, z, ew, e, {==})
    case Inr{Inr{Inl{Tuple{+e, _}}}}: ask.no(Gc.Alt(Sa.Works.wrong(r, ws), Report(r, u, ws, ns, s, z)), w, Nt.Turn.more{}, es, ns, z, ew, e, {==})
    case Inr{Inr{Inr{Tuple{+e, Tuple{+q, a}}}}}: Inr{says.report(names, prog, r, u, ws, w, es, ns, s, z, ew, rd, told.says(names, prog, r, u, ws, w, e, q, a))}
