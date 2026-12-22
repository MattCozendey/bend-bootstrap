# naive: the plain code of a book, turn by turn
# =============================================
#
# A program can ask the host for something, and go on with the answer
# (../../Session/impl.bend). Here is what the machine of ../Code/impl.bend gives then:
# the function that came with the request gets the answer. A batch program is the case
# of no answers.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../Code/impl.bend as Cd
import ../Code/spec.bend as Ks
import ../Native/impl.bend as Nt
import ./impl.bend as Nv
import ./spec.bend as Sp

# Turns
# -----

type Turn is Data:
  # the bytes of a result
  Turn.halt{out: List<&2, Word(8n)>}
  # those of a request, and the function that takes the answer
  Turn.ask{req: List<&2, Word(8n)>, k: Cd.Val}
  # the program is stuck, or its value is neither
  Turn.none{}
  Turn.wrong{}
  # it takes more steps
  Turn.more{}

def Ask.if(ok: Bool, req: Maybe<&2, List<&2, Word(8n)>>, k: Cd.Val) -> Turn:
  match ok req:
    case True{} Some{bs}:
      Turn.ask{bs, k}
    case _ _:
      Turn.none{}

# the request that a value is: Do{req, k}, as Session.unstep reads its term
def Val.ask(v: Cd.Val) -> Turn:
  match v:
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{+j}, Cd.Val.tup{Bk.Quan.Q1{}, req, Cd.Val.tup{Bk.Quan.Q1{}, k, Cd.Val.lab{+u}}}}:
      Ask.if(Sd.Name.is_eq(j, Sn.Session.name.do()) && Sd.Name.is_eq(u, Pg.Program.name.unit()), Sp.Val.bytes(req), k)
    case _:
      Turn.none{}

def Val.turn.of(bs: Maybe<&2, List<&2, Word(8n)>>, v: Cd.Val) -> Turn:
  match bs:
    case Some{out}:
      Turn.halt{out}
    case None{}:
      Val.ask(v)

# how a turn ends whose last value is v
def Val.turn(+v: Cd.Val) -> Turn:
  Val.turn.of(Sp.Val.bytes(v), v)

def Step.turn(s: Cd.Step) -> Turn:
  match s:
    case Cd.Step.next{_}:
      Turn.more{}
    case Cd.Step.done{v}:
      Val.turn(v)
    case Cd.Step.stuck{}:
      Turn.none{}
    case Cd.Step.wrong{}:
      Turn.wrong{}

# the start of a turn of the book ds with the input i. k: the function that waits for
# it; None{}: it is the first turn
def Turn.start(k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>) -> Cd.Step:
  match k:
    case None{}:
      Sp.Book.begin(ds, i)
    case Some{f}:
      Cd.Step.app(Nv.Book.code(ds), False{}, f, Sp.Val.of(Pg.Program.bytes(i)), Nil{})

# a turn, in at most n steps
def Book.turn(n: Nat, +ds: List<&2, Bk.Def>, k: Maybe<&2, Cd.Val>, i: List<&2, Word(8n)>) -> Turn:
  Step.turn(Cd.State.run(n, Nv.Book.code(ds), Turn.start(k, ds, i)))

# how a run ends whose turn ended with t. rs: the answers that the host still has
def Book.turns(rs: List<&2, List<&2, Word(8n)>>, t: Turn, +n: Nat, +ds: List<&2, Bk.Def>) -> Nt.End:
  match rs t:
    case _ Turn.halt{out}:
      Nt.End.halt{Nil{}, out}
    case Nil{} Turn.ask{req, _}:
      Nt.End.yield{[req]}
    case Con{r, rest} Turn.ask{req, k}:
      Nt.End.after(req, Book.turns(rest, Book.turn(n, ds, Some{k}, r), n, ds))
    case _ Turn.none{}:
      Nt.End.none{}
    case _ Turn.wrong{}:
      Nt.End.wrong{}
    case _ Turn.more{}:
      Nt.End.more{}

# the run of the book ds with the input i and the answers rs to its requests, in at most
# n steps for each turn. It never ends with memory or trap
def Book.session(+n: Nat, +ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Nt.End:
  Book.turns(rs, Book.turn(n, ds, None{}, i), n, ds)

# Memory
# ------

# the words of the values that a turn starts with
def Start.words(k: Maybe<&2, Cd.Val>, i: List<&2, Word(8n)>) -> Nat:
  match k:
    case None{}:
      Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{})
    case Some{f}:
      Nat.add(Sp.Val.words(f, False{}), Sp.Val.words(Sp.Val.of(Pg.Program.bytes(i)), False{}))

def Words.or(w: Maybe<&2, Nat>) -> Nat:
  match w:
    case Some{n}:
      n
    case None{}:
      0n

# the most words that the first n steps from s on hold at the end of a block
def Run.words(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step) -> Nat:
  match n s:
    case 1n+m Cd.Step.next{+t}:
      Nat.max(Words.or(Sp.State.words(kd, t)), Run.words(m, kd, Cd.State.step(kd, t)))
    case _ _:
      0n

def Turn.words(n: Nat, +ds: List<&2, Bk.Def>, +k: Maybe<&2, Cd.Val>, +i: List<&2, Word(8n)>) -> Nat:
  Nat.max(Start.words(k, i), Run.words(n, Nv.Book.code(ds), Turn.start(k, ds, i)))

# the same for the turns after one that ended with t
def Book.turns.words(rs: List<&2, List<&2, Word(8n)>>, t: Turn, +n: Nat, +ds: List<&2, Bk.Def>) -> Nat:
  match rs t:
    case Con{+r, rest} Turn.ask{_, +k}:
      Nat.max(Turn.words(n, ds, Some{k}, r), Book.turns.words(rest, Book.turn(n, ds, Some{k}, r), n, ds))
    case _ _:
      0n

# the most words that the run of ds holds in the first n steps of its turns
def Book.words(+n: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Nat:
  Nat.max(Turn.words(n, ds, None{}, i), Book.turns.words(rs, Book.turn(n, ds, None{}, i), n, ds))

# Laws
# ----

# how a run ends that says tr
def Trace.end(tr: Sn.Session.Trace) -> Nt.End:
  match tr:
    case Sn.Session.Trace.halt{reqs, out}:
      Nt.End.halt{reqs, out}
    case Sn.Session.Trace.yield{reqs}:
      Nt.End.yield{reqs}

# LAW: what the plain code says, Eval says
law session.sound:
  for +ds: List<&2, Bk.Def>
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +n: Nat
  for +tr: Sn.Session.Trace
  for h: {Book.session(n, ds, i, rs) == Trace.end(tr) : Nt.End}
  exs ns: List<&2, Nat>
  {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}

# LAW: what Eval says, the plain code says
law session.complete:
  for +ds: List<&2, Bk.Def>
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +ns: List<&2, Nat>
  for +tr: Sn.Session.Trace
  for h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
  exs n: Nat
  {Book.session(n, ds, i, rs) == Trace.end(tr) : Nt.End}

# LAW: then it holds 5/2 words at most for each node of Eval's largest term
law session.memory:
  for +ds: List<&2, Bk.Def>
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +ns: List<&2, Nat>
  for +tr: Sn.Session.Trace
  for h: {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
  for +n: Nat
  {Nat.is_le(Nat.mul(2n, Book.words(n, ds, i, rs)), Nat.mul(5n, Sn.Session.largest.of(Some{ds}, ns, i, rs))) == True{} : Bool}

# after the turns with the inputs js, the last one first, the function k waits for the
# next one; None{}: no turn was yet
def Waits(js: List<&2, List<&2, Word(8n)>>, -k: Maybe<&2, Cd.Val>, +ds: List<&2, Bk.Def>) -> Data:
  match js:
    case Nil{}:
      {k == None{} : Maybe<&2, Cd.Val>}
    case Con{i, rest}:
      Sigma<&2, &2, Maybe<&2, Cd.Val>, k0 => Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, Word(8n)>, req => Sigma<&2, &2, Cd.Val, f =>
        Sigma<&2, &2, Waits(rest, k0, ds), _ => Sigma<&2, &2, {Book.turn(n, ds, k0, i) == Turn.ask{req, f} : Turn}, _ => {k == Some{f} : Maybe<&2, Cd.Val>}>>>>>>

# LAW: no turn gets to a state that has no rule
law turn.never_wrong:
  for +ds: List<&2, Bk.Def>
  for +js: List<&2, List<&2, Word(8n)>>
  for +k: Maybe<&2, Cd.Val>
  for w: Waits(js, k, ds)
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for h: {Cd.State.run(n, Nv.Book.code(ds), Turn.start(k, ds, i)) == Cd.Step.wrong{} : Cd.Step}
  Empty

# LAW: each state of a turn takes each value for what it is
law turn.fine:
  for +ds: List<&2, Bk.Def>
  for +js: List<&2, List<&2, Word(8n)>>
  for +k: Maybe<&2, Cd.Val>
  for w: Waits(js, k, ds)
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for +s: Cd.State
  for h: {Cd.State.run(n, Nv.Book.code(ds), Turn.start(k, ds, i)) == Cd.Step.next{s} : Cd.Step}
  {Ks.State.is_fine(Nv.Book.code(ds), s) == True{} : Bool}
