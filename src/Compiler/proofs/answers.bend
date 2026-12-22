# compiler: the answers that a session uses
# =========================================
#
# The host may have more answers than the program asks for. A session that says tr uses one
# answer for each request but the last one of a yield; the others change nothing.

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../Naive/turns.bend as Nu
import ../Naive/proofs/kit.bend as K
import ../Naive/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../Naive/proofs/peak.bend as Pk
import ../Naive/proofs/sessions.bend as Se
import ../Native/impl.bend as Nt
import ../Flow/spec.bend as Fs

def Bytes() -> Data:
  List<&2, Word(8n)>

def reqs(tr: Sn.Session.Trace) -> List<&2, Bytes()>:
  match tr:
    case Sn.Session.Trace.halt{rs, _}:
      rs
    case Sn.Session.Trace.yield{rs}:
      rs

# the answers among rs that a session with the requests qs uses
def used(rs: List<&2, Bytes()>, qs: List<&2, Bytes()>) -> List<&2, Bytes()>:
  match rs qs:
    case Con{r, rest} Con{_, qs2}:
      Con{r, used(rest, qs2)}
    case _ _:
      Nil{}

# the requests of a trace that starts with q
def reqs.cons(q: Bytes(), p: Sn.Session.Trace, +tr: Sn.Session.Trace, e: {Sn.Session.trace.cons(q, Some{p}) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> {Con{q, reqs(p)} == reqs(tr) : List<&2, Bytes()>}:
  match p:
    case Sn.Session.Trace.halt{+rs, +o}:
      Equal.cong(Sn.Session.Trace, List<&2, Bytes()>, t => reqs(t), Sn.Session.Trace.halt{Con{q, rs}, o}, tr, Se.tr.some.inj(Sn.Session.Trace.halt{Con{q, rs}, o}, tr, e))
    case Sn.Session.Trace.yield{+rs}:
      Equal.cong(Sn.Session.Trace, List<&2, Bytes()>, t => reqs(t), Sn.Session.Trace.yield{Con{q, rs}}, tr, Se.tr.some.inj(Sn.Session.Trace.yield{Con{q, rs}}, tr, e))

# The program
# -----------

# e says tr, after the request q
def End.cons(-q: Bytes(), -e: Nt.End, -tr: Sn.Session.Trace) -> Data:
  Sigma<&2, &2, Sn.Session.Trace, p => K.P2({e == Nu.Trace.end(p) : Nt.End}, {Sn.Session.trace.cons(q, Some{p}) == Some{tr} : Maybe<&2, Sn.Session.Trace>})>

def end.no(-X: Type, tr: Sn.Session.Trace, -e: Nt.End, n: {Se.tr.of(e) == None{} : Maybe<&2, Sn.Session.Trace>}, h: {e == Nu.Trace.end(tr) : Nt.End}) -> X:
  Se.tr.no(X, tr, Equal.trans(Maybe<&2, Sn.Session.Trace>, None{}, Se.tr.of(e), Some{tr}, Equal.sym(Maybe<&2, Sn.Session.Trace>, Se.tr.of(e), None{}, n),
    (%Equal.sym(Nt.End, e, Nu.Trace.end(tr), h) : {Se.tr.of(_) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; Se.tr.end(tr) : {Se.tr.of(e) == Some{tr} : Maybe<&2, Sn.Session.Trace>})))

def some.of(+e: Nt.End, +tr: Sn.Session.Trace, h: {e == Nu.Trace.end(tr) : Nt.End}) -> {Se.tr.of(e) == Some{tr} : Maybe<&2, Sn.Session.Trace>}:
  %Equal.sym(Nt.End, e, Nu.Trace.end(tr), h) : {Se.tr.of(_) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
  Se.tr.end(tr)

def end.cons(e: Nt.End, +q: Bytes(), +tr: Sn.Session.Trace, h: {Nt.End.after(q, e) == Nu.Trace.end(tr) : Nt.End}) -> End.cons(q, e, tr):
  match e:
    case Nt.End.halt{+rs, +o}:
      (Sn.Session.Trace.halt{rs, o}, {==}, some.of(Nt.End.halt{Con{q, rs}, o}, tr, h))
    case Nt.End.yield{+rs}:
      (Sn.Session.Trace.yield{rs}, {==}, some.of(Nt.End.yield{Con{q, rs}}, tr, h))
    case Nt.End.memory{}:
      end.no(End.cons(q, Nt.End.memory{}, tr), tr, Nt.End.memory{}, {==}, h)
    case Nt.End.none{}:
      end.no(End.cons(q, Nt.End.none{}, tr), tr, Nt.End.none{}, {==}, h)
    case Nt.End.trap{}:
      end.no(End.cons(q, Nt.End.trap{}, tr), tr, Nt.End.trap{}, {==}, h)
    case Nt.End.wrong{}:
      end.no(End.cons(q, Nt.End.wrong{}, tr), tr, Nt.End.wrong{}, {==}, h)
    case Nt.End.more{}:
      end.no(End.cons(q, Nt.End.more{}, tr), tr, Nt.End.more{}, {==}, h)

# a program that says tr with the answers that it uses says it with all of them
def Same(+n: Nat, +p: Nt.Program, +rs: List<&2, Bytes()>, +us: List<&2, Bytes()>, +t: Nt.Turn, -tr: Sn.Session.Trace) -> Type:
  @h: {Nt.Program.turns(us, t, n, p) == Nu.Trace.end(tr) : Nt.End} -> {Nt.Program.turns(rs, t, n, p) == Nu.Trace.end(tr) : Nt.End}

def same.con(+n: Nat, +p: Nt.Program, +r: Bytes(), +rest: List<&2, Bytes()>, +us: List<&2, Bytes()>, +q: Bytes(), +s: Nt.State, +tr: Sn.Session.Trace, h: End.cons(q, Nt.Program.turns(us, Nt.Program.turn(n, p, r, s), n, p), tr),
  ih: @+t: Sn.Session.Trace -> @-c: {Sn.Session.trace.cons(q, Some{t}) == Some{tr} : Maybe<&2, Sn.Session.Trace>} -> @h: {Nt.Program.turns(us, Nt.Program.turn(n, p, r, s), n, p) == Nu.Trace.end(t) : Nt.End} -> {Nt.Program.turns(rest, Nt.Program.turn(n, p, r, s), n, p) == Nu.Trace.end(t) : Nt.End}) ->
  {Nt.End.after(q, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, s), n, p)) == Nu.Trace.end(tr) : Nt.End}:
  (+t, e, +c) = h
  %Equal.sym(Nt.End, Nt.Program.turns(rest, Nt.Program.turn(n, p, r, s), n, p), Nu.Trace.end(t), ih(t, c, e)) : {Nt.End.after(q, _) == Nu.Trace.end(tr) : Nt.End}
  Se.tr.end.of(t, tr, q, c)

def list.is(xs: List<&2, Bytes()>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

# rs: the answers of the host; qs: the requests of tr
def same.go(rs: List<&2, Bytes()>, qs: List<&2, Bytes()>, +n: Nat, +p: Nt.Program, t: Nt.Turn, +tr: Sn.Session.Trace, +e: {qs == reqs(tr) : List<&2, Bytes()>}, h: {Nt.Program.turns(used(rs, qs), t, n, p) == Nu.Trace.end(tr) : Nt.End}) ->
  {Nt.Program.turns(rs, t, n, p) == Nu.Trace.end(tr) : Nt.End}:
  match rs qs t:
    case Nil{} _ t0:
      h
    case Con{_, _} _ Nt.Turn.halt{_}:
      h.halt
    case _ _ _:
      ?TODO
