# What the ordinary program of a pair gives after the requests of the pair
# ========================================================================
#
# A book has one trace for an input and the responses. So a replay that starts with requests which the book makes is the ordinary session.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Book/impl.bend as Bk
import ../../../Session/impl.bend as Sn
import ../../../Compiler/Naive/turns.bend as Nu
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Flow/impl.bend as Fl
import ../../../Compiler/Build/program.bend as Pr
import ../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../Compiler/proofs/core.bend as Co
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../Wasm/tuning.bend as Tune
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../../Wasm/Model/proofs/restores.bend as Re
import ./make_homes.bend as Mh

def Bs() -> Data:
  List<&2, T.Bytes()>

def Len(xs: Bs()) -> Nat:
  List.length(&2, T.Bytes(), xs)

def Take(xs: Bs(), n: Nat) -> Bs():
  List.take(&2, T.Bytes(), xs, n)

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Eval gives tr
def Gives(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace) -> Data:
  Sigma<&2, &2, List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

# each request of qs is the next one of the book, with the responses before it
def Asked(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +qs: Bs()) -> Type:
  @+k: Nat -> Yes(Nat.is_lt(k, Len(qs))) -> Gives(p, i, Take(rs, k), Sn.Session.Trace.yield{Take(qs, 1n+k)})

# One trace
# ---------

def End.trace(e: Nt.End) -> Sn.Session.Trace:
  match e:
    case Nt.End.halt{reqs, out}: Sn.Session.Trace.halt{reqs, out}
    case Nt.End.yield{reqs}: Sn.Session.Trace.yield{reqs}
    case _: Sn.Session.Trace.yield{Nil{}}

def trace.back(tr: Sn.Session.Trace) -> {End.trace(Nu.Trace.end(tr)) == tr : Sn.Session.Trace}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def trace.over(tr: Sn.Session.Trace) -> {Rf.End.is_more(Nu.Trace.end(tr)) == False{} : Bool}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def flow.up(+m: Nat, +n: Nat, +q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +a: Sn.Session.Trace, +e: {Fs.Flow.run(m, q, i, rs) == Nu.Trace.end(a) : Nt.End}) -> {Fs.Flow.run(Nat.add(m, n), q, i, rs) == Nu.Trace.end(a) : Nt.End}:
  Equal.trans(Nt.End, Fs.Flow.run(Nat.add(m, n), q, i, rs), Fs.Flow.run(m, q, i, rs), Nu.Trace.end(a),
    Rf.flow.stays(m, n, Fs.Prog.blocks(q), None{}, i, rs, (%Equal.sym(Nt.End, Fs.Flow.run(m, q, i, rs), Nu.Trace.end(a), e) : {Rf.End.is_more(_) == False{} : Bool}; trace.over(a))), e)

def flow.one(+q: Fs.Prog, +i: T.Bytes(), +rs: Bs(), +a: Sn.Session.Trace, +b: Sn.Session.Trace, x: Sigma<Nat, m => {Fs.Flow.run(m, q, i, rs) == Nu.Trace.end(a) : Nt.End}>, y: Sigma<Nat, m => {Fs.Flow.run(m, q, i, rs) == Nu.Trace.end(b) : Nt.End}>) -> {a == b : Sn.Session.Trace}:
  (+m, +e) = x
  (+n, +g) = y
  +h = {K.sym_trans(Nt.End, Fs.Flow.run(Nat.add(m, n), q, i, rs), Nu.Trace.end(a), Nu.Trace.end(b), flow.up(m, n, q, i, rs, a, e),
    (%K.add.comm(n, m) : {Fs.Flow.run(_, q, i, rs) == Nu.Trace.end(b) : Nt.End}; flow.up(n, m, q, i, rs, b, g))) : {Nu.Trace.end(a) == Nu.Trace.end(b) : Nt.End}}
  K.trans3(Sn.Session.Trace, a, End.trace(Nu.Trace.end(a)), End.trace(Nu.Trace.end(b)), b, Equal.sym(Sn.Session.Trace, End.trace(Nu.Trace.end(a)), a, trace.back(a)), Equal.cong(Nt.End, Sn.Session.Trace, z => End.trace(z), Nu.Trace.end(a), Nu.Trace.end(b), h), trace.back(b))

def gives.flow(+ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Bs(), +a: Sn.Session.Trace, g: Gives(p, i, rs, a)) ->
  Sigma<Nat, m => {Fs.Flow.run(m, Pr.Book.prog(~Tune.limits(), 0n, ds, Mh.The.homes(0n, ds)), i, rs) == Nu.Trace.end(a) : Nt.End}>:
  (+ns, e) = g
  Co.eval.flow(~Tune.limits(), 0n, ds, Mh.The.homes(0n, ds), Mh.book.ok(0n, ds), i, rs, ns, a, (%read : {Sn.Session.gives.of(_, ns, i, rs) == Some{a} : Maybe<&2, Sn.Session.Trace>}; e))

# LAW: Eval gives one trace, whatever the steps of its turns are
def gives.one(+ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Bs(), +a: Sn.Session.Trace, +b: Sn.Session.Trace, g: Gives(p, i, rs, a), h: Gives(p, i, rs, b)) -> {a == b : Sn.Session.Trace}:
  flow.one(Pr.Book.prog(~Tune.limits(), 0n, ds, Mh.The.homes(0n, ds)), i, rs, a, b, gives.flow(ds, p, read, i, rs, a, g), gives.flow(ds, p, read, i, rs, b, h))

# The replay
# ----------

def Right.wrong(+w: T.Bytes(), +p: T.Bytes()) -> Type:
  T.NoWrongTrace(W.Wasm.Engine, f => i => rs => d => W.Wasm.run_session(f, w, i, rs, d), p)

def Trace.reqs(tr: Sn.Session.Trace) -> Bs():
  match tr:
    case Sn.Session.Trace.halt{qs, _}: qs
    case Sn.Session.Trace.yield{qs}: qs

def Trace.halts(tr: Sn.Session.Trace) -> Bool:
  match tr:
    case Sn.Session.Trace.halt{_, _}: True{}
    case Sn.Session.Trace.yield{_}: False{}

def halt.not(-X: Type, +qs: Bs(), +out: T.Bytes(), +ps: Bs(), e: {Sn.Session.Trace.halt{qs, out} == Sn.Session.Trace.yield{ps} : Sn.Session.Trace}) -> X:
  K.ft(X, Equal.cong(Sn.Session.Trace, Bool, t => Trace.halts(t), Sn.Session.Trace.halt{qs, out}, Sn.Session.Trace.yield{ps}, e))

def one.of(+ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Bs(), +a: Sn.Session.Trace, +b: Sn.Session.Trace, x: Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{a} : Maybe<&2, Sn.Session.Trace>}>, g: Gives(p, i, rs, b)) -> {a == b : Sn.Session.Trace}:
  (+ns, +e) = x
  gives.one(ds, p, read, i, rs, a, b, (ns, e), g)

# what a session gives fits to the request that the book makes
def fits(o: Oc.Outcome, +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Bs(), +qs: Bs(), g: Gives(p, i, rs, Sn.Session.Trace.yield{qs}),
  h: @+tr: Sn.Session.Trace -> {o == T.Outcome.of(tr) : Oc.Outcome} -> Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>) -> Re.Fits(o, qs):
  match o h:
    case Oc.Outcome.halt{+ps, +out} k:
      halt.not(Empty, ps, out, qs, one.of(ds, p, read, i, rs, Sn.Session.Trace.halt{ps, out}, Sn.Session.Trace.yield{qs}, k(Sn.Session.Trace.halt{ps, out})({==}), g))
    case Oc.Outcome.yield{+ps} k:
      Equal.cong(Sn.Session.Trace, Bs(), t => Trace.reqs(t), Sn.Session.Trace.yield{ps}, Sn.Session.Trace.yield{qs}, one.of(ds, p, read, i, rs, Sn.Session.Trace.yield{ps}, Sn.Session.Trace.yield{qs}, k(Sn.Session.Trace.yield{ps})({==}), g))
    case Oc.Outcome.out_of_memory{} _:
      Unit{}
    case Oc.Outcome.out_of_stack{} _:
      Unit{}
    case Oc.Outcome.refused{} _:
      Unit{}
    case Oc.Outcome.no_result{} _:
      Unit{}
    case Oc.Outcome.unsupported{} _:
      Unit{}
    case Oc.Outcome.trap{} _:
      Unit{}
    case Oc.Outcome.not_done{} _:
      Unit{}

def sent(+f: Nat, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Bs(), +d: W.Wasm.Engine, +qs: Bs(), a: Asked(p, i, rs, qs), wrong: Right.wrong(w, p)) ->
  Re.Sent(g => xs => W.Wasm.run_session(g, w, i, xs, d), rs, qs):
  +g => +k => l => fits(W.Wasm.run_session(g, w, i, Take(rs, k), d), ds, p, read, i, Take(rs, k), Take(qs, 1n+k), a(k)(l), wrong(g)(i)(Take(rs, k))(d))

# LAW: a replay after requests of the book is the ordinary session
def replay(+f: Nat, +w: T.Bytes(), +ds: List<&2, Bk.Def>, +p: T.Bytes(), +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +i: T.Bytes(), +rs: Bs(), +d: W.Wasm.Engine, +qs: Bs(), +l: Yes(Nat.is_le(Len(qs), Len(rs))), a: Asked(p, i, rs, qs), wrong: Right.wrong(w, p)) ->
  {Wh.Wasm.restore(f, w, i, rs, d, qs) == W.Wasm.run_session(f, w, i, rs, d) : Oc.Outcome}:
  Re.restore_is_run()(f)(w)(i)(rs)(d)(qs)(l)(sent(f, w, ds, p, read, i, rs, d, qs, a, wrong))
