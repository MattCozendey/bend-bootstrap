# The turns of a role are a session of its book
# =============================================
#
# p: the bytes of a book, which is read as ds, and q: its program with the homes hs at the level n (Build). FACTS halts, asks: the turn at hand halts or asks,
# after any number m of steps, and the session of p gives the same trace: with all responses, or with those that were used. FACT back: a session of p with a
# trace gives one number of steps for all turns that can come, and each of them ends as the trace says. They rest on prog.sound and prog.complete.

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Session/impl.bend as Sn
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/proofs/core.bend as Co
import ../../../Wasm/tuning.bend as Tune
import ./turns_flow.bend as F

def Homes() -> Data:
  List<&2, Nt.Home>

def Reads(+p: T.Bytes(), +ds: List<&2, Bk.Def>) -> Data:
  {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}

# the session of p on these responses gives tr
def Gives(+p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace) -> Type:
  Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

def gives.of(+p: T.Bytes(), +ds: List<&2, Bk.Def>, +r: Reads(p, ds), +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, h: &ns: List<&2, Nat> -> {Sn.Session.gives.of(Some{ds}, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Gives(p, i, rs, tr):
  (+ns, e) = h
  (ns, (%Equal.sym(Maybe<List<&2, Bk.Def>>, Bk.Book.read(p), Some{ds}, r) : {Sn.Session.gives.of(_, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; e))

# FACT
def halts(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: Homes(), +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +p: T.Bytes(), +r: Reads(p, ds), +t: Nat, +n1: Nat, +m: Nat, +i: T.Bytes(), +rs: F.Bs(), +us: F.Bs(), +asked: F.Bs(), +k: F.Fn(), +j: T.Bytes(), +out: T.Bytes(),
  h: F.At(t, n1, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), None{}, i, rs, us, asked, k, j), +e: {F.Turn(m, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), k, j) == Fs.Turn.halt{out} : Fs.Turn}) -> Gives(p, i, rs, Sn.Session.Trace.halt{asked, out}):
  gives.of(p, ds, r, i, rs, Sn.Session.Trace.halt{asked, out}, Co.flow.eval(~limits, n, ds, hs, ok, i, rs, Sn.Session.Trace.halt{asked, out}, Nat.add(n1, m), F.halts(t, n1, m, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), i, rs, us, asked, k, j, out, h, e)))

# FACT
def asks(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: Homes(), +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +p: T.Bytes(), +r: Reads(p, ds), +t: Nat, +n1: Nat, +m: Nat, +i: T.Bytes(), +rs: F.Bs(), +us: F.Bs(), +asked: F.Bs(), +k: F.Fn(), +j: T.Bytes(), +a: T.Bytes(), +f: Fl.Val,
  h: F.At(t, n1, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), None{}, i, rs, us, asked, k, j), +e: {F.Turn(m, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), k, j) == Fs.Turn.ask{a, f} : Fs.Turn}) ->
  Gives(p, i, F.take(rs, F.len(asked)), Sn.Session.Trace.yield{F.app(asked, [a])}):
  gives.of(p, ds, r, i, F.take(rs, F.len(asked)), Sn.Session.Trace.yield{F.app(asked, [a])},
    Co.flow.eval(~limits, n, ds, hs, ok, i, F.take(rs, F.len(asked)), Sn.Session.Trace.yield{F.app(asked, [a])}, Nat.add(n1, m), F.asks(t, n1, m, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), i, rs, us, asked, k, j, a, f, h, e)))

# with b steps each turn that comes ends, as the trace tr says
def Enough(+b: Nat, +bs: F.Bls(), +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace) -> Type:
  @+t: Nat -> @+n: Nat -> @+us: F.Bs() -> @+asked: F.Bs() -> @+k: F.Fn() -> @+j: T.Bytes() -> F.At(t, n, bs, None{}, i, rs, us, asked, k, j) ->
    Gc.And(F.At(t, b, bs, None{}, i, rs, us, asked, k, j), F.Fits(F.Turn(b, bs, k, j), us, asked, tr))

def back.of(+q: Fs.Prog, +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, h: &m: Nat -> {Fs.Flow.run(m, q, i, rs) == Nu.Trace.end(tr) : Nt.End}) -> Sigma<Nat, b => Enough(b, Fs.Prog.blocks(q), i, rs, tr)>:
  (+b, +e) = h
  (b, +t => +n => +us => +asked => +k => +j => h => F.back(b, Fs.Prog.blocks(q), i, rs, tr, e, t, n, us, asked, k, j, h))

# FACT
def back(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: Homes(), +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +p: T.Bytes(), +r: Reads(p, ds), +i: T.Bytes(), +rs: F.Bs(), +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  h: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Sigma<Nat, b => Enough(b, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), i, rs, tr)>:
  back.of(Pr.Book.prog(~limits, n, ds, hs), i, rs, tr, Co.eval.flow(~limits, n, ds, hs, ok, i, rs, ns, tr, (%r : {Sn.Session.gives.of(_, ns, i, rs) == Some{tr} : Maybe<&2, Sn.Session.Trace>}; h)))

# With the limits of the WASM target
# ----------------------------------

def halts.wasm(+n: Nat, +ds: List<&2, Bk.Def>, +hs: Homes(), +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +p: T.Bytes(), +r: Reads(p, ds), +t: Nat, +n1: Nat, +m: Nat, +i: T.Bytes(), +rs: F.Bs(), +us: F.Bs(), +asked: F.Bs(), +k: F.Fn(), +j: T.Bytes(), +out: T.Bytes(),
  h: F.At(t, n1, Fs.Prog.blocks(Pr.Book.prog(~Tune.limits(), n, ds, hs)), None{}, i, rs, us, asked, k, j), +e: {F.Turn(m, Fs.Prog.blocks(Pr.Book.prog(~Tune.limits(), n, ds, hs)), k, j) == Fs.Turn.halt{out} : Fs.Turn}) -> Gives(p, i, rs, Sn.Session.Trace.halt{asked, out}):
  halts(~Tune.limits(), n, ds, hs, ok, p, r, t, n1, m, i, rs, us, asked, k, j, out, h, e)

def asks.wasm(+n: Nat, +ds: List<&2, Bk.Def>, +hs: Homes(), +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +p: T.Bytes(), +r: Reads(p, ds), +t: Nat, +n1: Nat, +m: Nat, +i: T.Bytes(), +rs: F.Bs(), +us: F.Bs(), +asked: F.Bs(), +k: F.Fn(), +j: T.Bytes(), +a: T.Bytes(), +f: Fl.Val,
  h: F.At(t, n1, Fs.Prog.blocks(Pr.Book.prog(~Tune.limits(), n, ds, hs)), None{}, i, rs, us, asked, k, j), +e: {F.Turn(m, Fs.Prog.blocks(Pr.Book.prog(~Tune.limits(), n, ds, hs)), k, j) == Fs.Turn.ask{a, f} : Fs.Turn}) ->
  Gives(p, i, F.take(rs, F.len(asked)), Sn.Session.Trace.yield{F.app(asked, [a])}):
  asks(~Tune.limits(), n, ds, hs, ok, p, r, t, n1, m, i, rs, us, asked, k, j, a, f, h, e)

def back.wasm(+n: Nat, +ds: List<&2, Bk.Def>, +hs: Homes(), +ok: Pr.Homes.are_ok(~Tune.limits(), n, ds, hs), +p: T.Bytes(), +r: Reads(p, ds), +i: T.Bytes(), +rs: F.Bs(), +ns: List<&2, Nat>, +tr: Sn.Session.Trace,
  h: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Sigma<Nat, b => Enough(b, Fs.Prog.blocks(Pr.Book.prog(~Tune.limits(), n, ds, hs)), i, rs, tr)>:
  back(~Tune.limits(), n, ds, hs, ok, p, r, i, rs, ns, tr, h)
