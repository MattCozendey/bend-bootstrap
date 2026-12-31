# Told.law and Turns.law of steps.bend, from the facts of turns_gives.bend
# ========================================================================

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
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../Pair/role.bend as Ro
import ../../../Wasm/tuning.bend as Tune
import ./main_end_spec.bend as Me
import ./turns_flow.bend as F
import ./turns_gives.bend as G
import ./steps.bend as St

# Each turn is one of the session
# -------------------------------

def told.of(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: G.Homes(), +ok: Pr.Homes.are_ok(~limits, n, ds, hs), +p: T.Bytes(), +r: G.Reads(p, ds), +i: T.Bytes(), +rs: F.Bs(), +t: Nat, +n1: Nat, +m: Nat, +k: F.Fn(), +j: T.Bytes(), +us: F.Bs(), +asked: F.Bs(),
  +h: F.At(t, n1, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), None{}, i, rs, us, asked, k, j), u: Fs.Turn, +e: {F.Turn(m, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), k, j) == u : Fs.Turn}) -> Me.Turn.told(u, p, i, rs, asked):
  match u:
    case Fs.Turn.halt{+out}:
      G.halts(~limits, n, ds, hs, ok, p, r, t, n1, m, i, rs, us, asked, k, j, out, h, e)
    case Fs.Turn.ask{+a, +f}:
      G.asks(~limits, n, ds, hs, ok, p, r, t, n1, m, i, rs, us, asked, k, j, a, f, h, e)
    case Fs.Turn.none{}:
      Unit{}
    case Fs.Turn.wrong{}:
      Unit{}
    case Fs.Turn.more{}:
      Unit{}

def told.good(~limits: Cfg.Limits, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), good: St.Run.good(~limits, Ro.Run{q, p, i, rs})) -> Me.Told(Ro.Run{q, p, i, rs}):
  (+n, (+ds, (+hs, (+r, (+ok, (+eq, _)))))) = good
  %Equal.sym(Fs.Prog, q, Pr.Book.prog(~limits, n, ds, hs), eq) : Me.Told(Ro.Run{_, p, i, rs})
  +t => +n1 => +m => +k => +j => +us => +asked => +h =>
    told.of(~limits, n, ds, hs, ok, p, r, i, rs, t, n1, m, k, j, us, asked, h, F.Turn(m, Fs.Prog.blocks(Pr.Book.prog(~limits, n, ds, hs)), k, j), {==})

def told.run(~limits: Cfg.Limits, run: Ro.Run) -> St.Run.good(~limits, run) -> Me.Told(run):
  match run:
    case Ro.Run{+q, +p, +i, +rs}:
      good => told.good(~limits, q, p, i, rs, good)

# FACT
def told(~limits: Cfg.Limits) -> St.Told.law(~limits):
  +run => told.run(~limits, run)

# With a trace each turn ends
# ---------------------------

def more.no(-X: Type, +u: Fs.Turn, +z: {Rf.Turn.is_more(u) == False{} : Bool}, a: {u == Fs.Turn.more{} : Fs.Turn}) -> X:
  K.ff(X, Equal.trans(Bool, False{}, Rf.Turn.is_more(u), True{}, Equal.sym(Bool, Rf.Turn.is_more(u), False{}, z), Equal.cong(Fs.Turn, Bool, x => Rf.Turn.is_more(x), u, Fs.Turn.more{}, a)))

def fits.not(+us: F.Bs(), +asked: F.Bs(), +tr: Sn.Session.Trace, +u: Fs.Turn, h: F.Fits(u, us, asked, tr), +e: {u == Fs.Turn.more{} : Fs.Turn}) -> Empty:
  match h:
    case Inl{Tuple{+out, Tuple{a, _}}}:
      more.no(Empty, u, (%Equal.sym(Fs.Turn, u, Fs.Turn.halt{out}, a) : {Rf.Turn.is_more(_) == False{} : Bool}; {==}), e)
    case Inr{Tuple{+q, Tuple{+f, Tuple{a, _}}}}:
      more.no(Empty, u, (%Equal.sym(Fs.Turn, u, Fs.Turn.ask{q, f}, a) : {Rf.Turn.is_more(_) == False{} : Bool}; {==}), e)

def end.last(-A: Data, +us: F.Bs(), +asked: F.Bs(), +tr: Sn.Session.Trace, +u: Fs.Turn, h: Gc.And(A, F.Fits(u, us, asked, tr)), +e: {u == Fs.Turn.more{} : Fs.Turn}) -> Empty:
  (_, f) = h
  fits.not(us, asked, tr, u, f, e)

def end.of(+b: Nat, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, h: G.Enough(b, Fs.Prog.blocks(q), i, rs, tr)) -> St.Turns.end(b, Ro.Run{q, p, i, rs}):
  +t => +n => +us => +asked => +k => +j => at => +e => end.last(F.At(t, b, Fs.Prog.blocks(q), None{}, i, rs, us, asked, k, j), us, asked, tr, F.Turn(b, Fs.Prog.blocks(q), k, j), h(t)(n)(us)(asked)(k)(j)(at), e)

# a number of steps, and that it is enough for each turn
def Ends(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs()) -> Type:
  Sigma<Nat, b => St.Turns.end(b, Ro.Run{q, p, i, rs})>

def ends.of(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, h: Sigma<Nat, b => G.Enough(b, Fs.Prog.blocks(q), i, rs, tr)>) -> Ends(q, p, i, rs):
  (+b, f) = h
  (b, end.of(b, q, p, i, rs, tr, f))

def ends.good(~limits: Cfg.Limits, +q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), good: St.Run.good(~limits, Ro.Run{q, p, i, rs}), +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Ends(q, p, i, rs):
  (+n, (+ds, (+hs, (+r, (+ok, (+eq, _)))))) = good
  %Equal.sym(Fs.Prog, q, Pr.Book.prog(~limits, n, ds, hs), eq) : Ends(_, p, i, rs)
  ends.of(Pr.Book.prog(~limits, n, ds, hs), p, i, rs, tr, G.back(~limits, n, ds, hs, ok, p, r, i, rs, ns, tr, gives))

def ends.steps(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), h: Ends(q, p, i, rs)) -> Nat:
  match h:
    case Tuple{b, _}:
      b

def ends.enough(+q: Fs.Prog, +p: T.Bytes(), +i: T.Bytes(), +rs: F.Bs(), h: Ends(q, p, i, rs)) -> St.Turns.end(ends.steps(q, p, i, rs, h), Ro.Run{q, p, i, rs}):
  match h:
    case Tuple{+b, f}:
      f

# the bound of the turns
def bound(~limits: Cfg.Limits) -> St.Bounds(~limits):
  +q => +p => +i => +rs => +good => +ns => +tr => +gives => ends.steps(q, p, i, rs, ends.good(~limits, q, p, i, rs, good, ns, tr, gives))

# FACT
def turns(~limits: Cfg.Limits) -> St.Turns.law(~limits, ~bound(~limits)):
  +q => +p => +i => +rs => +good => +ns => +tr => +gives => ends.enough(q, p, i, rs, ends.good(~limits, q, p, i, rs, good, ns, tr, gives))

# With the limits of the WASM target
# ----------------------------------

def told.wasm() -> St.Told.law(~Tune.limits()):
  told(~Tune.limits())

def turns.wasm() -> St.Turns.law(~Tune.limits(), ~bound(~Tune.limits())):
  turns(~Tune.limits())
