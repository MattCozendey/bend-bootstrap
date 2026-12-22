# selection: a turn from the host's input to its first call
# =========================================================
#
# The host calls Rt.alloc, writes its input there and calls Rt.run (Native: Program.turn). Law
# input (Runtime) is for the first call, law begins (turn_spec.bend) for the second one.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_mem.bend as M
import ../../Runtime/proofs/gc_more.bend as Mo
import ../../Runtime/proofs/gc_input.bend as Gi
import ../../Link/spec.bend as Ls
import ./spec.bend as Sp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_steps.bend as Sb
import ./sim_rstart.bend as Rs
import ./turn_spec.bend as Ts
import ./turn_free.bend as Tf
import ./turn_input.bend as Ti
import ./turn_begin.bend as Tb
import ./run_open.bend as Op

# The host
# --------

# what the status r of a turn says
def Status(r: Nt.Res) -> Nt.Turn:
  Nt.Turn.then(r, w => +s => Nt.Turn.status(w, s))

# the host got the end r of Rt.alloc
def Alloced(+n: Nat, +fs: List<&2, Nt.Fun>, +i: List<&2, Word(8n)>, r: Nt.Res) -> Nt.Turn:
  Nt.Turn.then(r, w => t => Nt.Turn.alloced(w, +a => Nt.Turn.state(Nt.State.write(t, a, i), +t2 => Status(Ts.Turn.run(n, a, List.length(&2, Word(8n), i), t2, fs)))))

# a turn of the program with the functions fs
def Turn.of(+n: Nat, +fs: List<&2, Nt.Fun>, +i: List<&2, Word(8n)>, +s: Nt.State) -> Nt.Turn:
  Nt.Turn.sized(Nt.Nat.fits(List.length(&2, Word(8n), i)), _ => Alloced(n, fs, i, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs)))

# the program in the low language
def Prog.low(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Nt.Program:
  Ls.Source.program(Sp.Prog.source(Fs.Prog{st, ps}))

def turn.eq(+n: Nat, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: List<&2, Word(8n)>, +s: Nt.State) -> {Nt.Program.turn(n, Prog.low(st, ps), i, s) == Turn.of(n, Ss.Fix.fs(Ss.Fix{Rt.Layout.main(), q, max, st, ps}), i, s) : Nt.Turn}:
  {==}

# Rt.alloc
# --------

def code.more(c: Maybe<&2, Nt.Ins>, +n: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Gc.Alt({Nt.Res.code(c, c0 => Nt.Ins.run(n, c0, ws, s, fs)) == Nt.Res.more{} : Nt.Res},
  {Nt.Res.code(c, c0 => Nt.Ins.run(1n+n, c0, ws, s, fs)) == Nt.Res.code(c, c0 => Nt.Ins.run(n, c0, ws, s, fs)) : Nt.Res}):
  match c:
    case Some{+c0}:
      Hp.more(n, 1n, c0, ws, s, fs)
    case None{}:
      Inr{{==}}

# Rt.alloc ends with e, or it has too few steps
def Alloc.ends(+max: Nat, +n: Nat, +r: Nt.Res, +e: Nt.Res) -> Data:
  Gc.Alt({r == e : Nt.Res}, Gc.And({r == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, 1n+Gc.Steps(max))))

def ends.one(+max: Nat, +p: Nat, +r: Nt.Res, +e: Nt.Res, h: Gc.Runs(p, max, r, e)) -> Alloc.ends(max, 1n+p, r, e):
  match h:
    case Inl{g}:
      Inl{g}
    case Inr{Tuple{g, lt}}:
      Inr{(g, lt)}

def ends.zero(+max: Nat, +r0: Nt.Res, +r1: Nt.Res, +e: Nt.Res, o: Gc.Alt({r0 == Nt.Res.more{} : Nt.Res}, {r1 == r0 : Nt.Res}), h: Gc.Runs(0n, max, r1, e)) -> Alloc.ends(max, 0n, r0, e):
  match o h:
    case Inl{g} _:
      Inr{(g, {==})}
    case Inr{q} Inl{g}:
      Inl{Equal.trans(Nt.Res, r0, r1, e, Equal.sym(Nt.Res, r1, r0, q), g)}
    case Inr{q} Inr{Tuple{g, _}}:
      Inr{(Equal.trans(Nt.Res, r0, r1, Nt.Res.more{}, Equal.sym(Nt.Res, r1, r0, q), g), {==})}

def alloc.ends(n: Nat, +max: Nat, +s: Nt.State, +fs: List<&2, Nt.Fun>, +i: List<&2, Word(8n)>, +e: Nt.Res, runs: (@+p: Nat -> Gc.Runs(p, max, Gc.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs), e))) -> Alloc.ends(max, n, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs), e):
  match n:
    case 0n:
      ends.zero(max, Gc.Fn.run(0n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs), Gc.Fn.run(1n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs), e, code.more(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}), 1n), 0n, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs), runs(0n))
    case 1n+(+p):
      ends.one(max, p, Gc.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs), e, runs(p))

# The turn
# --------

# enough steps to get to the first call
def Open.steps(max: Nat, +i: List<&2, Word(8n)>) -> Nat:
  Nat.add(2n+List.length(&2, Word(8n), i), 1n+Gc.Steps(max))

# how the turn t of n steps opens: it needs more steps or more memory, or it is what Rt.turn
# gives after some steps
def TurnOpens(+x: Ss.Fix, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +n: Nat, +t: Nt.Turn) -> Data:
  Gc.Alt(Gc.And({t == Nt.Turn.more{} : Nt.Turn}, Gc.Lt(n, Open.steps(Ss.Fix.max(x), i))), Gc.Alt(Gc.And({t == Nt.Turn.memory{} : Nt.Turn}, {Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}),
    Hp.Ex(Nat, p => Hp.Ex(Nt.Res, r => Gc.And({t == Status(r) : Nt.Turn}, Gc.And(Gc.Le(n, Nat.add(Open.steps(Ss.Fix.max(x), i), p)), Op.Opens(x, f, i, p, r)))))))
