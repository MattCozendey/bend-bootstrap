# selection: a turn from the host's input to its first call
# =========================================================
#
# The host calls Rt.alloc, writes its input there and calls Rt.run (Native: Program.turn). Law
# input (Runtime) is for the first call, law begins (turn_spec.bend) for the second one.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_mem.bend as M
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_more.bend as Mo
import ../../Runtime/proofs/gc_input.bend as Gi
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_hold.bend as Ah
import ../../Runtime/proofs/arr_kept.bend as Ak
import ./spec.bend as Sp
import ./source.bend as So
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_steps.bend as Sb
import ./sim_rstart.bend as Rs
import ./sim_block.bend as Bl
import ./turn_spec.bend as Ts
import ./rel_pure.bend as Rp
import ./turn_free.bend as Tf
import ./turn_input.bend as Ti
import ./turn_begin.bend as Tb
import ./run_open.bend as Op
import ../../Runtime/program.bend as Rup
import ../../../Shared/proofs/split.bend as By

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

# the program in the low language is Ls.Source.program(So.Source.of(y, st, ps)), for any layout y
# of the memory
def turn.eq(+n: Nat, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +i: List<&2, Word(8n)>, +s: Nt.State) -> {Nt.Program.turn(n, Rup.Source.program(So.Source.of(y, st, ps)), i, s) == Turn.of(n, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), i, s) : Nt.Turn}:
  {==}

# Rt.alloc ends with e, or it has too few steps
def Alloc.ends(+max: Nat, +n: Nat, +r: Nt.Res, +e: Nt.Res) -> Data:
  Gc.Alt({r == e : Nt.Res}, Gc.And({r == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, 1n+Gc.Steps(max))))

def ends.one(+max: Nat, +p: Nat, +r: Nt.Res, +e: Nt.Res, h: Gc.Runs(p, max, r, e)) -> Alloc.ends(max, 1n+p, r, e):
  match h:
    case Inl{_}:
      h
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

# Rt.run
# ------

# fl says which flat arrays there are, in at most max pages
def Flat(+fl: Nt.Wd, +max: Nat) -> Data:
  Hp.Ex(List<&2, A.Blk>, ds => A.Flat.is(fl, ds, max))

def run.goes(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +fs: List<&2, Nt.Fun>, +fe: {Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}) == fs : List<&2, Nt.Fun>}, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +good: Ss.T(Op.Next.is_good(f)), +fl: Nt.Wd, +few: Flat(fl, max), +a: Nat, +s: Nt.State, g: Ti.Goes(y, q, max, fl, Op.Next.tree(f), i, fs, 2n+List.length(&2, Word(8n), i), p => Ts.Turn.run(p, a, List.length(&2, Word(8n), i), s, fs)), o: Gc.Alt(Gc.Le(2n+List.length(&2, Word(8n), i), n), Gc.Le(1n+n, 2n+List.length(&2, Word(8n), i)))) -> TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Status(Ts.Turn.run(n, a, List.length(&2, Word(8n), i), s, fs))):
  match g o:
    case Tuple{+w, Tuple{+h, Tuple{b, Tuple{eq, _}}}} Inl{+le}:
      %K.le.sub(2n+List.length(&2, Word(8n), i), n, le) : TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, _, Status(Ts.Turn.run(_, a, List.length(&2, Word(8n), i), s, fs)))
      %fe : TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, Nat.add(2n+List.length(&2, Word(8n), i), Nat.sub(n, 2n+List.length(&2, Word(8n), i))), Status(Ts.Turn.run(Nat.add(2n+List.length(&2, Word(8n), i), Nat.sub(n, 2n+List.length(&2, Word(8n), i))), a, List.length(&2, Word(8n), i), s, _)))
      Inr{Inr{(Nat.sub(n, 2n+List.length(&2, Word(8n), i)), (Nt.Ins.run(Nat.sub(n, 2n+List.length(&2, Word(8n), i)), Ts.Turn.code(), [w], Ss.Here.state(h), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), (Equal.cong(Nt.Res, Nt.Turn, r => Status(r), Ts.Turn.run(Nat.add(2n+List.length(&2, Word(8n), i), Nat.sub(n, 2n+List.length(&2, Word(8n), i))), a, List.length(&2, Word(8n), i), s, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(Nat.sub(n, 2n+List.length(&2, Word(8n), i)), Ts.Turn.code(), [w], Ss.Here.state(h), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), (%Equal.sym(List<&2, Nt.Fun>, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), fs, fe) : {Ts.Turn.run(Nat.add(2n+List.length(&2, Word(8n), i), Nat.sub(n, 2n+List.length(&2, Word(8n), i))), a, List.length(&2, Word(8n), i), s, _) == Nt.Ins.run(Nat.sub(n, 2n+List.length(&2, Word(8n), i)), Ts.Turn.code(), [w], Ss.Here.state(h), _) : Nt.Res}; eq(Nat.sub(n, 2n+List.length(&2, Word(8n), i))))), (L.le([List.length(&2, Word(8n), i), Gc.Steps(max), Nat.sub(n, 2n+List.length(&2, Word(8n), i))], Nil{}, L.P{L.P{L.C{2n}, L.V{0n}}, L.V{2n}}, L.P{L.P{L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}}, {==}), {\{Ss.Here: +m => +r2 => +g2 => +new => +old => \{Tuple: \{Tuple: live => fe2 => \{Tuple: room => \{Tuple: hn => \{Tuple: hw => \{Tuple: hk => _ => Op.opens(f, Ss.Fix{y, q, max, st, ps}, fine, Nat.sub(n, 2n+List.length(&2, Word(8n), i)), i, Ss.Here{m, r2, g2, new, old}, (Sh.live.in(y, q, max, st, ps, m, r2, g2, new, old, live, (%Equal.sym(Nt.Wd, Nt.Mem.get(m, Nt.Flat.at()), fl, fe2) : Flat(_, max); few)), room), good, hn, w, hw, hk); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Ss.Here -> @b2: Ts.Begun(y, q, max, fl, Op.Next.tree(f), i, h2, w) -> Op.Opens(Ss.Fix{y, q, max, st, ps}, f, i, Nat.sub(n, 2n+List.length(&2, Word(8n), i)), Nt.Ins.run(Nat.sub(n, 2n+List.length(&2, Word(8n), i)), Ts.Turn.code(), [w], Ss.Here.state(h2), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))}(h, b)))))}}
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, less}}}} Inr{+lt}:
      Inl{(Equal.cong(Nt.Res, Nt.Turn, r3 => Status(r3), Ts.Turn.run(n, a, List.length(&2, Word(8n), i), s, fs), Nt.Res.more{}, less(n, K.le.lt(n, 2n+List.length(&2, Word(8n), i), lt))), Sb.lt.more(n, 2n+List.length(&2, Word(8n), i), 1n+Gc.Steps(max), K.le.lt(n, 2n+List.length(&2, Word(8n), i), lt)))}

# with any functions fs, so that Bend does not unfold those of the program
def written.goes(+y: Rt.Layout, +layout: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +fl: Nt.Wd, +m2: List<&2, Nt.Wd>, +r2: Gc.Regs, +g2: Hp.Eng, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>, +a: Nat, +fe: {Nt.Mem.get(m2, Nt.Flat.at()) == fl : Nt.Wd}, inp: Ah.Input.is(y, q, max, Op.Next.tree(f), i, a, Hp.Turned.goes{ws, m2, r2, g2, new2, old2})) ->
  Ti.Goes(y, q, max, fl, Op.Next.tree(f), i, fs, 2n+List.length(&2, Word(8n), i), p => Ts.Turn.run(p, a, List.length(&2, Word(8n), i), Hp.State.of(m2, r2, g2), fs)):
  Ts.begins(y, layout, fs, linked, q, max, m2, r2, g2, new2, old2, Op.Next.tree(f), i, a, ws, fl, fe, inp, By.maybe(Fl.Val, f, f2 => Ss.T(Ts.Tree.is_free(Op.Next.tree(f2))), {==}, +k => Tf.free(k, False{})))

def input.flats(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m2: List<&2, Nt.Wd>, +r2: Gc.Regs, +g2: Hp.Eng, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +a: Nat, inp: Ah.Input.is(y, q, max, Op.Next.tree(f), i, a, Hp.Turned.goes{ws, m2, r2, g2, new2, old2})) -> Flat(Nt.Mem.get(m2, Nt.Flat.at()), max):
  (_, (_, (_, (_, (_, (_, (flats, _))))))) = inp
  flats

def written(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +fs: List<&2, Nt.Fun>, +fe: {Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}) == fs : List<&2, Nt.Fun>}, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +good: Ss.T(Op.Next.is_good(f)), +m2: List<&2, Nt.Wd>, +r2: Gc.Regs, +g2: Hp.Eng, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>, +a: Nat, +t: Nt.State, +inp: Ah.Input.is(y, q, max, Op.Next.tree(f), i, a, Hp.Turned.goes{ws, m2, r2, g2, new2, old2}), run: {Nt.State.write(t, a, i) == Some{Hp.State.of(m2, r2, g2)} : Maybe<&2, Nt.State>}) ->
  TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Nt.Turn.state(Nt.State.write(t, a, i), +t2 => Status(Ts.Turn.run(n, a, List.length(&2, Word(8n), i), t2, fs)))):
  %Equal.sym(Maybe<&2, Nt.State>, Nt.State.write(t, a, i), Some{Hp.State.of(m2, r2, g2)}, run) : TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Nt.Turn.state(_, +t2 => Status(Ts.Turn.run(n, a, List.length(&2, Word(8n), i), t2, fs))))
  run.goes(y, q, max, st, ps, fine, fs, fe, linked, n, f, i, good, Nt.Mem.get(m2, Nt.Flat.at()), input.flats(y, q, max, m2, r2, g2, new2, old2, ws, f, i, a, inp), a, Hp.State.of(m2, r2, g2), written.goes(y, Bl.fine.layout(y, q, max, st, ps, fine), fs, linked, q, max, f, i, Nt.Mem.get(m2, Nt.Flat.at()), m2, r2, g2, new2, old2, ws, a, {==}, inp), M.le.or(2n+List.length(&2, Word(8n), i), n))

def ret.opens(e: Hp.Turned, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +fs: List<&2, Nt.Fun>, +fe: {Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}) == fs : List<&2, Nt.Fun>}, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +good: Ss.T(Op.Next.is_good(f)), +a: Nat, +t: Nt.State, inp: Ah.Input.is(y, q, max, Op.Next.tree(f), i, a, e), run: Hp.Input.run(e, i, a, t)) -> TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Alloced(n, fs, i, Nt.Res.ret{Hp.Input.word(e, a), t})):
  match e inp run:
    case Hp.Turned.goes{+ws, +m2, +r2, +g2, +new2, +old2} is0 run0:
      written(y, q, max, st, ps, fine, fs, fe, linked, n, f, i, good, m2, r2, g2, new2, old2, ws, a, t, is0, run0)
    case Hp.Turned.full{_} none _:
      Inr{Inl{({==}, none)}}

def alloc.opens(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +fs: List<&2, Nt.Fun>, +fe: {Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}) == fs : List<&2, Nt.Fun>}, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +good: Ss.T(Op.Next.is_good(f)), +s: Nt.State, +e: Hp.Turned, +a: Nat, +t: Nt.State, inp: Ah.Input.is(y, q, max, Op.Next.tree(f), i, a, e), run: Hp.Input.run(e, i, a, t), h: Alloc.ends(max, n, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs), Nt.Res.ret{Hp.Input.word(e, a), t})) -> TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Alloced(n, fs, i, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs))):
  match h:
    case Inl{g}:
      %Equal.sym(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs), Nt.Res.ret{Hp.Input.word(e, a), t}, g) : TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Alloced(n, fs, i, _))
      ret.opens(e, y, q, max, st, ps, fine, fs, fe, linked, n, f, i, good, a, t, inp, run)
    case Inr{Tuple{g, lt}}:
      %Equal.sym(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], s, fs), Nt.Res.more{}, g) : TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Alloced(n, fs, i, _))
      Inl{({==}, K.lt.le.lt(n, 1n+Gc.Steps(max), Open.steps(max, i), lt, Sh.le.up(2n+List.length(&2, Word(8n), i), 1n+Gc.Steps(max))))}

def inputs.open(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +fs: List<&2, Nt.Fun>, +fe: {Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}) == fs : List<&2, Nt.Fun>}, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +good: Ss.T(Op.Next.is_good(f)), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, in: Ah.Inputs(y, fs, q, max, m, r, g, Op.Next.tree(f), i)) -> TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Alloced(n, fs, i, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Hp.State.of(m, r, g), fs))):
  match in:
    case Tuple{+e, Tuple{+a, Tuple{+t, Tuple{inp, Tuple{run, runs}}}}}:
      alloc.opens(y, q, max, st, ps, fine, fs, fe, linked, n, f, i, good, Hp.State.of(m, r, g), e, a, t, inp, run, {\{Zero: ends.zero(max, Gc.Fn.run(0n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Hp.State.of(m, r, g), fs), Gc.Fn.run(1n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Hp.State.of(m, r, g), fs), Nt.Res.ret{Hp.Input.word(e, a), t}, By.maybe(Nt.Ins, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}), 1n), c => Gc.Alt({Nt.Res.code(c, c0 => Nt.Ins.run(0n, c0, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Hp.State.of(m, r, g), fs)) == Nt.Res.more{} : Nt.Res}, {Nt.Res.code(c, c0 => Nt.Ins.run(1n+0n, c0, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Hp.State.of(m, r, g), fs)) == Nt.Res.code(c, c0 => Nt.Ins.run(0n, c0, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Hp.State.of(m, r, g), fs)) : Nt.Res}), Inr{{==}}, +c0 => Hp.more(0n, 1n, c0, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Hp.State.of(m, r, g), fs)), runs(0n)); \{Succ: +p => ends.one(max, p, Gc.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Hp.State.of(m, r, g), fs), Nt.Res.ret{Hp.Input.word(e, a), t}, runs(p)); \{}}} : @n2: Nat -> Alloc.ends(max, n2, Gc.Fn.run(n2, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Hp.State.of(m, r, g), fs), Nt.Res.ret{Hp.Input.word(e, a), t})}(n))

# The turn
# --------

# between two turns: the heap is live, and Reg.next holds f
def Ready(+x: Ss.Fix, +h: Ss.Here, +f: Maybe<&2, Fl.Val>) -> Data:
  Gc.And(Ss.Here.live(x, h), Gc.And(Ss.Here.holds(h, Op.Next.tree(f), Op.Here.next(h)), Ss.T(Op.Next.is_good(f))))

# what is known of the memory allows for f and the input i
def Lim.input(q: Gc.Lim, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>) -> Data:
  match q:
    case Gc.Lim.none{}:
      Unit
    case Gc.Lim.most{+l, +k}:
      Gc.And(Ss.T(Nt.Nat.fits(List.length(&2, Word(8n), i))), Gc.And(Gc.Le(Gc.Tree.words(Op.Next.tree(f)), l), Gc.Le(Gc.Alloc.words(List.length(&2, Word(8n), i)), k)))

def input.asks(q: Gc.Lim, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, lim: Lim.input(q, f, i)) -> Gc.Lim.asks(q, Op.Next.tree(f), Gc.Alloc.words(List.length(&2, Word(8n), i))):
  match q lim:
    case Gc.Lim.none{} _:
      Unit{}
    case Gc.Lim.most{_, _} Tuple{_, more}:
      more

# an input that has too many bytes for a word
def input.large(q: Gc.Lim, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, lim: Lim.input(q, f, i), no: {Nt.Nat.fits(List.length(&2, Word(8n), i)) == False{} : Bool}) -> {Hp.Lim.is_none(q) == True{} : Bool}:
  match q lim:
    case Gc.Lim.none{} _:
      {==}
    case Gc.Lim.most{_, _} Tuple{fits, _}:
      K.ft({Hp.Lim.is_none(q) == True{} : Bool}, (%fits : {_ == False{} : Bool}; no))

# the same with any functions and any turn, so that Bend does not unfold them
def opens.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +fs: List<&2, Nt.Fun>, +fe: {Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}) == fs : List<&2, Nt.Fun>}, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +t: Nt.Turn, +s: Nt.State, +es: {s == Hp.State.of(m, r, g) : Nt.State}, e: {t == Turn.of(n, fs, i, s) : Nt.Turn}, +live: Ss.Here.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}), hn: Ss.Here.holds(Ss.Here{m, r, g, new, old}, Op.Next.tree(f), Op.Here.next(Ss.Here{m, r, g, new, old})), good: Ss.T(Op.Next.is_good(f)), +lim: Lim.input(q, f, i)) -> TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, t):
  %Equal.sym(Nt.Turn, t, Turn.of(n, fs, i, s), e) : TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, _)
  %Equal.sym(Nt.State, s, Hp.State.of(m, r, g), es) : TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Turn.of(n, fs, i, _))
  By.bool.of(Nt.Nat.fits(List.length(&2, Word(8n), i)), b => TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Nt.Turn.sized(b, _ => Alloced(n, fs, i, Gc.Fn.run(n, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), i)}], Hp.State.of(m, r, g), fs)))), +fits => inputs.open(y, q, max, st, ps, fine, fs, fe, linked, n, f, i, good, m, r, g, new, old, Ah.input(y, Bl.fine.layout(y, q, max, st, ps, fine), fs, linked, q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), Op.Next.tree(f), By.maybe(Fl.Val, f, f2 => Ak.Pure(Op.Next.tree(f2)), {==}, +k => Rp.value(k, False{})), hn, i, fits, input.asks(q, f, i, lim))), +fits => Inr{Inl{({==}, input.large(q, f, i, lim, fits))}})

# LAW: a turn in the low language opens as in Flow, or it ends before
def opens(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, q, max, st, ps}), +n: Nat, +f: Maybe<&2, Fl.Val>, +i: List<&2, Word(8n)>, h: Ss.Here, ready: Ready(Ss.Fix{y, q, max, st, ps}, h, f), lim: Lim.input(q, f, i)) -> TurnOpens(Ss.Fix{y, q, max, st, ps}, f, i, n, Nt.Program.turn(n, Rup.Source.program(So.Source.of(y, st, ps)), i, Ss.Here.state(h))):
  match h ready:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{+live, Tuple{hn, good}}:
      opens.of(y, q, max, st, ps, fine, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), {==}, Rs.linked(y, q, max, st, ps), n, f, i, m, r, g, new, old, Nt.Program.turn(n, Rup.Source.program(So.Source.of(y, st, ps)), i, Ss.Here.state(h)), Ss.Here.state(h), {==}, turn.eq(n, y, q, max, st, ps, i, Ss.Here.state(h)), live, hn, good, lim)
