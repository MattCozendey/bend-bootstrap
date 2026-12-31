# A program for lanes that runs on one lane
# =========================================
#
# As sim_spec.bend and sim_round.bend of ../../../../Compiler/Select/proofs, for a lane that is alone: it has no shown cells and no watched frames, and its places are in the registers us behind the first eight. x may
# count the memory. FACT round: each call but the last one of a turn runs until the next one, or stops, as Flow does.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as Ps
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_low.bend as Lw
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ./lanes_block.bend as Bl
import ./lane_named.bend as Nm
import ./lane_tight.bend as Tj
import ./alone_tight.bend as Ti
import ./alone_law.bend as Al
import ./alone_stop.bend as So
import ./alone_words.bend as Wo

def Words() -> Data:
  List<&2, Nt.Wd>

def Nil0() -> Gc.Tree:
  Gc.Tree.nil{}

# x: the program and the memory; q: the places, which us are the registers of; w: where the number of the watched frames is
type Lone is Data:
  Lone{x: Ss.Fix, q: R.Places, us: Words(), w: Nat}

def fixed(z: Lone) -> Ss.Fix:
  match z:
    case Lone{x, _, _, _}:
      x

def place(z: Lone) -> Bl.Where:
  match z:
    case Lone{_, q, us, w}:
      Bl.Where{q, us, Nil{}, w, 0n, None{}}

def bs(z: Lone) -> List<&2, Fl.Block>:
  Ss.Fix.bs(fixed(z))

def lq(z: Lone) -> Gc.Lim:
  Ss.Fix.q(fixed(z))

def max(z: Lone) -> Nat:
  Ss.Fix.max(fixed(z))

def fs(z: Lone) -> List<&2, Nt.Fun>:
  Bl.Lane.fs(fixed(z))

def state(z: Lone, +h: Ss.Here) -> Nt.State:
  Bl.Lane.state(place(z), h)

def tight(+z: Lone, +h: Ss.Here) -> Data:
  Bl.Lane.tight(fixed(z), place(z), h, Nil0())

def all(z: Lone, +h: Ss.Here, +xs: Gc.Tree, +ws: Words()) -> Data:
  Bl.Lane.all(place(z), h, xs, ws)

# What does not change
def fine(z: Lone) -> Data:
  match z:
    case Lone{Ss.Fix{+y, +q, +m, +st, +ps}, _, _, _}:
      Gc.And(Nm.Fix.fine(Ss.Fix{y, q, m, st, ps}), Gc.And(Al.Wides(y, st), Gc.And(Lw.High(y, 8n), Lm.Few(q, 64n))))

# where memory is counted, the words of the call c are those that a run may have
def asks(z: Lone, +c: Ss.Call) -> Data:
  match z:
    case Lone{Ss.Fix{_, +q, _, +st, +ps}, _, _, _}:
      Al.Called(q, 0n, Nil0(), st, ps, c)

# as Ss.Is.call
def Is.call(+z: Lone, +c: Ss.Call, +p: Nat, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, o => Hp.Ex(Words(), ws => Hp.Ex(Ss.Here, h => Gc.And({r == Ss.Go.run(p, o, ws, state(z, h), fs(z)) : Nt.Res},
    Gc.And(Gc.And({Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(o, c))), Gc.And(tight(z, h), Gc.And(all(z, h, Ss.Call.trees(c), ws), Ss.T(Ss.Call.is_good(c)))))))))

# as Rd.Round.next
def Round.next(+z: Lone, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And(Ss.Path(i, bs(z), t, s),
    Gc.And({Fl.State.step(bs(z), s) == Ss.Call.step(bs(z), d) : Fl.Step}, Gc.And(Th.Ends.in(s, d), Gc.And(Gc.Le(Rd.Call.words(d), 2n+Fs.State.words(s)),
      Gc.And(Rd.Fuel(n, k, p), Is.call(z, d, p, r))))))))))

# as Rd.Round.pass
def Round.pass(+z: Lone, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And({Ss.Call.step(bs(z), c) == Ss.Call.step(bs(z), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)),
    Gc.And(Gc.Le(Rd.Call.words(d), Nat.add(Nu.n17(), Rd.Call.words(c))), Gc.And(Rd.Fuel(n, k, p), Is.call(z, d, p, r))))))))

# as Rd.Round
def Round(+z: Lone, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(fixed(z), Ss.Call.step(bs(z), c)), Gc.Alt(Ss.Ends.stuck(fixed(z), Ss.Call.step(bs(z), c), r), Gc.Alt(Ss.Ends.more(b, n, r),
    Gc.Alt(Ss.Ends.memory(fixed(z), Ss.Call.step(bs(z), c), r), Gc.Alt(Round.next(z, k, n, Ss.Call.step(bs(z), c), r), Round.pass(z, k, n, c, r))))))

# The next call
# -------------

def goes.at(+x: Ss.Fix, +n: Nat, +o: Ss.Go, +ws: Words(), +s: Nt.State, +j: Nat, +o2: Ss.Go, +us: Words(), +t: Nt.State, +f: Nt.Fn, +c: Nt.Ins, +f2: Nt.Fn, +e1: {Ss.Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}, +e2: {Nt.Fun.code(Nt.Fun.find(Bl.Lane.fs(x), f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}, +e3: {Ss.Go.fn(o2) == Some{f2} : Maybe<&2, Nt.Fn>},
  +ps: Ps.Passes(n, c, ws, s, Bl.Lane.fs(x), Ps.Stop{j, f2, us, t}), h: So.Has(Ps.Stop{j, f2, us, t}, Bl.Lane.fs(x))) -> {Ss.Go.run(n, o, ws, s, Bl.Lane.fs(x)) == Ss.Go.run(j, o2, us, t, Bl.Lane.fs(x)) : Nt.Res}:
  match h:
    case Tuple{+b, +has}:
      +gs = {Bl.Lane.fs(x) : List<&2, Nt.Fun>}
      Equal.trans(Nt.Res, Ss.Go.run(n, o, ws, s, gs), Ps.Fn.run(n, f, ws, s, gs), Ss.Go.run(j, o2, us, t, gs), So.same(o, n, f, ws, s, gs, c, e1, e2),
        Equal.trans(Nt.Res, Ps.Fn.run(n, f, ws, s, gs), Nt.Ins.run(n, c, ws, s, gs), Ss.Go.run(j, o2, us, t, gs),
          (%Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(gs, f), List.length(&2, Nt.Wd, ws)), Some{c}, e2) : {Nt.Res.code(_, d => Nt.Ins.run(n, d, ws, s, gs)) == Nt.Ins.run(n, c, ws, s, gs) : Nt.Res}; {==}),
          Equal.trans(Nt.Res, Nt.Ins.run(n, c, ws, s, gs), Ps.Fn.run(j, f2, us, t, gs), Ss.Go.run(j, o2, us, t, gs), Ps.run(n, c, ws, s, gs, Ps.Stop{j, f2, us, t}, ps),
            Equal.sym(Nt.Res, Ss.Go.run(j, o2, us, t, gs), Ps.Fn.run(j, f2, us, t, gs), So.same(o2, j, f2, us, t, gs, b, e3, has)))))

def goes.eq(+x: Ss.Fix, +p: Bl.Where, +h: Ss.Here, +n: Nat, +o: Ss.Go, +ws: Words(), +j: Nat, +o2: Ss.Go, +us: Words(), +k: Ss.Here, g: Bl.Goes.on(x, p, h, n, o, ws, j, o2, us, k)) -> {Ss.Go.run(n, o, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x)) == Ss.Go.run(j, o2, us, Bl.Lane.state(p, k), Bl.Lane.fs(x)) : Nt.Res}:
  match g:
    case Tuple{+f, Tuple{+c, Tuple{+f2, Tuple{+e1, Tuple{+e2, Tuple{+e3, +ps}}}}}}:
      goes.at(x, n, o, ws, Bl.Lane.state(p, h), j, o2, us, Bl.Lane.state(p, k), f, c, f2, e1, e2, e3, ps, So.code(n, c, ws, Bl.Lane.state(p, h), Bl.Lane.fs(x), Ps.Stop{j, f2, us, Bl.Lane.state(p, k)}, ps))

def take.nil(i: Nat) -> {Lc.take(i, Nil0()) == Nil0() : Gc.Tree}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      {==}

def is.of(+z: Lone, +h: Ss.Here, +c: Ss.Call, +d: Ss.Call, +j: Nat, +n: Nat, +o: Ss.Go, +ws: Words(), i: Bl.Is.next(fixed(z), place(z), h, Nil0(), c, d, j, n, o, ws)) -> Is.call(z, d, j, Ss.Go.run(n, o, ws, state(z, h), fs(z))):
  (+o2, (+us, (+k, (+i0, (_, (go, ((nm, su), (ti, (al, (_, good)))))))))) = i
  (o2, (us, (k, (goes.eq(fixed(z), place(z), h, n, o, ws, j, o2, us, k, go), ((nm, su), ((%take.nil(i0) : Bl.Lane.tight(fixed(z), place(z), k, _); ti), (al, good)))))))

def good.of(+z: Lone, +d: Ss.Call, +j: Nat, +r: Nt.Res, i: Is.call(z, d, j, r)) -> Ss.T(Ss.Call.is_good(d)):
  (_, (_, (_, (_, (_, (_, (_, good))))))) = i
  good

def next.of(+z: Lone, +h: Ss.Here, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), e: Bl.Ends.call(fixed(z), place(z), h, Nil0(), c, n, o, ws)) -> Round.next(z, 3n, n, Ss.Call.step(bs(z), c), Ss.Go.run(n, o, ws, state(z, h), fs(z))):
  (+i, (+s, (+d, (+j, (pa, (st, (+en, (fu, ia)))))))) = e
  +ib = {is.of(z, h, c, d, j, n, o, ws, ia) : Is.call(z, d, j, Ss.Go.run(n, o, ws, state(z, h), fs(z)))}
  (i, (s, (d, (j, (pa, (st, (en, (Wo.in(s, d, en, good.of(z, d, j, Ss.Go.run(n, o, ws, state(z, h), fs(z)), ib)), (fu, ib)))))))))

def pass.of(+z: Lone, +h: Ss.Here, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +good: Ss.T(Ss.Call.is_good(c)), e: Bl.Ends.pass(fixed(z), place(z), h, Nil0(), c, n, o, ws)) -> Round.pass(z, 3n, n, c, Ss.Go.run(n, o, ws, state(z, h), fs(z))):
  (+d, (+j, (st, (+en, (rk, (fu, ia)))))) = e
  (d, (j, (st, (en, (rk, (Wo.over(c, d, en, good), (fu, is.of(z, h, c, d, j, n, o, ws, ia))))))))

# The round
# ---------

def round.of(+z: Lone, +h: Ss.Here, +c: Ss.Call, +n: Nat, +o: Ss.Go, +ws: Words(), +good: Ss.T(Ss.Call.is_good(c)),
  l: Gc.Alt(Ss.Ends.wrong(fixed(z), Ss.Call.step(bs(z), c)), Gc.Alt(Gc.And(Ss.Ends.stuck(fixed(z), Ss.Call.step(bs(z), c), Ss.Go.run(n, o, ws, state(z, h), fs(z))), Bl.Ends.last(fixed(z), place(z), h, n, o, ws, Ss.Go.run(n, o, ws, state(z, h), fs(z)))),
    Gc.Alt(Ss.Ends.more(Nat.add(3n, Gc.Steps(max(z))), n, Ss.Go.run(n, o, ws, state(z, h), fs(z))), Gc.Alt(Gc.And(Ss.Ends.memory(fixed(z), Ss.Call.step(bs(z), c), Ss.Go.run(n, o, ws, state(z, h), fs(z))), Bl.Ends.last(fixed(z), place(z), h, n, o, ws, Ss.Go.run(n, o, ws, state(z, h), fs(z)))),
      Gc.Alt(Bl.Ends.call(fixed(z), place(z), h, Nil0(), c, n, o, ws), Bl.Ends.pass(fixed(z), place(z), h, Nil0(), c, n, o, ws))))))) -> Round(z, Nat.add(3n, Gc.Steps(max(z))), 3n, n, c, Ss.Go.run(n, o, ws, state(z, h), fs(z))):
  match l:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{s, _}}}:
      Inr{Inl{s}}
    case Inr{Inr{Inl{m}}}:
      Inr{Inr{Inl{m}}}
    case Inr{Inr{Inr{Inl{Tuple{m, _}}}}}:
      Inr{Inr{Inr{Inl{m}}}}
    case Inr{Inr{Inr{Inr{Inl{e}}}}}:
      Inr{Inr{Inr{Inr{Inl{next.of(z, h, c, n, o, ws, e)}}}}}
    case Inr{Inr{Inr{Inr{Inr{e}}}}}:
      Inr{Inr{Inr{Inr{Inr{pass.of(z, h, c, n, o, ws, good, e)}}}}}

# FACT round
def round(z: Lone, +fi: fine(z), +c: Ss.Call, +goes: Ss.T(Rd.Call.goes(c)), +good: Ss.T(Ss.Call.is_good(c)), h: Ss.Here, +ti: tight(z, h), +ws: Words(), +al: all(z, h, Ss.Call.trees(c), ws), +as: asks(z, c), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +n: Nat) ->
  Round(z, Nat.add(3n, Gc.Steps(max(z))), 3n, n, c, Ss.Go.run(n, o, ws, state(z, h), fs(z))):
  match z fi h ti al as:
    case Lone{Ss.Fix{+y, +l, +mx, +st, +ps}, +q, +us, +w} Tuple{+f1, Tuple{+wi, Tuple{+hy, +few}}} Ss.Here{+m, +r, +g, +new, +old} +ti1 +al1 +as1:
      +z1 = {Lone{Ss.Fix{y, l, mx, st, ps}, q, us, w} : Lone}
      +h1 = {Ss.Here{m, r, g, new, old} : Ss.Here}
      round.of(z1, h1, c, n, o, ws, good,
        Al.kind.law(c, l, y, mx, q, us, Nil{}, w, 0n, None{}, m, r, g, new, old, Nil0(), st, ps, n, o, ws, f1, wi, Ti.side(l, y, mx, q, us, Nil{}, w, 0n, None{}, m, r, g, new, old, Nil0(), st, ps, ti1, Unit{}, {==}),
          ({==}, (Unit{}, ({==}, (Unit{}, Unit{})))), hy, Ss.Go.run(n, o, ws, state(z1, h1), fs(z1)), {==}, Tj.all.of(Ss.Call.trees(c), m, new, old, Nil{}, ws, al1), names, suits, goes, good, as1))
