# A WRONG STEP IN A BLOCK: Flow comes from t to a step that is wrong and does not leave the block before it. Ends.wrong of sim_spec.bend says only that a wrong step comes at some time: a later block may make it, or the frames that wait

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_below.bend as Be
import ../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../Shared/proofs/kit.bend as K

def run.zero(-bs: List<&2, Fl.Block>, t: Fl.Step) -> {Fl.State.run(0n, bs, t) == t : Fl.Step}:
  match t:
    case Fl.Step.next{_}:
      {==}
    case _:
      {==}

def Goes(+x: Ss.Fix, +t: Fl.Step) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Gc.And(Fg.Goes(i, Ss.Fix.bs(x), t, s), {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step})))

def Wrong(+x: Ss.Fix, +t: Fl.Step) -> Data:
  Gc.Alt({t == Fl.Step.wrong{} : Fl.Step}, Goes(x, t))

# the block of c calls d (as Ends.call of lanes_kept_next.bend says it) and d has no first step
def Calls(+x: Ss.Fix, +c: Ss.Call) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
    Gc.And(Th.Ends.in(s, d), {Ss.Call.step(Ss.Fix.bs(x), d) == Fl.Step.wrong{} : Fl.Step}))))))

# the wrong step is the one of c, comes in the block of c, or is the one of the next call
def Block(+x: Ss.Fix, +c: Ss.Call) -> Data:
  Gc.Alt({Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.wrong{} : Fl.Step}, Gc.And(Be.Keeps(Ss.Fix.bs(x), c), Gc.Alt(Goes(x, Ss.Call.step(Ss.Fix.bs(x), c)), Calls(x, c))))

def calls(+x: Ss.Fix, +c: Ss.Call, +i: Nat, +s: Fl.State, +d: Ss.Call, p: Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), q: {Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step},
  to: Gc.And(Th.Ends.in(s, d), Be.Keeps(Ss.Fix.bs(x), c)), e: {Ss.Call.step(Ss.Fix.bs(x), d) == Fl.Step.wrong{} : Fl.Step}) -> Block(x, c):
  (t, ke) = to
  Inr{(ke, Inr{(i, (s, (d, (p, (q, (t, e))))))})}

def block(+x: Ss.Fix, +c: Ss.Call, +ke: Be.Keeps(Ss.Fix.bs(x), c), h: Wrong(x, Ss.Call.step(Ss.Fix.bs(x), c))) -> Block(x, c):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{g}:
      Inr{(ke, Inl{g})}

def one(+x: Ss.Fix, +s: Fl.State, e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}) -> Wrong(x, Fl.Step.next{s}):
  Inr{(0n, (s, ({==}, e)))}

def step.at(+i: Nat, +bs: List<&2, Fl.Block>, +s: Fl.State, +u: Fl.State, l: Ph.Inner(s), h: Fg.Goes(i, bs, Fl.State.step(bs, s), u)) -> Fg.Goes(1n+i, bs, Fl.Step.next{s}, u):
  match s:
    case Fl.State{+c, +v, +fs}:
      %Equal.sym(Bool, Ex.Leaver(c), False{}, l) : {Fg.Inner.on(_, o => Fg.Inner.at(i, bs, Fl.State.step(bs, Fl.State{c, v, fs}))) == Some{u} : Maybe<&2, Fl.State>}
      h

def step(+x: Ss.Fix, +s: Fl.State, +l: Ph.Inner(s), h: Wrong(x, Fl.State.step(Ss.Fix.bs(x), s))) -> Wrong(x, Fl.Step.next{s}):
  match h:
    case Inl{e}:
      one(x, s, e)
    case Inr{(+i, (+u, (p, e)))}:
      Inr{(1n+i, (u, (step.at(i, Ss.Fix.bs(x), s, u, l, p), e)))}

# two steps, the second wrong
def two.at(t: Fl.Step, +x: Ss.Fix, +s: Fl.State, +l: Ph.Inner(s), +es: {Fl.State.step(Ss.Fix.bs(x), s) == t : Fl.Step}, e: {Fl.State.run(1n, Ss.Fix.bs(x), t) == Fl.Step.wrong{} : Fl.Step}) -> Wrong(x, Fl.Step.next{s}):
  match t:
    case Fl.Step.next{Fl.State{+c, +v, +fs}}:
      step(x, s, l, (%Equal.sym(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), Fl.Step.next{Fl.State{c, v, fs}}, es) : Wrong(x, _); one(x, Fl.State{c, v, fs}, Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), Fl.State{c, v, fs}), Fl.State.run(0n, Ss.Fix.bs(x), Fl.State.step(Ss.Fix.bs(x), Fl.State{c, v, fs})), Fl.Step.wrong{}, Equal.sym(Fl.Step, Fl.State.run(0n, Ss.Fix.bs(x), Fl.State.step(Ss.Fix.bs(x), Fl.State{c, v, fs})), Fl.State.step(Ss.Fix.bs(x), Fl.State{c, v, fs}), run.zero(Ss.Fix.bs(x), Fl.State.step(Ss.Fix.bs(x), Fl.State{c, v, fs}))), e))))
    case Fl.Step.wrong{}:
      one(x, s, es)
    case Fl.Step.done{+v}:
      one(x, s, Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), Fl.Step.done{v}, Fl.Step.wrong{}, es, e))
    case Fl.Step.stuck{}:
      one(x, s, Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), Fl.Step.stuck{}, Fl.Step.wrong{}, es, e))

# The text of sim_spec.bend
# -------------------------

def path.on(b: Bool, +n: Nat, +bs: List<&2, Fl.Block>, +c: Fl.Code, +e: Fl.Val, +js: List<&2, Fl.Frame>, +t: Fl.State, +l: {Ex.Leaver(c) == b : Bool}, h: Fg.Goes(1n+n, bs, Fl.Step.next{Fl.State{c, e, js}}, t),
  ih: Fg.Goes(n, bs, Fl.State.step(bs, Fl.State{c, e, js}), t) -> Ss.Path(n, bs, Fl.State.step(bs, Fl.State{c, e, js}), t)) -> Ss.Path(1n+n, bs, Fl.Step.next{Fl.State{c, e, js}}, t):
  match b:
    case True{}:
      Fg.goes.out(Ss.Path(1n+n, bs, Fl.Step.next{Fl.State{c, e, js}}, t), n, bs, c, e, js, t, l, h)
    case False{}:
      Ph.step(bs, n, Fl.State{c, e, js}, t, l, ih(Fg.goes.step(n, bs, c, e, js, t, Fl.State.step(bs, Fl.State{c, e, js}), l, {==}, h)))

def path(n: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step, +t: Fl.State, +h: Fg.Goes(n, bs, s, t)) -> Ss.Path(n, bs, s, t):
  match n s:
    case 0n Fl.Step.next{+s0}:
      %K.some.inj(Fl.State, s0, t, h) : Ss.Path(0n, bs, Fl.Step.next{s0}, _)
      Ph.here(bs, s0)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      path.on(Ex.Leaver(c), m, bs, c, e, js, t, {==}, h, g => path(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), t, g))
    case 0n Fl.Step.done{+v}:
      K.none.some(Fl.State, Ss.Path(0n, bs, Fl.Step.done{v}, t), t, h)
    case 1n+(+m) Fl.Step.done{+v}:
      K.none.some(Fl.State, Ss.Path(1n+m, bs, Fl.Step.done{v}, t), t, h)
    case +n0 Fl.Step.stuck{}:
      Fg.goes.stuck(Ss.Path(n0, bs, Fl.Step.stuck{}, t), n0, bs, t, h)
    case +n0 Fl.Step.wrong{}:
      Fg.goes.not(Ss.Path(n0, bs, Fl.Step.wrong{}, t), n0, bs, t, h)

def run.wrong(+x: Ss.Fix, +i: Nat, +t: Fl.Step, +s: Fl.State, p: Ss.Path(i, Ss.Fix.bs(x), t, s), e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}) -> Ss.Ends.wrong(x, t):
  (r, _) = p
  (Nat.add(i, 1n), Rf.run.on(i, 0n, Ss.Fix.bs(x), t, s, Fl.Step.wrong{}, r, e))

def goes.ends(+x: Ss.Fix, +t: Fl.Step, h: Goes(x, t)) -> Ss.Ends.wrong(x, t):
  (+i, (+s, (+g, e))) = h
  run.wrong(x, i, t, s, path(i, Ss.Fix.bs(x), t, s, g), e)

# the step of s, from which a path of c comes to it, is wrong
def block.wrong(+x: Ss.Fix, +c: Ss.Call, h: Gc.And(Be.Keeps(Ss.Fix.bs(x), c), Gc.Alt(Goes(x, Ss.Call.step(Ss.Fix.bs(x), c)), Calls(x, c)))) -> Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}))):
  match h:
    case Tuple{_, Inl{(+i, (+s, (+g, e)))}}:
      (i, (s, (path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s, g), e)))
    case Tuple{_, Inr{(+i, (+s, (+d, (p, (q, (_, e))))))}}:
      (i, (s, (p, Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), Ss.Call.step(Ss.Fix.bs(x), d), Fl.Step.wrong{}, q, e))))

def block.ends.at(+x: Ss.Fix, +c: Ss.Call, h: Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step})))) -> Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)):
  (+i, (+s, (p, e))) = h
  run.wrong(x, i, Ss.Call.step(Ss.Fix.bs(x), c), s, p, e)

def block.ends(+x: Ss.Fix, +c: Ss.Call, h: Block(x, c)) -> Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)):
  match h:
    case Inl{e}:
      (0n, (%Equal.sym(Fl.Step, Ss.Call.step(Ss.Fix.bs(x), c), Fl.Step.wrong{}, e) : {Fl.State.run(0n, Ss.Fix.bs(x), _) == Fl.Step.wrong{} : Fl.Step}; {==}))
    case Inr{g}:
      block.ends.at(x, c, block.wrong(x, c, g))

# A new array of a value that is no term
# --------------------------------------

def At(+n: Nat, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Data:
  {Fl.State.run(2n, bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), Fl.Val.con{ty, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.con{v, Fl.Val.nil{}}}}, fs}}) == Fl.Step.wrong{} : Fl.Step}

def new.at(n: Nat, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +no: {Fl.Val.is_term(v) == False{} : Bool}) -> At(n, bs, h, l, ty, v, fs):
  match n:
    case 0n:
      Fv.val.nonterm.elim(v, u => At(0n, bs, h, l, ty, u, fs), no, _ => {==}, {==}, _ => _ => {==})
    case 1n+(+p):
      Fv.val.nonterm.elim(v, u => At(1n+p, bs, h, l, ty, u, fs), no, _ => {==}, {==}, _ => _ => {==})

def new.value(+n: Nat, +x: Ss.Fix, +h: Nt.Fn, +l: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +no: {Fl.Val.is_term(v) == False{} : Bool}) -> Wrong(x, Fl.Step.next{Fl.State{Sl.Code.new(h, l), Fl.Val.con{ty, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.con{v, Fl.Val.nil{}}}}, fs}}):
  two.at(Fl.State.step(Ss.Fix.bs(x), Fl.State{Sl.Code.new(h, l), Fl.Val.con{ty, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.con{v, Fl.Val.nil{}}}}, fs}), x, Fl.State{Sl.Code.new(h, l), Fl.Val.con{ty, Fl.Val.con{Fl.Val.nat{n}, Fl.Val.con{v, Fl.Val.nil{}}}}, fs}, {==}, {==}, new.at(n, Ss.Fix.bs(x), h, l, ty, v, fs, no))

def Count(+n: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>) -> Data:
  {Fl.State.run(1n, bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, fs}}) == Fl.Step.wrong{} : Fl.Step}

def count.at(+n: Fl.Val, +bs: List<&2, Fl.Block>, +h: Nt.Fn, +l: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +no: {Fl.Val.number(n) == None{} : Maybe<&2, Nt.Number>}) -> Count(n, bs, h, l, ty, v, fs):
  Fv.val.nonnum.f(Fl.Step, n, u => Fl.State.run(1n, bs, Fl.Step.next{Fl.State{Sl.Code.new(h, l), Fl.Val.con{ty, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}, fs}}), _ => Fl.Step.wrong{}, _ => r => {r == Fl.Step.wrong{} : Fl.Step}, no, _ => {==}, {==})

def new.count(+n: Fl.Val, +x: Ss.Fix, +h: Nt.Fn, +l: Nt.Fn, +ty: Fl.Val, +v: Fl.Val, +fs: List<&2, Fl.Frame>, +no: {Fl.Val.number(n) == None{} : Maybe<&2, Nt.Number>}) -> Wrong(x, Fl.Step.next{Fl.State{Sl.Code.new(h, l), Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, fs}}):
  +s = {Fl.State{Sl.Code.new(h, l), Fl.Val.con{ty, Fl.Val.con{n, Fl.Val.con{v, Fl.Val.nil{}}}}, fs} : Fl.State}
  one(x, s, Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), Fl.State.run(0n, Ss.Fix.bs(x), Fl.State.step(Ss.Fix.bs(x), s)), Fl.Step.wrong{}, Equal.sym(Fl.Step, Fl.State.run(0n, Ss.Fix.bs(x), Fl.State.step(Ss.Fix.bs(x), s)), Fl.State.step(Ss.Fix.bs(x), s), run.zero(Ss.Fix.bs(x), Fl.State.step(Ss.Fix.bs(x), s))), count.at(n, Ss.Fix.bs(x), h, l, ty, v, fs, no)))
