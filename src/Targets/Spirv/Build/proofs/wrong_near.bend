# A WRONG STEP BEFORE THE END OF A BLOCK: Flow comes from t to a step that is wrong, and takes none of the frames that wait at t. Ends.wrong of sim_spec.bend says only that a wrong step comes at some time: the frames that wait may make it

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as Ph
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

def Wrong(+x: Ss.Fix, +t: Fl.Step) -> Data:
  Gc.Alt({t == Fl.Step.wrong{} : Fl.Step}, Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Gc.And(Ss.Path(i, Ss.Fix.bs(x), t, s), {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}))))

# the wrong step comes in the block of the call c, and no frame below c was taken
def Block(+x: Ss.Fix, +c: Ss.Call) -> Data:
  Gc.Alt({Ss.Call.step(Ss.Fix.bs(x), c) == Fl.Step.wrong{} : Fl.Step}, Gc.And(Be.Keeps(Ss.Fix.bs(x), c), Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c), s), {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step})))))

def keeps(-A: Data, +bs: List<&2, Fl.Block>, +c: Ss.Call, p: Gc.And(A, Be.Keeps(bs, c))) -> Be.Keeps(bs, c):
  (_, k) = p
  k

def block(+x: Ss.Fix, +c: Ss.Call, +ke: Be.Keeps(Ss.Fix.bs(x), c), h: Wrong(x, Ss.Call.step(Ss.Fix.bs(x), c))) -> Block(x, c):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{g}:
      Inr{(ke, g)}

def one(+x: Ss.Fix, +s: Fl.State, e: {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}) -> Wrong(x, Fl.Step.next{s}):
  Inr{(0n, (s, (Ph.here(Ss.Fix.bs(x), s), e)))}

def step(+x: Ss.Fix, +s: Fl.State, +l: Ph.Inner(s), h: Wrong(x, Fl.State.step(Ss.Fix.bs(x), s))) -> Wrong(x, Fl.Step.next{s}):
  match h:
    case Inl{e}:
      one(x, s, e)
    case Inr{(+i, (+u, (p, e)))}:
      Inr{(1n+i, (u, (Ph.step(Ss.Fix.bs(x), i, s, u, l, p), e)))}

def Is.next(t: Fl.Step) -> Bool:
  match t:
    case Fl.Step.next{_}:
      True{}
    case _:
      False{}

def back(+j: Nat, +x: Ss.Fix, +t: Fl.Step, +d: Fl.Code, +w: Fl.Val, +js: List<&2, Fl.Frame>, +e: {Fl.State.run(j, Ss.Fix.bs(x), t) == Fl.Step.next{Fl.State{d, w, js}} : Fl.Step}, +up: Ss.Above(j, Ss.Fix.bs(x), t, Ss.Step.frames(t)), h: Wrong(x, Fl.Step.next{Fl.State{d, w, js}})) -> Wrong(x, t):
  match h:
    case Inl{f}:
      K.ft(Wrong(x, t), Equal.cong(Fl.Step, Bool, r => Is.next(r), Fl.Step.next{Fl.State{d, w, js}}, Fl.Step.wrong{}, f))
    case Inr{(+i, (+s, (p, f)))}:
      Inr{(Nat.add(j, i), (s, (Ph.path.on(j, i, Ss.Fix.bs(x), t, d, w, js, s, e, up, p), f)))}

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

# a step of the call, and the wrong step of the next call
def on(+x: Ss.Fix, +i: Nat, +t: Fl.Step, +s: Fl.State, +u: Fl.Step, +p: Ss.Path(i, Ss.Fix.bs(x), t, s), +g: {Fl.State.step(Ss.Fix.bs(x), s) == u : Fl.Step}, +e: {u == Fl.Step.wrong{} : Fl.Step}) -> Wrong(x, t):
  Inr{(i, (s, (p, Equal.trans(Fl.Step, Fl.State.step(Ss.Fix.bs(x), s), u, Fl.Step.wrong{}, g, e))))}

# The text of sim_spec.bend
# -------------------------

def ends(+x: Ss.Fix, +t: Fl.Step, h: Wrong(x, t)) -> Ss.Ends.wrong(x, t):
  match h:
    case Inl{e}:
      (0n, (%Equal.sym(Fl.Step, t, Fl.Step.wrong{}, e) : {Fl.State.run(0n, Ss.Fix.bs(x), _) == Fl.Step.wrong{} : Fl.Step}; {==}))
    case Inr{(+i, (+s, ((p, _), e)))}:
      (Nat.add(i, 1n), Rf.run.on(i, 0n, Ss.Fix.bs(x), t, s, Fl.Step.wrong{}, p, e))

def block.ends(+x: Ss.Fix, +c: Ss.Call, h: Block(x, c)) -> Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)):
  match h:
    case Inl{e}:
      ends(x, Ss.Call.step(Ss.Fix.bs(x), c), Inl{e})
    case Inr{(_, g)}:
      ends(x, Ss.Call.step(Ss.Fix.bs(x), c), Inr{g})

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
