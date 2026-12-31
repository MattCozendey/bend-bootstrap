# A turn that ends with a value is right
# ======================================
#
# Lane.law asks of the program that it is Right (lanes_jump_tasks.bend): it is not wrong, no call beside of one of its offers is wrong, and the frames of these calls take a value.
# That the program is not wrong does not give this: a call that never ends hides a wrong call beside it. But when Flow ends the turn with a value, each frame that waits gets its
# value. So the program comes to each call beside, and that call gives a value to its frame. The same then holds for the offers inside the call beside.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/one.bend as On
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_spec.bend as L
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_calls.bend as C
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Fo
import ./lanes_state.bend as T
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_gets.bend as I
import ./lanes_offer_real.bend as Of
import ./lanes_wrong.bend as Wr
import ./lanes_jump_tasks.bend as J

# THE STATEMENT
def Ends.right() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+n: Nat -> @+v: Fl.Val -> {Fl.State.run(n, bs, s) == Fl.Step.done{v} : Fl.Step} -> J.Right(bs, s)

# Runs that end with a value
# --------------------------

def Ev(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step) -> Data:
  Hp.Ex(Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step})

def Fin(+bs: P.Bls(), +s: Fl.Step) -> Data:
  Hp.Ex(Fl.Val, v => Ev(bs, s, Fl.Step.done{v}))

def Is.done(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.done{_}:
      True{}
    case _:
      False{}

def ev.of(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, h: T.Comes(bs, s, t)) -> Ev(bs, s, t):
  (+n, +e) = h
  (n, e)

# the run from s goes on from t to the same end
def fin.to(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +f: Fin(bs, s), +h: Ev(bs, s, t)) -> Fin(bs, t):
  (+v, (+n, +e)) = f
  (+m, +q) = h
  +no = {(%Equal.sym(Fl.Step, Fl.State.run(n, bs, s), Fl.Step.done{v}, e) : {Rf.is_next(_) == False{} : Bool}; {==}) : {Rf.is_next(Fl.State.run(n, bs, s)) == False{} : Bool}}
  +a = {Equal.trans(Fl.Step, Fl.State.run(Nat.add(n, m), bs, s), Fl.State.run(n, bs, s), Fl.Step.done{v}, Rf.run.stays(n, m, bs, s, no), e) : {Fl.State.run(Nat.add(n, m), bs, s) == Fl.Step.done{v} : Fl.Step}}
  +b = {(%K.add.comm(n, m) : {Fl.State.run(_, bs, s) == Fl.Step.done{v} : Fl.Step}; a) : {Fl.State.run(Nat.add(m, n), bs, s) == Fl.Step.done{v} : Fl.Step}}
  (v, (n, (%q : {Fl.State.run(n, bs, _) == Fl.Step.done{v} : Fl.Step}; %Rf.run.add(m, n, bs, s) : {_ == Fl.Step.done{v} : Fl.Step}; b)))

def fin.from(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +h: Ev(bs, s, t), +f: Fin(bs, t)) -> Fin(bs, s):
  (+m, +q) = h
  (+v, (+n, +e)) = f
  (v, (Nat.add(m, n), Equal.trans(Fl.Step, Fl.State.run(Nat.add(m, n), bs, s), Fl.State.run(n, bs, Fl.State.run(m, bs, s)), Fl.Step.done{v}, Rf.run.add(m, n, bs, s),
    (%Equal.sym(Fl.Step, Fl.State.run(m, bs, s), t, q) : {Fl.State.run(n, bs, _) == Fl.Step.done{v} : Fl.Step}; e))))

# a step that is no next one and no value does not come to a value
def fin.not(-X: Type, +bs: P.Bls(), +t: Fl.Step, +a: {Rf.is_next(t) == False{} : Bool}, +b: {Is.done(t) == False{} : Bool}, +f: Fin(bs, t)) -> X:
  (+v, (+n, +e)) = f
  K.ft(X, (%b : {True{} == _ : Bool}; %Rf.run.end(n, bs, t, a) : {True{} == Is.done(_) : Bool}; %Equal.sym(Fl.Step, Fl.State.run(n, bs, t), Fl.Step.done{v}, e) : {True{} == Is.done(_) : Bool}; {==}))

def fin.wrong(-X: Type, +bs: P.Bls(), +f: Fin(bs, Fl.Step.wrong{})) -> X:
  fin.not(X, bs, Fl.Step.wrong{}, {==}, {==}, f)

def fin.stuck(-X: Type, +bs: P.Bls(), +f: Fin(bs, Fl.Step.stuck{})) -> X:
  fin.not(X, bs, Fl.Step.stuck{}, {==}, {==}, f)

# A frame that waits gets its value
# ---------------------------------

def Pops(+bs: P.Bls(), +s: Fl.Step, +f: Fl.Frame, +fs: P.Fs()) -> Data:
  Hp.Ex(Fl.Val, x => Gc.And(Ev(bs, s, Fl.Step.ret(bs, x, Con{f, fs})), Fin(bs, Fl.Step.ret(bs, x, Con{f, fs}))))

def pop.at(st: Nc.Stage, +m: Nat, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +f: Fl.Frame, +fs: P.Fs(), +v: Fl.Val, a: A.T(Nc.Stage.is_after(st, m, n)), h: Nc.Stage.holds(st, bs, Con{f, fs}, Fl.State.run(m, bs, s)), +e: {Fl.State.run(n, bs, s) == Fl.Step.done{v} : Fl.Step}) -> Pops(bs, s, f, fs):
  match st h:
    case Nc.Stage.more{} Tuple{+c, Tuple{+u, Tuple{+js, +q}}}:
      K.ft(Pops(bs, s, f, fs), Equal.cong(Fl.Step, Bool, z => Rf.is_next(z), Fl.Step.next{Fl.State{c, u, List.append(&2, Fl.Frame, js, Con{f, fs})}}, Fl.Step.done{v},
        Equal.trans(Fl.Step, Fl.Step.next{Fl.State{c, u, List.append(&2, Fl.Frame, js, Con{f, fs})}}, Fl.State.run(m, bs, s), Fl.Step.done{v}, Equal.sym(Fl.Step, Fl.State.run(m, bs, s), Fl.Step.next{Fl.State{c, u, List.append(&2, Fl.Frame, js, Con{f, fs})}}, q),
          (%Equal.sym(Nat, m, n, K.eq.nat(m, n, a)) : {Fl.State.run(_, bs, s) == Fl.Step.done{v} : Fl.Step}; e))))
    case Nc.Stage.back{+y} +q:
      (y, ((m, q), fin.to(bs, s, Fl.Step.ret(bs, y, Con{f, fs}), (v, (n, e)), (m, q))))
    case Nc.Stage.stuck{} +q:
      fin.stuck(Pops(bs, s, f, fs), bs, fin.to(bs, s, Fl.Step.stuck{}, (v, (n, e)), (m, q)))
    case Nc.Stage.wrong{} +q:
      fin.wrong(Pops(bs, s, f, fs), bs, fin.to(bs, s, Fl.Step.wrong{}, (v, (n, e)), (m, q)))

def pop.on(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +f: Fl.Frame, +fs: P.Fs(), +h: Fin(bs, P.At(c, e, js, Con{f, fs}))) -> Pops(bs, P.At(c, e, js, Con{f, fs}), f, fs):
  (+v, (+n, +q)) = h
  pop.at(Cc.stage.of(bs, n, c, e, Nil{}, js, On.one(bs, n, c, e, Nil{}, js, On.sees.nil(c))), Cc.stage.steps(bs, n, c, e, Nil{}, js, On.one(bs, n, c, e, Nil{}, js, On.sees.nil(c))), n, bs, P.At(c, e, js, Con{f, fs}), f, fs, v,
    Cc.stage.after(bs, n, c, e, Nil{}, js, On.one(bs, n, c, e, Nil{}, js, On.sees.nil(c))), Cc.stage.at(bs, n, c, e, Nil{}, js, On.one(bs, n, c, e, Nil{}, js, On.sees.nil(c)), e, A.same.refl(Nil{}, e), f, fs), q)

def pop(o: Ex.Out, +bs: P.Bls(), +f: Fl.Frame, +fs: P.Fs(), +h: Fin(bs, Ex.Out.step(bs, o, f, fs))) -> Pops(bs, Ex.Out.step(bs, o, f, fs), f, fs):
  match o:
    case Ex.Out.on{+c, +e, +js}:
      pop.on(bs, c, e, js, f, fs, h)
    case Ex.Out.back{+y}:
      (y, ((0n, C.run.zero(bs, Fl.Step.ret(bs, y, Con{f, fs}))), h))
    case Ex.Out.stuck{}:
      fin.stuck(Pops(bs, Fl.Step.stuck{}, f, fs), bs, h)
    case Ex.Out.wrong{}:
      fin.wrong(Pops(bs, Fl.Step.wrong{}, f, fs), bs, h)

# A point at which the frame f waits
# ----------------------------------

# the step t is one on the frames f and gs, or it gives f its value
def Has(+bs: P.Bls(), +t: Fl.Step, +f: Fl.Frame, +gs: P.Fs()) -> Data:
  Hp.Ex(Ex.Out, o => {t == Ex.Out.step(bs, o, f, gs) : Fl.Step})

def has.on(+bs: P.Bls(), +c: Ss.Call, +f: Fl.Frame, +gs: P.Fs()) -> Has(bs, Ss.Call.step(bs, L.Call.over(c, Con{f, gs})), f, gs):
  (Lp.starts.out(bs, c, Lp.starts(bs, c)), Lp.starts.at(bs, c, Lp.starts(bs, c), f, gs))

def nil.not(-X: Type, js: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), h: {Nil{} == P.On(js, Con{f, gs}) : P.Fs()}) -> X:
  match js:
    case Nil{}:
      K.ft(X, Equal.cong(P.Fs(), Bool, z => L.Frames.is_none(z), Nil{}, Con{f, gs}, h))
    case Con{+j, +rest}:
      K.ft(X, Equal.cong(P.Fs(), Bool, z => L.Frames.is_none(z), Nil{}, Con{j, P.On(rest, Con{f, gs})}, h))

def has.frame(js: P.Fs(), +bs: P.Bls(), +h: Nt.Fn, +x: Fl.Val, +vs: Fl.Val, +fs: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), +q: {Con{Fl.Frame{h, vs}, fs} == P.On(js, Con{f, gs}) : P.Fs()}) -> Has(bs, Ss.Call.step(bs, Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{x, vs}, fs}), f, gs):
  match js:
    case Nil{}:
      (Ex.Out.back{x}, (%q : {Ss.Call.step(bs, Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{x, vs}, fs}) == Fl.Step.ret(bs, x, _) : Fl.Step}; C.give.step(bs, x, Con{Fl.Frame{h, vs}, fs})))
    case Con{+j, +rest}:
      %Equal.sym(P.Fs(), fs, P.On(rest, Con{f, gs}), Equal.cong(P.Fs(), P.Fs(), z => Lp.rest(z), Con{Fl.Frame{h, vs}, fs}, Con{j, P.On(rest, Con{f, gs})}, q)) : Has(bs, Ss.Call.step(bs, Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{x, vs}, _}), f, gs)
      has.on(bs, Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{x, vs}, rest}, f, gs)

def has.other(+bs: P.Bls(), +h: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: P.Fs(), +js: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), +q: {fs == P.On(js, Con{f, gs}) : P.Fs()}) -> Has(bs, Ss.Call.step(bs, Ss.Call.block{h, w, vs, fs}), f, gs):
  %Equal.sym(P.Fs(), fs, P.On(js, Con{f, gs}), q) : Has(bs, Ss.Call.step(bs, Ss.Call.block{h, w, vs, _}), f, gs)
  has.on(bs, Ss.Call.block{h, w, vs, js}, f, gs)

def has.block(w: Fl.Way, vs: Fl.Val, +bs: P.Bls(), +h: Nt.Fn, +fs: P.Fs(), +js: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), +q: {T.Call.frames(Ss.Call.block{h, w, vs, fs}) == P.On(js, Con{f, gs}) : P.Fs()}) -> Has(bs, Ss.Call.step(bs, Ss.Call.block{h, w, vs, fs}), f, gs):
  match w vs:
    case Fl.Way.frame{} Fl.Val.con{+x, +v0}:
      has.frame(js, bs, h, x, v0, fs, f, gs, q)
    case Fl.Way.run{} +v0:
      has.other(bs, h, Fl.Way.run{}, v0, fs, js, f, gs, q)
    case Fl.Way.exp{} +v0:
      has.other(bs, h, Fl.Way.exp{}, v0, fs, js, f, gs, q)
    case Fl.Way.fun{+z} +v0:
      has.other(bs, h, Fl.Way.fun{z}, v0, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.lab{+x}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.lab{x}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.rfl{}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.rfl{}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.opq{}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.opq{}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.tup{+x, +y, +z}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.tup{x, y, z}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.ctor{+x, +y}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.ctor{x, y}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.nat{+x}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.nat{x}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.u32{+x}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.u32{x}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.word{+x, +y}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.word{x, y}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.odd{+x}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.odd{x}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.fun{+x, +y}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.fun{x, y}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.exp{+x, +y}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.exp{x, y}, fs, js, f, gs, q)
    case Fl.Way.frame{} Fl.Val.nil{}:
      has.other(bs, h, Fl.Way.frame{}, Fl.Val.nil{}, fs, js, f, gs, q)

def has.call(c: Ss.Call, +bs: P.Bls(), +js: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), +q: {T.Call.frames(c) == P.On(js, Con{f, gs}) : P.Fs()}) -> Has(bs, Ss.Call.step(bs, c), f, gs):
  match c:
    case Ss.Call.done{+v}:
      nil.not(Has(bs, Fl.Step.done{v}, f, gs), js, f, gs, q)
    case Ss.Call.block{+h, +w, +vs, +fs}:
      has.block(w, vs, bs, h, fs, js, f, gs, q)
    case Ss.Call.eval{+v, +fs}:
      %Equal.sym(P.Fs(), fs, P.On(js, Con{f, gs}), q) : Has(bs, Ss.Call.step(bs, Ss.Call.eval{v, _}), f, gs)
      has.on(bs, Ss.Call.eval{v, js}, f, gs)
    case Ss.Call.apply{+t, +h, +p, +fs}:
      %Equal.sym(P.Fs(), fs, P.On(js, Con{f, gs}), q) : Has(bs, Ss.Call.step(bs, Ss.Call.apply{t, h, p, _}), f, gs)
      has.on(bs, Ss.Call.apply{t, h, p, js}, f, gs)
    case Ss.Call.call{+t, +i, +h, +x, +fs}:
      %Equal.sym(P.Fs(), fs, P.On(js, Con{f, gs}), q) : Has(bs, Ss.Call.step(bs, Ss.Call.call{t, i, h, x, _}), f, gs)
      has.on(bs, Ss.Call.call{t, i, h, x, js}, f, gs)

def has.beside(r: Nc.Beside, +bs: P.Bls(), +fs: P.Fs(), +js: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), +q: {fs == P.On(js, Con{f, gs}) : P.Fs()}) -> Has(bs, T.Beside.go(r, fs), f, gs):
  match r:
    case Nc.Beside{+c, +e, _, +g, _, +ks}:
      (Ex.Out.on{c, e, Con{g, P.On(ks, js)}}, (%Equal.sym(P.Fs(), fs, P.On(js, Con{f, gs}), q) : {Fl.Step.next{Fl.State{c, e, Con{g, P.On(ks, _)}}} == Fl.Step.next{Fl.State{c, e, Con{g, P.On(P.On(ks, js), Con{f, gs})}}} : Fl.Step};
        %P.on.on(ks, js, Con{f, gs}) : {Fl.Step.next{Fl.State{c, e, Con{g, _}}} == Fl.Step.next{Fl.State{c, e, Con{g, P.On(P.On(ks, js), Con{f, gs})}}} : Fl.Step}; {==}))

def has(p: T.Point, +bs: P.Bls(), +js: P.Fs(), +f: Fl.Frame, +gs: P.Fs(), +q: {T.Point.stay(p) == P.On(js, Con{f, gs}) : P.Fs()}) -> Has(bs, T.Point.step(bs, p), f, gs):
  match p:
    case T.Point.call{+c}:
      has.call(c, bs, js, f, gs, q)
    case T.Point.waits{_, _, +r, +fs}:
      has.beside(r, bs, fs, js, f, gs, q)

# The call beside on other frames
# -------------------------------

def next.not(-X: Type, +s: Fl.State, +t: Fl.Step, +n: {Rf.is_next(t) == False{} : Bool}, h: {Fl.Step.next{s} == t : Fl.Step}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, Rf.is_next(t), False{}, Equal.cong(Fl.Step, Bool, z => Rf.is_next(z), Fl.Step.next{s}, t, h), n))

def lost.all(+bs: P.Bls(), +y: Fl.Val, g: Fl.Frame, +fs: P.Fs(), h: I.Lost(bs, y, g)) -> {Fl.Step.ret(bs, y, Con{g, fs}) == Fl.Step.wrong{} : Fl.Step}:
  match g:
    case Fl.Frame{+f, +vs}:
      I.enter.lost(Fl.Block.find(bs, f), Fl.Val.con{y, vs}, fs, h)

# the step of the call on g and us is a step above the frame f, which waits above them: then it is so on k and ks too
def on.back(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +x: Fl.Val, +f: Fl.Frame, +ls: P.Fs(), +g: Fl.Frame, +us: P.Fs(), +k: Fl.Frame, +ks: P.Fs(), +q: {P.At(c, e, js, Con{g, us}) == Fl.Step.ret(bs, x, Con{f, P.On(ls, Con{g, us})}) : Fl.Step}, w: I.Took(bs, x, f)) ->
  {P.At(c, e, js, Con{k, ks}) == Fl.Step.ret(bs, x, Con{f, P.On(ls, Con{k, ks})}) : Fl.Step}:
  match w:
    case Inl{+h}:
      next.not({P.At(c, e, js, Con{k, ks}) == Fl.Step.ret(bs, x, Con{f, P.On(ls, Con{k, ks})}) : Fl.Step}, Fl.State{c, e, P.On(js, Con{g, us})}, Fl.Step.wrong{}, {==},
        Equal.trans(Fl.Step, P.At(c, e, js, Con{g, us}), Fl.Step.ret(bs, x, Con{f, P.On(ls, Con{g, us})}), Fl.Step.wrong{}, q, lost.all(bs, x, f, P.On(ls, Con{g, us}), h)))
    case Inr{Tuple{+d, +h}}:
      Equal.trans(Fl.Step, P.At(c, e, js, Con{k, ks}), P.At(d, Fl.Val.con{x, I.env(f)}, ls, Con{k, ks}), Fl.Step.ret(bs, x, Con{f, P.On(ls, Con{k, ks})}),
        Lp.same.all(c, e, js, d, Fl.Val.con{x, I.env(f)}, ls, g, us, Equal.trans(Fl.Step, P.At(c, e, js, Con{g, us}), Fl.Step.ret(bs, x, Con{f, P.On(ls, Con{g, us})}), P.At(d, Fl.Val.con{x, I.env(f)}, ls, Con{g, us}), q, I.takes.all(bs, x, f, d, P.On(ls, Con{g, us}), h)), Con{k, ks}),
        Equal.sym(Fl.Step, Fl.Step.ret(bs, x, Con{f, P.On(ls, Con{k, ks})}), P.At(d, Fl.Val.con{x, I.env(f)}, ls, Con{k, ks}), I.takes.all(bs, x, f, d, P.On(ls, Con{k, ks}), h)))

def on.on(+c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +d: Fl.Code, +u: Fl.Val, +hs: P.Fs(), +f: Fl.Frame, +ls: P.Fs(), +g: Fl.Frame, +us: P.Fs(), +k: Fl.Frame, +ks: P.Fs(), +q: {P.At(c, e, js, Con{g, us}) == P.At(d, u, hs, Con{f, P.On(ls, Con{g, us})}) : Fl.Step}) ->
  {P.At(c, e, js, Con{k, ks}) == P.At(d, u, hs, Con{f, P.On(ls, Con{k, ks})}) : Fl.Step}:
  %P.on.on(hs, Con{f, ls}, Con{k, ks}) : {P.At(c, e, js, Con{k, ks}) == Fl.Step.next{Fl.State{d, u, _}} : Fl.Step}
  Lp.same.all(c, e, js, d, u, P.On(hs, Con{f, ls}), g, us, (%Equal.sym(P.Fs(), P.On(P.On(hs, Con{f, ls}), Con{g, us}), P.On(hs, Con{f, P.On(ls, Con{g, us})}), P.on.on(hs, Con{f, ls}, Con{g, us})) : {P.At(c, e, js, Con{g, us}) == Fl.Step.next{Fl.State{d, u, _}} : Fl.Step}; q), Con{k, ks})

def on.same(o: Ex.Out, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +f: Fl.Frame, +ls: P.Fs(), +g: Fl.Frame, +us: P.Fs(), +k: Fl.Frame, +ks: P.Fs(), +q: {P.At(c, e, js, Con{g, us}) == Ex.Out.step(bs, o, f, P.On(ls, Con{g, us})) : Fl.Step}) ->
  {P.At(c, e, js, Con{k, ks}) == Ex.Out.step(bs, o, f, P.On(ls, Con{k, ks})) : Fl.Step}:
  match o:
    case Ex.Out.on{+d, +u, +hs}:
      on.on(c, e, js, d, u, hs, f, ls, g, us, k, ks, q)
    case Ex.Out.back{+x}:
      on.back(bs, c, e, js, x, f, ls, g, us, k, ks, q, I.takes.or(bs, x, f))
    case Ex.Out.stuck{}:
      next.not({P.At(c, e, js, Con{k, ks}) == Fl.Step.stuck{} : Fl.Step}, Fl.State{c, e, P.On(js, Con{g, us})}, Fl.Step.stuck{}, {==}, q)
    case Ex.Out.wrong{}:
      next.not({P.At(c, e, js, Con{k, ks}) == Fl.Step.wrong{} : Fl.Step}, Fl.State{c, e, P.On(js, Con{g, us})}, Fl.Step.wrong{}, {==}, q)

# after the value went to g, the frame f does not wait above g
def low.not(-X: Type, +c: Fl.Code, +e: Fl.Val, +us: P.Fs(), +d: Fl.Code, +u: Fl.Val, +hs: P.Fs(), +g: Fl.Frame, h: {Fl.Step.next{Fl.State{c, e, us}} == Fl.Step.next{Fl.State{d, u, P.On(hs, Con{g, us})}} : Fl.Step}) -> X:
  Cc.not.less(X, hs, g, us, Equal.sym(P.Fs(), us, P.On(hs, Con{g, us}), Equal.cong(Fl.Step, P.Fs(), z => Cc.Frames(z), Fl.Step.next{Fl.State{c, e, us}}, Fl.Step.next{Fl.State{d, u, P.On(hs, Con{g, us})}}, h)))

def back.back(-X: Type, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +us: P.Fs(), +x: Fl.Val, +f: Fl.Frame, +ls: P.Fs(), +g: Fl.Frame, +q: {Fl.Step.next{Fl.State{c, e, us}} == Fl.Step.ret(bs, x, Con{f, P.On(ls, Con{g, us})}) : Fl.Step}, w: I.Took(bs, x, f)) -> X:
  match w:
    case Inl{+h}:
      next.not(X, Fl.State{c, e, us}, Fl.Step.wrong{}, {==}, Equal.trans(Fl.Step, Fl.Step.next{Fl.State{c, e, us}}, Fl.Step.ret(bs, x, Con{f, P.On(ls, Con{g, us})}), Fl.Step.wrong{}, q, lost.all(bs, x, f, P.On(ls, Con{g, us}), h)))
    case Inr{Tuple{+d, +h}}:
      low.not(X, c, e, us, d, Fl.Val.con{x, I.env(f)}, ls, g, Equal.trans(Fl.Step, Fl.Step.next{Fl.State{c, e, us}}, Fl.Step.ret(bs, x, Con{f, P.On(ls, Con{g, us})}), P.At(d, Fl.Val.con{x, I.env(f)}, ls, Con{g, us}), q, I.takes.all(bs, x, f, d, P.On(ls, Con{g, us}), h)))

def back.not(o: Ex.Out, -X: Type, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +us: P.Fs(), +f: Fl.Frame, +ls: P.Fs(), +g: Fl.Frame, +q: {Fl.Step.next{Fl.State{c, e, us}} == Ex.Out.step(bs, o, f, P.On(ls, Con{g, us})) : Fl.Step}) -> X:
  match o:
    case Ex.Out.on{+d, +u, +hs}:
      low.not(X, c, e, us, d, u, P.On(hs, Con{f, ls}), g, (%Equal.sym(P.Fs(), P.On(P.On(hs, Con{f, ls}), Con{g, us}), P.On(hs, Con{f, P.On(ls, Con{g, us})}), P.on.on(hs, Con{f, ls}, Con{g, us})) : {Fl.Step.next{Fl.State{c, e, us}} == Fl.Step.next{Fl.State{d, u, _}} : Fl.Step}; q))
    case Ex.Out.back{+x}:
      back.back(X, bs, c, e, us, x, f, ls, g, q, I.takes.or(bs, x, f))
    case Ex.Out.stuck{}:
      next.not(X, Fl.State{c, e, us}, Fl.Step.stuck{}, {==}, q)
    case Ex.Out.wrong{}:
      next.not(X, Fl.State{c, e, us}, Fl.Step.wrong{}, {==}, q)

def Next(+bs: P.Bls(), +g: Fl.Frame) -> Data:
  {Rf.is_next(Fl.Step.ret(bs, Fl.Val.opq{}, [g])) == True{} : Bool}

def back.took(-X: Type, +o: Ex.Out, +bs: P.Bls(), +y: Fl.Val, +f: Fl.Frame, +ls: P.Fs(), +g: Fl.Frame, +us: P.Fs(), +nx: Next(bs, g), +q: {Fl.Step.ret(bs, y, Con{g, us}) == Ex.Out.step(bs, o, f, P.On(ls, Con{g, us})) : Fl.Step}, w: I.Took(bs, y, g)) -> X:
  match w:
    case Inl{+h}:
      Empty.absurd(X, Wr.lost.not(g, bs, y, Fl.Val.opq{}, h, nx))
    case Inr{Tuple{+d, +h}}:
      back.not(o, X, bs, d, Fl.Val.con{y, I.env(g)}, us, f, ls, g, (%I.takes.all(bs, y, g, d, us, h) : {_ == Ex.Out.step(bs, o, f, P.On(ls, Con{g, us})) : Fl.Step}; q))

def landed(m: Ex.Out, +o: Ex.Out, +bs: P.Bls(), +f: Fl.Frame, +ls: P.Fs(), +g: Fl.Frame, +us: P.Fs(), +k: Fl.Frame, +ks: P.Fs(), +nx: Next(bs, g), +q: {Ex.Out.step(bs, m, g, us) == Ex.Out.step(bs, o, f, P.On(ls, Con{g, us})) : Fl.Step}, +e: Fin(bs, Ex.Out.step(bs, m, k, ks))) ->
  {Ex.Out.step(bs, m, k, ks) == Ex.Out.step(bs, o, f, P.On(ls, Con{k, ks})) : Fl.Step}:
  match m:
    case Ex.Out.on{+c, +u, +js}:
      on.same(o, bs, c, u, js, f, ls, g, us, k, ks, q)
    case Ex.Out.back{+y}:
      back.took({Fl.Step.ret(bs, y, Con{k, ks}) == Ex.Out.step(bs, o, f, P.On(ls, Con{k, ks})) : Fl.Step}, o, bs, y, f, ls, g, us, nx, q, I.takes.or(bs, y, g))
    case Ex.Out.stuck{}:
      fin.stuck({Fl.Step.stuck{} == Ex.Out.step(bs, o, f, P.On(ls, Con{k, ks})) : Fl.Step}, bs, e)
    case Ex.Out.wrong{}:
      fin.wrong({Fl.Step.wrong{} == Ex.Out.step(bs, o, f, P.On(ls, Con{k, ks})) : Fl.Step}, bs, e)

def above.done(i: Nat, -X: Type, -bs: P.Bls(), -v: Fl.Val, -fs: P.Fs(), a: Ss.Above(i, bs, Fl.Step.done{v}, fs)) -> X:
  match i:
    case 0n:
      Empty.absurd(X, a)
    case 1n+_:
      Empty.absurd(X, a)

# the state after n steps above the frames fs
def Stands(+bs: P.Bls(), +s: Fl.Step, +n: Nat, +fs: P.Fs()) -> Data:
  Hp.Ex(Fl.Code, d => Hp.Ex(Fl.Val, u => Hp.Ex(P.Fs(), hs => {Fl.State.run(n, bs, s) == P.At(d, u, hs, fs) : Fl.Step})))

def stands(n: Nat, +bs: P.Bls(), s: Fl.Step, +fs: P.Fs(), a: Ss.Above(n, bs, s, fs)) -> Stands(bs, s, n, fs):
  match n s:
    case 0n Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (+js, +q) = a
      (c, (e, (js, Equal.cong(P.Fs(), Fl.Step, z => Fl.Step.next{Fl.State{c, e, z}}, gs, P.On(js, fs), q))))
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +gs}}:
      (_, r) = a
      stands(m, bs, Fl.State.step(bs, Fl.State{c, e, gs}), fs, r)
    case +i Fl.Step.done{+v}:
      above.done(i, Stands(bs, Fl.Step.done{v}, i, fs), bs, v, fs, a)
    case +i Fl.Step.stuck{}:
      Lp.no.stuck(Stands(bs, Fl.Step.stuck{}, i, fs), i, bs, fs, a)
    case +i Fl.Step.wrong{}:
      Lp.no.wrong(Stands(bs, Fl.Step.wrong{}, i, fs), i, bs, fs, a)

# one step more
def run.next(+m: Nat, +bs: P.Bls(), +s: Fl.Step, +t: Fl.State, +e: {Fl.State.run(m, bs, s) == Fl.Step.next{t} : Fl.Step}) -> {Fl.State.run(1n+m, bs, s) == Fl.State.step(bs, t) : Fl.Step}:
  %K.add.comm(m, 1n) : {Fl.State.run(_, bs, s) == Fl.State.step(bs, t) : Fl.Step}
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(m, 1n), bs, s), Fl.State.run(1n, bs, Fl.State.run(m, bs, s)), Fl.State.step(bs, t), Rf.run.add(m, 1n, bs, s),
    (%Equal.sym(Fl.Step, Fl.State.run(m, bs, s), Fl.Step.next{t}, e) : {Fl.State.run(1n, bs, _) == Fl.State.step(bs, t) : Fl.Step}; C.run.zero(bs, Fl.State.step(bs, t))))

def Landed(+bs: P.Bls(), +o: Ex.Out, +f: Fl.Frame, +ls: P.Fs(), +k: Fl.Frame, +ks: P.Fs()) -> Data:
  Fin(bs, Ex.Out.step(bs, o, f, P.On(ls, Con{k, ks})))

def later(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +o: Ex.Out, +f: Fl.Frame, +ls: P.Fs(), +g: Fl.Frame, +us: P.Fs(), +k: Fl.Frame, +ks: P.Fs(), +nx: Next(bs, g), +h: Fin(bs, P.At(c, e, Nil{}, Con{k, ks})),
  +q: {Fl.State.run(1n+m, bs, P.At(c, e, Nil{}, Con{g, us})) == Ex.Out.step(bs, o, f, P.On(ls, Con{g, us})) : Fl.Step}, +a: Ss.Above(m, bs, P.At(c, e, Nil{}, Con{g, us}), Con{g, us}), st: Stands(bs, P.At(c, e, Nil{}, Con{g, us}), m, Con{g, us})) -> Landed(bs, o, f, ls, k, ks):
  (+d, (+u, (+hs, +r))) = st
  +x = Lp.Does(bs, d, u, hs)
  +r2 = {Lp.all(m, bs, Ex.Out.on{c, e, Nil{}}, d, u, hs, g, us, a, r, k, ks) : {Fl.State.run(m, bs, P.At(c, e, Nil{}, Con{k, ks})) == P.At(d, u, hs, Con{k, ks}) : Fl.Step}}
  +q1 = {Equal.trans(Fl.Step, Ex.Out.step(bs, x, g, us), Fl.State.step(bs, Fl.State{d, u, P.On(hs, Con{g, us})}), Ex.Out.step(bs, o, f, P.On(ls, Con{g, us})), Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{d, u, P.On(hs, Con{g, us})}), Ex.Out.step(bs, x, g, us), Lp.does(bs, d, u, hs, g, us)),
    (%run.next(m, bs, P.At(c, e, Nil{}, Con{g, us}), Fl.State{d, u, P.On(hs, Con{g, us})}, r) : {_ == Ex.Out.step(bs, o, f, P.On(ls, Con{g, us})) : Fl.Step}; q)) : {Ex.Out.step(bs, x, g, us) == Ex.Out.step(bs, o, f, P.On(ls, Con{g, us})) : Fl.Step}}
  +w = {fin.to(bs, P.At(c, e, Nil{}, Con{k, ks}), Ex.Out.step(bs, x, k, ks), h, (1n+m, Equal.trans(Fl.Step, Fl.State.run(1n+m, bs, P.At(c, e, Nil{}, Con{k, ks})), Fl.State.step(bs, Fl.State{d, u, P.On(hs, Con{k, ks})}), Ex.Out.step(bs, x, k, ks),
    run.next(m, bs, P.At(c, e, Nil{}, Con{k, ks}), Fl.State{d, u, P.On(hs, Con{k, ks})}, r2), Lp.does(bs, d, u, hs, k, ks)))) : Fin(bs, Ex.Out.step(bs, x, k, ks))}
  %landed(x, o, bs, f, ls, g, us, k, ks, nx, q1, w) : Fin(bs, _)
  w

def arrives(n: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +o: Ex.Out, +f: Fl.Frame, +ls: P.Fs(), +g: Fl.Frame, +us: P.Fs(), +k: Fl.Frame, +ks: P.Fs(), +nx: Next(bs, g), +h: Fin(bs, P.At(c, e, Nil{}, Con{k, ks})),
  +q: {Fl.State.run(n, bs, P.At(c, e, Nil{}, Con{g, us})) == Ex.Out.step(bs, o, f, P.On(ls, Con{g, us})) : Fl.Step}, +a: Ss.Above(Nat.sub(n, 1n), bs, P.At(c, e, Nil{}, Con{g, us}), Con{g, us})) -> Landed(bs, o, f, ls, k, ks):
  match n:
    case 0n:
      %landed(Ex.Out.on{c, e, Nil{}}, o, bs, f, ls, g, us, k, ks, nx, q, h) : Fin(bs, _)
      h
    case 1n+(+m):
      +b = {(%B.sub.zero(m) : Ss.Above(_, bs, P.At(c, e, Nil{}, Con{g, us}), Con{g, us}); a) : Ss.Above(m, bs, P.At(c, e, Nil{}, Con{g, us}), Con{g, us})}
      later(m, bs, c, e, o, f, ls, g, us, k, ks, nx, h, q, b, stands(m, bs, P.At(c, e, Nil{}, Con{g, us}), Con{g, us}, b))

def arrive(r: Nc.Beside, +bs: P.Bls(), +fs: P.Fs(), +t: Fl.Step, +o: Ex.Out, +f: Fl.Frame, +ls: P.Fs(), +k: Fl.Frame, +ks: P.Fs(), +nx: Next(bs, I.frame(r)), +h: Fin(bs, Nc.Beside.start(r, Nc.Beside.values(r), Con{k, ks})), +up: E.Up(bs, T.Beside.go(r, fs), t, Nc.Beside.frames(r, fs)),
  +q: {t == Ex.Out.step(bs, o, f, P.On(ls, Nc.Beside.frames(r, fs))) : Fl.Step}) -> Landed(bs, o, f, ls, k, ks):
  match r:
    case Nc.Beside{+c, +e, _, +g, _, +js}:
      (+n, (+u, +a)) = up
      arrives(n, bs, c, e, o, f, ls, g, P.On(js, fs), k, ks, nx, h, Equal.trans(Fl.Step, Fl.State.run(n, bs, P.At(c, e, Nil{}, Con{g, P.On(js, fs)})), t, Ex.Out.step(bs, o, f, P.On(ls, Con{g, P.On(js, fs)})), u, q), a)

# The frame of an offer that gets its value
# -----------------------------------------

# the call beside of o comes to a value of the turn on some frames, and its frame takes a value
def Got(+bs: P.Bls(), +o: T.Offer) -> Data:
  Hp.Ex(Fl.Frame, k => Hp.Ex(P.Fs(), ks => Gc.And(Fin(bs, Nc.Beside.start(T.Offer.beside(o), Nc.Beside.values(T.Offer.beside(o)), Con{k, ks})), Wr.Takes(bs, o))))

def hole.at(i: Nat, +x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, h: {Nc.Holes.has([0n], i) == False{} : Bool}) -> {Fl.Val.at(Fl.Val.con{x, vs}, i) == Fl.Val.at(Fl.Val.con{y, vs}, i) : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      K.ft({Some{x} == Some{y} : Maybe<&2, Fl.Val>}, h)
    case 1n+(+p):
      {==}

def alike.sym(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, h: Nc.Alike(hs, e, u)) -> Nc.Alike(hs, u, e):
  (n, f) = h
  (Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), n), +i => g => Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(e, i), Fl.Val.at(u, i), f(i, g)))

def takes.start(ok: Bool, +bs: P.Bls(), +c: Fl.Code, +vs: Fl.Val, +ws: Fl.Val, +fs: P.Fs(), h: Fin(bs, Fl.Step.start(ok, c, vs, fs))) -> {Rf.is_next(Fl.Step.start(ok, c, ws, Nil{})) == True{} : Bool}:
  match ok h:
    case True{} _:
      {==}
    case False{} +h0:
      fin.wrong({False{} == True{} : Bool}, bs, h0)

def takes.enter(b: Maybe<&2, Fl.Block>, +bs: P.Bls(), +vs: Fl.Val, +ws: Fl.Val, +fs: P.Fs(), +l: {Fl.Val.length(vs) == Fl.Val.length(ws) : Nat}, h: Fin(bs, Fl.Step.enter(b, Fl.Way.frame{}, vs, fs))) -> {Rf.is_next(Fl.Step.enter(b, Fl.Way.frame{}, ws, Nil{})) == True{} : Bool}:
  match b h:
    case Some{Fl.Block{_, +w, +n, +c}} +h0:
      %l : {Rf.is_next(Fl.Step.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, _), c, ws, Nil{})) == True{} : Bool}
      takes.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(vs)), bs, c, vs, ws, fs, h0)
    case None{} +h0:
      fin.wrong({False{} == True{} : Bool}, bs, h0)

def got.pop(+bs: P.Bls(), +f: Fl.Frame, +c: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +vs: Fl.Val, +g1: Nc.Holes(), +js: P.Fs(), +d: Fl.Code, +u: Fl.Val, +i: Nt.Fn, +ws: Fl.Val, +ks: P.Fs(), +free: Ac.Sees(c, hs), +cd: {c == d : Fl.Code}, +gi: {g == i : Nt.Fn}, +s: A.Same(hs, u, e),
  +n: {1n+Fl.Val.length(vs) == 1n+Fl.Val.length(ws) : Nat}, h: Pops(bs, P.At(d, u, Nil{}, Con{Fl.Frame{i, ws}, ks}), Fl.Frame{i, ws}, ks)) -> Got(bs, T.Offer{f, Nc.Beside{c, e, hs, Fl.Frame{g, vs}, g1, js}}):
  (+y, ((+m, +q), +w)) = h
  +k = {Fl.Frame{i, ws} : Fl.Frame}
  +to = {Cc.call.same(m, bs, c, u, e, hs, y, k, ks, free, s, (%Equal.sym(Fl.Code, c, d, cd) : {Fl.State.run(m, bs, Wa.St(_, u, Con{k, ks})) == Fl.Step.ret(bs, y, Con{k, ks}) : Fl.Step}; q)) : {Fl.State.run(m, bs, Wa.St(c, e, Con{k, ks})) == Fl.Step.ret(bs, y, Con{k, ks}) : Fl.Step}}
  (k, (ks, (fin.from(bs, Wa.St(c, e, Con{k, ks}), Fl.Step.ret(bs, y, Con{k, ks}), (m, to), w),
    (%Equal.sym(Nt.Fn, g, i, gi) : {Rf.is_next(Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{_, vs}])) == True{} : Bool}; takes.enter(Fl.Block.find(bs, i), bs, Fl.Val.con{y, ws}, Fl.Val.con{Fl.Val.opq{}, vs}, ks, Equal.sym(Nat, 1n+Fl.Val.length(vs), 1n+Fl.Val.length(ws), n), w)))))

# r is the call that the program makes, and b is that of the offer, with holes
def got.like(b: Nc.Beside, r: Nc.Beside, +bs: P.Bls(), +f: Fl.Frame, +gs: P.Fs(), +free: Cc.Free(b), l: Nc.Beside.is_like(b, r), +h: Fin(bs, Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, gs)))) -> Got(bs, T.Offer{f, b}):
  match b r:
    case Nc.Beside{+c, +e, +hs, Fl.Frame{+g, +vs}, +g1, +js} Nc.Beside{+d, +u, +hs2, Fl.Frame{+i, +ws}, +g2, +js2}:
      (+cd, (_, (+gi, (_, (s, (+n2, _)))))) = l
      got.pop(bs, f, c, e, hs, g, vs, g1, js, d, u, i, ws, P.On(js2, gs), free, cd, gi, A.same.of(hs, u, e, alike.sym(hs, e, u, s)), n2, pop.on(bs, d, u, Nil{}, Fl.Frame{i, ws}, P.On(js2, gs), h))

def got.ends(-I: Type, +k: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, w: I & (@+ws: Fl.Val -> @+x: Fl.Val -> Nc.Alike([0n], Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}) -> Cc.Ends(k, bs, [0n], b, f, ws, x))) -> Cc.Ends(k, bs, [0n], b, f, vs, x):
  (_, g) = w
  g(vs, x, ({==}, +i => h => hole.at(i, Fl.Val.opq{}, x, vs, h)))

def got.needed(+bs: P.Bls(), +f: Fl.Frame, +b: Nc.Beside, +r: Nc.Beside, +x: Fl.Val, +gs: P.Fs(), +free: Cc.Free(b), l: Nc.Beside.is_like(b, r), +h: Fin(bs, Fl.Step.ret(bs, x, Con{f, gs})), w: Fo.Needed(bs, f, x, b, r, gs)) -> Got(bs, T.Offer{f, b}):
  (s, _) = w
  got.like(b, r, bs, f, gs, free, l, fin.to(bs, Fl.Step.ret(bs, x, Con{f, gs}), Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, gs)), h, ev.of(bs, Fl.Step.ret(bs, x, Con{f, gs}), Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, gs)), s)))

def got.or(+k: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +gs: P.Fs(), +free: Cc.Free(b), +h: Fin(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, gs})), o: Cc.Ends(k, bs, [0n], b, f, vs, x)) -> Got(bs, T.Offer{Fl.Frame{f, vs}, b}):
  match o:
    case Inl{Tuple{_, w}}:
      fin.wrong(Got(bs, T.Offer{Fl.Frame{f, vs}, b}), bs, fin.to(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, gs}), Fl.Step.wrong{}, h, ev.of(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, gs}), Fl.Step.wrong{}, w(gs))))
    case Inr{Tuple{+r, Tuple{_, Tuple{l, w}}}}:
      got.needed(bs, Fl.Frame{f, vs}, b, r, x, gs, free, l, h, w(gs))

# LEMMA: the frame of an offer gets x, and the turn ends with a value. Then the call beside of the offer gives a value too
def got(o: T.Offer, +bs: P.Bls(), +x: Fl.Val, +gs: P.Fs(), +fine: G.Fine(bs, o), +h: Fin(bs, Fl.Step.ret(bs, x, Con{T.Offer.frame(o), gs}))) -> Got(bs, o):
  match o:
    case T.Offer{Fl.Frame{+f, +vs}, +b}:
      (+k, +found) = fine
      got.or(k, bs, f, vs, b, x, gs, Cc.find.free(k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, Nil{}}), [0n], b, found), h, got.ends(Nc.Beside.is_one(bs, b), k, bs, f, vs, b, x, Cc.found.needs(bs, k, [0n], f, vs, Fl.Val.opq{}, b, found)))

# Each offer of the program
# -------------------------

def got.popped(+bs: P.Bls(), +o: T.Offer, +t: Fl.Step, +gs: P.Fs(), +fine: G.Fine(bs, o), h: Pops(bs, t, T.Offer.frame(o), gs)) -> Got(bs, o):
  (+x, (_, +e)) = h
  got(o, bs, x, gs, fine, e)

# the frame of o waits at a point of the program
def got.first(+bs: P.Bls(), +s: Fl.Step, +o: T.Offer, +t: Fl.Step, +gs: P.Fs(), +fine: G.Fine(bs, o), +e: Fin(bs, t), h: Has(bs, t, T.Offer.frame(o), gs)) -> Got(bs, o):
  (+m, +q) = h
  got.popped(bs, o, Ex.Out.step(bs, m, T.Offer.frame(o), gs), gs, fine, pop(m, bs, T.Offer.frame(o), gs, (%q : Fin(bs, _); e)))

# or in the call beside of u
def got.inner(+bs: P.Bls(), +u: T.Offer, +fs: P.Fs(), +o: T.Offer, +t: Fl.Step, +gs: P.Fs(), +ls: P.Fs(), +fine: G.Fine(bs, o), +eg: {gs == P.On(ls, Nc.Beside.frames(T.Offer.beside(u), fs)) : P.Fs()},
  +up: E.Up(bs, T.Beside.go(T.Offer.beside(u), fs), t, Nc.Beside.frames(T.Offer.beside(u), fs)), +g: Got(bs, u), h: Has(bs, t, T.Offer.frame(o), gs)) -> Got(bs, o):
  (+k, (+ks, (+e, +nx))) = g
  (+m, +q) = h
  got.popped(bs, o, Ex.Out.step(bs, m, T.Offer.frame(o), P.On(ls, Con{k, ks})), P.On(ls, Con{k, ks}), fine, pop(m, bs, T.Offer.frame(o), P.On(ls, Con{k, ks}),
    arrive(T.Offer.beside(u), bs, fs, t, m, T.Offer.frame(o), ls, k, ks, nx, e, up, (%eg : {t == Ex.Out.step(bs, m, T.Offer.frame(o), _) : Fl.Step}; q))))

def real(k: Nat, +bs: P.Bls(), +s: Fl.Step, +o: T.Offer, +e: Fin(bs, s), h: Of.Is.real(k, bs, s, o)) -> Got(bs, o):
  match k:
    case 0n:
      (f, (+p, (+gs, (c, ((+js, +q), _))))) = h
      got.first(bs, s, o, T.Point.step(bs, p), gs, G.fine.of(bs, o, f), fin.to(bs, s, T.Point.step(bs, p), e, ev.of(bs, s, T.Point.step(bs, p), c)), has(p, bs, js, T.Offer.frame(o), gs, q))
    case 1n+(+m):
      (f, (+u, (+fs, (r, (+p, (+gs, (c, ((+js, +q), (+ls, +eg))))))))) = h
      got.inner(bs, u, fs, o, T.Point.step(bs, p), gs, ls, G.fine.of(bs, o, f), eg, E.up.of(bs, T.Beside.go(T.Offer.beside(u), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(u), fs), c), real(m, bs, s, u, e, r), has(p, bs, js, T.Offer.frame(o), gs, q))

def real.of(+bs: P.Bls(), +s: Fl.Step, +o: T.Offer, +e: Fin(bs, s), h: Of.Real(bs, s, o)) -> Got(bs, o):
  (+k, r) = h
  real(k, bs, s, o, e, r)

# The law
# -------

def beside.not(+bs: P.Bls(), +o: T.Offer, g: Got(bs, o), w: Fo.Beside.is_wrong(bs, T.Offer.beside(o))) -> Empty:
  (+k, (+ks, (+e, _))) = g
  +t = Nc.Beside.start(T.Offer.beside(o), Nc.Beside.values(T.Offer.beside(o)), Con{k, ks})
  fin.wrong(Empty, bs, fin.to(bs, t, Fl.Step.wrong{}, e, ev.of(bs, t, Fl.Step.wrong{}, w(k, ks))))

def beside.takes(+bs: P.Bls(), +o: T.Offer, g: Got(bs, o)) -> Wr.Takes(bs, o):
  (_, (_, (_, +t))) = g
  t

# LEMMA: a program whose turn ends with a value is right
def ends.right() -> Ends.right():
  +bs => +s => +n => +v => +e => (+m => +q => fin.wrong(Empty, bs, fin.to(bs, s, Fl.Step.wrong{}, (v, (n, e)), (m, q))),
    (+o => r => w => beside.not(bs, o, real.of(bs, s, o, (v, (n, e)), r), w), +o => r => beside.takes(bs, o, real.of(bs, s, o, (v, (n, e)), r))))
