# A call that goes over into another one, with no step of Flow
# ============================================================
#
# Rt.eval, Rt.apply and Rt.call do this (Goes.over of sim_then.bend). The call d does the same as c. It gives a value to the frames of c, or it has these frames, or one more: that of
# Rt.apply for the other arguments. So nothing changes for the entries of the task, and for the frames of Held only this one is new. The jump itself is in lanes_jump_proof.bend.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Code/impl.bend as Cd
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Flow/spec.bend as Fs
import ./lanes_state.bend as T
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_blank.bend as Bl
import ./lanes_tasks_steps.bend as G
import ./lanes_offer_real.bend as Of
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_fine.bend as Fi

# The call d
# ----------

def Rest(+t: Bool, +v: Fl.Val) -> Fl.Frame:
  Fl.Frame{Fl.Rt.apply(t), v}

# d after a call on the frames gs
def Fits(+gs: P.Fs(), +d: Ss.Call) -> Data:
  Gc.Alt(Hp.Ex(Fl.Val, v => {d == Ss.Give.call(v, gs) : Ss.Call}), Gc.Alt({T.Call.frames(d) == gs : P.Fs()}, Hp.Ex(Bool, t => Hp.Ex(Fl.Val, v => {T.Call.frames(d) == Con{Rest(t, v), gs} : P.Fs()}))))

def Shape(+gs: P.Fs(), m: Th.Then) -> Data:
  match m:
    case Th.Then.pass{+d}:
      Fits(gs, d)
    case Th.Then.eval{_, _}:
      Unit
    case Th.Then.none{}:
      Unit

def rest(xs: Fl.Val, +t: Bool, +q: List<&2, Word(8n)>, +f: Fl.Val, +x: Fl.Val, +fs: P.Fs()) -> Fits(fs, Ss.Call.call{t, q, f, x, Fl.Step.apply.rest(t, xs, fs)}):
  match xs:
    case Fl.Val.nil{}:
      Inr{Inl{{==}}}
    case Fl.Val.lab{+z0}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.lab{z0}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.rfl{}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.rfl{}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.opq{}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.opq{}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.tup{+z0, +z1, +z2}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.tup{z0, z1, z2}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.ctor{+z0, +z1}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.ctor{z0, z1}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.nat{+z0}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.nat{z0}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.u32{+z0}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.u32{z0}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.word{+z0, +z1}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.word{z0, z1}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.odd{+z0}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.odd{z0}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.fun{+z0, +z1}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.fun{z0, z1}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.exp{+z0, +z1}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.exp{z0, z1}, Fl.Val.nil{}}, {==}))}}
    case Fl.Val.con{+z0, +z1}:
      Inr{Inr{(t, (Fl.Val.con{Fl.Val.con{z0, z1}, Fl.Val.nil{}}, {==}))}}

def lab(y: Fl.Val, +t: Bool, +f: Fl.Val, +q: List<&2, Word(8n)>, +fs: P.Fs()) -> Shape(fs, Th.List.then(t, f, Fl.Val.con{Fl.Val.lab{q}, y}, fs)):
  match y:
    case Fl.Val.con{+x, +xs}:
      rest(xs, t, q, f, x, fs)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}

def con(a: Fl.Val, +t: Bool, +f: Fl.Val, +y: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.List.then(t, f, Fl.Val.con{a, y}, fs)):
  match a:
    case Fl.Val.lab{+q}:
      lab(y, t, f, q, fs)
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def list(xs: Fl.Val, +t: Bool, +f: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.List.then(t, f, xs, fs)):
  match xs:
    case Fl.Val.nil{}:
      Inl{(f, {==})}
    case Fl.Val.con{+a, +y}:
      con(a, t, f, y, fs)
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}

def pair(dead: Bool, +q: Bk.Quan, +a: Fl.Val, +b: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.Pair.then(dead, q, a, b, fs)):
  match dead:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def two(t: Maybe<&2, Fl.Two>, +v: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.Two.then(t, v, fs)):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      pair(Cd.Quan.is_dead(q), q, a, b, fs)
    case None{}:
      Inl{(v, {==})}

def not(v: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.Not.then(v, fs)):
  match v:
    case Fl.Val.exp{_, _}:
      Inr{Inl{{==}}}
    case Fl.Val.lab{+z0}:
      two(Fl.Val.two(Fl.Val.lab{z0}), Fl.Val.lab{z0}, fs)
    case Fl.Val.rfl{}:
      two(Fl.Val.two(Fl.Val.rfl{}), Fl.Val.rfl{}, fs)
    case Fl.Val.opq{}:
      two(Fl.Val.two(Fl.Val.opq{}), Fl.Val.opq{}, fs)
    case Fl.Val.tup{+z0, +z1, +z2}:
      two(Fl.Val.two(Fl.Val.tup{z0, z1, z2}), Fl.Val.tup{z0, z1, z2}, fs)
    case Fl.Val.ctor{+z0, +z1}:
      two(Fl.Val.two(Fl.Val.ctor{z0, z1}), Fl.Val.ctor{z0, z1}, fs)
    case Fl.Val.nat{+z0}:
      two(Fl.Val.two(Fl.Val.nat{z0}), Fl.Val.nat{z0}, fs)
    case Fl.Val.u32{+z0}:
      two(Fl.Val.two(Fl.Val.u32{z0}), Fl.Val.u32{z0}, fs)
    case Fl.Val.word{+z0, +z1}:
      two(Fl.Val.two(Fl.Val.word{z0, z1}), Fl.Val.word{z0, z1}, fs)
    case Fl.Val.odd{+z0}:
      two(Fl.Val.two(Fl.Val.odd{z0}), Fl.Val.odd{z0}, fs)
    case Fl.Val.fun{+z0, +z1}:
      two(Fl.Val.two(Fl.Val.fun{z0, z1}), Fl.Val.fun{z0, z1}, fs)
    case Fl.Val.nil{}:
      two(Fl.Val.two(Fl.Val.nil{}), Fl.Val.nil{}, fs)
    case Fl.Val.con{+z0, +z1}:
      two(Fl.Val.two(Fl.Val.con{z0, z1}), Fl.Val.con{z0, z1}, fs)

def eval(data: Bool, +v: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.Eval.then(data, v, fs)):
  match data:
    case True{}:
      Inl{(v, {==})}
    case False{}:
      not(v, fs)

def app(f: Fl.Val, +d: Bool, +x: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.App.then(d, f, x, fs)):
  match f:
    case Fl.Val.fun{_, _}:
      Inr{Inl{{==}}}
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def call(dead: Bool, t: Bool, +f: Fl.Val, +x: Fl.Val, +fs: P.Fs()) -> Shape(fs, Th.Apply.then(dead, t, f, x, fs)):
  match dead t:
    case True{} True{}:
      app(f, True{}, x, fs)
    case True{} False{}:
      app(f, True{}, x, fs)
    case False{} False{}:
      app(f, False{}, x, fs)
    case False{} True{}:
      Unit{}

def then(c: Ss.Call) -> Shape(T.Call.frames(c), Th.Call.then(c)):
  match c:
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.block{_, _, _, _}:
      Unit{}
    case Ss.Call.eval{+v, +fs}:
      eval(Fl.Val.is_data(v), v, fs)
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      list(xs, t, f, fs)
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      call(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, f, x, fs)

def pair.val(+c: Ss.Call, +d: Ss.Call, +fs: P.Fs(), +v: Fl.Val, +w: Fl.Val, +a: {c == Ss.Call.eval{v, fs} : Ss.Call}, +b: {d == Ss.Call.eval{w, fs} : Ss.Call}) -> Fits(T.Call.frames(c), d):
  %Equal.sym(Ss.Call, c, Ss.Call.eval{v, fs}, a) : Fits(T.Call.frames(_), d)
  %Equal.sym(Ss.Call, d, Ss.Call.eval{w, fs}, b) : Fits(fs, _)
  Inr{Inl{{==}}}

# FACT
def fits(+c: Ss.Call, +d: Ss.Call, h: Th.Goes.over(c, d)) -> Fits(T.Call.frames(c), d):
  match h:
    case Inl{+e}:
      (%e : Shape(T.Call.frames(c), _); then(c))
    case Inr{Tuple{+k, Tuple{+vs, Tuple{+fs, Tuple{+a, Tuple{+b, _}}}}}}:
      pair.val(c, d, fs, Fl.Val.ctor{k, vs}, Th.Pair.val(k, vs), a, b)

# FACT: c gives no value itself
def Gives(c: Ss.Call, m: Th.Then) -> Data:
  match m:
    case Th.Then.pass{_}:
      {J.Call.gives(c) == False{} : Bool}
    case Th.Then.eval{_, _}:
      Unit
    case Th.Then.none{}:
      Unit

def gives.any(m: Th.Then, +c: Ss.Call, +e: {J.Call.gives(c) == False{} : Bool}) -> Gives(c, m):
  match m:
    case Th.Then.pass{_}:
      e
    case Th.Then.eval{_, _}:
      Unit{}
    case Th.Then.none{}:
      Unit{}

def gives.then(c: Ss.Call) -> Gives(c, Th.Call.then(c)):
  match c:
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.block{_, _, _, _}:
      Unit{}
    case Ss.Call.eval{+v, +fs}:
      gives.any(Th.Call.then(Ss.Call.eval{v, fs}), Ss.Call.eval{v, fs}, {==})
    case Ss.Call.apply{+t, +f, +xs, +fs}:
      gives.any(Th.Call.then(Ss.Call.apply{t, f, xs, fs}), Ss.Call.apply{t, f, xs, fs}, {==})
    case Ss.Call.call{+t, +q, +f, +x, +fs}:
      gives.any(Th.Call.then(Ss.Call.call{t, q, f, x, fs}), Ss.Call.call{t, q, f, x, fs}, {==})

def gives(+c: Ss.Call, +d: Ss.Call, h: Th.Goes.over(c, d)) -> {J.Call.gives(c) == False{} : Bool}:
  match h:
    case Inl{+e}:
      (%e : Gives(c, _); gives.then(c))
    case Inr{Tuple{+k, Tuple{+vs, Tuple{+fs, Tuple{+a, _}}}}}:
      %Equal.sym(Ss.Call, c, Ss.Call.eval{Fl.Val.ctor{k, vs}, fs}, a) : {J.Call.gives(_) == False{} : Bool}
      {==}

# The task at d. The frames of c are among those of d
# ---------------------------------------------------

def on(+c: Ss.Call, +d: Ss.Call, +gs: P.Fs(), +b: P.Over(T.Call.frames(d), T.Call.frames(c)), o: T.On(T.Call.frames(c), gs)) -> T.On(T.Call.frames(d), gs):
  B.over.on(T.Call.frames(d), gs, E.over.trans(T.Call.frames(d), T.Call.frames(c), gs, b, B.on.over(T.Call.frames(c), gs, o)))

def entry(e: T.Entry, +bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +d: Ss.Call, +a: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, +b: P.Over(T.Call.frames(d), T.Call.frames(c)), h: T.Entry.fine(bs, s, T.Point.call{c}, e)) -> T.Entry.fine(bs, s, T.Point.call{d}, e):
  match e:
    case T.Entry{+i, +o, T.Phase.self{+r}, +fs}:
      (x, (y, (z, (v, w)))) = h
      (x, (y, (z, ((%a : T.Comes.above(bs, T.Beside.go(r, fs), _, Nc.Beside.frames(r, fs)); v), on(c, d, Nc.Beside.frames(r, fs), b, w)))))
    case T.Entry{+i, +o, T.Phase.open{}, +fs}:
      (x, w) = h
      (x, on(c, d, Con{T.Offer.frame(o), fs}, b, w))
    case T.Entry{+i, +o, T.Phase.given{}, +fs}:
      (x, w) = h
      (x, on(c, d, Con{T.Offer.frame(o), fs}, b, w))
    case T.Entry.closed{+f, +fs}:
      on(c, d, Con{f, fs}, b, h)

def entries(es: J.Entries(), +n: Nat, +bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +d: Ss.Call, +a: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, +b: P.Over(T.Call.frames(d), T.Call.frames(c)), h: T.Entries.fine(es, bs, s, T.Point.call{c}, n)) -> T.Entries.fine(es, bs, s, T.Point.call{d}, n):
  match es:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (l, (e, r)) = h
      (l, (entry(x, bs, s, c, d, a, b, e), entries(rest, T.Entry.depth(x), bs, s, c, d, a, b, r)))

def comes.if(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, +d: Ss.Call, +a: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, +b: P.Over(T.Call.frames(d), T.Call.frames(c)), +n: {J.Call.gives(c) == False{} : Bool}, f: T.Offer.comes(bs, o),
  h: Either<{T.Point.call{c} == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Call.frames(c), Nc.Beside.frames(T.Offer.beside(o), fs))>) -> G.OwnIn(bs, o, fs, T.Point.call{d}):
  match h:
    case Inl{+e}:
      K.ft(G.OwnIn(bs, o, fs, T.Point.call{d}), (%Fi.enter.gives(o, fs) : {_ == False{} : Bool}; %Fi.call.eq(c, T.Offer.enter(o, fs), e) : {J.Call.gives(_) == False{} : Bool}; n))
    case Inr{Tuple{x, y}}:
      (f, Inr{((%a : T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), _, Nc.Beside.frames(T.Offer.beside(o), fs)); x), on(c, d, Nc.Beside.frames(T.Offer.beside(o), fs), b, y))})

def comes.some(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, +d: Ss.Call, +a: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, +b: P.Over(T.Call.frames(d), T.Call.frames(c)), +n: {J.Call.gives(c) == False{} : Bool}, h: G.OwnIn(bs, o, fs, T.Point.call{c})) -> G.OwnIn(bs, o, fs, T.Point.call{d}):
  (f, e) = h
  comes.if(bs, o, fs, c, d, a, b, n, f, e)

def comes(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +d: Ss.Call, +a: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, +b: P.Over(T.Call.frames(d), T.Call.frames(c)), +n: {J.Call.gives(c) == False{} : Bool}, h: T.Task.comes(bs, s, own, T.Point.call{c})) -> T.Task.comes(bs, s, own, T.Point.call{d}):
  match own:
    case None{}:
      %a : T.Comes(bs, s, _)
      h
    case Some{T.Own{_, +o, +fs}}:
      Inr{comes.some(bs, o, fs, c, d, a, b, n, Bl.works(bs, o, fs, T.Point.call{c}, +z => Fi.gives.bare(bs, o, fs, c, n, z), h))}

# FACT: the task is as fine at d
def fine(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(), k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}), +a: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step},
  +b: P.Over(T.Call.frames(d), T.Call.frames(c)), +n: {J.Call.gives(c) == False{} : Bool}, g: T.Call.suits(bs, d)) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}):
  (x, (_, e)) = k
  (comes(own, bs, s, c, d, a, b, n, x), (g, entries(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), c, d, a, b, e)))

# FACT: and each of its frames waits where a block ends, or only calls
def calls(t: Bool, +v: Fl.Val, +bs: P.Bls(), h: J.Rt.there(bs)) -> Of.Frame.calls(bs, Rest(t, v)):
  match t:
    case True{}:
      (_, +e) = h
      (True{}, e)
    case False{}:
      (+e, _) = h
      (False{}, e)

# the frames of d with what is said of them, when d gives no value
def Kept(+own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +d: Ss.Call) -> Data:
  Gc.And(P.Over(T.Call.frames(d), T.Call.frames(c)), Of.Held(T.Call.frames(d), own, bs, s))

def kept(+own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, +d: Ss.Call, +r: J.Rt.there(bs), +h: Of.Held(T.Call.frames(c), own, bs, s), f: Gc.Alt({T.Call.frames(d) == T.Call.frames(c) : P.Fs()}, Hp.Ex(Bool, t => Hp.Ex(Fl.Val, v => {T.Call.frames(d) == Con{Rest(t, v), T.Call.frames(c)} : P.Fs()})))) -> Kept(own, bs, s, c, d):
  match f:
    case Inl{+e}:
      ((Nil{}, e), (%Equal.sym(P.Fs(), T.Call.frames(d), T.Call.frames(c), e) : Of.Held(_, own, bs, s); h))
    case Inr{Tuple{+t, Tuple{+v, +e}}}:
      (([Rest(t, v)], e), (%Equal.sym(P.Fs(), T.Call.frames(d), Con{Rest(t, v), T.Call.frames(c)}, e) : Of.Held(_, own, bs, s); (Inr{Inl{calls(t, v, bs, r)}}, h)))

# FACT: the blocks of a compiled program are there
def there(+st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> J.Rt.there(Fs.Prog.blocks(Fs.Prog{st, ps})):
  ({==}, {==})
