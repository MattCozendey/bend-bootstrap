# A helper in a quiet frame is wrong or stuck only when the owner is
# ==================================================================
#
# Quiet.choice (lanes_quiet_choice.bend) goes from the owner to the helper. Here it goes the other way. x is any value that comes to the frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_tasks_ways.bend as W
import ./lanes_tasks_above.bend as B
import ./lanes_quiet.bend as S
import ./lanes_quiet_proof.bend as Qp
import ./lanes_sizes.bend as Z
import ./lanes_quiet_choice.bend as Qc

def Step.is_bad(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.wrong{}:
      True{}
    case Fl.Step.stuck{}:
      True{}
    case Fl.Step.next{_}:
      False{}
    case Fl.Step.done{_}:
      False{}

# from s on, Flow comes to a wrong or a stuck step after some steps
def Bad(+bs: P.Bls(), +s: Fl.Step) -> Data:
  Hp.Ex(Nat, i => A.T(Step.is_bad(Fl.State.run(i, bs, s))))

# STATEMENT: the frame f with the values vs, whose block a is quiet and comes to no call beside. After j steps in this block the helper is at v, whose next step is
# wrong or stuck. v does not evaluate the hole: there the helper gives up
def Quiet.only() -> Type:
  @+bs: P.Bls() -> @+f: Nt.Fn -> @+vs: Fl.Val -> @+a: Fl.Block -> {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>} -> A.T(Fk.Block.is_quiet(a)) ->
    {Nc.Frame.beside(Z.Block.size(a), bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}) == None{} : W.MB()} -> @+x: Fl.Val -> @+js: P.Fs() -> @+j: Nat -> @+v: Fl.State -> Fg.Goes(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v) ->
      A.F(S.Code.is_eval(W.Code.of(v))) -> A.T(Step.is_bad(Fl.State.step(bs, v))) -> Bad(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}))

# How far the owner comes in its block
# ------------------------------------

# after j steps it is at t; or it is at the end of the block before that, with k steps to go; or it is bad; or it has given a value
def Far(+j: Nat, +bs: P.Bls(), +s: Fl.Step) -> Data:
  Gc.Alt(Hp.Ex(Fl.State, t => Fg.Goes(j, bs, s, t)), Gc.Alt(Hp.Ex(Nat, i => Hp.Ex(Nat, k => Hp.Ex(Fl.State, t => Gc.And({j == Nat.add(i, 1n+k) : Nat}, Gc.And(Fg.Goes(i, bs, s, t), A.T(Ex.Leaver(W.Code.of(t)))))))),
    Gc.Alt(Bad(bs, s), Hp.Ex(Fl.Val, y => {s == Fl.Step.done{y} : Fl.Step}))))

def Is.done(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.done{_}:
      True{}
    case Fl.Step.next{_}:
      False{}
    case Fl.Step.stuck{}:
      False{}
    case Fl.Step.wrong{}:
      False{}

def act.not(o: Ac.Act, +e: Fl.Val, +js: P.Fs()) -> A.F(Is.done(Ac.Act.step(o, e, js))):
  match o:
    case Ac.Act.stay{_}:
      {==}
    case Ac.Act.bind{_, _}:
      {==}
    case Ac.Act.stuck{}:
      {==}
    case Ac.Act.wrong{}:
      {==}

def push.not(m: A.MV(), +g: Nt.Fn, +d: Fl.Code, +e: Fl.Val, +js: P.Fs()) -> A.F(Is.done(Fl.Step.with(m, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, js}}}))):
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def way.not(+c: Fl.Code, w: P.Way(c), +bs: P.Bls(), +e: Fl.Val, +js: P.Fs(), +l: A.F(Ex.Leaver(c))) -> A.F(Is.done(Fl.State.step(bs, Fl.State{c, e, js}))):
  match w:
    case Inl{Tuple{+n, _}}:
      %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, js}), Ac.Act.step(Fg.Which(bs, c, e, n), e, js), Fg.which.step(bs, c, e, n, Fg.Which(bs, c, e, n), {==}, js)) : A.F(Is.done(_))
      act.not(Fg.Which(bs, c, e, n), e, js)
    case Inr{Inl{t}}:
      K.ft(A.F(Is.done(Fl.State.step(bs, Fl.State{c, e, js}))), Equal.trans(Bool, True{}, Ex.Leaver(c), False{}, Equal.sym(Bool, Ex.Leaver(c), True{}, t), l))
    case Inr{Inr{Tuple{+g, Tuple{+as, Tuple{+d, +q}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.push{g, as, d}, q) : A.F(Is.done(Fl.State.step(bs, Fl.State{_, e, js})))
      push.not(Fl.Atom.vals(e, as), g, d, e, js)

def done.not(-G: Type, +s: Fl.Step, +y: Fl.Val, n: A.F(Is.done(s)), h: {s == Fl.Step.done{y} : Fl.Step}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Is.done(s), True{}, Equal.sym(Bool, Is.done(s), False{}, n), Equal.cong(Fl.Step, Bool, z => Is.done(z), s, Fl.Step.done{y}, h)))

# a step inside of a block gives no value
def not.done(-G: Type, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +y: Fl.Val, l: A.F(Ex.Leaver(c)), h: {Fl.State.step(bs, Fl.State{c, e, js}) == Fl.Step.done{y} : Fl.Step}) -> G:
  done.not(G, Fl.State.step(bs, Fl.State{c, e, js}), y, way.not(c, P.way(c), bs, e, js, l), h)

def far.up(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +l: A.F(Ex.Leaver(c)), h: Far(m, bs, Fl.State.step(bs, Fl.State{c, e, js}))) -> Far(1n+m, bs, Wa.St(c, e, js)):
  match h:
    case Inl{Tuple{+t, +g}}:
      Inl{(t, W.goes.up(m, bs, c, e, js, t, Fl.State.step(bs, Fl.State{c, e, js}), l, {==}, g))}
    case Inr{Inl{Tuple{+i, Tuple{+k, Tuple{+t, Tuple{+q, Tuple{+g, +z}}}}}}}:
      Inr{Inl{(1n+i, (k, (t, (Equal.cong(Nat, Nat, w => 1n+w, m, Nat.add(i, 1n+k), q), (W.goes.up(i, bs, c, e, js, t, Fl.State.step(bs, Fl.State{c, e, js}), l, {==}, g), z)))))}}
    case Inr{Inr{Inl{Tuple{+i, +b}}}}:
      Inr{Inr{Inl{(1n+i, b)}}}
    case Inr{Inr{Inr{Tuple{+y, +q}}}}:
      not.done(Far(1n+m, bs, Wa.St(c, e, js)), bs, c, e, js, y, l, q)

def far.if(b: Bool, +m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +l: {Ex.Leaver(c) == b : Bool}, h: Far(m, bs, Fl.State.step(bs, Fl.State{c, e, js}))) -> Far(1n+m, bs, Wa.St(c, e, js)):
  match b:
    case True{}:
      Inr{Inl{(0n, (m, (Fl.State{c, e, js}, ({==}, ({==}, l)))))}}
    case False{}:
      far.up(m, bs, c, e, js, l, h)

def far(j: Nat, +bs: P.Bls(), s: Fl.Step) -> Far(j, bs, s):
  match j s:
    case 0n Fl.Step.next{+t}:
      Inl{(t, {==})}
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      far.if(Ex.Leaver(c), m, bs, c, e, js, {==}, far(m, bs, Fl.State.step(bs, Fl.State{c, e, js})))
    case +k Fl.Step.stuck{}:
      Inr{Inr{Inl{(0n, {==})}}}
    case +k Fl.Step.wrong{}:
      Inr{Inr{Inl{(0n, {==})}}}
    case +k Fl.Step.done{+y}:
      Inr{Inr{Inr{(y, {==})}}}

# Nothing comes after the end of the block
# ----------------------------------------

def past.if(b: Bool, -G: Type, +i: Nat, +k: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +t: Fl.State, +v: Fl.State, +l: {Ex.Leaver(c) == b : Bool}, g: Fg.Goes(1n+i, bs, Wa.St(c, e, js), t), h: Fg.Goes(1n+Nat.add(i, 1n+k), bs, Wa.St(c, e, js), v),
  f: Fg.Goes(i, bs, Fl.State.step(bs, Fl.State{c, e, js}), t) -> Fg.Goes(Nat.add(i, 1n+k), bs, Fl.State.step(bs, Fl.State{c, e, js}), v) -> G) -> G:
  match b:
    case True{}:
      Fg.goes.out(G, i, bs, c, e, js, t, l, g)
    case False{}:
      f(Fg.goes.step(i, bs, c, e, js, t, Fl.State.step(bs, Fl.State{c, e, js}), l, {==}, g), Fg.goes.step(Nat.add(i, 1n+k), bs, c, e, js, v, Fl.State.step(bs, Fl.State{c, e, js}), l, {==}, h))

def past(i: Nat, s: Fl.Step, -G: Type, +k: Nat, +bs: P.Bls(), +t: Fl.State, +v: Fl.State, +z: A.T(Ex.Leaver(W.Code.of(t))), g: Fg.Goes(i, bs, s, t), h: Fg.Goes(Nat.add(i, 1n+k), bs, s, v)) -> G:
  match i s:
    case 0n Fl.Step.next{Fl.State{+c, +e, +js}}:
      Fg.goes.out(G, k, bs, c, e, js, v, (%Equal.sym(Fl.State, Fl.State{c, e, js}, t, K.some.inj(Fl.State, Fl.State{c, e, js}, t, g)) : A.T(Ex.Leaver(W.Code.of(_))); z), h)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      past.if(Ex.Leaver(c), G, m, k, bs, c, e, js, t, v, {==}, g, h, a => b => past(m, Fl.State.step(bs, Fl.State{c, e, js}), G, k, bs, t, v, z, a, b))
    case +n Fl.Step.done{+y}:
      W.no.goes(G, n, bs, y, t, g)
    case +n Fl.Step.stuck{}:
      Fg.goes.stuck(G, n, bs, t, g)
    case +n Fl.Step.wrong{}:
      Fg.goes.not(G, n, bs, t, g)

# The owner is bad too
# --------------------

def good.bad(s: Fl.Step, r: Fl.Step, h: A.T(S.Step.is_as_good(s, r)), b: A.T(Step.is_bad(s))) -> A.T(Step.is_bad(r)):
  match s r:
    case Fl.Step.wrong{} Fl.Step.wrong{}:
      {==}
    case Fl.Step.wrong{} Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{} Fl.Step.next{_}:
      h
    case Fl.Step.wrong{} Fl.Step.done{_}:
      h
    case Fl.Step.stuck{} Fl.Step.wrong{}:
      {==}
    case Fl.Step.stuck{} Fl.Step.stuck{}:
      {==}
    case Fl.Step.stuck{} Fl.Step.next{_}:
      h
    case Fl.Step.stuck{} Fl.Step.done{_}:
      h
    case Fl.Step.next{_} +q:
      K.ff(A.T(Step.is_bad(q)), b)
    case Fl.Step.done{_} +q:
      K.ff(A.T(Step.is_bad(q)), b)

def same.end(+j: Nat, +bs: P.Bls(), +s: Fl.Step, +v: Fl.State, +w: Fl.State, a: Fg.Goes(j, bs, s, v), b: Fg.Goes(j, bs, s, w)) -> {v == w : Fl.State}:
  K.some.inj(Fl.State, v, w, Equal.trans(Maybe<&2, Fl.State>, Some{v}, Fg.Inner.at(j, bs, s), Some{w}, Equal.sym(Maybe<&2, Fl.State>, Fg.Inner.at(j, bs, s), Some{v}, a), b))

def twin.bad(+bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +js: P.Fs(), +x: Fl.Val, +j: Nat, +t: Fl.State, +v: Fl.State, +g: Fg.Goes(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), t), h: Fg.Goes(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v),
  +n: A.F(S.Code.is_eval(W.Code.of(v))), +b: A.T(Step.is_bad(Fl.State.step(bs, v))), w: Qc.Twin(bs, f, vs, js, j, t)) -> Bad(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js})):
  (+u, (p, (+c, (_, (+k, _))))) = w
  +q = {same.end(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v, u, h, p) : {v == u : Fl.State}}
  +e = {(%c : A.F(S.Code.is_eval(_)); %q : A.F(S.Code.is_eval(W.Code.of(_))); n) : A.F(S.Code.is_eval(W.Code.of(t)))}
  +o = {(%e : A.T(S.Next.if(_, bs, t, u)); k) : A.T(S.Step.is_as_good(Fl.State.step(bs, u), Fl.State.step(bs, t)))}
  (1n+j, (%Equal.sym(Fl.Step, Fl.State.run(1n+j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js})), Fl.State.step(bs, t), B.next.run(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), t,
      B.path.run(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), t, W.path(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), t, g)))) : A.T(Step.is_bad(_));
    good.bad(Fl.State.step(bs, u), Fl.State.step(bs, t), o, (%q : A.T(Step.is_bad(Fl.State.step(bs, _))); b))))

def twin.past(+bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +js: P.Fs(), +x: Fl.Val, +i: Nat, +k: Nat, +t: Fl.State, +v: Fl.State, +z: A.T(Ex.Leaver(W.Code.of(t))), h: Fg.Goes(Nat.add(i, 1n+k), bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v),
  w: Qc.Twin(bs, f, vs, js, i, t)) -> Bad(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js})):
  (+u, (+p, (+c, _))) = w
  past(i, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), Bad(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js})), k, bs, u, v, (%Equal.sym(Fl.Code, W.Code.of(u), W.Code.of(t), c) : A.T(Ex.Leaver(_)); z), p, h)

def start.not(b: Bool, +c: Fl.Code, +u: Fl.Val, +js: P.Fs()) -> A.F(Is.done(Fl.Step.start(b, c, u, js))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def enter.not(m: Maybe<&2, Fl.Block>, +u: Fl.Val, +js: P.Fs()) -> A.F(Is.done(Fl.Step.enter(m, Fl.Way.frame{}, u, js))):
  match m:
    case Some{Fl.Block{+f, +w, +n, +c}}:
      start.not(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(u)), c, u, js)
    case None{}:
      {==}

def bad.of(+bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +js: P.Fs(), +x: Fl.Val, +j: Nat, +v: Fl.State, tw: @+i: Nat -> @+t: Fl.State -> Fg.Goes(i, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), t) -> Qc.Twin(bs, f, vs, js, i, t),
  +h: Fg.Goes(j, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v), +n: A.F(S.Code.is_eval(W.Code.of(v))), +b: A.T(Step.is_bad(Fl.State.step(bs, v))), w: Far(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}))) -> Bad(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js})):
  match w:
    case Inl{Tuple{+t, +g}}:
      twin.bad(bs, f, vs, js, x, j, t, v, g, h, n, b, tw(j, t, g))
    case Inr{Inl{Tuple{+i, Tuple{+k, Tuple{+t, Tuple{+q, Tuple{+g, +z}}}}}}}:
      twin.past(bs, f, vs, js, x, i, k, t, v, z, (%q : Fg.Goes(_, bs, Fl.Step.ret(bs, Fl.Val.opq{}, Con{Fl.Frame{f, vs}, js}), v); h), tw(i, t, g))
    case Inr{Inr{Inl{+p}}}:
      p
    case Inr{Inr{Inr{Tuple{+y, +q}}}}:
      done.not(Bad(bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js})), Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), y, enter.not(Fl.Block.find(bs, f), Fl.Val.con{x, vs}, js), q)

def only() -> Quiet.only():
  +bs => +f => +vs => +a => +e => +q => +n => +x => +js => +j => +v => +h => +m => +b =>
    bad.of(bs, f, vs, js, x, j, v, +i => +t => g => Qc.left.out(Qc.Twin(bs, f, vs, js, i, t), Nc.Frame.beside(i, bs, [0n], Fl.Frame{f, vs}, Fl.Val.opq{}), Qp.quiet()(bs, f, vs, x, a, js, i, t, e, q, g), Qc.never(i, bs, f, vs, a, e, n)), h, m, b,
      far(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js})))
