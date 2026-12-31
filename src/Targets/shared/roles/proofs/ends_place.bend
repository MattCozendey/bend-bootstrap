# Each place of a turn that ends
# ==============================
#
# A place (Pa.Path.fork) is a frame that waits. With values in its holes it is a frame of a turn, or of a call beside such a frame. FACT place: when each turn ends in at
# most b steps, then each place is good: with some real values it gets some value x, and the run from there ends in at most b steps, too. So a call that the
# program has begun ends, since the program goes on after it.

import Base
import ../../target.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/one.bend as Oc
import ../../../../Compiler/Native/proofs/same_run.bend as Sr
import ../../../../Compiler/Native/proofs/terms.bend as Te
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../Pair/partner.bend as Pa
import ../../../Pair/proofs/partner.bend as Pp
import ../../../../Compiler/Native/proofs/over_run.bend as Fm
import ./hook_source.bend as Hs
import ./turns_flow.bend as F
import ./turns_gives.bend as G
import ./value_flow.bend as Vf
import ../../../../Session/impl.bend as Sn

def Bs() -> Data:
  List<&2, Fl.Block>

def Fs() -> Data:
  List<&2, Fl.Frame>

# the run from s ends with a value in at most b steps
def Ends(+b: Nat, +bs: Bs(), +s: Fl.Step) -> Data:
  A.Ex(Fl.Val, v => {Fl.State.run(b, bs, s) == Fl.Step.done{v} : Fl.Step})

def is_done(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.done{_}:
      True{}
    case _:
      False{}

def done.over(-s: Fl.Step, -v: Fl.Val, h: {s == Fl.Step.done{v} : Fl.Step}) -> {Rf.is_next(s) == False{} : Bool}:
  %Equal.sym(Fl.Step, s, Fl.Step.done{v}, h) : {Rf.is_next(_) == False{} : Bool}
  {==}

# so does the run from each step on the way
def ends.at(+n: Nat, +b: Nat, +bs: Bs(), +s: Fl.Step, +t: Fl.Step, +h: {Fl.State.run(n, bs, s) == t : Fl.Step}, en: Ends(b, bs, s)) -> Ends(b, bs, t):
  (+v, +e) = en
  (v, (%h : {Fl.State.run(b, bs, _) == Fl.Step.done{v} : Fl.Step}; (%Rf.run.add(n, b, bs, s) : {_ == Fl.Step.done{v} : Fl.Step}; (%K.add.comm(b, n) : {Fl.State.run(_, bs, s) == Fl.Step.done{v} : Fl.Step};
    Equal.trans(Fl.Step, Fl.State.run(Nat.add(b, n), bs, s), Fl.State.run(b, bs, s), Fl.Step.done{v}, Rf.run.stays(b, n, bs, s, done.over(Fl.State.run(b, bs, s), v, e)), e)))))

# a step that stays as it is, and is no value, ends in no value
def ends.no(-G: Type, +b: Nat, +bs: Bs(), +t: Fl.Step, z: {Fl.State.run(b, bs, t) == t : Fl.Step}, +d: {is_done(t) == False{} : Bool}, en: Ends(b, bs, t)) -> G:
  (+v, e) = en
  K.ft(G, (%Equal.trans(Fl.Step, t, Fl.State.run(b, bs, t), Fl.Step.done{v}, Equal.sym(Fl.Step, Fl.State.run(b, bs, t), t, z), e) : {is_done(_) == False{} : Bool}; d))

def wrong.no(-G: Type, +b: Nat, +bs: Bs(), en: Ends(b, bs, Fl.Step.wrong{})) -> G:
  ends.no(G, b, bs, Fl.Step.wrong{}, Wa.run.wrong(b, bs), {==}, en)

def stuck.no(-G: Type, +b: Nat, +bs: Bs(), en: Ends(b, bs, Fl.Step.stuck{})) -> G:
  ends.no(G, b, bs, Fl.Step.stuck{}, Vf.run.stuck(b, bs), {==}, en)

# A call comes back
# -----------------

# the call gave some value to its frame f
def Back(+b: Nat, +bs: Bs(), +f: Fl.Frame, +fs: Fs()) -> Data:
  A.Ex(Fl.Val, y => Ends(b, bs, Fl.Step.ret(bs, y, Con{f, fs})))

def more.no(-G: Type, +bs: Bs(), +fs: Fs(), +s: Fl.Step, +v: Fl.Val, h: Nc.Stage.holds(Nc.Stage.more{}, bs, fs, s), +e: {s == Fl.Step.done{v} : Fl.Step}) -> G:
  (+c, (+u, (+js, q))) = h
  K.ft(G, (%q : {Rf.is_next(_) == False{} : Bool}; done.over(s, v, e)))

def more.end(-G: Type, +b: Nat, +bs: Bs(), +fs: Fs(), +s: Fl.Step, en: Ends(b, bs, s), h: Nc.Stage.holds(Nc.Stage.more{}, bs, fs, Fl.State.run(b, bs, s))) -> G:
  (+v, +e) = en
  more.no(G, bs, fs, Fl.State.run(b, bs, s), v, h, e)

def stage.back(h: Nc.Stage, +m: Nat, +b: Nat, +bs: Bs(), +s: Fl.Step, +f: Fl.Frame, +fs: Fs(), +a: A.T(Nc.Stage.is_after(h, m, b)), +en: Ends(b, bs, s), hh: Nc.Stage.holds(h, bs, Con{f, fs}, Fl.State.run(m, bs, s))) -> Back(b, bs, f, fs):
  match h:
    case Nc.Stage.more{}:
      more.end(Back(b, bs, f, fs), b, bs, Con{f, fs}, s, en, (%K.eq.nat(m, b, a) : Nc.Stage.holds(Nc.Stage.more{}, bs, Con{f, fs}, Fl.State.run(_, bs, s)); hh))
    case Nc.Stage.back{+y}:
      (y, ends.at(m, b, bs, s, Fl.Step.ret(bs, y, Con{f, fs}), hh, en))
    case Nc.Stage.stuck{}:
      stuck.no(Back(b, bs, f, fs), b, bs, ends.at(m, b, bs, s, Fl.Step.stuck{}, hh, en))
    case Nc.Stage.wrong{}:
      wrong.no(Back(b, bs, f, fs), b, bs, ends.at(m, b, bs, s, Fl.Step.wrong{}, hh, en))

# LEMMA: a call in a run that ends comes back to its frame. e: values like u but for the holes
def back(+b: Nat, +bs: Bs(), +c: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +q: Ac.Sees(c, hs), +s: A.Same(hs, e, u), +f: Fl.Frame, +fs: Fs(), +en: Ends(b, bs, Wa.St(c, u, Con{f, fs}))) -> Back(b, bs, f, fs):
  stage.back(Cc.stage.of(bs, b, c, e, hs, Nil{}, Oc.one(bs, b, c, e, hs, Nil{}, q)), Cc.stage.steps(bs, b, c, e, hs, Nil{}, Oc.one(bs, b, c, e, hs, Nil{}, q)), b, bs, Wa.St(c, u, Con{f, fs}), f, fs,
    Cc.stage.after(bs, b, c, e, hs, Nil{}, Oc.one(bs, b, c, e, hs, Nil{}, q)), en, Cc.stage.at(bs, b, c, e, hs, Nil{}, Oc.one(bs, b, c, e, hs, Nil{}, q), u, s, f, fs))

# Good places
# -----------

def Good(+b: Nat, +bs: Bs(), p: Pa.Place) -> Data:
  match p:
    case Pa.Place{Fl.Frame{+f, +vs}, +hs}:
      A.Ex(Fl.Val, x => A.Ex(Fl.Val, ws => A.Ex(Fs(), fs => K.P2(A.Same(hs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{x, ws}), Ends(b, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}))))))

def back.good(+b: Nat, +bs: Bs(), +f: Nt.Fn, +vs: Fl.Val, +ks: Fs(), h: Back(b, bs, Fl.Frame{f, vs}, ks)) -> Good(b, bs, Pa.Place{Fl.Frame{f, vs}, [0n]}):
  (+y, en) = h
  (y, (vs, (ks, (A.same.of([0n], Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{y, vs}, Hs.alike(y, vs)), en))))

# the frame that a push makes in a run that ends. e: values like the real ones u
def push.good(+b: Nat, +bs: Bs(), +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +ks: Fs(), +vs: Fl.Val, q: Ac.Sees(Fl.Code.push{f, as, d}, hs), +s: A.Same(hs, e, u), +v: {Fl.Atom.vals(e, as) == Some{vs} : A.MV()},
  +en: Ends(b, bs, Wa.St(Fl.Code.push{f, as, d}, u, ks))) -> Good(b, bs, Pa.Place{Fl.Frame{f, vs}, [0n]}):
  (+t, +r) = q
  +w = {Equal.trans(A.MV(), Fl.Atom.vals(u, as), Fl.Atom.vals(e, as), Some{vs}, Equal.sym(A.MV(), Fl.Atom.vals(e, as), Fl.Atom.vals(u, as), Te.atoms.same(hs, e, u, as, s, t)), v) : {Fl.Atom.vals(u, as) == Some{vs} : A.MV()}}
  back.good(b, bs, f, vs, ks, back(b, bs, d, e, u, hs, r, s, Fl.Frame{f, vs}, ks,
    ends.at(1n, b, bs, Wa.St(Fl.Code.push{f, as, d}, u, ks), Wa.St(d, u, Con{Fl.Frame{f, vs}, ks}),
      (%Equal.sym(A.MV(), Fl.Atom.vals(u, as), Some{vs}, w) : {Fl.State.run(0n, bs, Fl.Step.with(_, us => Fl.Step.next{Fl.State{d, u, Con{Fl.Frame{f, us}, ks}}})) == Wa.St(d, u, Con{Fl.Frame{f, vs}, ks}) : Fl.Step}; {==}), en)))

# Where a frame is pushed
# -----------------------

def MP() -> Data:
  Maybe<&2, Pa.Place>

# s is at a push, and p is its frame
def Pushes(+s: Fl.Step, +p: Pa.Place) -> Data:
  A.Ex(Nt.Fn, f => A.Ex(List<&2, Fl.Atom>, as => A.Ex(Fl.Code, d => A.Ex(Fl.Val, e => A.Ex(Fs(), ks => A.Ex(Fl.Val, vs =>
    K.P2({s == Wa.St(Fl.Code.push{f, as, d}, e, ks) : Fl.Step}, K.P2({Fl.Atom.vals(e, as) == Some{vs} : A.MV()}, {Pa.Place{Fl.Frame{f, vs}, [0n]} == p : Pa.Place}))))))))

def vals.push(m: A.MV(), +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +ks: Fs(), +p: Pa.Place, +v: {Fl.Atom.vals(e, as) == m : A.MV()}, h: {Maybe.bind(&2, Fl.Val, Pa.Place, m, vs => Some{Pa.Place{Fl.Frame{f, vs}, [0n]}}) == Some{p} : MP()}) ->
  Pushes(Wa.St(Fl.Code.push{f, as, d}, e, ks), p):
  match m:
    case Some{+vs}:
      (f, (as, (d, (e, (ks, (vs, ({==}, (v, K.some.inj(Pa.Place, Pa.Place{Fl.Frame{f, vs}, [0n]}, p, h)))))))))
    case None{}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.push{f, as, d}, e, ks), p), p, h)

def pushes(s: Fl.Step, +p: Pa.Place, hh: {Pa.Step.fork(s) == Some{p} : MP()}) -> Pushes(s, p):
  match s:
    case Fl.Step.next{Fl.State{Fl.Code.push{+f, +as, +d}, +e, +ks}}:
      vals.push(Fl.Atom.vals(e, as), f, as, d, e, ks, p, {==}, hh)
    case Fl.Step.next{Fl.State{Fl.Code.op{+a, +b}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.op{a, b}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.open{+a, +b}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.open{a, b}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.split{+a, +b, +d}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.split{a, b, d}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.unpair{+a, +b}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.unpair{a, b}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.pair{+a, +b, +d}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.pair{a, b, d}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.data{+a, +b}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.data{a, b}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.rfl{+a, +b}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.rfl{a, b}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.norm{+a, +b}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.norm{a, b}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.mat{+a, +b, +d, +g}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.mat{a, b, d, g}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.arm{+a, +b, +d, +g, +h, +k}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.arm{a, b, d, g, h, k}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.more{+a, +b, +d}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.more{a, b, d}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.num{+a, +b, +d, +g}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.num{a, b, d, g}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.test{+a, +b, +d, +g, +h}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.test{a, b, d, g, h}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.len{+a, +b, +d}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.len{a, b, d}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.at{+a, +b, +d, +g, +h}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.at{a, b, d, g, h}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.put{+a, +b, +d, +g, +h, +k}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.put{a, b, d, g, h, k}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.ret{+a}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.ret{a}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.eval{+a}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.eval{a}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.app{+a, +b, +d}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.app{a, b, d}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.apply{+a, +b, +d}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.apply{a, b, d}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.jump{+a, +b}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.jump{a, b}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.min{+a, +b}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.min{a, b}, e, ks), p), p, hh)
    case Fl.Step.next{Fl.State{Fl.Code.stuck{}, +e, +ks}}:
      K.none.some(Pa.Place, Pushes(Wa.St(Fl.Code.stuck{}, e, ks), p), p, hh)
    case Fl.Step.done{+v}:
      K.none.some(Pa.Place, Pushes(Fl.Step.done{v}, p), p, hh)
    case Fl.Step.stuck{}:
      K.none.some(Pa.Place, Pushes(Fl.Step.stuck{}, p), p, hh)
    case Fl.Step.wrong{}:
      K.none.some(Pa.Place, Pushes(Fl.Step.wrong{}, p), p, hh)

# In a turn
# ---------

# all of the run is known, so nothing is a hole
def turn.push(+n: Nat, +b: Nat, +bs: Bs(), +s: Fl.Step, +t: Fl.Step, +p: Pa.Place, +r: {Fl.State.run(n, bs, s) == t : Fl.Step}, +en: Ends(b, bs, s), h: Pushes(t, p)) -> Good(b, bs, p):
  (+f, (+as, (+d, (+e, (+ks, (+vs, (+q, (+v, g)))))))) = h
  %g : Good(b, bs, _)
  push.good(b, bs, f, as, d, e, e, Nil{}, ks, vs, Oc.sees.nil(Fl.Code.push{f, as, d}), A.same.refl(Nil{}, e), v, ends.at(n, b, bs, s, Wa.St(Fl.Code.push{f, as, d}, e, ks), Equal.trans(Fl.Step, Fl.State.run(n, bs, s), t, Wa.St(Fl.Code.push{f, as, d}, e, ks), r, q), en))

def turn.good(+n: Nat, +b: Nat, +bs: Bs(), +s: Fl.Step, +p: Pa.Place, +en: Ends(b, bs, s), h: {Pa.Step.fork(Fl.State.run(n, bs, s)) == Some{p} : MP()}) -> Good(b, bs, p):
  turn.push(n, b, bs, s, Fl.State.run(n, bs, s), p, {==}, en, pushes(Fl.State.run(n, bs, s), p, h))

# In a call beside
# ----------------

# the state of a step that goes on
def Step.code(s: Fl.Step) -> Fl.Code:
  match s:
    case Fl.Step.next{Fl.State{c, _, _}}:
      c
    case _:
      Fl.Code.stuck{}

def Step.vals(s: Fl.Step) -> Fl.Val:
  match s:
    case Fl.Step.next{Fl.State{_, e, _}}:
      e
    case _:
      Fl.Val.nil{}

# the real run: it is at the same push, over the frame g
def one(-X: Data, -Y: Data, h: K.P2(X, Y)) -> X:
  (x, _) = h
  x

def real.push(+m: Nat, +b: Nat, +bs: Bs(), +s: Fl.Step, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +e2: Fl.Val, +hs2: Nc.Holes(), +js2: Fs(), +vs: Fl.Val, +g: Fl.Frame, +fs: Fs(), +q: Ac.Sees(Fl.Code.push{f, as, d}, hs2), +s1: A.Same(hs2, e2, e),
  +v: {Fl.Atom.vals(e, as) == Some{vs} : A.MV()}, +en: Ends(b, bs, s), h: A.Ex(Fl.Val, u => K.P2(A.Same(hs2, e2, u), {Fl.State.run(m, bs, s) == Fl.Step.next{Fl.State{Fl.Code.push{f, as, d}, u, Ex.Below(js2, g, fs)}} : Fl.Step}))) ->
  Good(b, bs, Pa.Place{Fl.Frame{f, vs}, [0n]}):
  (+u, (+s2, +r)) = h
  push.good(b, bs, f, as, d, e2, u, hs2, Ex.Below(js2, g, fs), vs, q, s2, Equal.trans(A.MV(), Fl.Atom.vals(e2, as), Fl.Atom.vals(e, as), Some{vs}, Te.atoms.same(hs2, e2, e, as, s1, one(A.T(Nc.Atoms.are_there(as, hs2)), Ac.Sees(d, hs2), q)), v),
    ends.at(m, b, bs, s, Wa.St(Fl.Code.push{f, as, d}, u, Ex.Below(js2, g, fs)), r, en))

# the run of the place, over the frame that takes no value, is at the push
def on.push(+m: Nat, +n: Nat, +b: Nat, +bs: Bs(), +s0: Fl.Step, +s: Fl.Step, +c2: Fl.Code, +e2: Fl.Val, +hs2: Nc.Holes(), +js2: Fs(), +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +ks: Fs(), +vs: Fl.Val, +g: Fl.Frame, +fs: Fs(), +a: {m == n : Nat},
  +q: Ac.Sees(c2, hs2), +r: {Fl.State.run(n, bs, s0) == Wa.St(Fl.Code.push{f, as, d}, e, ks) : Fl.Step}, +v: {Fl.Atom.vals(e, as) == Some{vs} : A.MV()}, +en: Ends(b, bs, s),
  l: A.Ex(Fl.Val, u => K.P2(A.Same(hs2, e2, u), {Fl.State.run(m, bs, s0) == Fl.Step.next{Fl.State{c2, u, Ex.Below(js2, P.Low.frame(bs), Nil{})}} : Fl.Step})),
  h: A.Ex(Fl.Val, u => K.P2(A.Same(hs2, e2, u), {Fl.State.run(m, bs, s) == Fl.Step.next{Fl.State{c2, u, Ex.Below(js2, g, fs)}} : Fl.Step}))) -> Good(b, bs, Pa.Place{Fl.Frame{f, vs}, [0n]}):
  (+u, (+s1, +r1)) = l
  +z = {Equal.trans(Fl.Step, Fl.Step.next{Fl.State{c2, u, Ex.Below(js2, P.Low.frame(bs), Nil{})}}, Fl.State.run(m, bs, s0), Wa.St(Fl.Code.push{f, as, d}, e, ks), Equal.sym(Fl.Step, Fl.State.run(m, bs, s0), Fl.Step.next{Fl.State{c2, u, Ex.Below(js2, P.Low.frame(bs), Nil{})}}, r1),
    (%Equal.sym(Nat, m, n, a) : {Fl.State.run(_, bs, s0) == Wa.St(Fl.Code.push{f, as, d}, e, ks) : Fl.Step}; r)) : {Fl.Step.next{Fl.State{c2, u, Ex.Below(js2, P.Low.frame(bs), Nil{})}} == Wa.St(Fl.Code.push{f, as, d}, e, ks) : Fl.Step}}
  +zc = {Equal.cong(Fl.Step, Fl.Code, x => Step.code(x), Fl.Step.next{Fl.State{c2, u, Ex.Below(js2, P.Low.frame(bs), Nil{})}}, Wa.St(Fl.Code.push{f, as, d}, e, ks), z) : {c2 == Fl.Code.push{f, as, d} : Fl.Code}}
  +ze = {Equal.cong(Fl.Step, Fl.Val, x => Step.vals(x), Fl.Step.next{Fl.State{c2, u, Ex.Below(js2, P.Low.frame(bs), Nil{})}}, Wa.St(Fl.Code.push{f, as, d}, e, ks), z) : {u == e : Fl.Val}}
  real.push(m, b, bs, s, f, as, d, e, e2, hs2, js2, vs, g, fs, (%zc : Ac.Sees(_, hs2); q), (%ze : A.Same(hs2, e2, _); s1), v, en,
    (%zc : A.Ex(Fl.Val, u2 => K.P2(A.Same(hs2, e2, u2), {Fl.State.run(m, bs, s) == Fl.Step.next{Fl.State{_, u2, Ex.Below(js2, g, fs)}} : Fl.Step})); h))

# the run is at an end after m steps, so it is at no push after n
def gone(-G: Type, +m: Nat, +n: Nat, +bs: Bs(), +s: Fl.Step, +t: Fl.Step, +u: Fl.State, +l: A.T(Nat.is_le(m, n)), +o: {Rf.is_next(t) == False{} : Bool}, +h: {Fl.State.run(m, bs, s) == t : Fl.Step}, +r: {Fl.State.run(n, bs, s) == Fl.Step.next{u} : Fl.Step}) -> G:
  K.ft(G, (%Equal.trans(Fl.Step, t, Fl.State.run(n, bs, s), Fl.Step.next{u}, Equal.sym(Fl.Step, Fl.State.run(n, bs, s), t, Equal.trans(Fl.Step, Fl.State.run(n, bs, s), Fl.State.run(Nat.sub(n, m), bs, t), t, Vf.run.on(m, n, bs, s, t, l, h), Rf.run.end(Nat.sub(n, m), bs, t, o))), r) :
    {Rf.is_next(_) == False{} : Bool}; o))

def spot.good(o: Sr.Spot, +m: Nat, +n: Nat, +b: Nat, +bs: Bs(), +s0: Fl.Step, +s: Fl.Step, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +ks: Fs(), +vs: Fl.Val, +g: Fl.Frame, +fs: Fs(), +a: A.T(Sr.Spot.is_after(o, m, n)),
  +q: Sr.Spot.sees(o), +r: {Fl.State.run(n, bs, s0) == Wa.St(Fl.Code.push{f, as, d}, e, ks) : Fl.Step}, +v: {Fl.Atom.vals(e, as) == Some{vs} : A.MV()}, +en: Ends(b, bs, s),
  +l: Sr.Spot.holds(o, bs, P.Low.frame(bs), Nil{}, Fl.State.run(m, bs, s0)), +h: Sr.Spot.holds(o, bs, g, fs, Fl.State.run(m, bs, s))) -> Good(b, bs, Pa.Place{Fl.Frame{f, vs}, [0n]}):
  match o:
    case Sr.Spot.on{+c2, +e2, +hs2, +js2}:
      on.push(m, n, b, bs, s0, s, c2, e2, hs2, js2, f, as, d, e, ks, vs, g, fs, K.eq.nat(m, n, a), q, r, v, en, l, h)
    case Sr.Spot.back{+y}:
      gone(Good(b, bs, Pa.Place{Fl.Frame{f, vs}, [0n]}), m, n, bs, s0, Fl.Step.wrong{}, Fl.State{Fl.Code.push{f, as, d}, e, ks}, a, {==}, Equal.trans(Fl.Step, Fl.State.run(m, bs, s0), Fl.Step.ret(bs, y, [P.Low.frame(bs)]), Fl.Step.wrong{}, l, P.low.wrong(bs, y, Nil{})), r)
    case Sr.Spot.stuck{}:
      gone(Good(b, bs, Pa.Place{Fl.Frame{f, vs}, [0n]}), m, n, bs, s0, Fl.Step.stuck{}, Fl.State{Fl.Code.push{f, as, d}, e, ks}, a, {==}, l, r)
    case Sr.Spot.wrong{}:
      gone(Good(b, bs, Pa.Place{Fl.Frame{f, vs}, [0n]}), m, n, bs, s0, Fl.Step.wrong{}, Fl.State{Fl.Code.push{f, as, d}, e, ks}, a, {==}, l, r)

def spot.steps(-bs: Bs(), -n: Nat, -c: Fl.Code, -e: Fl.Val, -hs: Nc.Holes(), r: Sr.Runs(bs, n, c, e, hs, Nil{})) -> Nat:
  (m, _) = r
  m

def spot.of(-bs: Bs(), -n: Nat, -c: Fl.Code, -e: Fl.Val, -hs: Nc.Holes(), r: Sr.Runs(bs, n, c, e, hs, Nil{})) -> Sr.Spot:
  (_, k) = r
  (h, _) = k
  h

def spot.says(-bs: Bs(), -n: Nat, -c: Fl.Code, -e: Fl.Val, -hs: Nc.Holes(), r: Sr.Runs(bs, n, c, e, hs, Nil{})) ->
  K.P2(A.T(Sr.Spot.is_after(spot.of(bs, n, c, e, hs, r), spot.steps(bs, n, c, e, hs, r), n)), Sr.Spot.sees(spot.of(bs, n, c, e, hs, r))):
  (_, k) = r
  (_, q) = k
  (a, _) = q
  a

def spot.at(-bs: Bs(), -n: Nat, -c: Fl.Code, -e: Fl.Val, -hs: Nc.Holes(), r: Sr.Runs(bs, n, c, e, hs, Nil{}), +u: Fl.Val, s: A.Same(hs, e, u), +f: Fl.Frame, +fs: Fs()) ->
  Sr.Spot.holds(spot.of(bs, n, c, e, hs, r), bs, f, fs, Fl.State.run(spot.steps(bs, n, c, e, hs, r), bs, Wa.St(c, u, Con{f, fs}))):
  (_, k) = r
  (_, q) = k
  (_, g) = q
  g(u, s, f, fs)

def two(-X: Data, -Y: Data, h: K.P2(X, Y)) -> Y:
  (_, y) = h
  y

# c with the values e0 comes to a push after n steps, on no frames. In a run that ends it was started with u over g
def child.push(+n: Nat, +b: Nat, +bs: Bs(), +c: Fl.Code, +e0: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +qc: Ac.Sees(c, hs), +g: Fl.Frame, +fs: Fs(), +s: A.Same(hs, e0, u), +t: Fl.Step, +p: Pa.Place, +r: {Fl.State.run(n, bs, Wa.St(c, e0, Nil{})) == t : Fl.Step},
  +en: Ends(b, bs, Wa.St(c, u, Con{g, fs})), h: Pushes(t, p)) -> Good(b, bs, p):
  (+f, (+as, (+d, (+e, (+ks, (+vs, (+q, (+v, z)))))))) = h
  %z : Good(b, bs, _)
  +m = spot.steps(bs, n, c, e0, hs, Sr.runs(bs, n, c, e0, hs, Nil{}, qc))
  +o = spot.of(bs, n, c, e0, hs, Sr.runs(bs, n, c, e0, hs, Nil{}, qc))
  +a = {spot.says(bs, n, c, e0, hs, Sr.runs(bs, n, c, e0, hs, Nil{}, qc)) : K.P2(A.T(Sr.Spot.is_after(o, m, n)), Sr.Spot.sees(o))}
  spot.good(o, m, n, b, bs, Wa.St(c, e0, [P.Low.frame(bs)]), Wa.St(c, u, Con{g, fs}), f, as, d, e, Fm.On(ks, [P.Low.frame(bs)]), vs, g, fs, one(A.T(Sr.Spot.is_after(o, m, n)), Sr.Spot.sees(o), a), two(A.T(Sr.Spot.is_after(o, m, n)), Sr.Spot.sees(o), a),
    Fm.run(n, bs, Wa.St(c, e0, Nil{}), [P.Low.frame(bs)], Fl.State{Fl.Code.push{f, as, d}, e, ks}, Equal.trans(Fl.Step, Fl.State.run(n, bs, Wa.St(c, e0, Nil{})), t, Wa.St(Fl.Code.push{f, as, d}, e, ks), r, q)), v, en,
    spot.at(bs, n, c, e0, hs, Sr.runs(bs, n, c, e0, hs, Nil{}, qc), e0, A.same.refl(hs, e0), P.Low.frame(bs), Nil{}), spot.at(bs, n, c, e0, hs, Sr.runs(bs, n, c, e0, hs, Nil{}, qc), u, s, g, fs))

# The call beside a good place
# ----------------------------

# the program comes to r, which is c with the real values, and its run ends
def Real(+b: Nat, +bs: Bs(), +c: Nc.Beside) -> Data:
  A.Ex(Nc.Beside, r => A.Ex(Fs(), fs => K.P2(Wa.Like(c, r), Ends(b, bs, Wa.Start(r, fs)))))

def like.data(c: Nc.Beside, r: Nc.Beside, l: Nc.Beside.is_like(c, r)) -> Wa.Like(c, r):
  match c r:
    case Nc.Beside{+c1, +e, +hs, Fl.Frame{+g, +vs}, +gs, _} Nc.Beside{+c2, +u, +hs2, Fl.Frame{+h, +ws}, +gs2, _}:
      (a1, (a2, (a3, (a4, (s1, s2))))) = l
      (a1, (a2, (a3, (a4, (A.same.of(hs, e, u, s1), A.same.of(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws}, s2))))))

def real.wrong(-G: Type, +b: Nat, +bs: Bs(), +s: Fl.Step, +en: Ends(b, bs, s), h: Sigma<Nat, n => {Fl.State.run(n, bs, s) == Fl.Step.wrong{} : Fl.Step}>) -> G:
  (+n, +e) = h
  wrong.no(G, b, bs, ends.at(n, b, bs, s, Fl.Step.wrong{}, e, en))

def real.at(+b: Nat, +bs: Bs(), +c: Nc.Beside, +r: Nc.Beside, +fs: Fs(), +s: Fl.Step, l: Wa.Like(c, r), +en: Ends(b, bs, s), h: Sigma<Nat, n => {Fl.State.run(n, bs, s) == Wa.Start(r, fs) : Fl.Step}>) -> Real(b, bs, c):
  (+n, +e) = h
  (r, (fs, (l, ends.at(n, b, bs, s, Wa.Start(r, fs), e, en))))

def real.start(+b: Nat, +bs: Bs(), +c: Nc.Beside, +r: Nc.Beside, +fs: Fs(), +s: Fl.Step, -Y: Type, l: Wa.Like(c, r), +en: Ends(b, bs, s), h: Sigma<Nat, n => {Fl.State.run(n, bs, s) == Wa.Start(r, fs) : Fl.Step}> & Y) -> Real(b, bs, c):
  (n0, _) = h
  real.at(b, bs, c, r, fs, s, l, en, n0)

def real.of(+k: Nat, +b: Nat, +bs: Bs(), +hs: Nc.Holes(), +c: Nc.Beside, +f: Nt.Fn, +ws: Fl.Val, +x: Fl.Val, +fs: Fs(), +en: Ends(b, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs})), h: Cc.Ends(k, bs, hs, c, f, ws, x)) -> Real(b, bs, c):
  match h:
    case Inl{Tuple{_, w}}:
      real.wrong(Real(b, bs, c), b, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), en, w(fs))
    case Inr{Tuple{+r, Tuple{_, Tuple{l, nd}}}}:
      real.start(b, bs, c, r, fs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs}), @+y: Fl.Val -> Nc.Beside.gives(bs, c, y) -> Sigma<Nat, n => {Fl.State.run(n, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, ws}, fs})) == Fl.Step.ret(bs, y, Nc.Beside.frames(r, fs)) : Fl.Step}>,
        like.data(c, r, l), en, nd(fs))

def first.is(a: Wa.MB(), +c: Wa.MB(), +x: Nc.Beside, h: {Pa.Beside.first(a, c) == Some{x} : Wa.MB()}) -> {c == Some{x} : Wa.MB()}:
  match a:
    case None{}:
      h
    case Some{_}:
      K.none.some(Nc.Beside, {c == Some{x} : Wa.MB()}, x, h)

# FACT
def beside.real(+k: Nat, +b: Nat, +bs: Bs(), p: Pa.Place, +c: Nc.Beside, +h: {Pa.Place.beside(k, bs, p) == Some{c} : Wa.MB()}, g: Good(b, bs, p)) -> K.P2(Cc.Free(c), Real(b, bs, c)):
  match p:
    case Pa.Place{Fl.Frame{+f, +vs}, +hs}:
      (+x, (+ws, (+fs, (+s, +en)))) = g
      +fd = {first.is(Nc.Frame.beside(k, bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}), Nc.Frame.beside(1n+k, bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}), c, h) : {Nc.Frame.beside(1n+k, bs, hs, Fl.Frame{f, vs}, Fl.Val.opq{}) == Some{c} : Wa.MB()}}
      +q = {Cc.find.free(1n+k, bs, Fl.Step.ret(bs, Fl.Val.opq{}, [Fl.Frame{f, vs}]), hs, c, fd) : Cc.Free(c)}
      (q, real.of(1n+k, b, bs, hs, c, f, ws, x, fs, en, Cc.both(1n+k, bs, hs, f, vs, Fl.Val.opq{}, c, fd, q, ws, x, s)))

# The next places
# ---------------

def child.like(+n: Nat, +b: Nat, +bs: Bs(), +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +js: Fs(), z: Nc.Beside, +fs: Fs(), +p: Pa.Place, +q: Ac.Sees(d, hs), +h: {Pa.Step.fork(Fl.State.run(n, bs, Wa.St(d, e, Nil{}))) == Some{p} : MP()},
  l: Wa.Like(Nc.Beside{d, e, hs, Fl.Frame{g, vs}, gs, js}, z), en: Ends(b, bs, Wa.Start(z, fs))) -> Good(b, bs, p):
  match z:
    case Nc.Beside{+d2, +u, +hs2, Fl.Frame{+g2, +ws}, +gs2, +js2}:
      (+a1, (_, (_, (_, (+s, _))))) = l
      child.push(n, b, bs, d, e, u, hs, q, Fl.Frame{g2, ws}, Fm.On(js2, fs), s, Fl.State.run(n, bs, Wa.St(d, e, Nil{})), p, {==}, (%Equal.sym(Fl.Code, d, d2, a1) : Ends(b, bs, Wa.St(_, u, Con{Fl.Frame{g2, ws}, Fm.On(js2, fs)})); en),
        pushes(Fl.State.run(n, bs, Wa.St(d, e, Nil{})), p, h))

def child.good(+n: Nat, +b: Nat, +bs: Bs(), c: Nc.Beside, +p: Pa.Place, h: {Pa.Step.fork(Fl.State.run(n, bs, Nc.Beside.start(c, Nc.Beside.values(c), Nil{}))) == Some{p} : MP()}, r: K.P2(Cc.Free(c), Real(b, bs, c))) -> Good(b, bs, p):
  match c:
    case Nc.Beside{+d, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js}:
      (+q, (+z, (+fs, (l, en)))) = r
      child.like(n, b, bs, d, e, hs, g, vs, gs, js, z, fs, p, q, h, l, en)

# 0 is a hole, so any value can be there
def head.at(+i: Nat, +hs: Nc.Holes(), +x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, +ws: Fl.Val, +z: A.T(Nc.Holes.has(hs, 0n)), f: @+j: Nat -> {Nc.Holes.has(hs, j) == False{} : Bool} -> {Fl.Val.at(Fl.Val.con{x, vs}, j) == Fl.Val.at(Fl.Val.con{x, ws}, j) : A.MV()},
  h: {Nc.Holes.has(hs, i) == False{} : Bool}) -> {Fl.Val.at(Fl.Val.con{x, vs}, i) == Fl.Val.at(Fl.Val.con{y, ws}, i) : A.MV()}:
  match i:
    case 0n:
      K.ft({Fl.Val.at(Fl.Val.con{x, vs}, 0n) == Fl.Val.at(Fl.Val.con{y, ws}, 0n) : A.MV()}, (%z : {_ == False{} : Bool}; h))
    case 1n+(+j):
      f(1n+j)(h)

def head.alike(+hs: Nc.Holes(), +x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, +ws: Fl.Val, +z: A.T(Nc.Holes.has(hs, 0n)), +s: A.Same(hs, Fl.Val.con{x, vs}, Fl.Val.con{x, ws})) -> A.Same(hs, Fl.Val.con{x, vs}, Fl.Val.con{y, ws}):
  A.same.of(hs, Fl.Val.con{x, vs}, Fl.Val.con{y, ws}, (A.same.length(hs, Fl.Val.con{x, vs}, Fl.Val.con{x, ws}, s),
    +i => h => head.at(i, hs, x, y, vs, ws, z, +j => g => A.same.at(hs, Fl.Val.con{x, vs}, Fl.Val.con{x, ws}, j, s, g), h)))

def next.back(+b: Nat, +bs: Bs(), +g: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +ws: Fl.Val, +ks: Fs(), +z: A.T(Nc.Holes.has(gs, 0n)), +s: A.Same(gs, Fl.Val.con{Fl.Val.opq{}, vs}, Fl.Val.con{Fl.Val.opq{}, ws}), h: Back(b, bs, Fl.Frame{g, ws}, ks)) -> Good(b, bs, Pa.Place{Fl.Frame{g, vs}, gs}):
  (+y, en) = h
  (y, (ws, (ks, (head.alike(gs, Fl.Val.opq{}, y, vs, ws, z, s), en))))

def next.like(+b: Nat, +bs: Bs(), +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +g: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), +js: Fs(), z: Nc.Beside, +fs: Fs(), +q: Ac.Sees(d, hs), +o: A.T(Nc.Holes.has(gs, 0n)), l: Wa.Like(Nc.Beside{d, e, hs, Fl.Frame{g, vs}, gs, js}, z), en: Ends(b, bs, Wa.Start(z, fs))) ->
  Good(b, bs, Pa.Place{Fl.Frame{g, vs}, gs}):
  match z:
    case Nc.Beside{+d2, +u, +hs2, Fl.Frame{+g2, +ws}, +gs2, +js2}:
      (+a1, (_, (+a3, (_, (+s, +s2))))) = l
      next.back(b, bs, g, vs, gs, ws, Fm.On(js2, fs), o, s2, (%Equal.sym(Nt.Fn, g, g2, a3) : Back(b, bs, Fl.Frame{_, ws}, Fm.On(js2, fs));
        back(b, bs, d, e, u, hs, q, s, Fl.Frame{g2, ws}, Fm.On(js2, fs), (%Equal.sym(Fl.Code, d, d2, a1) : Ends(b, bs, Wa.St(_, u, Con{Fl.Frame{g2, ws}, Fm.On(js2, fs)})); en))))

def ok.zero(+g: Nt.Fn, +vs: Fl.Val, +gs: Nc.Holes(), h: Pp.Ok(Pa.Place{Fl.Frame{g, vs}, gs})) -> A.T(Nc.Holes.has(gs, 0n)):
  (z, _) = h
  z

def next.good(+b: Nat, +bs: Bs(), c: Nc.Beside, +p: Pa.Place, h: {Pa.Next.fork(Some{c}) == Some{p} : MP()}, +o: Pp.Ok(p), r: K.P2(Cc.Free(c), Real(b, bs, c))) -> Good(b, bs, p):
  match c:
    case Nc.Beside{+d, +e, +hs, Fl.Frame{+g, +vs}, +gs, +js}:
      (+q, (+z, (+fs, (l, en)))) = r
      +i = {K.some.inj(Pa.Place, Pa.Place{Fl.Frame{g, vs}, gs}, p, h) : {Pa.Place{Fl.Frame{g, vs}, gs} == p : Pa.Place}}
      %i : Good(b, bs, _)
      next.like(b, bs, d, e, hs, g, vs, gs, js, z, fs, q, ok.zero(g, vs, gs, (%Equal.sym(Pa.Place, Pa.Place{Fl.Frame{g, vs}, gs}, p, i) : Pp.Ok(_); o)), l, en)

# The turns
# ---------

# the place p is in a turn that comes
def Turned(+bs: Bs(), +n: Nat, +t: Nat, +m: Nat, +k0: F.Fn(), +i0: T.Bytes(), +rs: F.Bs(), +p: Pa.Place) -> Data:
  A.Ex(F.Bs(), us => A.Ex(F.Bs(), asked => A.Ex(F.Fn(), k => A.Ex(T.Bytes(), j => K.P2(F.At(t, n, bs, k0, i0, rs, us, asked, k, j), {Pa.Step.fork(Fl.State.run(m, bs, Fl.Step.next{Fs.Turn.start(k, j)})) == Some{p} : MP()})))))

def turned.up(+bs: Bs(), +n: Nat, +t: Nat, +m: Nat, +k0: F.Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: F.Bs(), +p: Pa.Place, +a: T.Bytes(), +f: Fl.Val, +e: {Fs.Flow.turn(n, bs, k0, i0) == Fs.Turn.ask{a, f} : Fs.Turn}, h: Turned(bs, n, t, m, Some{f}, r, rest, p)) ->
  Turned(bs, n, 1n+t, m, k0, i0, Con{r, rest}, p):
  (+us, (+asked, (+k, (+j, (at, g))))) = h
  (us, (Con{a, asked}, (k, (j, ((f, (e, at)), g)))))

def after.turned(u: Fs.Turn, +bs: Bs(), +n: Nat, +t: Nat, +m: Nat, +k0: F.Fn(), +i0: T.Bytes(), +r: T.Bytes(), +rest: F.Bs(), +p: Pa.Place, +e: {Fs.Flow.turn(n, bs, k0, i0) == u : Fs.Turn},
  h: {Pa.Turn.after(u, next => Pa.Turn.fork(bs, n, t, m, Some{next}, r, rest)) == Some{p} : MP()}, ih: @+v: Fl.Val -> {Pa.Turn.fork(bs, n, t, m, Some{v}, r, rest) == Some{p} : MP()} -> Turned(bs, n, t, m, Some{v}, r, rest, p)) ->
  Turned(bs, n, 1n+t, m, k0, i0, Con{r, rest}, p):
  match u:
    case Fs.Turn.ask{+a, +v}:
      turned.up(bs, n, t, m, k0, i0, r, rest, p, a, v, e, ih(v)(h))
    case Fs.Turn.halt{_}:
      K.none.some(Pa.Place, Turned(bs, n, 1n+t, m, k0, i0, Con{r, rest}, p), p, h)
    case Fs.Turn.none{}:
      K.none.some(Pa.Place, Turned(bs, n, 1n+t, m, k0, i0, Con{r, rest}, p), p, h)
    case Fs.Turn.wrong{}:
      K.none.some(Pa.Place, Turned(bs, n, 1n+t, m, k0, i0, Con{r, rest}, p), p, h)
    case Fs.Turn.more{}:
      K.none.some(Pa.Place, Turned(bs, n, 1n+t, m, k0, i0, Con{r, rest}, p), p, h)

def turned(t: Nat, +bs: Bs(), +n: Nat, +m: Nat, +k0: F.Fn(), +i0: T.Bytes(), rs: F.Bs(), +p: Pa.Place, h: {Pa.Turn.fork(bs, n, t, m, k0, i0, rs) == Some{p} : MP()}) -> Turned(bs, n, t, m, k0, i0, rs, p):
  match t rs:
    case 0n Nil{}:
      (Nil{}, (Nil{}, (k0, (i0, (({==}, ({==}, {==})), h)))))
    case 0n Con{+r, +rest}:
      (Con{r, rest}, (Nil{}, (k0, (i0, (({==}, ({==}, {==})), h)))))
    case 1n+(+q) Con{+r, +rest}:
      after.turned(Fs.Flow.turn(n, bs, k0, i0), bs, n, q, m, k0, i0, r, rest, p, {==}, h, +v => g => turned(q, bs, n, m, Some{v}, r, rest, p, g))
    case 1n+(+q) Nil{}:
      K.none.some(Pa.Place, Turned(bs, n, 1n+q, m, k0, i0, Nil{}, p), p, h)

# a turn that halts or asks ended with a value
def Is.last(u: Fs.Turn) -> Bool:
  match u:
    case Fs.Turn.halt{_}:
      True{}
    case Fs.Turn.ask{_, _}:
      True{}
    case _:
      False{}

def step.last(s: Fl.Step, h: {Is.last(Fs.Step.turn(s)) == True{} : Bool}) -> A.Ex(Fl.Val, v => {s == Fl.Step.done{v} : Fl.Step}):
  match s:
    case Fl.Step.done{+v}:
      (v, {==})
    case Fl.Step.next{+u}:
      K.ff(A.Ex(Fl.Val, v => {Fl.Step.next{u} == Fl.Step.done{v} : Fl.Step}), h)
    case Fl.Step.stuck{}:
      K.ff(A.Ex(Fl.Val, v => {Fl.Step.stuck{} == Fl.Step.done{v} : Fl.Step}), h)
    case Fl.Step.wrong{}:
      K.ff(A.Ex(Fl.Val, v => {Fl.Step.wrong{} == Fl.Step.done{v} : Fl.Step}), h)

def fits.last(+u: Fs.Turn, +us: F.Bs(), +asked: F.Bs(), +tr: Sn.Session.Trace, h: F.Fits(u, us, asked, tr)) -> {Is.last(u) == True{} : Bool}:
  match h:
    case Inl{Tuple{+out, Tuple{+a, _}}}:
      %Equal.sym(Fs.Turn, u, Fs.Turn.halt{out}, a) : {Is.last(_) == True{} : Bool}
      {==}
    case Inr{Tuple{+q, Tuple{+f, Tuple{+a, _}}}}:
      %Equal.sym(Fs.Turn, u, Fs.Turn.ask{q, f}, a) : {Is.last(_) == True{} : Bool}
      {==}

def enough.ends(-X: Data, +b: Nat, +bs: Bs(), +us: F.Bs(), +asked: F.Bs(), +tr: Sn.Session.Trace, +k: F.Fn(), +j: T.Bytes(), h: K.P2(X, F.Fits(Fs.Flow.turn(b, bs, k, j), us, asked, tr))) -> Ends(b, bs, Fl.Step.next{Fs.Turn.start(k, j)}):
  (_, f) = h
  step.last(Fl.State.run(b, bs, Fl.Step.next{Fs.Turn.start(k, j)}), fits.last(Fs.Flow.turn(b, bs, k, j), us, asked, tr, f))

def turned.good(+b: Nat, +bs: Bs(), +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, en: G.Enough(b, bs, i, rs, tr), +n: Nat, +t: Nat, +m: Nat, +p: Pa.Place, h: Turned(bs, n, t, m, None{}, i, rs, p)) -> Good(b, bs, p):
  (+us, (+asked, (+k, (+j, (at, g))))) = h
  turn.good(m, b, bs, Fl.Step.next{Fs.Turn.start(k, j)}, p, enough.ends(F.At(t, b, bs, None{}, i, rs, us, asked, k, j), b, bs, us, asked, tr, k, j, en(t)(n)(us)(asked)(k)(j)(at)), g)

# All places
# ----------

def bind.got(m: MP(), +k: Nat, +bs: Bs(), +c: Nc.Beside, h: {Maybe.bind(&2, Pa.Place, Nc.Beside, m, q => Pa.Place.beside(k, bs, q)) == Some{c} : Wa.MB()}) -> A.Ex(Pa.Place, q => K.P2({m == Some{q} : MP()}, {Pa.Place.beside(k, bs, q) == Some{c} : Wa.MB()})):
  match m:
    case Some{+q}:
      (q, ({==}, h))
    case None{}:
      K.none.some(Nc.Beside, A.Ex(Pa.Place, q => K.P2({None{} == Some{q} : MP()}, {Pa.Place.beside(k, bs, q) == Some{c} : Wa.MB()})), c, h)

def got.real(+k: Nat, +b: Nat, +bs: Bs(), +m: MP(), +c: Nc.Beside, h: A.Ex(Pa.Place, q => K.P2({m == Some{q} : MP()}, {Pa.Place.beside(k, bs, q) == Some{c} : Wa.MB()})), ih: @+q: Pa.Place -> {m == Some{q} : MP()} -> Good(b, bs, q)) -> K.P2(Cc.Free(c), Real(b, bs, c)):
  (+q, (e, g)) = h
  beside.real(k, b, bs, q, c, g, ih(q)(e))

def child.place(z: Wa.MB(), +k: Nat, +n: Nat, +b: Nat, +bs: Bs(), +m: MP(), +p: Pa.Place, +e: {Maybe.bind(&2, Pa.Place, Nc.Beside, m, q => Pa.Place.beside(k, bs, q)) == z : Wa.MB()}, h: {Pa.Child.fork(bs, n, z) == Some{p} : MP()},
  ih: @+q: Pa.Place -> {m == Some{q} : MP()} -> Good(b, bs, q)) -> Good(b, bs, p):
  match z:
    case Some{+c}:
      child.good(n, b, bs, c, p, h, got.real(k, b, bs, m, c, bind.got(m, k, bs, c, e), ih))
    case None{}:
      K.none.some(Pa.Place, Good(b, bs, p), p, h)

def next.place(z: Wa.MB(), +k: Nat, +b: Nat, +bs: Bs(), +m: MP(), +p: Pa.Place, +o: Pp.Ok(p), +e: {Maybe.bind(&2, Pa.Place, Nc.Beside, m, q => Pa.Place.beside(k, bs, q)) == z : Wa.MB()}, h: {Pa.Next.fork(z) == Some{p} : MP()},
  ih: @+q: Pa.Place -> {m == Some{q} : MP()} -> Good(b, bs, q)) -> Good(b, bs, p):
  match z:
    case Some{+c}:
      next.good(b, bs, c, p, h, o, got.real(k, b, bs, m, c, bind.got(m, k, bs, c, e), ih))
    case None{}:
      K.none.some(Pa.Place, Good(b, bs, p), p, h)

# FACT: each place of a session with a trace is good
def place(path: Pa.Path, +b: Nat, +bs: Bs(), +i: T.Bytes(), +rs: F.Bs(), +tr: Sn.Session.Trace, en: G.Enough(b, bs, i, rs, tr), +p: Pa.Place, +h: {Pa.Path.fork(bs, path, i, rs) == Some{p} : MP()}) -> Good(b, bs, p):
  match path:
    case Pa.Path.turn{+n, +t, +m}:
      turned.good(b, bs, i, rs, tr, en, n, t, m, p, turned(t, bs, n, m, None{}, i, rs, p, h))
    case Pa.Path.child{+q, +k, +n}:
      child.place(Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs, q, i, rs), x => Pa.Place.beside(k, bs, x)), k, n, b, bs, Pa.Path.fork(bs, q, i, rs), p, {==}, h, +x => g => place(q, b, bs, i, rs, tr, en, x, g))
    case Pa.Path.next{+q, +k}:
      next.place(Maybe.bind(&2, Pa.Place, Nc.Beside, Pa.Path.fork(bs, q, i, rs), x => Pa.Place.beside(k, bs, x)), k, b, bs, Pa.Path.fork(bs, q, i, rs), p, Pp.path.ok(bs, Pa.Path.next{q, k}, i, rs, p, h), {==}, h, +x => g => place(q, b, bs, i, rs, tr, en, x, g))
