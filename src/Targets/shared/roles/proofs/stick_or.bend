# A frame that waits comes to its call, or it gets stuck before
# ============================================================
#
# The code c of a frame has a cut with the holes hs, so it uses none of them before its push. e: the values with nothing in the holes. u: values that a run
# of the program has, which are the same but for the holes, and a term of u is a term in e. FACT walk: c comes to its push with e, or it gets stuck with e
# (Step.sticks of Pair/role.bend), or it goes wrong with u. The last one never happens in a program that is never wrong.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../../../../Compiler/Native/proofs/terms.bend as Te
import ../../../../Compiler/Flow/proofs/vals.bend as Vs
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ./cut_found.bend as F
import ./cut_offer.bend as O
import ./stick_same.bend as Sk

def Bs() -> Data:
  List<&2, Fl.Block>

def Wrong(+bs: Bs(), +t: Fl.Step) -> Data:
  A.Ex(Nat, n => {Fl.State.run(n, bs, t) == Fl.Step.wrong{} : Fl.Step})

# s: the run with e, whose push is j instructions further. t: the run with u
def Out(+j: Nat, +bs: Bs(), +s: Fl.Step, +hs: Nc.Holes(), +t: Fl.Step) -> Data:
  Either<&2, &2, A.T(O.Step.pushes(Fl.State.run(j, bs, s))), Either<&2, &2, A.Ex(Nat, k => Sk.Sticks(k, bs, s, hs)), Wrong(bs, t)>>

def up(+j: Nat, +bs: Bs(), +x: Fl.State, +s: Fl.Step, +y: Fl.State, +t: Fl.Step, +hs: Nc.Holes(), +h2: Nc.Holes(), +es: {Fl.State.step(bs, x) == s : Fl.Step}, +et: {Fl.State.step(bs, y) == t : Fl.Step},
  f: @+k: Nat -> {Ro.Step.sticks(1n+k, bs, Fl.Step.next{x}, hs) == Ro.Step.sticks(k, bs, s, h2) : Bool}, h: Out(j, bs, s, h2, t)) -> Out(1n+j, bs, Fl.Step.next{x}, hs, Fl.Step.next{y}):
  match h:
    case Inl{+a}:
      Inl{(%Equal.sym(Fl.Step, Fl.State.step(bs, x), s, es) : A.T(O.Step.pushes(Fl.State.run(j, bs, _))); a)}
    case Inr{Inl{Tuple{+k, +a}}}:
      Inr{Inl{(1n+k, Equal.trans(Bool, Ro.Step.sticks(1n+k, bs, Fl.Step.next{x}, hs), Ro.Step.sticks(k, bs, s, h2), True{}, f(k), a))}}
    case Inr{Inr{+a}}:
      Inr{Inr{Wa.run.up(bs, y, t, Fl.Step.wrong{}, et, a)}}

# the code d after the instruction, with k values more
def After(+d: Fl.Code, +bs: Bs(), +hs: Nc.Holes(), +n: Nat, +js: Ac.Fs(), +js2: Ac.Fs()) -> Type:
  @+w: Fl.Val -> @+v: Fl.Val -> {Fl.Val.length(w) == n : Nat} -> A.Same(hs, w, v) -> Te.Terms(True{}, v, w) -> Out(O.depth(d), bs, Wa.St(d, w, js), hs, Wa.St(d, v, js2))

# An instruction that uses no hole
# --------------------------------

def Goes(s: Fl.Step) -> Data:
  match s:
    case Fl.Step.next{_}:
      Unit
    case _:
      Empty

def no.goes(-G: Type, -x: Fl.State, -s: Fl.Step, e: {Fl.Step.next{x} == s : Fl.Step}, no: Goes(s) -> Empty) -> G:
  Empty.absurd(G, no((%e : Goes(_); Unit{})))

def there(+j: Nat, +c: Fl.Code, +d: Fl.Code, +c2: Fl.Code, +bs: Bs(), +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +w: Fl.Val, +v: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +ec: {c2 == d : Fl.Code},
  +es: {Fl.State.step(bs, Fl.State{c, e, js}) == Wa.St(c2, w, js) : Fl.Step}, +et: {Fl.State.step(bs, Fl.State{c, u, js2}) == Wa.St(c2, v, js2) : Fl.Step},
  f: @+k: Nat -> {Ro.Step.sticks(1n+k, bs, Wa.St(c, e, js), hs) == Ro.Step.sticks(k, bs, Wa.St(c2, w, js), hs) : Bool}, h: Out(j, bs, Wa.St(d, w, js), hs, Wa.St(d, v, js2))) -> Out(1n+j, bs, Wa.St(c, e, js), hs, Wa.St(c, u, js2)):
  up(j, bs, Fl.State{c, e, js}, Wa.St(c2, w, js), Fl.State{c, u, js2}, Wa.St(c2, v, js2), hs, hs, es, et, f,
    (%Equal.sym(Fl.Code, c2, d, ec) : Out(j, bs, Wa.St(_, w, js), hs, Wa.St(_, v, js2)); h))

def act(a: Ac.Act, o: F.Do, +c: Fl.Code, +d: Fl.Code, +bs: Bs(), +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +n: Nat, +m: Nat, +t: A.T(Ac.Head(c, hs)), +q: {Wa.Does(bs, c, hs, e, t) == a : Ac.Act}, +s: A.Same(hs, e, u), +g: Te.Terms(True{}, u, e),
  +l: F.Do.long(o, e, m), +en: {Nat.add(m, Fl.Val.length(e)) == n : Nat}, +fe: {Ac.Act.step(a, e, js) == F.Do.step(o, d, js) : Fl.Step}, ih: After(d, bs, hs, n, js, js2)) -> Out(1n+O.depth(d), bs, Wa.St(c, e, js), hs, Wa.St(c, u, js2)):
  match a o:
    case Ac.Act.stuck{} _:
      Inr{Inl{(1n, Equal.trans(Bool, Ro.Step.sticks(1n, bs, Wa.St(c, e, js), hs), Ro.Step.sticks(0n, bs, Fl.Step.stuck{}, hs), True{}, Sk.sticks.act(0n, bs, c, hs, e, t, Ac.Act.stuck{}, q, e, A.same.refl(hs, e), js), {==}))}}
    case Ac.Act.wrong{} _:
      Inr{Inr{Wa.run.up(bs, Fl.State{c, u, js2}, Fl.Step.wrong{}, Fl.Step.wrong{}, Wa.does(bs, c, hs, e, t, Ac.Act.wrong{}, q, u, s, js2), (0n, {==}))}}
    case Ac.Act.stay{+c2} F.Do.on{+w}:
      +ec = {Equal.cong(Fl.Step, Fl.Code, z => Lp.Step.code(z), Wa.St(c2, e, js), Wa.St(d, w, js), fe) : {c2 == d : Fl.Code}}
      +ew = {Equal.cong(Fl.Step, Fl.Val, z => Lp.Step.env(z), Wa.St(c2, e, js), Wa.St(d, w, js), fe) : {e == w : Fl.Val}}
      there(O.depth(d), c, d, c2, bs, hs, e, u, e, u, js, js2, ec, Wa.does(bs, c, hs, e, t, Ac.Act.stay{c2}, q, e, A.same.refl(hs, e), js), Wa.does(bs, c, hs, e, t, Ac.Act.stay{c2}, q, u, s, js2),
        +k => Sk.sticks.act(k, bs, c, hs, e, t, Ac.Act.stay{c2}, q, e, A.same.refl(hs, e), js), ih(e)(u)((%Equal.sym(Fl.Val, e, w, ew) : {Fl.Val.length(_) == n : Nat}; Equal.trans(Nat, Fl.Val.length(w), Nat.add(m, Fl.Val.length(e)), n, l, en)))(s)(g))
    case Ac.Act.bind{+c2, +vs} F.Do.on{+w}:
      +ec = {Equal.cong(Fl.Step, Fl.Code, z => Lp.Step.code(z), Wa.St(c2, Fl.Val.append(e, vs), js), Wa.St(d, w, js), fe) : {c2 == d : Fl.Code}}
      +ew = {Equal.cong(Fl.Step, Fl.Val, z => Lp.Step.env(z), Wa.St(c2, Fl.Val.append(e, vs), js), Wa.St(d, w, js), fe) : {Fl.Val.append(e, vs) == w : Fl.Val}}
      there(O.depth(d), c, d, c2, bs, hs, e, u, Fl.Val.append(e, vs), Fl.Val.append(u, vs), js, js2, ec, Wa.does(bs, c, hs, e, t, Ac.Act.bind{c2, vs}, q, e, A.same.refl(hs, e), js), Wa.does(bs, c, hs, e, t, Ac.Act.bind{c2, vs}, q, u, s, js2),
        +k => Sk.sticks.act(k, bs, c, hs, e, t, Ac.Act.bind{c2, vs}, q, e, A.same.refl(hs, e), js),
        ih(Fl.Val.append(e, vs))(Fl.Val.append(u, vs))((%Equal.sym(Fl.Val, Fl.Val.append(e, vs), w, ew) : {Fl.Val.length(_) == n : Nat}; Equal.trans(Nat, Fl.Val.length(w), Nat.add(m, Fl.Val.length(e)), n, l, en)))(A.same.append(hs, e, u, vs, s))(
          Te.terms.append(True{}, u, e, vs, Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), A.same.length(hs, e, u, s)), g)))
    case Ac.Act.stay{+c2} F.Do.stuck{}:
      no.goes(Out(1n+O.depth(d), bs, Wa.St(c, e, js), hs, Wa.St(c, u, js2)), Fl.State{c2, e, js}, Fl.Step.stuck{}, fe, x => x)
    case Ac.Act.stay{+c2} F.Do.wrong{}:
      no.goes(Out(1n+O.depth(d), bs, Wa.St(c, e, js), hs, Wa.St(c, u, js2)), Fl.State{c2, e, js}, Fl.Step.wrong{}, fe, x => x)
    case Ac.Act.bind{+c2, +vs} F.Do.stuck{}:
      no.goes(Out(1n+O.depth(d), bs, Wa.St(c, e, js), hs, Wa.St(c, u, js2)), Fl.State{c2, Fl.Val.append(e, vs), js}, Fl.Step.stuck{}, fe, x => x)
    case Ac.Act.bind{+c2, +vs} F.Do.wrong{}:
      no.goes(Out(1n+O.depth(d), bs, Wa.St(c, e, js), hs, Wa.St(c, u, js2)), Fl.State{c2, Fl.Val.append(e, vs), js}, Fl.Step.wrong{}, fe, x => x)

def instr(-i: Fl.Code -> Fl.Code, +c: Fl.Code, +d: Fl.Code, +ec: {i(d) == c : Fl.Code}, +bs: Bs(), +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +n: Nat, +m: Nat, x: F.Instr(i, e, m), +t: A.T(Ac.Head(c, hs)), +s: A.Same(hs, e, u), +g: Te.Terms(True{}, u, e), +en: {Nat.add(m, Fl.Val.length(e)) == n : Nat}, ih: After(d, bs, hs, n, js, js2)) ->
  Out(1n+O.depth(d), bs, Wa.St(c, e, js), hs, Wa.St(c, u, js2)):
  (+o, (+l, f)) = x
  +b = f(bs, d, js, bs, d, js)
  +a = Wa.Does(bs, c, hs, e, t)
  act(a, o, c, d, bs, hs, e, u, js, js2, n, m, t, {==}, s, g, l, en,
    Equal.trans(Fl.Step, Ac.Act.step(a, e, js), Fl.State.step(bs, Fl.State{c, e, js}), F.Do.step(o, d, js), Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, js}), Ac.Act.step(a, e, js), Wa.does(bs, c, hs, e, t, a, {==}, e, A.same.refl(hs, e), js)), (%ec : {Fl.State.step(bs, Fl.State{_, e, js}) == F.Do.step(o, d, js) : Fl.Step}; K.p2.fst({Fl.State.step(bs, Fl.State{i(d), e, js}) == F.Do.step(o, d, js) : Fl.Step}, {Fl.State.step(bs, Fl.State{i(d), e, js}) == F.Do.step(o, d, js) : Fl.Step}, b))), ih)

# A cell with a hole in it
# ------------------------

def cell.wrong(+j: Nat, +bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +s: Fl.Step, +u: Fl.Val, +js2: Ac.Fs(), +e: {Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, u, js2}) == Fl.Step.wrong{} : Fl.Step}) -> Out(j, bs, s, hs, Wa.St(Fl.Code.op{o, d}, u, js2)):
  Inr{Inr{Wa.run.up(bs, Fl.State{Fl.Code.op{o, d}, u, js2}, Fl.Step.wrong{}, Fl.Step.wrong{}, e, (0n, {==}))}}

def one.length(+e: Fl.Val, +v: Fl.Val, +n: Nat, +l: {Fl.Val.length(e) == n : Nat}) -> {Fl.Val.length(Fl.Val.append(e, A.One(v))) == 1n+n : Nat}:
  %l : {Fl.Val.length(Fl.Val.append(e, A.One(v))) == 1n+_ : Nat}
  Equal.trans(Nat, Fl.Val.length(Fl.Val.append(e, A.One(v))), Nat.add(Fl.Val.length(e), 1n), 1n+Fl.Val.length(e), Vs.length.append(e, A.One(v)), K.add.comm(Fl.Val.length(e), 1n))

def cell.on(+bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +n: Nat, +l: {Fl.Val.length(e) == n : Nat}, +s: A.Same(hs, e, u), +g: Te.Terms(True{}, u, e), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)),
  +x: Fl.Val, +fu: {Fl.Op.is_fine(o, u) == True{} : Bool}, +ru: {Fl.Op.run(o, u) == Some{x} : A.MV()}, w: Te.Got(Fl.Op.run(o, e)), ih: After(d, bs, Con{n, hs}, 1n+n, js, js2)) -> Out(1n+O.depth(d), bs, Wa.St(Fl.Code.op{o, d}, e, js), hs, Wa.St(Fl.Code.op{o, d}, u, js2)):
  (+v, +re) = w
  +fe = {Te.cell.fine(True{}, u, e, o, g, {==}, c, fu) : {Fl.Op.is_fine(o, e) == True{} : Bool}}
  +ln = {Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), A.same.length(hs, e, u, s)) : {Fl.Val.length(u) == Fl.Val.length(e) : Nat}}
  +es = {Re.cell.step(bs, o, d, e, js, True{}, Some{v}, fe, re) : {Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}) == Wa.St(d, Fl.Val.append(e, A.One(v)), js) : Fl.Step}}
  up(O.depth(d), bs, Fl.State{Fl.Code.op{o, d}, e, js}, Wa.St(d, Fl.Val.append(e, A.One(v)), js), Fl.State{Fl.Code.op{o, d}, u, js2}, Wa.St(d, Fl.Val.append(u, A.One(x)), js2), hs, Con{n, hs}, es, Re.cell.step(bs, o, d, u, js2, True{}, Some{x}, fu, ru),
    +k => Sk.cell.sticks(k, bs, o, d, e, hs, js, n, Wa.St(d, Fl.Val.append(e, A.One(v)), js), l, p, c, es),
    ih(Fl.Val.append(e, A.One(v)))(Fl.Val.append(u, A.One(x)))(one.length(e, v, n, l))((%l : A.Same(Con{_, hs}, Fl.Val.append(e, A.One(v)), Fl.Val.append(u, A.One(x))); A.same.cell(hs, e, u, v, x, s)))(
      Te.terms.cell(True{}, u, e, x, v, ln, g, Te.cell.term(u, e, o, x, v, ru, re, c, fe))))

def cell(fu: Bool, mu: A.MV(), +bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +n: Nat, +l: {Fl.Val.length(e) == n : Nat}, +s: A.Same(hs, e, u), +g: Te.Terms(True{}, u, e), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)),
  +ef: {Fl.Op.is_fine(o, u) == fu : Bool}, +er: {Fl.Op.run(o, u) == mu : A.MV()}, ih: After(d, bs, Con{n, hs}, 1n+n, js, js2)) -> Out(1n+O.depth(d), bs, Wa.St(Fl.Code.op{o, d}, e, js), hs, Wa.St(Fl.Code.op{o, d}, u, js2)):
  match fu mu:
    case True{} Some{+x}:
      cell.on(bs, o, d, hs, e, u, js, js2, n, l, s, g, p, c, x, ef, er, Te.cell.got(u, e, o, x, Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), A.same.length(hs, e, u, s)), c, er), ih)
    case True{} None{}:
      cell.wrong(1n+O.depth(d), bs, o, d, hs, Wa.St(Fl.Code.op{o, d}, e, js), u, js2, Re.cell.step(bs, o, d, u, js2, True{}, None{}, ef, er))
    case False{} +m:
      cell.wrong(1n+O.depth(d), bs, o, d, hs, Wa.St(Fl.Code.op{o, d}, e, js), u, js2, Re.cell.step(bs, o, d, u, js2, False{}, m, ef, er))

# The push
# --------

def none.has(m: A.MV(), h: {False{} == Te.Has(m) : Bool}) -> {m == None{} : A.MV()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      K.ft({Some{x} == None{} : A.MV()}, Equal.sym(Bool, False{}, True{}, h))

def push(m: A.MV(), +bs: Bs(), +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +ln: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}, +q: {Fl.Atom.vals(e, as) == m : A.MV()}) ->
  Out(0n, bs, Wa.St(Fl.Code.push{f, as, d}, e, js), hs, Wa.St(Fl.Code.push{f, as, d}, u, js2)):
  match m:
    case Some{+x}:
      Inl{(%Equal.sym(A.MV(), Fl.Atom.vals(e, as), Some{x}, q) : A.T(Maybe.is_some(&2, Fl.Val, _)); {==})}
    case None{}:
      +n = {none.has(Fl.Atom.vals(u, as), (%q : {Te.Has(_) == Te.Has(Fl.Atom.vals(u, as)) : Bool}; Te.atoms.some(e, u, as, ln))) : {Fl.Atom.vals(u, as) == None{} : A.MV()}}
      Inr{Inr{(1n, (%Equal.sym(A.MV(), Fl.Atom.vals(u, as), None{}, n) : {Fl.Step.with(_, vs => Fl.Step.next{Fl.State{d, u, Con{Fl.Frame{f, vs}, js2}}}) == Fl.Step.wrong{} : Fl.Step}; {==}))}}

# The walk
# --------

def is.there(b: Bool, +hs: Nc.Holes(), +h1: Nc.Holes(), e: {Nc.Holes.when(b, hs) == Some{h1} : Maybe<&2, Nc.Holes()>}) -> K.P2({b == True{} : Bool}, {hs == h1 : Nc.Holes()}):
  match b:
    case True{}:
      ({==}, K.some.inj(Nc.Holes(), hs, h1, e))
    case False{}:
      K.none.some(Nc.Holes(), K.P2({False{} == True{} : Bool}, {hs == h1 : Nc.Holes()}), h1, e)

# an instruction that uses the atom a
def uses(-i: Fl.Code -> Fl.Code, +c: Fl.Code, +a: Fl.Atom, +d: Fl.Code, +ec: {i(d) == c : Fl.Code}, +bs: Bs(), +hs: Nc.Holes(), +h1: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +n: Nat, +m: Nat, +l: {Fl.Val.length(e) == n : Nat}, x: F.Instr(i, e, m), h: K.P2({Nc.Atom.is_there(a, hs) == True{} : Bool}, {hs == h1 : Nc.Holes()}),
  head: {Ac.Head(c, hs) == Nc.Atom.is_there(a, hs) : Bool}, +s: A.Same(hs, e, u), +g: Te.Terms(True{}, u, e), ih: After(d, bs, h1, Nat.add(m, n), js, js2)) -> Out(1n+O.depth(d), bs, Wa.St(c, e, js), hs, Wa.St(c, u, js2)):
  (+t, +eh) = h
  instr(i, c, d, ec, bs, hs, e, u, js, js2, Nat.add(m, n), m, x, Equal.trans(Bool, Ac.Head(c, hs), Nc.Atom.is_there(a, hs), True{}, head, t), s, g, (%Equal.sym(Nat, Fl.Val.length(e), n, l) : {Nat.add(m, _) == Nat.add(m, n) : Nat}; {==}),
    (%Equal.sym(Nc.Holes(), hs, h1, eh) : After(d, bs, _, Nat.add(m, n), js, js2); ih))

def op(t: Bool, z: Bool, +o: Fl.Op, +d: Fl.Code, +bs: Bs(), +hs: Nc.Holes(), +h1: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +n: Nat, +l: {Fl.Val.length(e) == n : Nat}, +et: {Nc.Op.is_there(o, hs) == t : Bool}, +ez: {Nc.Op.is_cell(o) == z : Bool},
  h: {Nc.Op.holes.if(t, z, n, hs) == Some{h1} : Maybe<&2, Nc.Holes()>}, +s: A.Same(hs, e, u), +g: Te.Terms(True{}, u, e), ih: After(d, bs, h1, 1n+n, js, js2)) -> Out(1n+O.depth(d), bs, Wa.St(Fl.Code.op{o, d}, e, js), hs, Wa.St(Fl.Code.op{o, d}, u, js2)):
  match t z:
    case True{} _:
      instr(x => Fl.Code.op{o, x}, Fl.Code.op{o, d}, d, {==}, bs, hs, e, u, js, js2, 1n+n, 1n, F.op.instr(o, e), et, s, g, (%Equal.sym(Nat, Fl.Val.length(e), n, l) : {1n+_ == 1n+n : Nat}; {==}),
        (%Equal.sym(Nc.Holes(), hs, h1, K.some.inj(Nc.Holes(), hs, h1, h)) : After(d, bs, _, 1n+n, js, js2); ih))
    case False{} True{}:
      cell(Fl.Op.is_fine(o, u), Fl.Op.run(o, u), bs, o, d, hs, e, u, js, js2, n, l, s, g, et, ez, {==}, {==}, (%Equal.sym(Nc.Holes(), Con{n, hs}, h1, K.some.inj(Nc.Holes(), Con{n, hs}, h1, h)) : After(d, bs, _, 1n+n, js, js2); ih))
    case False{} False{}:
      K.none.some(Nc.Holes(), Out(1n+O.depth(d), bs, Wa.St(Fl.Code.op{o, d}, e, js), hs, Wa.St(Fl.Code.op{o, d}, u, js2)), h1, h)

# FACT
def walk(c: Fl.Code, +bs: Bs(), +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +n: Nat, +l: {Fl.Val.length(e) == n : Nat}, +end: Cu.End, +r: Fl.Code, +s: A.Same(hs, e, u), +g: Te.Terms(True{}, u, e), +q: {Cu.Code.cut(c, n, hs, end) == Some{r} : O.MC()}) ->
  Out(O.depth(c), bs, Wa.St(c, e, js), hs, Wa.St(c, u, js2)):
  match c:
    case Fl.Code.push{+f, +as, +d}:
      push(Fl.Atom.vals(e, as), bs, f, as, d, hs, e, u, js, js2, A.same.length(hs, e, u, s), {==})
    case Fl.Code.op{+o, +d}:
      O.next.use(Nc.Op.holes(o, n, hs), d, 1n+n, end, Out(O.depth(Fl.Code.op{o, d}), bs, Wa.St(Fl.Code.op{o, d}, e, js), hs, Wa.St(Fl.Code.op{o, d}, u, js2)), O.next.of(Nc.Op.holes(o, n, hs), x => Fl.Code.op{o, x}, d, 1n+n, end, r, q), +h1 => +a1 => +r1 => +q1 =>
        op(Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), o, d, bs, hs, h1, e, u, js, js2, n, l, {==}, {==}, a1, s, g, +w => +v => +l2 => +s2 => +g2 => walk(d, bs, h1, w, v, js, js2, 1n+n, l2, end, r1, s2, g2, q1)))
    case Fl.Code.open{+a, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, 2n+n, end, Out(O.depth(Fl.Code.open{a, d}), bs, Wa.St(Fl.Code.open{a, d}, e, js), hs, Wa.St(Fl.Code.open{a, d}, u, js2)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), x => Fl.Code.open{a, x}, d, 2n+n, end, r, q), +h1 => +a1 => +r1 => +q1 =>
        uses(x => Fl.Code.open{a, x}, Fl.Code.open{a, d}, a, d, {==}, bs, hs, h1, e, u, js, js2, n, 2n, l, F.open.instr(a, e), is.there(Nc.Atom.is_there(a, hs), hs, h1, a1), {==}, s, g, +w => +v => +l2 => +s2 => +g2 => walk(d, bs, h1, w, v, js, js2, 2n+n, l2, end, r1, s2, g2, q1)))
    case Fl.Code.split{+z, +a, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, 2n+n, end, Out(O.depth(Fl.Code.split{z, a, d}), bs, Wa.St(Fl.Code.split{z, a, d}, e, js), hs, Wa.St(Fl.Code.split{z, a, d}, u, js2)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), x => Fl.Code.split{z, a, x}, d, 2n+n, end, r, q), +h1 => +a1 => +r1 => +q1 =>
        uses(x => Fl.Code.split{z, a, x}, Fl.Code.split{z, a, d}, a, d, {==}, bs, hs, h1, e, u, js, js2, n, 2n, l, F.split.instr(z, a, e), is.there(Nc.Atom.is_there(a, hs), hs, h1, a1), {==}, s, g, +w => +v => +l2 => +s2 => +g2 => walk(d, bs, h1, w, v, js, js2, 2n+n, l2, end, r1, s2, g2, q1)))
    case Fl.Code.unpair{+a, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, 3n+n, end, Out(O.depth(Fl.Code.unpair{a, d}), bs, Wa.St(Fl.Code.unpair{a, d}, e, js), hs, Wa.St(Fl.Code.unpair{a, d}, u, js2)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), x => Fl.Code.unpair{a, x}, d, 3n+n, end, r, q), +h1 => +a1 => +r1 => +q1 =>
        uses(x => Fl.Code.unpair{a, x}, Fl.Code.unpair{a, d}, a, d, {==}, bs, hs, h1, e, u, js, js2, n, 3n, l, F.unpair.instr(a, e), is.there(Nc.Atom.is_there(a, hs), hs, h1, a1), {==}, s, g, +w => +v => +l2 => +s2 => +g2 => walk(d, bs, h1, w, v, js, js2, 3n+n, l2, end, r1, s2, g2, q1)))
    case Fl.Code.pair{+z, +a, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, 2n+n, end, Out(O.depth(Fl.Code.pair{z, a, d}), bs, Wa.St(Fl.Code.pair{z, a, d}, e, js), hs, Wa.St(Fl.Code.pair{z, a, d}, u, js2)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), x => Fl.Code.pair{z, a, x}, d, 2n+n, end, r, q), +h1 => +a1 => +r1 => +q1 =>
        uses(x => Fl.Code.pair{z, a, x}, Fl.Code.pair{z, a, d}, a, d, {==}, bs, hs, h1, e, u, js, js2, n, 2n, l, F.pair.instr(z, a, e), is.there(Nc.Atom.is_there(a, hs), hs, h1, a1), {==}, s, g, +w => +v => +l2 => +s2 => +g2 => walk(d, bs, h1, w, v, js, js2, 2n+n, l2, end, r1, s2, g2, q1)))
    case Fl.Code.data{+a, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, n, end, Out(O.depth(Fl.Code.data{a, d}), bs, Wa.St(Fl.Code.data{a, d}, e, js), hs, Wa.St(Fl.Code.data{a, d}, u, js2)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), x => Fl.Code.data{a, x}, d, n, end, r, q), +h1 => +a1 => +r1 => +q1 =>
        uses(x => Fl.Code.data{a, x}, Fl.Code.data{a, d}, a, d, {==}, bs, hs, h1, e, u, js, js2, n, 0n, l, F.data.instr(a, e), is.there(Nc.Atom.is_there(a, hs), hs, h1, a1), {==}, s, g, +w => +v => +l2 => +s2 => +g2 => walk(d, bs, h1, w, v, js, js2, n, l2, end, r1, s2, g2, q1)))
    case Fl.Code.rfl{+a, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, n, end, Out(O.depth(Fl.Code.rfl{a, d}), bs, Wa.St(Fl.Code.rfl{a, d}, e, js), hs, Wa.St(Fl.Code.rfl{a, d}, u, js2)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), x => Fl.Code.rfl{a, x}, d, n, end, r, q), +h1 => +a1 => +r1 => +q1 =>
        uses(x => Fl.Code.rfl{a, x}, Fl.Code.rfl{a, d}, a, d, {==}, bs, hs, h1, e, u, js, js2, n, 0n, l, F.rfl.instr(a, e), is.there(Nc.Atom.is_there(a, hs), hs, h1, a1), {==}, s, g, +w => +v => +l2 => +s2 => +g2 => walk(d, bs, h1, w, v, js, js2, n, l2, end, r1, s2, g2, q1)))
    case Fl.Code.norm{+a, +d}:
      O.next.use(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), d, 1n+n, end, Out(O.depth(Fl.Code.norm{a, d}), bs, Wa.St(Fl.Code.norm{a, d}, e, js), hs, Wa.St(Fl.Code.norm{a, d}, u, js2)), O.next.of(Nc.Holes.when(Nc.Atom.is_there(a, hs), hs), x => Fl.Code.norm{a, x}, d, 1n+n, end, r, q), +h1 => +a1 => +r1 => +q1 =>
        uses(x => Fl.Code.norm{a, x}, Fl.Code.norm{a, d}, a, d, {==}, bs, hs, h1, e, u, js, js2, n, 1n, l, F.norm.instr(a, e), is.there(Nc.Atom.is_there(a, hs), hs, h1, a1), {==}, s, g, +w => +v => +l2 => +s2 => +g2 => walk(d, bs, h1, w, v, js, js2, 1n+n, l2, end, r1, s2, g2, q1)))
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.mat{x0, x1, x2, x3}), bs, Wa.St(Fl.Code.mat{x0, x1, x2, x3}, e, js), hs, Wa.St(Fl.Code.mat{x0, x1, x2, x3}, u, js2)), r, q)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.arm{x0, x1, x2, x3, x4, x5}), bs, Wa.St(Fl.Code.arm{x0, x1, x2, x3, x4, x5}, e, js), hs, Wa.St(Fl.Code.arm{x0, x1, x2, x3, x4, x5}, u, js2)), r, q)
    case Fl.Code.more{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.more{x0, x1, x2}), bs, Wa.St(Fl.Code.more{x0, x1, x2}, e, js), hs, Wa.St(Fl.Code.more{x0, x1, x2}, u, js2)), r, q)
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.num{x0, x1, x2, x3}), bs, Wa.St(Fl.Code.num{x0, x1, x2, x3}, e, js), hs, Wa.St(Fl.Code.num{x0, x1, x2, x3}, u, js2)), r, q)
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.test{x0, x1, x2, x3, x4}), bs, Wa.St(Fl.Code.test{x0, x1, x2, x3, x4}, e, js), hs, Wa.St(Fl.Code.test{x0, x1, x2, x3, x4}, u, js2)), r, q)
    case Fl.Code.len{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.len{x0, x1, x2}), bs, Wa.St(Fl.Code.len{x0, x1, x2}, e, js), hs, Wa.St(Fl.Code.len{x0, x1, x2}, u, js2)), r, q)
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.at{x0, x1, x2, x3, x4}), bs, Wa.St(Fl.Code.at{x0, x1, x2, x3, x4}, e, js), hs, Wa.St(Fl.Code.at{x0, x1, x2, x3, x4}, u, js2)), r, q)
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.put{x0, x1, x2, x3, x4, x5}), bs, Wa.St(Fl.Code.put{x0, x1, x2, x3, x4, x5}, e, js), hs, Wa.St(Fl.Code.put{x0, x1, x2, x3, x4, x5}, u, js2)), r, q)
    case Fl.Code.ret{+x0}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.ret{x0}), bs, Wa.St(Fl.Code.ret{x0}, e, js), hs, Wa.St(Fl.Code.ret{x0}, u, js2)), r, q)
    case Fl.Code.eval{+x0}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.eval{x0}), bs, Wa.St(Fl.Code.eval{x0}, e, js), hs, Wa.St(Fl.Code.eval{x0}, u, js2)), r, q)
    case Fl.Code.app{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.app{x0, x1, x2}), bs, Wa.St(Fl.Code.app{x0, x1, x2}, e, js), hs, Wa.St(Fl.Code.app{x0, x1, x2}, u, js2)), r, q)
    case Fl.Code.apply{+x0, +x1, +x2}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.apply{x0, x1, x2}), bs, Wa.St(Fl.Code.apply{x0, x1, x2}, e, js), hs, Wa.St(Fl.Code.apply{x0, x1, x2}, u, js2)), r, q)
    case Fl.Code.jump{+x0, +x1}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.jump{x0, x1}), bs, Wa.St(Fl.Code.jump{x0, x1}, e, js), hs, Wa.St(Fl.Code.jump{x0, x1}, u, js2)), r, q)
    case Fl.Code.min{+x0, +x1}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.min{x0, x1}), bs, Wa.St(Fl.Code.min{x0, x1}, e, js), hs, Wa.St(Fl.Code.min{x0, x1}, u, js2)), r, q)
    case Fl.Code.stuck{}:
      K.none.some(Fl.Code, Out(O.depth(Fl.Code.stuck{}), bs, Wa.St(Fl.Code.stuck{}, e, js), hs, Wa.St(Fl.Code.stuck{}, u, js2)), r, q)
