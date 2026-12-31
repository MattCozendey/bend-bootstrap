# The walk comes to B
# ===================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Nt
import ../calls.bend as Nc
import ./alike.bend as A
import ./terms.bend as Te
import ./acts.bend as Ac
import ./scan.bend as Sc
import ./walk.bend as Wa

# The values of the frame g
# -------------------------

def Cons(+a: A.MV(), +b: A.MV(), +w: Fl.Val) -> Data:
  A.Ex(Fl.Val, x => A.Ex(Fl.Val, xs => K.P2({a == Some{x} : A.MV()}, K.P2({b == Some{xs} : A.MV()}, {Fl.Val.con{x, xs} == w : Fl.Val}))))

def cons.of(a: A.MV(), b: A.MV(), +w: Fl.Val, h: {Fl.Atom.vals.con(a, b) == Some{w} : A.MV()}) -> Cons(a, b, w):
  match a b:
    case Some{+x} Some{+y}:
      (x, (y, ({==}, ({==}, K.some.inj(Fl.Val, Fl.Val.con{x, y}, w, h)))))
    case Some{+x} None{}:
      K.none.some(Fl.Val, Cons(Some{x}, None{}, w), w, h)
    case None{} Some{+y}:
      K.none.some(Fl.Val, Cons(None{}, Some{y}, w), w, h)
    case None{} None{}:
      K.none.some(Fl.Val, Cons(None{}, None{}, w), w, h)

def has.zero(b: Bool, +i: Nat, +ks: Nc.Holes(), h: A.F(Nc.Holes.has(Nc.Holes.add(b, i, ks), Nat.add(i, 0n)))) -> A.T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff(A.T(False{}), Equal.trans(Bool, False{}, Nat.is_eq(i, Nat.add(i, 0n)), True{},
        Equal.sym(Bool, Nat.is_eq(i, Nat.add(i, 0n)), False{}, A.or.fl(Nat.is_eq(i, Nat.add(i, 0n)), Nc.Holes.has(ks, Nat.add(i, 0n)), h)),
        (%Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : {Nat.is_eq(i, _) == True{} : Bool}; K.eq.refl(i))))

def has.succ.if(b: Bool, +i: Nat, +j: Nat, +ks: Nc.Holes(), h: A.F(Nc.Holes.has(Nc.Holes.add(b, i, ks), j))) -> A.F(Nc.Holes.has(ks, j)):
  match b:
    case True{}:
      h
    case False{}:
      A.or.fr(Nat.is_eq(i, j), Nc.Holes.has(ks, j), h)

def has.succ(+b: Bool, +i: Nat, +j: Nat, +ks: Nc.Holes(), h: A.F(Nc.Holes.has(Nc.Holes.add(b, i, ks), Nat.add(i, 1n+j)))) -> A.F(Nc.Holes.has(ks, 1n+Nat.add(i, j))):
  %K.add.succ(i, j) : A.F(Nc.Holes.has(ks, _))
  has.succ.if(b, i, Nat.add(i, 1n+j), ks, h)

# ws and ws2 are the same values, but for those of as that are not there
def Kept(+hs: Nc.Holes(), +as: List<&2, Fl.Atom>, +i: Nat, +ws: Fl.Val, +ws2: Fl.Val) -> Type:
  {Fl.Val.length(ws) == Fl.Val.length(ws2) : Nat} &
    (@+j: Nat -> A.F(Nc.Holes.has(Nc.Holes.kept(as, i, hs), Nat.add(i, j))) -> {Fl.Val.at(ws, j) == Fl.Val.at(ws2, j) : A.MV()})

def kept.at(+hs: Nc.Holes(), +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +i: Nat, +x: Fl.Val, +xs: Fl.Val, +y: Fl.Val, +ys: Fl.Val, j: Nat,
  f: A.T(Nc.Atom.is_there(a, hs)) -> {Some{x} == Some{y} : A.MV()},
  g: @+j: Nat -> A.F(Nc.Holes.has(Nc.Holes.kept(rest, 1n+i, hs), Nat.add(1n+i, j))) -> {Fl.Val.at(xs, j) == Fl.Val.at(ys, j) : A.MV()},
  h: A.F(Nc.Holes.has(Nc.Holes.kept(Con{a, rest}, i, hs), Nat.add(i, j)))) -> {Fl.Val.at(Fl.Val.con{x, xs}, j) == Fl.Val.at(Fl.Val.con{y, ys}, j) : A.MV()}:
  match j:
    case 0n:
      f(has.zero(Nc.Atom.is_there(a, hs), i, Nc.Holes.kept(rest, 1n+i, hs), h))
    case 1n+(+p):
      g(p, has.succ(Nc.Atom.is_there(a, hs), i, p, Nc.Holes.kept(rest, 1n+i, hs), h))

def both.vals(-x: Fl.Val, -y: Fl.Val, -a: A.MV(), -b: A.MV(), ea: {a == Some{x} : A.MV()}, eb: {b == Some{y} : A.MV()}, h: {a == b : A.MV()}) -> {Some{x} == Some{y} : A.MV()}:
  K.trans3(A.MV(), Some{x}, a, b, Some{y}, Equal.sym(A.MV(), a, Some{x}, ea), h, eb)

def kept.next(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +i: Nat, +x: Fl.Val, +xs: Fl.Val, +y: Fl.Val, +ys: Fl.Val, +s: A.Same(hs, e, u),
  +ex: {Fl.Atom.val(e, a) == Some{x} : A.MV()}, +ey: {Fl.Atom.val(u, a) == Some{y} : A.MV()}, k: Kept(hs, rest, 1n+i, xs, ys)) -> Kept(hs, Con{a, rest}, i, Fl.Val.con{x, xs}, Fl.Val.con{y, ys}):
  (n, f) = k
  (Equal.cong(Nat, Nat, z => 1n+z, Fl.Val.length(xs), Fl.Val.length(ys), n), +j => q => kept.at(hs, a, rest, i, x, xs, y, ys, j,
    t => both.vals(x, y, Fl.Atom.val(e, a), Fl.Atom.val(u, a), ex, ey, Te.atom.same(hs, e, u, a, s, t)), f, q))

def kept.con(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +i: Nat, +ws: Fl.Val, +ws2: Fl.Val, +s: A.Same(hs, e, u),
  h: Cons(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), ws), g: Cons(Fl.Atom.val(u, a), Fl.Atom.vals(u, rest), ws2),
  ih: @+xs: Fl.Val -> @+ys: Fl.Val -> {Fl.Atom.vals(e, rest) == Some{xs} : A.MV()} -> {Fl.Atom.vals(u, rest) == Some{ys} : A.MV()} -> Kept(hs, rest, 1n+i, xs, ys)) ->
  Kept(hs, Con{a, rest}, i, ws, ws2):
  (+x, (+xs, (+ex, (rx, ew)))) = h
  (+y, (+ys, (+ey, (ry, ew2)))) = g
  %ew : Kept(hs, Con{a, rest}, i, _, ws2)
  %ew2 : Kept(hs, Con{a, rest}, i, Fl.Val.con{x, xs}, _)
  kept.next(hs, e, u, a, rest, i, x, xs, y, ys, s, ex, ey, ih(xs, ys, rx, ry))

def kept.same(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, as: List<&2, Fl.Atom>, +i: Nat, +ws: Fl.Val, +ws2: Fl.Val, +s: A.Same(hs, e, u), h: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()}, g: {Fl.Atom.vals(u, as) == Some{ws2} : A.MV()}) ->
  Kept(hs, as, i, ws, ws2):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, ws, h) : Kept(hs, Nil{}, i, _, ws2)
      %K.some.inj(Fl.Val, Fl.Val.nil{}, ws2, g) : Kept(hs, Nil{}, i, Fl.Val.nil{}, _)
      ({==}, +j => _ => {==})
    case Con{+a, +rest}:
      kept.con(hs, e, u, a, rest, i, ws, ws2, s, cons.of(Fl.Atom.val(e, a), Fl.Atom.vals(e, rest), ws, h), cons.of(Fl.Atom.val(u, a), Fl.Atom.vals(u, rest), ws2, g),
        +xs => +ys => p => q => kept.same(hs, e, u, rest, 1n+i, xs, ys, s, p, q))

def frame.at(+ks: Nc.Holes(), +ws: Fl.Val, +ws2: Fl.Val, i: Nat, f: @+j: Nat -> A.F(Nc.Holes.has(ks, Nat.add(1n, j))) -> {Fl.Val.at(ws, j) == Fl.Val.at(ws2, j) : A.MV()},
  h: A.F(Nc.Holes.has(Con{0n, ks}, i))) -> {Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, ws}, i) == Fl.Val.at(Fl.Val.con{Fl.Val.opq{}, ws2}, i) : A.MV()}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      f(p, h)

# the frame g has the same values, but for its holes
def frame.same(+hs: Nc.Holes(), +as: List<&2, Fl.Atom>, +ws: Fl.Val, +ws2: Fl.Val, k: Kept(hs, as, 1n, ws, ws2)) ->
  A.Same(Nc.Holes.frame(as, hs), Fl.Val.con{Fl.Val.opq{}, ws}, Fl.Val.con{Fl.Val.opq{}, ws2}):
  (n, f) = k
  A.same.of(Nc.Holes.frame(as, hs), Fl.Val.con{Fl.Val.opq{}, ws}, Fl.Val.con{Fl.Val.opq{}, ws2},
    (Equal.cong(Nat, Nat, z => 1n+z, Fl.Val.length(ws), Fl.Val.length(ws2), n), +i => h => frame.at(Nc.Holes.kept(as, 1n, hs), ws, ws2, i, f, h)))

# A push
# ------

# what the walk does at a push. ok: the code d is a B. m: the values of the frame
def Pushed(ok: Bool, m: A.MV(), +n: Nat, +bs: List<&2, Fl.Block>, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs()) -> Wa.MB():
  +m2 = m
  Nc.Beside.or(Nc.Beside.with(ok, m2, g, as, d, e, hs, js), Some{hs}, h => Nc.Beside.find(n, bs, Fl.Step.with(m2, vs => Wa.St(d, e, Con{Fl.Frame{g, vs}, js})), h))

def Is.b(+d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes()) -> Bool:
  Nc.Reads.is_beside(Nc.Code.scan(d, Fl.Val.length(e), hs, Nil{}))

def pushed(+n: Nat, +bs: List<&2, Fl.Block>, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +ok: Bool, +m: A.MV(),
  p: {Is.b(d, e, hs) == ok : Bool}, q: {Fl.Atom.vals(e, as) == m : A.MV()}) ->
  {Nc.Beside.find(1n+n, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), hs) == Pushed(ok, m, n, bs, g, as, d, e, hs, js) : Wa.MB()}:
  %p : {Nc.Beside.find(1n+n, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), hs) == Pushed(_, m, n, bs, g, as, d, e, hs, js) : Wa.MB()}
  %q : {Nc.Beside.find(1n+n, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), hs) == Pushed(Is.b(d, e, hs), _, n, bs, g, as, d, e, hs, js) : Wa.MB()}
  {==}

def push.on(+bs: List<&2, Fl.Block>, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +ws: Fl.Val, +fs: Ac.Fs(), q: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()}) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.push{g, as, d}, e, fs}) == Wa.St(d, e, Con{Fl.Frame{g, ws}, fs}) : Fl.Step}:
  %Equal.sym(A.MV(), Fl.Atom.vals(e, as), Some{ws}, q) : {Fl.Step.with(_, vs => Wa.St(d, e, Con{Fl.Frame{g, vs}, fs})) == Wa.St(d, e, Con{Fl.Frame{g, ws}, fs}) : Fl.Step}
  {==}

def same.b(+d: Fl.Code, +e: Fl.Val, +u: Fl.Val, +hs: Nc.Holes(), +ok: Bool, n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}, p: {Is.b(d, e, hs) == ok : Bool}) -> {Is.b(d, u, hs) == ok : Bool}:
  %n : {Nc.Reads.is_beside(Nc.Code.scan(d, _, hs, Nil{})) == ok : Bool}
  p

# both environments have the values of the frame
def push.go(ok: Bool, +m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +g0: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(),
  +ws: Fl.Val, +ws2: Fl.Val, +s: A.Same(hs, e, u), ts: Te.Terms(g, e, u), +p: {Is.b(d, e, hs) == ok : Bool}, +q: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()}, +q2: {Fl.Atom.vals(u, as) == Some{ws2} : A.MV()},
  h: {Pushed(ok, Some{ws}, m, bs, g0, as, d, e, hs, js) == Some{b} : Wa.MB()}, ih: Wa.Walk(m, bs, g, b)) -> Wa.Walks(1n+m, bs, hs, g, Fl.Code.push{g0, as, d}, u, js2, b):
  match ok:
    case True{}:
      Inr{(Nc.Beside{d, u, hs, Fl.Frame{g0, ws2}, Nc.Holes.frame(as, hs), js2},
        (pushed(m, bs, g0, as, d, u, hs, js2, True{}, Some{ws2}, same.b(d, e, u, hs, True{}, A.same.length(hs, e, u, s), p), q2),
          ((%K.some.inj(Nc.Beside, Nc.Beside{d, e, hs, Fl.Frame{g0, ws}, Nc.Holes.frame(as, hs), js}, b, h) : Wa.Like(_, Nc.Beside{d, u, hs, Fl.Frame{g0, ws2}, Nc.Holes.frame(as, hs), js2});
            ({==}, ({==}, ({==}, ({==}, (s, frame.same(hs, as, ws, ws2, kept.same(hs, e, u, as, 1n, ws, ws2, s, q, q2)))))))),
            +fs => (1n, push.on(bs, g0, as, d, u, ws2, Wa.On(js2, fs), q2)))))}
    case False{}:
      Wa.walked.up(m, bs, hs, hs, g, Fl.Code.push{g0, as, d}, u, js2, d, u, Con{Fl.Frame{g0, ws2}, js2}, b,
        pushed(m, bs, g0, as, d, u, hs, js2, False{}, Some{ws2}, same.b(d, e, u, hs, False{}, A.same.length(hs, e, u, s), p), q2),
        +fs => push.on(bs, g0, as, d, u, ws2, Wa.On(js2, fs), q2),
        ih(d, hs, e, u, Con{Fl.Frame{g0, ws}, js}, Con{Fl.Frame{g0, ws2}, js2}, s, ts, h))

def push.got(+m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +g0: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(),
  +ws: Fl.Val, w: Te.Got(Fl.Atom.vals(u, as)), +s: A.Same(hs, e, u), ts: Te.Terms(g, e, u), +q: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()},
  h: {Pushed(Is.b(d, e, hs), Some{ws}, m, bs, g0, as, d, e, hs, js) == Some{b} : Wa.MB()}, ih: Wa.Walk(m, bs, g, b)) -> Wa.Walks(1n+m, bs, hs, g, Fl.Code.push{g0, as, d}, u, js2, b):
  (+ws2, q2) = w
  push.go(Is.b(d, e, hs), m, bs, g, b, g0, as, d, hs, e, u, js, js2, ws, ws2, s, ts, {==}, q, q2, h, ih)

def pushed.none(ok: Bool, +n: Nat, +bs: List<&2, Fl.Block>, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs()) -> {Pushed(ok, None{}, n, bs, g, as, d, e, hs, js) == None{} : Wa.MB()}:
  match ok:
    case True{}:
      Wa.find.wrong(n, bs, hs)
    case False{}:
      Wa.find.wrong(n, bs, hs)

def vals.got(+e: Fl.Val, +u: Fl.Val, +as: List<&2, Fl.Atom>, +ws: Fl.Val, +n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}, q: {Fl.Atom.vals(e, as) == Some{ws} : A.MV()}) -> Te.Got(Fl.Atom.vals(u, as)):
  Te.got(Fl.Atom.vals(u, as), (%Te.atoms.some(e, u, as, n) : A.T(_); %Equal.sym(A.MV(), Fl.Atom.vals(e, as), Some{ws}, q) : A.T(Te.Has(_)); {==}))

def push.walk(v: A.MV(), +m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +g0: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(),
  +s: A.Same(hs, e, u), ts: Te.Terms(g, e, u), +q: {Fl.Atom.vals(e, as) == v : A.MV()}, h: {Pushed(Is.b(d, e, hs), v, m, bs, g0, as, d, e, hs, js) == Some{b} : Wa.MB()}, ih: Wa.Walk(m, bs, g, b)) ->
  Wa.Walks(1n+m, bs, hs, g, Fl.Code.push{g0, as, d}, u, js2, b):
  match v:
    case Some{+ws}:
      push.got(m, bs, g, b, g0, as, d, hs, e, u, js, js2, ws, vals.got(e, u, as, ws, A.same.length(hs, e, u, s), q), s, ts, q, h, ih)
    case None{}:
      K.none.some(Nc.Beside, Wa.Walks(1n+m, bs, hs, g, Fl.Code.push{g0, as, d}, u, js2, b), b,
        Equal.trans(Wa.MB(), None{}, Pushed(Is.b(d, e, hs), None{}, m, bs, g0, as, d, e, hs, js), Some{b},
          Equal.sym(Wa.MB(), Pushed(Is.b(d, e, hs), None{}, m, bs, g0, as, d, e, hs, js), None{}, pushed.none(Is.b(d, e, hs), m, bs, g0, as, d, e, hs, js)), h))

# A cell with a hole in it
# ------------------------

def Cell(b: Bool, m: A.MV(), +d: Fl.Code, +e: Fl.Val, +fs: Ac.Fs()) -> Fl.Step:
  Ac.Gate(b, Fl.Step.with(m, v => Wa.St(d, Fl.Val.append(e, A.One(v)), fs)))

def cell.snoc(m: A.MV(), +d: Fl.Code, +e: Fl.Val, +fs: Ac.Fs()) -> {Fl.Step.with(m, v => Wa.St(d, Fl.Val.snoc(e, v), fs)) == Fl.Step.with(m, v => Wa.St(d, Fl.Val.append(e, A.One(v)), fs)) : Fl.Step}:
  match m:
    case Some{+v}:
      Equal.cong(Fl.Val, Fl.Step, z => Wa.St(d, z, fs), Fl.Val.snoc(e, v), Fl.Val.append(e, A.One(v)), Ac.one.snoc(e, v))
    case None{}:
      {==}

def cell.step(+bs: List<&2, Fl.Block>, +o: Fl.Op, +d: Fl.Code, +e: Fl.Val, +fs: Ac.Fs(), +b: Bool, +m: A.MV(), p: {Fl.Op.is_fine(o, e) == b : Bool}, q: {Fl.Op.run(o, e) == m : A.MV()}) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, fs}) == Cell(b, m, d, e, fs) : Fl.Step}:
  %p : {Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, fs}) == Cell(_, m, d, e, fs) : Fl.Step}
  %q : {Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, fs}) == Cell(Fl.Op.is_fine(o, e), _, d, e, fs) : Fl.Step}
  %cell.snoc(Fl.Op.run(o, e), d, e, fs) : {Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, fs}) == Ac.Gate(Fl.Op.is_fine(o, e), _) : Fl.Step}
  Ac.step.gate(bs, Fl.State{Fl.Code.op{o, d}, e, fs})

# n is the number of values
def cell.find(+m: Nat, +bs: List<&2, Fl.Block>, +o: Fl.Op, +d: Fl.Code, +e: Fl.Val, +hs: Nc.Holes(), +js: Ac.Fs(), +n: Nat, +t: Fl.Step, l: {Fl.Val.length(e) == n : Nat},
  p: A.F(Nc.Op.is_there(o, hs)), c: A.T(Nc.Op.is_cell(o)), q: {Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}) == t : Fl.Step}) ->
  {Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs) == Nc.Beside.find(m, bs, t, Con{n, hs}) : Wa.MB()}:
  %q : {Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs) == Nc.Beside.find(m, bs, _, Con{n, hs}) : Wa.MB()}
  %l : {Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs) == Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), Con{_, hs}) : Wa.MB()}
  %Equal.sym(Bool, Nc.Op.is_there(o, hs), False{}, p) : {Nc.Beside.or(None{}, Nc.Op.holes.if(_, Nc.Op.is_cell(o), Fl.Val.length(e), hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs3)) ==
    Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), Con{Fl.Val.length(e), hs}) : Wa.MB()}
  %Equal.sym(Bool, Nc.Op.is_cell(o), True{}, c) : {Nc.Beside.or(None{}, Nc.Op.holes.if(False{}, _, Fl.Val.length(e), hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs3)) ==
    Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), Con{Fl.Val.length(e), hs}) : Wa.MB()}
  {==}

def not.terms(g: Bool, +o: Fl.Op, +e: Fl.Val, +u: Fl.Val, +ts: Te.Terms(g, e, u), c: A.T(Nc.Op.is_cell(o)), t: A.T(Fl.Op.is_fine(o, e)), p: A.F(Fl.Op.is_fine(o, u))) -> {g == False{} : Bool}:
  match g:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Fl.Op.is_fine(o, u), True{}, Equal.sym(Bool, Fl.Op.is_fine(o, u), False{}, p), Te.cell.fine(True{}, e, u, o, ts, {==}, c, t)))

def cell.go(fu: Bool, +m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +v: Fl.Val, +w: Fl.Val,
  +s: A.Same(hs, e, u), +ts: Te.Terms(g, e, u), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)), +fe: A.T(Fl.Op.is_fine(o, e)), +hv: {Fl.Op.run(o, e) == Some{v} : A.MV()}, +hw: {Fl.Op.run(o, u) == Some{w} : A.MV()},
  +q: {Fl.Op.is_fine(o, u) == fu : Bool}, h: {Nc.Beside.find(m, bs, Wa.St(d, Fl.Val.append(e, A.One(v)), js), Con{Fl.Val.length(e), hs}) == Some{b} : Wa.MB()}, ih: Wa.Walk(m, bs, g, b)) ->
  Wa.Walks(1n+m, bs, hs, g, Fl.Code.op{o, d}, u, js2, b):
  match fu:
    case True{}:
      Wa.walked.up(m, bs, hs, Con{Fl.Val.length(e), hs}, g, Fl.Code.op{o, d}, u, js2, d, Fl.Val.append(u, A.One(w)), js2, b,
        cell.find(m, bs, o, d, u, hs, js2, Fl.Val.length(e), Cell(True{}, Some{w}, d, u, js2), Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), A.same.length(hs, e, u, s)), p, c, cell.step(bs, o, d, u, js2, True{}, Some{w}, q, hw)),
        +fs => cell.step(bs, o, d, u, Wa.On(js2, fs), True{}, Some{w}, q, hw),
        ih(d, Con{Fl.Val.length(e), hs}, Fl.Val.append(e, A.One(v)), Fl.Val.append(u, A.One(w)), js, js2, A.same.cell(hs, e, u, v, w, s),
          Te.terms.cell(g, e, u, v, w, A.same.length(hs, e, u, s), ts, Te.cell.term(e, u, o, v, w, hv, hw, c, q)), h))
    case False{}:
      Inl{(not.terms(g, o, e, u, ts, c, fe, q), +fs => ((js2, {==}), (True{}, cell.step(bs, o, d, u, Wa.On(js2, fs), False{}, Some{w}, q, hw))))}

def cell.got(+m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +v: Fl.Val, w: Te.Got(Fl.Op.run(o, u)),
  +s: A.Same(hs, e, u), +ts: Te.Terms(g, e, u), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)), +fe: A.T(Fl.Op.is_fine(o, e)), +hv: {Fl.Op.run(o, e) == Some{v} : A.MV()},
  h: {Nc.Beside.find(m, bs, Wa.St(d, Fl.Val.append(e, A.One(v)), js), Con{Fl.Val.length(e), hs}) == Some{b} : Wa.MB()}, ih: Wa.Walk(m, bs, g, b)) ->
  Wa.Walks(1n+m, bs, hs, g, Fl.Code.op{o, d}, u, js2, b):
  (+x, hw) = w
  cell.go(Fl.Op.is_fine(o, u), m, bs, g, b, o, d, hs, e, u, js, js2, v, x, s, ts, p, c, fe, hv, hw, {==}, h, ih)

def cell.walk(fe: Bool, me: A.MV(), +m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(),
  +s: A.Same(hs, e, u), +ts: Te.Terms(g, e, u), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)), +q: {Fl.Op.is_fine(o, e) == fe : Bool}, +r: {Fl.Op.run(o, e) == me : A.MV()},
  h: {Nc.Beside.find(m, bs, Cell(fe, me, d, e, js), Con{Fl.Val.length(e), hs}) == Some{b} : Wa.MB()}, ih: Wa.Walk(m, bs, g, b)) -> Wa.Walks(1n+m, bs, hs, g, Fl.Code.op{o, d}, u, js2, b):
  match fe me:
    case True{} Some{+v}:
      cell.got(m, bs, g, b, o, d, hs, e, u, js, js2, v, Te.cell.got(e, u, o, v, A.same.length(hs, e, u, s), c, r), s, ts, p, c, q, r, h, ih)
    case True{} None{}:
      Wa.not.found(Wa.Walks(1n+m, bs, hs, g, Fl.Code.op{o, d}, u, js2, b), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), b, {==},
        Wa.find.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)
    case False{} Some{+v}:
      Wa.not.found(Wa.Walks(1n+m, bs, hs, g, Fl.Code.op{o, d}, u, js2, b), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), b, {==},
        Wa.find.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)
    case False{} None{}:
      Wa.not.found(Wa.Walks(1n+m, bs, hs, g, Fl.Code.op{o, d}, u, js2, b), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Nc.Beside.find(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), b, {==},
        Wa.find.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)

# The walk
# --------

# c cannot go on when it uses a hole
def Stops(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.op{o, _}:
      Bool.not(Nc.Op.is_cell(o))
    case Fl.Code.push{_, _, _}:
      False{}
    case _:
      True{}

def stops(c: Fl.Code, +m: Nat, +bs: List<&2, Fl.Block>, +hs: Nc.Holes(), +e: Fl.Val, +js: Ac.Fs(), +t: A.F(Ac.Head(c, hs)), n: A.T(Stops(c))) -> {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == None{} : Wa.MB()}:
  match c:
    case Fl.Code.op{+o, +d}:
      %Equal.sym(Bool, Nc.Op.is_there(o, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Op.holes.if(_, Nc.Op.is_cell(o), Fl.Val.length(e), hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs3)) == None{} : Wa.MB()}
      %Equal.sym(Bool, Nc.Op.is_cell(o), False{}, K.not.t(Nc.Op.is_cell(o), n)) : {Nc.Beside.or(None{}, Nc.Op.holes.if(False{}, _, Fl.Val.length(e), hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.push{+f, +as, +d}:
      K.ff({Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.push{f, as, d}, e, js), hs) == None{} : Wa.MB()}, n)
    case Fl.Code.open{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.open{a, d}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.open{a, d}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.split{+z, +a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.split{z, a, d}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.split{z, a, d}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.unpair{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.unpair{a, d}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.unpair{a, d}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.pair{+z, +a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.pair{z, a, d}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.pair{z, a, d}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.data{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.data{a, d}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.data{a, d}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.rfl{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.rfl{a, d}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.rfl{a, d}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.mat{+a, +k, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.mat{a, k, h, w}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.mat{a, k, h, w}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.norm{+a, +d}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.norm{a, d}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.norm{a, d}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.arm{+a, +k, +n1, +h, +o, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.arm{a, k, n1, h, o, w}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.arm{a, k, n1, h, o, w}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.more{+a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.more{a, h, w}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.more{a, h, w}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.num{+z, +a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.num{z, a, h, w}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.num{z, a, h, w}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.test{+r, +a, +b, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.test{r, a, b, h, w}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.test{r, a, b, h, w}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.len{+a, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.len{a, h, w}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.len{a, h, w}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.at{+a, +n1, +i, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.at{a, n1, i, h, w}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.at{a, n1, i, h, w}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.put{+a, +n1, +i, +x, +h, +w}:
      %Equal.sym(Bool, Ac.Head(Fl.Code.put{a, n1, i, x, h, w}, hs), False{}, t) : {Nc.Beside.or(None{}, Nc.Holes.when(_, hs), hs3 => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.put{a, n1, i, x, h, w}, e, js}), hs3)) == None{} : Wa.MB()}
      {==}
    case Fl.Code.ret{+a}:
      {==}
    case Fl.Code.eval{+a}:
      {==}
    case Fl.Code.app{+z, +a, +b}:
      {==}
    case Fl.Code.apply{+z, +a, +b}:
      {==}
    case Fl.Code.jump{+f, +as}:
      {==}
    case Fl.Code.min{+a, +b}:
      {==}
    case Fl.Code.stuck{}:
      {==}

def plain.walk(t: Bool, +m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +q: {Ac.Head(c, hs) == t : Bool}, n: A.T(Stops(c)),
  +s: A.Same(hs, e, u), +ts: Te.Terms(g, e, u), h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()}, ih: Wa.Walk(m, bs, g, b)) -> Wa.Walks(1n+m, bs, hs, g, c, u, js2, b):
  match t:
    case True{}:
      Wa.act.walk(Wa.Does(bs, c, hs, e, q), m, bs, g, b, c, hs, e, u, js, js2, q, {==}, s, ts, h, ih)
    case False{}:
      Wa.not.found(Wa.Walks(1n+m, bs, hs, g, c, u, js2, b), Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs), b, {==}, stops(c, m, bs, hs, e, js, q, n), h)

def op.walk(t: Bool, cell: Bool, +m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(),
  +q: {Nc.Op.is_there(o, hs) == t : Bool}, +c: {Nc.Op.is_cell(o) == cell : Bool}, +s: A.Same(hs, e, u), +ts: Te.Terms(g, e, u), h: {Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs) == Some{b} : Wa.MB()},
  ih: Wa.Walk(m, bs, g, b)) -> Wa.Walks(1n+m, bs, hs, g, Fl.Code.op{o, d}, u, js2, b):
  match t cell:
    case True{} True{}:
      Wa.act.walk(Wa.Does(bs, Fl.Code.op{o, d}, hs, e, q), m, bs, g, b, Fl.Code.op{o, d}, hs, e, u, js, js2, q, {==}, s, ts, h, ih)
    case True{} False{}:
      Wa.act.walk(Wa.Does(bs, Fl.Code.op{o, d}, hs, e, q), m, bs, g, b, Fl.Code.op{o, d}, hs, e, u, js, js2, q, {==}, s, ts, h, ih)
    case False{} True{}:
      cell.walk(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), m, bs, g, b, o, d, hs, e, u, js, js2, s, ts, q, c, {==}, {==},
        Wa.found.on(Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), Nc.Beside.find(m, bs, Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, js), Con{Fl.Val.length(e), hs}), b,
          cell.find(m, bs, o, d, e, hs, js, Fl.Val.length(e), Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, js), {==}, q, c, cell.step(bs, o, d, e, js, Fl.Op.is_fine(o, e), Fl.Op.run(o, e), {==}, {==})), h), ih)
    case False{} False{}:
      Wa.not.found(Wa.Walks(1n+m, bs, hs, g, Fl.Code.op{o, d}, u, js2, b), Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), Nc.Beside.find(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), b, {==},
        stops(Fl.Code.op{o, d}, m, bs, hs, e, js, q, (%Equal.sym(Bool, Nc.Op.is_cell(o), False{}, c) : A.T(Bool.not(_)); {==})), h)

def code.walk(c: Fl.Code, +m: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +s: A.Same(hs, e, u), +ts: Te.Terms(g, e, u),
  h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()}, ih: Wa.Walk(m, bs, g, b)) -> Wa.Walks(1n+m, bs, hs, g, c, u, js2, b):
  match c:
    case Fl.Code.op{+o, +d}:
      op.walk(Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), m, bs, g, b, o, d, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.push{+g0, +as, +d}:
      push.walk(Fl.Atom.vals(e, as), m, bs, g, b, g0, as, d, hs, e, u, js, js2, s, ts, {==}, h, ih)
    case Fl.Code.open{+x0, +x1}:
      plain.walk(Ac.Head(Fl.Code.open{x0, x1}, hs), m, bs, g, b, Fl.Code.open{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.split{+x0, +x1, +x2}:
      plain.walk(Ac.Head(Fl.Code.split{x0, x1, x2}, hs), m, bs, g, b, Fl.Code.split{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.unpair{+x0, +x1}:
      plain.walk(Ac.Head(Fl.Code.unpair{x0, x1}, hs), m, bs, g, b, Fl.Code.unpair{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.pair{+x0, +x1, +x2}:
      plain.walk(Ac.Head(Fl.Code.pair{x0, x1, x2}, hs), m, bs, g, b, Fl.Code.pair{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.data{+x0, +x1}:
      plain.walk(Ac.Head(Fl.Code.data{x0, x1}, hs), m, bs, g, b, Fl.Code.data{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.rfl{+x0, +x1}:
      plain.walk(Ac.Head(Fl.Code.rfl{x0, x1}, hs), m, bs, g, b, Fl.Code.rfl{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      plain.walk(Ac.Head(Fl.Code.mat{x0, x1, x2, x3}, hs), m, bs, g, b, Fl.Code.mat{x0, x1, x2, x3}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.norm{+x0, +x1}:
      plain.walk(Ac.Head(Fl.Code.norm{x0, x1}, hs), m, bs, g, b, Fl.Code.norm{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      plain.walk(Ac.Head(Fl.Code.arm{x0, x1, x2, x3, x4, x5}, hs), m, bs, g, b, Fl.Code.arm{x0, x1, x2, x3, x4, x5}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.more{+x0, +x1, +x2}:
      plain.walk(Ac.Head(Fl.Code.more{x0, x1, x2}, hs), m, bs, g, b, Fl.Code.more{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      plain.walk(Ac.Head(Fl.Code.num{x0, x1, x2, x3}, hs), m, bs, g, b, Fl.Code.num{x0, x1, x2, x3}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      plain.walk(Ac.Head(Fl.Code.test{x0, x1, x2, x3, x4}, hs), m, bs, g, b, Fl.Code.test{x0, x1, x2, x3, x4}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.len{+x0, +x1, +x2}:
      plain.walk(Ac.Head(Fl.Code.len{x0, x1, x2}, hs), m, bs, g, b, Fl.Code.len{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      plain.walk(Ac.Head(Fl.Code.at{x0, x1, x2, x3, x4}, hs), m, bs, g, b, Fl.Code.at{x0, x1, x2, x3, x4}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      plain.walk(Ac.Head(Fl.Code.put{x0, x1, x2, x3, x4, x5}, hs), m, bs, g, b, Fl.Code.put{x0, x1, x2, x3, x4, x5}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.ret{+x0}:
      plain.walk(Ac.Head(Fl.Code.ret{x0}, hs), m, bs, g, b, Fl.Code.ret{x0}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.eval{+x0}:
      plain.walk(Ac.Head(Fl.Code.eval{x0}, hs), m, bs, g, b, Fl.Code.eval{x0}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.app{+x0, +x1, +x2}:
      plain.walk(Ac.Head(Fl.Code.app{x0, x1, x2}, hs), m, bs, g, b, Fl.Code.app{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.apply{+x0, +x1, +x2}:
      plain.walk(Ac.Head(Fl.Code.apply{x0, x1, x2}, hs), m, bs, g, b, Fl.Code.apply{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.jump{+x0, +x1}:
      plain.walk(Ac.Head(Fl.Code.jump{x0, x1}, hs), m, bs, g, b, Fl.Code.jump{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.min{+x0, +x1}:
      plain.walk(Ac.Head(Fl.Code.min{x0, x1}, hs), m, bs, g, b, Fl.Code.min{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)
    case Fl.Code.stuck{}:
      plain.walk(Ac.Head(Fl.Code.stuck{}, hs), m, bs, g, b, Fl.Code.stuck{}, hs, e, u, js, js2, {==}, {==}, s, ts, h, ih)

# b is found with the values e: then with u the program gets wrong, or comes to a call like b
def walks(k: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +s: A.Same(hs, e, u), +ts: Te.Terms(g, e, u),
  h: {Nc.Beside.find(k, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()}) -> Wa.Walks(k, bs, hs, g, c, u, js2, b):
  match k:
    case 0n:
      K.none.some(Nc.Beside, Wa.Walks(0n, bs, hs, g, c, u, js2, b), b, h)
    case 1n+(+m):
      code.walk(c, m, bs, g, b, hs, e, u, js, js2, s, ts, h, +c2 => +hs2 => +e2 => +u2 => +ks => +ks2 => s2 => ts2 => h2 => walks(m, bs, g, b, c2, hs2, e2, u2, ks, ks2, s2, ts2, h2))

def walk(+k: Nat, +bs: List<&2, Fl.Block>, +g: Bool, +b: Nc.Beside, +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), s: A.Same(hs, e, u), ts: Te.Terms(g, e, u),
  h: {Nc.Beside.find(k, bs, Wa.St(c, e, js), hs) == Some{b} : Wa.MB()}) -> Wa.Walked(k, bs, hs, g, c, u, js2, b):
  Wa.walks.walked(k, bs, hs, g, c, u, js2, b, walks(k, bs, g, b, c, hs, e, u, js, js2, s, ts, h))
