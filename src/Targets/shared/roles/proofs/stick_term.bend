# A frame that gets stuck, with terms in the holes
# ================================================
#
# As stick_same.bend, but what is a term in the values e is one in u too. Then no cell of u is wrong. FACT same: a code that gets stuck with e gets
# stuck with u, on all frames. FACT blocks: and in all blocks, for it does not leave its own.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/terms.bend as Te
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/reach.bend as Re
import ../../../Pair/role.bend as Ro
import ./stick_same.bend as S

def Bs() -> Data:
  List<&2, Fl.Block>

# after m more steps
def Later(+m: Nat, +bs: Bs()) -> Type:
  @+c: Fl.Code -> @+hs: Nc.Holes() -> @+e: Fl.Val -> @+u: Fl.Val -> @+js: Ac.Fs() -> @+js2: Ac.Fs() -> A.Same(hs, e, u) -> Te.Terms(True{}, e, u) -> S.Sticks(m, bs, Wa.St(c, e, js), hs) -> S.Sticks(m, bs, Wa.St(c, u, js2), hs)

def same.up(+m: Nat, +bs: Bs(), +hs: Nc.Holes(), +hs2: Nc.Holes(), +c: Fl.Code, +u: Fl.Val, +js: Ac.Fs(), +c2: Fl.Code, +u2: Fl.Val, +js2: Ac.Fs(),
  f: {Ro.Step.sticks(1n+m, bs, Wa.St(c, u, js), hs) == Ro.Step.sticks(m, bs, Wa.St(c2, u2, js2), hs2) : Bool}, h: S.Sticks(m, bs, Wa.St(c2, u2, js2), hs2)) -> S.Sticks(1n+m, bs, Wa.St(c, u, js), hs):
  Equal.trans(Bool, Ro.Step.sticks(1n+m, bs, Wa.St(c, u, js), hs), Ro.Step.sticks(m, bs, Wa.St(c2, u2, js2), hs2), True{}, f, h)

def act.same(o: Ac.Act, +m: Nat, +bs: Bs(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +t: A.T(Ac.Head(c, hs)), +q: {Wa.Does(bs, c, hs, e, t) == o : Ac.Act}, +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u),
  h: S.Sticks(1n+m, bs, Wa.St(c, e, js), hs), ih: Later(m, bs)) -> S.Sticks(1n+m, bs, Wa.St(c, u, js2), hs):
  match o:
    case Ac.Act.stay{+d}:
      same.up(m, bs, hs, hs, c, u, js2, d, u, js2, S.sticks.act(m, bs, c, hs, e, t, Ac.Act.stay{d}, q, u, s, js2),
        ih(d, hs, e, u, js, js2, s, tt, S.on(Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs), Ro.Step.sticks(m, bs, Wa.St(d, e, js), hs), S.sticks.act(m, bs, c, hs, e, t, Ac.Act.stay{d}, q, e, A.same.refl(hs, e), js), h)))
    case Ac.Act.bind{+d, +vs}:
      same.up(m, bs, hs, hs, c, u, js2, d, Fl.Val.append(u, vs), js2, S.sticks.act(m, bs, c, hs, e, t, Ac.Act.bind{d, vs}, q, u, s, js2),
        ih(d, hs, Fl.Val.append(e, vs), Fl.Val.append(u, vs), js, js2, A.same.append(hs, e, u, vs, s), Te.terms.append(True{}, e, u, vs, A.same.length(hs, e, u, s), tt),
          S.on(Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs), Ro.Step.sticks(m, bs, Wa.St(d, Fl.Val.append(e, vs), js), hs), S.sticks.act(m, bs, c, hs, e, t, Ac.Act.bind{d, vs}, q, e, A.same.refl(hs, e), js), h)))
    case Ac.Act.stuck{}:
      Equal.trans(Bool, Ro.Step.sticks(1n+m, bs, Wa.St(c, u, js2), hs), Ro.Step.sticks(m, bs, Fl.Step.stuck{}, hs), True{}, S.sticks.act(m, bs, c, hs, e, t, Ac.Act.stuck{}, q, u, s, js2), S.sticks.stuck(m, bs, hs))
    case Ac.Act.wrong{}:
      S.not.sticks(S.Sticks(1n+m, bs, Wa.St(c, u, js2), hs), Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, hs), S.sticks.act(m, bs, c, hs, e, t, Ac.Act.wrong{}, q, e, A.same.refl(hs, e), js), S.sticks.wrong(m, bs, hs), h)

def push.go(ok: Bool, +m: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +ws: Fl.Val, +ws2: Fl.Val, +q2: {Fl.Atom.vals(u, as) == Some{ws2} : A.MV()},
  +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u), +p: {Re.Is.b(d, e, hs) == ok : Bool}, h: A.T(S.Pushed(ok, Some{ws}, m, bs, g, as, d, e, hs, js)), ih: Later(m, bs)) -> S.Sticks(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, u, js2), hs):
  match ok:
    case True{}:
      K.ff(S.Sticks(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, u, js2), hs), h)
    case False{}:
      same.up(m, bs, hs, hs, Fl.Code.push{g, as, d}, u, js2, d, u, Con{Fl.Frame{g, ws2}, js2},
        S.pushed(m, bs, g, as, d, u, hs, js2, False{}, Some{ws2}, Re.same.b(d, e, u, hs, False{}, A.same.length(hs, e, u, s), p), q2),
        ih(d, hs, e, u, Con{Fl.Frame{g, ws}, js}, Con{Fl.Frame{g, ws2}, js2}, s, tt, h))

def push.got(+m: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +ws: Fl.Val, w: Te.Got(Fl.Atom.vals(u, as)),
  +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u), h: A.T(S.Pushed(Re.Is.b(d, e, hs), Some{ws}, m, bs, g, as, d, e, hs, js)), ih: Later(m, bs)) -> S.Sticks(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, u, js2), hs):
  (+ws2, q2) = w
  push.go(Re.Is.b(d, e, hs), m, bs, g, as, d, hs, e, u, js, js2, ws, ws2, q2, s, tt, {==}, h, ih)

def push.same(v: A.MV(), +m: Nat, +bs: Bs(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u),
  +q: {Fl.Atom.vals(e, as) == v : A.MV()}, h: A.T(S.Pushed(Re.Is.b(d, e, hs), v, m, bs, g, as, d, e, hs, js)), ih: Later(m, bs)) -> S.Sticks(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, u, js2), hs):
  match v:
    case Some{+ws}:
      push.got(m, bs, g, as, d, hs, e, u, js, js2, ws, Re.vals.got(e, u, as, ws, A.same.length(hs, e, u, s), q), s, tt, h, ih)
    case None{}:
      S.not.sticks(S.Sticks(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, u, js2), hs), S.Pushed(Re.Is.b(d, e, hs), None{}, m, bs, g, as, d, e, hs, js), S.Pushed(Re.Is.b(d, e, hs), None{}, m, bs, g, as, d, e, hs, js), {==}, S.pushed.none(Re.Is.b(d, e, hs), m, bs, g, as, d, e, hs, js), h)

def cell.go(fu: Bool, +m: Nat, +bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +v: Fl.Val, +x: Fl.Val, +hw: {Fl.Op.run(o, u) == Some{x} : A.MV()}, +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)),
  +q: {Fl.Op.is_fine(o, u) == fu : Bool}, +hv: {Fl.Op.run(o, e) == Some{v} : A.MV()}, +ff: {Fl.Op.is_fine(o, e) == True{} : Bool}, h: S.Sticks(m, bs, Wa.St(d, Fl.Val.append(e, A.One(v)), js), Con{Fl.Val.length(e), hs}), ih: Later(m, bs)) -> S.Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, u, js2), hs):
  match fu:
    case True{}:
      same.up(m, bs, hs, Con{Fl.Val.length(e), hs}, Fl.Code.op{o, d}, u, js2, d, Fl.Val.append(u, A.One(x)), js2,
        S.cell.sticks(m, bs, o, d, u, hs, js2, Fl.Val.length(e), Re.Cell(True{}, Some{x}, d, u, js2), Equal.sym(Nat, Fl.Val.length(e), Fl.Val.length(u), A.same.length(hs, e, u, s)), p, c, Re.cell.step(bs, o, d, u, js2, True{}, Some{x}, q, hw)),
        ih(d, Con{Fl.Val.length(e), hs}, Fl.Val.append(e, A.One(v)), Fl.Val.append(u, A.One(x)), js, js2, A.same.cell(hs, e, u, v, x, s), Te.terms.cell(True{}, e, u, v, x, A.same.length(hs, e, u, s), tt, Te.cell.term(e, u, o, v, x, hv, hw, c, q)), h))
    case False{}:
      K.ff(S.Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, u, js2), hs), Equal.trans(Bool, False{}, Fl.Op.is_fine(o, u), True{}, Equal.sym(Bool, Fl.Op.is_fine(o, u), False{}, q), Te.cell.fine(True{}, e, u, o, tt, {==}, c, ff)))

def cell.got(+m: Nat, +bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +v: Fl.Val, w: Te.Got(Fl.Op.run(o, u)), +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)),
  +hv: {Fl.Op.run(o, e) == Some{v} : A.MV()}, +ff: {Fl.Op.is_fine(o, e) == True{} : Bool}, h: S.Sticks(m, bs, Wa.St(d, Fl.Val.append(e, A.One(v)), js), Con{Fl.Val.length(e), hs}), ih: Later(m, bs)) -> S.Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, u, js2), hs):
  (+x, hw) = w
  cell.go(Fl.Op.is_fine(o, u), m, bs, o, d, hs, e, u, js, js2, v, x, hw, s, tt, p, c, {==}, hv, ff, h, ih)

def cell.same(fe: Bool, me: A.MV(), +m: Nat, +bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u), +p: A.F(Nc.Op.is_there(o, hs)), +c: A.T(Nc.Op.is_cell(o)),
  +r: {Fl.Op.run(o, e) == me : A.MV()}, +ff: {Fl.Op.is_fine(o, e) == fe : Bool}, h: S.Sticks(m, bs, Re.Cell(fe, me, d, e, js), Con{Fl.Val.length(e), hs}), ih: Later(m, bs)) -> S.Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, u, js2), hs):
  match fe me:
    case True{} Some{+v}:
      cell.got(m, bs, o, d, hs, e, u, js, js2, v, Te.cell.got(e, u, o, v, A.same.length(hs, e, u, s), c, r), s, tt, p, c, r, ff, h, ih)
    case True{} None{}:
      S.not.sticks(S.Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, u, js2), hs), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), {==}, S.sticks.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)
    case False{} Some{+v}:
      S.not.sticks(S.Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, u, js2), hs), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), {==}, S.sticks.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)
    case False{} None{}:
      S.not.sticks(S.Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, u, js2), hs), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), Ro.Step.sticks(m, bs, Fl.Step.wrong{}, Con{Fl.Val.length(e), hs}), {==}, S.sticks.wrong(m, bs, Con{Fl.Val.length(e), hs}), h)

def plain.same(t: Bool, +m: Nat, +bs: Bs(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +q: {Ac.Head(c, hs) == t : Bool}, n: A.T(Re.Stops(c)), +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u),
  h: S.Sticks(1n+m, bs, Wa.St(c, e, js), hs), ih: Later(m, bs)) -> S.Sticks(1n+m, bs, Wa.St(c, u, js2), hs):
  match t:
    case True{}:
      act.same(Wa.Does(bs, c, hs, e, q), m, bs, c, hs, e, u, js, js2, q, {==}, s, tt, h, ih)
    case False{}:
      S.not.sticks(S.Sticks(1n+m, bs, Wa.St(c, u, js2), hs), Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs), Ro.Step.sticks(1n+m, bs, Wa.St(c, e, js), hs), {==}, S.stops(c, m, bs, hs, e, js, q, n), h)

def op.same(t: Bool, cell: Bool, +m: Nat, +bs: Bs(), +o: Fl.Op, +d: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +q: {Nc.Op.is_there(o, hs) == t : Bool}, +c: {Nc.Op.is_cell(o) == cell : Bool}, +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u),
  h: S.Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), ih: Later(m, bs)) -> S.Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, u, js2), hs):
  match t cell:
    case True{} True{}:
      act.same(Wa.Does(bs, Fl.Code.op{o, d}, hs, e, q), m, bs, Fl.Code.op{o, d}, hs, e, u, js, js2, q, {==}, s, tt, h, ih)
    case True{} False{}:
      act.same(Wa.Does(bs, Fl.Code.op{o, d}, hs, e, q), m, bs, Fl.Code.op{o, d}, hs, e, u, js, js2, q, {==}, s, tt, h, ih)
    case False{} True{}:
      cell.same(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), m, bs, o, d, hs, e, u, js, js2, s, tt, q, c, {==}, {==},
        S.on(Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), Ro.Step.sticks(m, bs, Re.Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, js), Con{Fl.Val.length(e), hs}),
          S.cell.sticks(m, bs, o, d, e, hs, js, Fl.Val.length(e), Re.Cell(Fl.Op.is_fine(o, e), Fl.Op.run(o, e), d, e, js), {==}, q, c, Re.cell.step(bs, o, d, e, js, Fl.Op.is_fine(o, e), Fl.Op.run(o, e), {==}, {==})), h), ih)
    case False{} False{}:
      S.not.sticks(S.Sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, u, js2), hs), Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), Ro.Step.sticks(1n+m, bs, Wa.St(Fl.Code.op{o, d}, e, js), hs), {==},
        S.stops(Fl.Code.op{o, d}, m, bs, hs, e, js, q, (%Equal.sym(Bool, Nc.Op.is_cell(o), False{}, c) : A.T(Bool.not(_)); {==})), h)

def code.same(c: Fl.Code, +m: Nat, +bs: Bs(), +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u), h: S.Sticks(1n+m, bs, Wa.St(c, e, js), hs), ih: Later(m, bs)) -> S.Sticks(1n+m, bs, Wa.St(c, u, js2), hs):
  match c:
    case Fl.Code.op{+o, +d}:
      op.same(Nc.Op.is_there(o, hs), Nc.Op.is_cell(o), m, bs, o, d, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.push{+g0, +as, +d}:
      push.same(Fl.Atom.vals(e, as), m, bs, g0, as, d, hs, e, u, js, js2, s, tt, {==}, h, ih)
    case Fl.Code.open{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.open{x0, x1}, hs), m, bs, Fl.Code.open{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.split{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.split{x0, x1, x2}, hs), m, bs, Fl.Code.split{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.unpair{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.unpair{x0, x1}, hs), m, bs, Fl.Code.unpair{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.pair{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.pair{x0, x1, x2}, hs), m, bs, Fl.Code.pair{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.data{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.data{x0, x1}, hs), m, bs, Fl.Code.data{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.rfl{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.rfl{x0, x1}, hs), m, bs, Fl.Code.rfl{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.mat{+x0, +x1, +x2, +x3}:
      plain.same(Ac.Head(Fl.Code.mat{x0, x1, x2, x3}, hs), m, bs, Fl.Code.mat{x0, x1, x2, x3}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.norm{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.norm{x0, x1}, hs), m, bs, Fl.Code.norm{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.arm{+x0, +x1, +x2, +x3, +x4, +x5}:
      plain.same(Ac.Head(Fl.Code.arm{x0, x1, x2, x3, x4, x5}, hs), m, bs, Fl.Code.arm{x0, x1, x2, x3, x4, x5}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.more{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.more{x0, x1, x2}, hs), m, bs, Fl.Code.more{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.num{+x0, +x1, +x2, +x3}:
      plain.same(Ac.Head(Fl.Code.num{x0, x1, x2, x3}, hs), m, bs, Fl.Code.num{x0, x1, x2, x3}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.test{+x0, +x1, +x2, +x3, +x4}:
      plain.same(Ac.Head(Fl.Code.test{x0, x1, x2, x3, x4}, hs), m, bs, Fl.Code.test{x0, x1, x2, x3, x4}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.len{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.len{x0, x1, x2}, hs), m, bs, Fl.Code.len{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.at{+x0, +x1, +x2, +x3, +x4}:
      plain.same(Ac.Head(Fl.Code.at{x0, x1, x2, x3, x4}, hs), m, bs, Fl.Code.at{x0, x1, x2, x3, x4}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.put{+x0, +x1, +x2, +x3, +x4, +x5}:
      plain.same(Ac.Head(Fl.Code.put{x0, x1, x2, x3, x4, x5}, hs), m, bs, Fl.Code.put{x0, x1, x2, x3, x4, x5}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.ret{+x0}:
      plain.same(Ac.Head(Fl.Code.ret{x0}, hs), m, bs, Fl.Code.ret{x0}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.eval{+x0}:
      plain.same(Ac.Head(Fl.Code.eval{x0}, hs), m, bs, Fl.Code.eval{x0}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.app{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.app{x0, x1, x2}, hs), m, bs, Fl.Code.app{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.apply{+x0, +x1, +x2}:
      plain.same(Ac.Head(Fl.Code.apply{x0, x1, x2}, hs), m, bs, Fl.Code.apply{x0, x1, x2}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.jump{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.jump{x0, x1}, hs), m, bs, Fl.Code.jump{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.min{+x0, +x1}:
      plain.same(Ac.Head(Fl.Code.min{x0, x1}, hs), m, bs, Fl.Code.min{x0, x1}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)
    case Fl.Code.stuck{}:
      plain.same(Ac.Head(Fl.Code.stuck{}, hs), m, bs, Fl.Code.stuck{}, hs, e, u, js, js2, {==}, {==}, s, tt, h, ih)

def same(k: Nat, +bs: Bs(), +c: Fl.Code, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +js: Ac.Fs(), +js2: Ac.Fs(), +s: A.Same(hs, e, u), +tt: Te.Terms(True{}, e, u), h: S.Sticks(k, bs, Wa.St(c, e, js), hs)) -> S.Sticks(k, bs, Wa.St(c, u, js2), hs):
  match k:
    case 0n:
      K.ff(S.Sticks(0n, bs, Wa.St(c, u, js2), hs), h)
    case 1n+(+m):
      code.same(c, m, bs, hs, e, u, js, js2, s, tt, h, +c2 => +hs2 => +e2 => +u2 => +ks => +ks2 => s2 => t2 => h2 => same(m, bs, c2, hs2, e2, u2, ks, ks2, s2, t2, h2))

# In other blocks
# ---------------

def fine.same(ok: Bool, +bs: Bs(), +cs: Bs(), +s: Fl.State, e: {Fl.State.step.of(bs, s) == Fl.State.step.of(cs, s) : Fl.Step}) -> {Fl.State.step.if(ok, bs, s) == Fl.State.step.if(ok, cs, s) : Fl.Step}:
  match ok:
    case True{}:
      e
    case False{}:
      {==}

# a step in the block does not read the blocks
def step.same(c: Fl.Code, +n: Nat, +bs: Bs(), +cs: Bs(), +e: Fl.Val, +js: Ac.Fs(), +hs: Nc.Holes(), +hs2: Nc.Holes(), h: {Nc.Code.holes(c, n, hs) == Some{hs2} : Maybe<&2, Nc.Holes()>}) ->
  {Fl.State.step(bs, Fl.State{c, e, js}) == Fl.State.step(cs, Fl.State{c, e, js}) : Fl.Step}:
  match c:
    case Fl.Code.op{+o, +d}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.op{o, d}, e, js}), bs, cs, Fl.State{Fl.Code.op{o, d}, e, js}, {==})
    case Fl.Code.push{+g, +as, +d}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.push{g, as, d}, e, js}), bs, cs, Fl.State{Fl.Code.push{g, as, d}, e, js}, {==})
    case Fl.Code.open{+a, +d}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.open{a, d}, e, js}), bs, cs, Fl.State{Fl.Code.open{a, d}, e, js}, {==})
    case Fl.Code.split{+z, +a, +d}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.split{z, a, d}, e, js}), bs, cs, Fl.State{Fl.Code.split{z, a, d}, e, js}, {==})
    case Fl.Code.unpair{+a, +d}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.unpair{a, d}, e, js}), bs, cs, Fl.State{Fl.Code.unpair{a, d}, e, js}, {==})
    case Fl.Code.pair{+z, +a, +d}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.pair{z, a, d}, e, js}), bs, cs, Fl.State{Fl.Code.pair{z, a, d}, e, js}, {==})
    case Fl.Code.data{+a, +d}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.data{a, d}, e, js}), bs, cs, Fl.State{Fl.Code.data{a, d}, e, js}, {==})
    case Fl.Code.rfl{+a, +d}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.rfl{a, d}, e, js}), bs, cs, Fl.State{Fl.Code.rfl{a, d}, e, js}, {==})
    case Fl.Code.mat{+a, +k, +h, +w}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.mat{a, k, h, w}, e, js}), bs, cs, Fl.State{Fl.Code.mat{a, k, h, w}, e, js}, {==})
    case Fl.Code.norm{+a, +d}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.norm{a, d}, e, js}), bs, cs, Fl.State{Fl.Code.norm{a, d}, e, js}, {==})
    case Fl.Code.arm{+a, +k, +i, +h, +o, +w}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.arm{a, k, i, h, o, w}, e, js}), bs, cs, Fl.State{Fl.Code.arm{a, k, i, h, o, w}, e, js}, {==})
    case Fl.Code.more{+a, +h, +w}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.more{a, h, w}, e, js}), bs, cs, Fl.State{Fl.Code.more{a, h, w}, e, js}, {==})
    case Fl.Code.num{+z, +a, +h, +w}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.num{z, a, h, w}, e, js}), bs, cs, Fl.State{Fl.Code.num{z, a, h, w}, e, js}, {==})
    case Fl.Code.test{+r, +a, +b, +h, +w}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.test{r, a, b, h, w}, e, js}), bs, cs, Fl.State{Fl.Code.test{r, a, b, h, w}, e, js}, {==})
    case Fl.Code.len{+a, +h, +w}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.len{a, h, w}, e, js}), bs, cs, Fl.State{Fl.Code.len{a, h, w}, e, js}, {==})
    case Fl.Code.at{+a, +k, +i, +h, +w}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.at{a, k, i, h, w}, e, js}), bs, cs, Fl.State{Fl.Code.at{a, k, i, h, w}, e, js}, {==})
    case Fl.Code.put{+a, +k, +i, +x, +h, +w}:
      fine.same(Fl.State.is_fine(Fl.State{Fl.Code.put{a, k, i, x, h, w}, e, js}), bs, cs, Fl.State{Fl.Code.put{a, k, i, x, h, w}, e, js}, {==})
    case Fl.Code.ret{+a}:
      K.none.some(Nc.Holes(), {Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, js}) == Fl.State.step(cs, Fl.State{Fl.Code.ret{a}, e, js}) : Fl.Step}, hs2, h)
    case Fl.Code.eval{+a}:
      K.none.some(Nc.Holes(), {Fl.State.step(bs, Fl.State{Fl.Code.eval{a}, e, js}) == Fl.State.step(cs, Fl.State{Fl.Code.eval{a}, e, js}) : Fl.Step}, hs2, h)
    case Fl.Code.app{+z, +a, +b}:
      K.none.some(Nc.Holes(), {Fl.State.step(bs, Fl.State{Fl.Code.app{z, a, b}, e, js}) == Fl.State.step(cs, Fl.State{Fl.Code.app{z, a, b}, e, js}) : Fl.Step}, hs2, h)
    case Fl.Code.apply{+z, +a, +b}:
      K.none.some(Nc.Holes(), {Fl.State.step(bs, Fl.State{Fl.Code.apply{z, a, b}, e, js}) == Fl.State.step(cs, Fl.State{Fl.Code.apply{z, a, b}, e, js}) : Fl.Step}, hs2, h)
    case Fl.Code.jump{+f, +as}:
      K.none.some(Nc.Holes(), {Fl.State.step(bs, Fl.State{Fl.Code.jump{f, as}, e, js}) == Fl.State.step(cs, Fl.State{Fl.Code.jump{f, as}, e, js}) : Fl.Step}, hs2, h)
    case Fl.Code.min{+a, +b}:
      K.none.some(Nc.Holes(), {Fl.State.step(bs, Fl.State{Fl.Code.min{a, b}, e, js}) == Fl.State.step(cs, Fl.State{Fl.Code.min{a, b}, e, js}) : Fl.Step}, hs2, h)
    case Fl.Code.stuck{}:
      K.none.some(Nc.Holes(), {Fl.State.step(bs, Fl.State{Fl.Code.stuck{}, e, js}) == Fl.State.step(cs, Fl.State{Fl.Code.stuck{}, e, js}) : Fl.Step}, hs2, h)

def blocks.next(b: Wa.MB(), z: Maybe<&2, Nc.Holes()>, +m: Nat, +bs: Bs(), +cs: Bs(), +c: Fl.Code, +e: Fl.Val, +js: Ac.Fs(), +hs: Nc.Holes(), +qb: {Nc.Beside.here(c, e, hs, js) == b : Wa.MB()}, +qz: {Nc.Code.holes(c, Fl.Val.length(e), hs) == z : Maybe<&2, Nc.Holes()>},
  h: A.T(Ro.Holes.go(b, z, h1 => Ro.Step.sticks(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), h1))), ih: @+h1: Nc.Holes() -> S.Sticks(m, bs, Fl.State.step(cs, Fl.State{c, e, js}), h1) -> S.Sticks(m, cs, Fl.State.step(cs, Fl.State{c, e, js}), h1)) ->
  A.T(Ro.Holes.go(b, z, h1 => Ro.Step.sticks(m, cs, Fl.State.step(cs, Fl.State{c, e, js}), h1))):
  match b z:
    case None{} Some{+h1}:
      ih(h1)((%step.same(c, Fl.Val.length(e), bs, cs, e, js, hs, h1, qz) : S.Sticks(m, bs, _, h1); h))
    case None{} None{}:
      h
    case Some{+x} Some{+h1}:
      h
    case Some{+x} None{}:
      h

# FACT: a code that gets stuck in the blocks bs does so in cs
def blocks(k: Nat, +bs: Bs(), +cs: Bs(), s: Fl.Step, +hs: Nc.Holes(), h: S.Sticks(k, bs, s, hs)) -> S.Sticks(k, cs, s, hs):
  match k s:
    case 0n Fl.Step.stuck{}:
      h
    case 0n Fl.Step.next{+t}:
      h
    case 0n Fl.Step.done{+v}:
      h
    case 0n Fl.Step.wrong{}:
      h
    case 1n+(+m) Fl.Step.stuck{}:
      h
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      blocks.next(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), m, bs, cs, c, e, js, hs, {==}, {==}, h, +h1 => g => blocks(m, bs, cs, Fl.State.step(cs, Fl.State{c, e, js}), h1, g))
    case 1n+(+m) Fl.Step.done{+v}:
      h
    case 1n+(+m) Fl.Step.wrong{}:
      h
