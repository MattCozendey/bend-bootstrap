import Base
import ../../Code/impl.bend as Cd
import ./bytes.bend as By
import ../../Wasm/Flat/proofs/terms.bend as Te

# The cost of a block
# ===================
#
# A block is one of four codes, with an exact cost, or has the cost of its function (bytes.bend:
# Block.cost).

# the code that only holds the lists a and b, and the one after them
def Lists(+a: Cd.Atom, +b: Cd.Atom, +c: Cd.Atom, +e: Cd.Atom, +as: List<&2, Cd.Atom>) -> Cd.Code:
  Cd.Code.con{a, b, Cd.Code.con{c, e, Cd.Code.cut{as, Cd.Code.stuck{}}}}

def hole.end(d: Cd.Code, +a: Cd.Atom, +b: Cd.Atom, +c: Cd.Atom, +e: Cd.Atom, +as: List<&2, Cd.Atom>, +kn: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat, -P: @c: Cd.Code -> @+k: Nat -> Type,
  h: P(Te.con.cut(a, b, c, e, as, d))(By.Fun.cost(nw, x, m, y)), hole: @+a: Cd.Atom -> @+b: Cd.Atom -> @+c: Cd.Atom -> @+e: Cd.Atom -> @+as: List<&2, Cd.Atom> -> P(Lists(a, b, c, e, as))(13n)) -> P(Te.con.cut(a, b, c, e, as, d))(By.Block.cost(Te.con.cut(a, b, c, e, as, d), kn, nw, k, x, m, y)):
  match d h hole:
    case Cd.Code.stuck{} _ hole: hole(a)(b)(c)(e)(as)
    case Cd.Code.ret{_} h _: h
    case Cd.Code.lit{_} h _: h
    case Cd.Code.eval{_} h _: h
    case Cd.Code.app{_, _, _} h _: h
    case Cd.Code.apply{_, _, _} h _: h
    case Cd.Code.min{_, _} h _: h
    case Cd.Code.call{_, _} h _: h
    case Cd.Code.jump{_} h _: h
    case Cd.Code.push{_, _, _} h _: h
    case Cd.Code.tup{_, _, _, _} h _: h
    case Cd.Code.con{_, _, _} h _: h
    case Cd.Code.clo{_, _, _, _} h _: h
    case Cd.Code.exp{_, _, _} h _: h
    case Cd.Code.pap{_, _, _, _} h _: h
    case Cd.Code.open{_, _} h _: h
    case Cd.Code.split{_, _, _} h _: h
    case Cd.Code.unpair{_, _} h _: h
    case Cd.Code.data{_, _} h _: h
    case Cd.Code.rfl{_, _} h _: h
    case Cd.Code.mat{_, _, _, _} h _: h
    case Cd.Code.more{_, _, _} h _: h
    case Cd.Code.case{_, _, _, _, _} h _: h
    case Cd.Code.cut{_, _} h _: h

def hole.next(d: Cd.Code, +a: Cd.Atom, +b: Cd.Atom, +c: Cd.Atom, +e: Cd.Atom, +kn: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat, -P: @c: Cd.Code -> @+k: Nat -> Type,
  h: P(Te.con.con(a, b, c, e, d))(By.Fun.cost(nw, x, m, y)), hole: @+a: Cd.Atom -> @+b: Cd.Atom -> @+c: Cd.Atom -> @+e: Cd.Atom -> @+as: List<&2, Cd.Atom> -> P(Lists(a, b, c, e, as))(13n)) -> P(Te.con.con(a, b, c, e, d))(By.Block.cost(Te.con.con(a, b, c, e, d), kn, nw, k, x, m, y)):
  match d h hole:
    case Cd.Code.cut{+as, +d} h hole: hole.end(d, a, b, c, e, as, kn, nw, k, x, m, y, P, h, hole)
    case Cd.Code.ret{_} h _: h
    case Cd.Code.lit{_} h _: h
    case Cd.Code.eval{_} h _: h
    case Cd.Code.app{_, _, _} h _: h
    case Cd.Code.apply{_, _, _} h _: h
    case Cd.Code.min{_, _} h _: h
    case Cd.Code.call{_, _} h _: h
    case Cd.Code.jump{_} h _: h
    case Cd.Code.push{_, _, _} h _: h
    case Cd.Code.tup{_, _, _, _} h _: h
    case Cd.Code.con{_, _, _} h _: h
    case Cd.Code.clo{_, _, _, _} h _: h
    case Cd.Code.exp{_, _, _} h _: h
    case Cd.Code.pap{_, _, _, _} h _: h
    case Cd.Code.open{_, _} h _: h
    case Cd.Code.split{_, _, _} h _: h
    case Cd.Code.unpair{_, _} h _: h
    case Cd.Code.data{_, _} h _: h
    case Cd.Code.rfl{_, _} h _: h
    case Cd.Code.mat{_, _, _, _} h _: h
    case Cd.Code.more{_, _, _} h _: h
    case Cd.Code.case{_, _, _, _, _} h _: h
    case Cd.Code.stuck{} h _: h

def hole.lists(d: Cd.Code, +a: Cd.Atom, +b: Cd.Atom, +kn: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat, -P: @c: Cd.Code -> @+k: Nat -> Type,
  h: P(Cd.Code.con{a, b, d})(By.Fun.cost(nw, x, m, y)), hole: @+a: Cd.Atom -> @+b: Cd.Atom -> @+c: Cd.Atom -> @+e: Cd.Atom -> @+as: List<&2, Cd.Atom> -> P(Lists(a, b, c, e, as))(13n)) -> P(Cd.Code.con{a, b, d})(By.Block.cost(Cd.Code.con{a, b, d}, kn, nw, k, x, m, y)):
  match d h hole:
    case Cd.Code.con{+c, +e, +d} h hole: hole.next(d, a, b, c, e, kn, nw, k, x, m, y, P, h, hole)
    case Cd.Code.ret{_} h _: h
    case Cd.Code.lit{_} h _: h
    case Cd.Code.eval{_} h _: h
    case Cd.Code.app{_, _, _} h _: h
    case Cd.Code.apply{_, _, _} h _: h
    case Cd.Code.min{_, _} h _: h
    case Cd.Code.call{_, _} h _: h
    case Cd.Code.jump{_} h _: h
    case Cd.Code.push{_, _, _} h _: h
    case Cd.Code.tup{_, _, _, _} h _: h
    case Cd.Code.clo{_, _, _, _} h _: h
    case Cd.Code.exp{_, _, _} h _: h
    case Cd.Code.pap{_, _, _, _} h _: h
    case Cd.Code.open{_, _} h _: h
    case Cd.Code.split{_, _, _} h _: h
    case Cd.Code.unpair{_, _} h _: h
    case Cd.Code.data{_, _} h _: h
    case Cd.Code.rfl{_, _} h _: h
    case Cd.Code.mat{_, _, _, _} h _: h
    case Cd.Code.more{_, _, _} h _: h
    case Cd.Code.case{_, _, _, _, _} h _: h
    case Cd.Code.cut{_, _} h _: h
    case Cd.Code.stuck{} h _: h

# LAW: what holds of the exact costs, and of the cost of the function, holds of the cost
def block(c: Cd.Code, +kn: List<&2, By.Know>, +nw: Nat, +k: Nat, +x: Nat, +m: Nat, +y: Nat, -P: @c: Cd.Code -> @+k: Nat -> Type,
  hole: @+a: Cd.Atom -> @+b: Cd.Atom -> @+c: Cd.Atom -> @+e: Cd.Atom -> @+as: List<&2, Cd.Atom> -> P(Lists(a, b, c, e, as))(13n),
  apply: @+t: Bool -> @+f: Cd.Atom -> @+p: Cd.Atom -> P(Cd.Code.apply{t, f, p})(By.Block.cost(Cd.Code.apply{t, f, p}, kn, nw, k, x, m, y)),
  min: @+a: Cd.Atom -> @+b: Cd.Atom -> P(Cd.Code.min{a, b})(By.Block.cost(Cd.Code.min{a, b}, kn, nw, k, x, m, y)),
  app: @+d: Bool -> @+f: Cd.Atom -> @+a: Cd.Atom -> P(Cd.Code.app{d, f, a})(By.Block.cost(Cd.Code.app{d, f, a}, kn, nw, k, x, m, y)),
  h: P(c)(By.Fun.cost(nw, x, m, y))) -> P(c)(By.Block.cost(c, kn, nw, k, x, m, y)):
  match c h:
    case Cd.Code.con{+a, +b, +d} h: hole.lists(d, a, b, kn, nw, k, x, m, y, P, h, hole)
    case Cd.Code.apply{+t, +f, +p} _: apply(t)(f)(p)
    case Cd.Code.min{+a, +b} _: min(a)(b)
    case Cd.Code.app{+d, +f, +a} _: app(d)(f)(a)
    case Cd.Code.ret{_} h: h
    case Cd.Code.lit{_} h: h
    case Cd.Code.eval{_} h: h
    case Cd.Code.call{_, _} h: h
    case Cd.Code.jump{_} h: h
    case Cd.Code.push{_, _, _} h: h
    case Cd.Code.tup{_, _, _, _} h: h
    case Cd.Code.clo{_, _, _, _} h: h
    case Cd.Code.exp{_, _, _} h: h
    case Cd.Code.pap{_, _, _, _} h: h
    case Cd.Code.open{_, _} h: h
    case Cd.Code.split{_, _, _} h: h
    case Cd.Code.unpair{_, _} h: h
    case Cd.Code.data{_, _} h: h
    case Cd.Code.rfl{_, _} h: h
    case Cd.Code.mat{_, _, _, _} h: h
    case Cd.Code.more{_, _, _} h: h
    case Cd.Code.case{_, _, _, _, _} h: h
    case Cd.Code.cut{_, _} h: h
    case Cd.Code.stuck{} h: h
