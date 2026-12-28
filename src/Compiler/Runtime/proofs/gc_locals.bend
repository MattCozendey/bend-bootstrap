# collector: the locals of Rt.collect, which saves n words and loads them again
# =============================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O

def app(xs: List<&2, Nt.Wd>, ys: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  List.append(&2, Nt.Wd, xs, ys)

# Locals
# ------

# the local i past the words ws
def get.past(ws: List<&2, Nt.Wd>, +i: Nat, +xs: List<&2, Nt.Wd>) -> {Nt.Wds.get(app(ws, xs), Nat.add(i, List.length(&2, Nt.Wd, ws))) == Nt.Wds.get(xs, i) : Maybe<&2, Nt.Wd>}:
  match ws:
    case Nil{}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : {Nt.Wds.get(xs, _) == Nt.Wds.get(xs, i) : Maybe<&2, Nt.Wd>}
      {==}
    case Con{+w, +rest}:
      +n = List.length(&2, Nt.Wd, rest)
      %Equal.sym(Nat, Nat.add(i, 1n+n), 1n+Nat.add(i, n), K.add.succ(i, n)) : {Nt.Wds.get(Con{w, app(rest, xs)}, _) == Nt.Wds.get(xs, i) : Maybe<&2, Nt.Wd>}
      get.past(rest, i, xs)

def local(+ws: List<&2, Nt.Wd>, +n: Nat, +i: Nat, +xs: List<&2, Nt.Wd>, e: {List.length(&2, Nt.Wd, ws) == n : Nat}) -> {Nt.Wds.get(app(ws, xs), Nat.add(i, n)) == Nt.Wds.get(xs, i) : Maybe<&2, Nt.Wd>}:
  %e : {Nt.Wds.get(app(ws, xs), Nat.add(i, _)) == Nt.Wds.get(xs, i) : Maybe<&2, Nt.Wd>}
  get.past(ws, i, xs)

def snoc.app(ws: List<&2, Nt.Wd>, +xs: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Nt.Wds.snoc(app(ws, xs), w) == app(ws, Nt.Wds.snoc(xs, w)) : List<&2, Nt.Wd>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, vs => Con{x, vs}, Nt.Wds.snoc(app(rest, xs), w), app(rest, Nt.Wds.snoc(xs, w)), snoc.app(rest, xs, w))

def len.two.of(ws: List<&2, Nt.Wd>, +x: Nt.Wd, +z: Nt.Wd) -> {List.length(&2, Nt.Wd, app(ws, [x, z])) == 2n+List.length(&2, Nt.Wd, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, app(rest, [x, z])), 2n+List.length(&2, Nt.Wd, rest), len.two.of(rest, x, z))

def len.two(+ws: List<&2, Nt.Wd>, -n: Nat, +x: Nt.Wd, +z: Nt.Wd, e: {List.length(&2, Nt.Wd, ws) == n : Nat}) -> {List.length(&2, Nt.Wd, app(ws, [x, z])) == 2n+n : Nat}:
  %e : {List.length(&2, Nt.Wd, app(ws, [x, z])) == 2n+_ : Nat}
  len.two.of(ws, x, z)

# the locals from i on are the words vs
def Gets(+ls: List<&2, Nt.Wd>, +i: Nat, vs: List<&2, Nt.Wd>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{+w, rest}:
      Sp.And({Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}, Gets(ls, 1n+i, rest))

def gets.cons(vs: List<&2, Nt.Wd>, +x: Nt.Wd, +ls: List<&2, Nt.Wd>, +i: Nat, h: Gets(ls, i, vs)) -> Gets(Con{x, ls}, 1n+i, vs):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{e, t}:
      (e, gets.cons(rest, x, ls, 1n+i, t))

def gets.app(ws: List<&2, Nt.Wd>, +xs: List<&2, Nt.Wd>) -> Gets(app(ws, xs), 0n, ws):
  match ws:
    case Nil{}:
      Unit{}
    case Con{+w, +rest}:
      ({==}, gets.cons(rest, w, app(rest, xs), 0n, gets.app(rest, xs)))

# Saves
# -----

# the words vs, which are the locals from i on, go to the address in the local j
def saves(vs: List<&2, Nt.Wd>, +q: Nat, +j: Nat, +i: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +a: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}, h: Gets(ls, i, vs), +le: Sp.Le(Nat.add(List.length(&2, Nt.Wd, vs), Nat.add(i, a)), end), +two: Sp.Le(2n, a)) ->
  {Nt.Ins.run(1n+q, Rt.Ins.save(List.length(&2, Nt.Wd, vs), Rt.L(j), i, c), ls, Hp.State.of(m, r, g), fs) == Nt.Ins.run(1n+q, c, ls, Hp.State.of(Nt.Mem.put(vs, m, Nat.add(i, a)), r, g), fs) : Nt.Res}:
  match vs h:
    case Nil{} _:
      {==}
    case Con{+w, +rest} Tuple{e, t}:
      +n = List.length(&2, Nt.Wd, rest)
      +b = Nat.add(i, a)
      +d = Rt.Ins.save(n, Rt.L(j), 1n+i, c)
      +m2 = Nt.Wds.set(m, b, w)
      +res = Nt.Ins.run(1n+q, c, ls, Hp.State.of(Nt.Mem.put(rest, m2, 1n+b), r, g), fs)
      D.adr.to(Nt.Wd.plus(Nt.Wds.get(ls, j), i), b, b0 => Nt.Res.word(Nt.Wds.get(ls, i), w0 => Nt.Res.state(Nt.State.store(Hp.State.of(m, r, g), b0, w0), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs))), res,
        (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, at) : {Nt.Wd.plus(_, i) == Some{b} : Maybe<&2, Nat>}; {==} : {Nt.Wd.plus(Nt.Wds.get(ls, j), i) == Some{b} : Maybe<&2, Nat>}),
        D.word.to(Nt.Wds.get(ls, i), w, w0 => Nt.Res.state(Nt.State.store(Hp.State.of(m, r, g), b, w0), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs)), res, e,
          D.state.to(Nt.State.store(Hp.State.of(m, r, g), b, w), Hp.State.of(m2, r, g), s2 => Nt.Ins.run(1n+q, d, ls, s2, fs), res, O.store(m, r, g, end, b, w, pg, L.lin([n, b, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==}), K.le.trans(2n, a, b, two, L.le.up(i, a))),
            saves(rest, q, j, 1n+i, c, ls, m2, r, g, fs, a, end, pg, at, t, L.lin([n, b, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==}), two))))

# Loads
# -----

def cons.to(-a: Maybe<&2, Nt.Wd>, -b: Maybe<&2, List<&2, Nt.Wd>>, -x: Nt.Wd, -xs: List<&2, Nt.Wd>, e: {a == Some{x} : Maybe<&2, Nt.Wd>}, g: {b == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}) -> {Nt.Wds.cons(a, b) == Some{Con{x, xs}} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Wds.cons(_, b) == Some{Con{x, xs}} : Maybe<&2, List<&2, Nt.Wd>>}
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, b, Some{xs}, g) : {Nt.Wds.cons(Some{x}, _) == Some{Con{x, xs}} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

def loads(n: Nat, +j: Nat, +i: Nat, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +a: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>},
  +le: Sp.Le(Nat.add(n, Nat.add(i, a)), end)) -> {Nt.State.exps(Hp.State.of(m, r, g), Rt.Exp.loads(n, Rt.L(j), i), ls) == Some{Hp.Mem.words(n, m, Nat.add(i, a))} : Maybe<&2, List<&2, Nt.Wd>>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = Nat.add(i, a)
      cons.to(Nt.Exp.load.run(m, Hp.Eng.pages(g), Nt.Wds.get(ls, j), i), Nt.State.exps(Hp.State.of(m, r, g), Rt.Exp.loads(p, Rt.L(j), 1n+i), ls), Nt.Mem.get(m, b), Hp.Mem.words(p, m, 1n+b),
        (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, at) : {Nt.Exp.load.run(m, Hp.Eng.pages(g), _, i) == Some{Nt.Mem.get(m, b)} : Maybe<&2, Nt.Wd>};
          O.load(m, Hp.Eng.pages(g), end, a, i, pg, L.lin([p, b, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==}))
          : {Nt.Exp.load.run(m, Hp.Eng.pages(g), Nt.Wds.get(ls, j), i) == Some{Nt.Mem.get(m, b)} : Maybe<&2, Nt.Wd>}),
        loads(p, j, 1n+i, ls, m, r, g, a, end, pg, at, L.lin([p, b, end], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==})))
