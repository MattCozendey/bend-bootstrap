# collector: what the heap holds after a slide
# ============================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_sim.bend as Sm
import ./gc_words.bend as W
import ./gc_list.bend as Li
import ./gc_slide.bend as Sl
import ./gc_down.bend as Dw

# The cells
# ---------

def Shift.spots(+x: Nat, ps: List<&2, Sp.Spot>) -> List<&2, Sp.Spot>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Sp.Spot{a, k}, rest}:
      Con{Sp.Spot{Nat.sub(a, x), k}, Shift.spots(x, rest)}

# a <= b, both past x: then so when they go down by x
def sub.mono(+k: Nat, +a: Nat, +b: Nat, +x: Nat, +xa: Sp.Le(x, a), +xb: Sp.Le(x, b), +h: Sp.Le(Nat.add(k, a), b)) -> Sp.Le(Nat.add(k, Nat.sub(a, x)), Nat.sub(b, x)):
  +c = Nat.sub(a, x)
  +d = Nat.sub(b, x)
  L.le.less(x, Nat.add(k, c), d, L.lin([x, k, c, d, a, b], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{0n}, L.V{3n}}, [L.F{L.P{L.V{0n}, L.V{2n}}, L.V{4n}}, L.F{L.P{L.V{1n}, L.V{4n}}, L.V{5n}}, L.F{L.V{5n}, L.P{L.V{0n}, L.V{3n}}}],
    (L.le.eq(Nat.add(x, c), a, K.le.sub(x, a, xa)), (h, (L.eq.le(b, Nat.add(x, d), K.le.sub(x, b, xb)), Unit{}))), {==}))

def fit.shift(ps: List<&2, Sp.Spot>, +x: Nat, +lo: Nat, +hi: Nat, +xl: Sp.Le(x, lo), +xh: Sp.Le(x, hi), +h: Sp.Spots.fit(ps, lo, hi)) -> Sp.Spots.fit(Shift.spots(x, ps), Nat.sub(lo, x), Nat.sub(hi, x)):
  match ps h:
    case Nil{} e:
      sub.mono(0n, lo, hi, x, xl, xh, e)
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{some, Tuple{e, f}}:
      +xa = K.le.trans(x, lo, a, xl, Wr.fit.le(rest, lo, a, f))
      (some, (sub.mono(k, a, hi, x, xa, xh, e), fit.shift(rest, x, lo, a, xl, xa, f)))

def fit.down(ps: List<&2, Sp.Spot>, +lo0: Nat, +lo: Nat, +hi: Nat, +le: Sp.Le(lo0, lo), h: Sp.Spots.fit(ps, lo, hi)) -> Sp.Spots.fit(ps, lo0, hi):
  match ps h:
    case Nil{} e:
      K.le.trans(lo0, lo, hi, le, e)
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{some, Tuple{e, f}}:
      (some, (e, fit.down(rest, lo0, lo, a, le, f)))

# x + b is a: then a goes down to b
def sub.of(+x: Nat, +b: Nat, -a: Nat, e: {Nat.add(x, b) == a : Nat}) -> {Nat.sub(a, x) == b : Nat}:
  %e : {Nat.sub(_, x) == b : Nat}
  K.sub.add(x, b)

# The words of one cell
# ---------------------

def part.down(+n: Nat, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +m3: List<&2, Nt.Wd>, +a: Nat, +k: Nat, +ex: {Nat.add(x, lo) == at : Nat}, +sum: {Nat.add(n, at) == top : Nat}, +from: Sp.Le(at, a), +to: Sp.Le(Nat.add(k, a), top),
  mv: Sm.Moves(n, at, top, Dw.Marks.mem(n, x, at), m, at, m3, lo)) -> Sm.Moves(k, at, top, Dw.Marks.mem(n, x, at), m, a, m3, Nat.sub(a, x)):
  +c = Nat.sub(a, at)
  +s = Equal.trans(Nat, Nat.add(c, at), Nat.add(at, c), a, K.add.comm(c, at), K.le.sub(at, a, from))
  +u = Equal.trans(Nat, Nat.add(x, Nat.add(c, lo)), Nat.add(c, Nat.add(x, lo)), a, K.add.swap(c, x, lo), Equal.trans(Nat, Nat.add(c, Nat.add(x, lo)), Nat.add(c, at), a, Equal.cong(Nat, Nat, b => Nat.add(c, b), Nat.add(x, lo), at, ex), s))
  %Equal.sym(Nat, Nat.sub(a, x), Nat.add(c, lo), sub.of(x, Nat.add(c, lo), a, u)) : Sm.Moves(k, at, top, Dw.Marks.mem(n, x, at), m, a, m3, _)
  %s : Sm.Moves(k, at, top, Dw.Marks.mem(n, x, at), m, _, m3, Nat.add(c, lo))
  W.moves.part(n, c, k, at, top, Dw.Marks.mem(n, x, at), m, at, m3, lo, L.le.less(at, Nat.add(c, k), n,
    L.lin([at, c, k, n, a, top], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{0n}, L.V{3n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{4n}}, L.F{L.P{L.V{2n}, L.V{4n}}, L.V{5n}}, L.F{L.V{5n}, L.P{L.V{3n}, L.V{0n}}}],
      (L.le.eq(Nat.add(c, at), a, s), (to, (L.eq.le(top, Nat.add(n, at), sum), Unit{}))), {==})), mv)

def places.down(ps: List<&2, Sp.Spot>, +hi: Nat, +cs: List<&2, Sp.Spot>, +n: Nat, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +m3: List<&2, Nt.Wd>, +ex: {Nat.add(x, lo) == at : Nat}, +sum: {Nat.add(n, at) == top : Nat},
  +h: Sp.Spots.fit(ps, at, hi), +le: Sp.Le(hi, top), +more: Hp.Spots.more(Shift.spots(x, ps), cs), +mv: Sm.Moves(n, at, top, Dw.Marks.mem(n, x, at), m, at, m3, lo)) -> Sm.Places(ps, at, top, Dw.Marks.mem(n, x, at), m, m3, cs):
  match ps h more:
    case Nil{} _ _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{some, Tuple{e, f}} +mo:
      +b = Nat.sub(a, x)
      +from = Wr.fit.le(rest, at, a, f)
      +to = K.le.trans(Nat.add(k, a), hi, top, e, le)
      (Inr{(b, (Dw.mark.at(n, x, at, top, a, sum, from, K.le.trans(1n+a, Nat.add(k, a), top, L.le.right(1n, k, a, some), to)),
          (Kp.has.more(Con{Sp.Spot{b, k}, Shift.spots(x, rest)}, cs, mo, b, k, Inl{({==}, {==})}), part.down(n, x, lo, at, top, m, m3, a, k, ex, sum, from, to, mv))))},
        places.down(rest, a, cs, n, x, lo, at, top, m, m3, ex, sum, f, K.le.trans(a, Nat.add(k, a), top, L.le.up(k, a), to),
          Kp.more.trans(Shift.spots(x, rest), Con{Sp.Spot{b, k}, Shift.spots(x, rest)}, cs, Kp.more.con(Sp.Spot{b, k}, Shift.spots(x, rest)), mo), mv))

# The old space as the cells that move
# ------------------------------------

def Turns(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +old: List<&2, Sp.Spot>) -> Type:
  @+a: Nat -> Sp.Holds.list(xs, m, Nil{}, old, a) -> Sp.Holds.list(xs, m, old, Nil{}, a)

def turn.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, c: Hp.Ex(Nat, a => Sp.And({w == Nt.Wd.ptr{t, d, a} : Nt.Wd}, Kp.Cell.in(t, xs, m, Nil{}, old, a))), ih: Turns(xs, m, old)) ->
  Sp.Holds(Sp.Tree.cell{t, d, xs}, m, old, Nil{}, w):
  (+a, (e, (size, (some, wh)))) = c
  match wh:
    case Inl{(f, _)}:
      match f:
    case Inr{Inl{(has, kids)}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, old, Nil{}, _)
      Kp.cell.out(t, d, xs, m, old, Nil{}, a, (size, (some, Inl{(has, ih(a, kids))})))
    case Inr{Inr{f}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, old, Nil{}, _)
      Kp.cell.out(t, d, xs, m, old, Nil{}, a, (size, (some, Inr{Inr{f}})))

def turn(x: Sp.Tree, +m: List<&2, Nt.Wd>, +old: List<&2, Sp.Spot>, p: Sp.At, h: Sp.Holds.at(x, m, Nil{}, old, p)) -> Sp.Holds.at(x, m, old, Nil{}, p):
  match x p h:
    case Sp.Tree.leaf{_} Sp.At.word{_} g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} g:
      turn.cell(t, d, xs, m, old, w, Kp.cell.inv(t, d, xs, m, Nil{}, old, w, g), +a => h0 => turn(xs, m, old, Sp.At.list{a}, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{g, gs}:
      (turn(z, m, old, Sp.At.word{Nt.Mem.get(m, a)}, g), turn(xs, m, old, Sp.At.list{1n+a}, gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} g:
      match g:

# The slide
# ---------

# the memory after a slide of n words from at to lo, by x
def Slid(+n: Nat, +x: Nat, +lo: Nat, +at: Nat, +m: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Nt.Mem.put(Sl.Shift.words(x, at, Hp.Mem.words(n, m, at)), m, lo)

def shift.len(ws: List<&2, Nt.Wd>, +x: Nat, +to: Nat) -> {List.length(&2, Nt.Wd, Sl.Shift.words(x, to, ws)) == List.length(&2, Nt.Wd, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Wd, Sl.Shift.words(x, to, rest)), List.length(&2, Nt.Wd, rest), shift.len(rest, x, to))

def slid.words(+n: Nat, +x: Nat, +lo: Nat, +at: Nat, +m: List<&2, Nt.Wd>) -> {Hp.Mem.words(n, Slid(n, x, lo, at, m), lo) == Sl.Shift.words(x, at, Hp.Mem.words(n, m, at)) : List<&2, Nt.Wd>}:
  +ws = Hp.Mem.words(n, m, at)
  +vs = Sl.Shift.words(x, at, ws)
  %Equal.trans(Nat, List.length(&2, Nt.Wd, vs), List.length(&2, Nt.Wd, ws), n, shift.len(ws, x, at), Li.len.words(n, m, at)) : {Hp.Mem.words(_, Nt.Mem.put(vs, m, lo), lo) == vs : List<&2, Nt.Wd>}
  Hp.put.words(vs, m, lo)

# all lists at at are now at lo; zs are all the words from at to top
def slid.list(+xs: Sp.Tree, +zs: Sp.Tree, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +four: Sp.Le(4n, lo), +ex: {Nat.add(x, lo) == at : Nat}, +fit: Sp.Spots.fit(ns, at, top),
  +hz: Sp.Holds.list(zs, m, Nil{}, ns, at), +sum: {Nat.add(Sp.Tree.count(zs), at) == top : Nat}, +hx: Sp.Holds.list(xs, m, Nil{}, ns, at), +le: Sp.Le(Sp.Tree.count(xs), Sp.Tree.count(zs))) ->
  Sp.Holds.list(xs, Slid(Sp.Tree.count(zs), x, lo, at, m), Nil{}, Shift.spots(x, ns), lo):
  +n = Sp.Tree.count(zs)
  +m3 = Slid(n, x, lo, at, m)
  +cs = Shift.spots(x, ns)
  +f = Dw.Marks.mem(n, x, at)
  +la = {(%ex : Sp.Le(lo, _); L.le.up(x, lo)) : Sp.Le(lo, at)}
  +fa = K.le.trans(4n, lo, at, four, la)
  +mv = Dw.moves.of(n, n, x, at, top, sum, m, at, m3, lo, slid.words(n, x, lo, at, m), Dw.words.of(zs, x, at, top, m, ns, at, fit, fa, hz))
  +sim = {(fa, (fit, (K.le.refl(top), (places.down(ns, top, cs, n, x, lo, at, top, m, m3, ex, sum, fit, K.le.refl(top), Kp.more.refl(cs), mv),
    (Unit{}, (Unit{}, (Kp.more.refl(Nil{}), (Kp.more.nil(cs), M.put.low(Sl.Shift.words(x, at, Hp.Mem.words(n, m, at)), 2n, m, lo, Rt.Bottom.frame(), four))))))))) : Sm.Sim(at, top, top, f, m, m3, ns, Nil{}, cs)}
  Sm.sim.at(xs, at, top, top, f, m, m3, ns, Nil{}, cs, sim, Sp.At.list{at}, Sp.At.list{lo}, W.moves.take(n, Sp.Tree.count(xs), at, top, f, m, at, m3, lo, le, mv), turn(xs, m, ns, Sp.At.list{at}, hx))
