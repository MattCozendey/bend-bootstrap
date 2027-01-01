# collector: what the heap holds after a slide
# ============================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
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
import ./gc_done.bend as Dn
import ./gc_young.bend as Yo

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

# at goes down to lo, and what is past at goes down to lo or past it
def sub.low(+x: Nat, +lo: Nat, +at: Nat, +a: Nat, +ex: {Nat.add(x, lo) == at : Nat}, +from: Sp.Le(at, a)) -> Sp.Le(lo, Nat.sub(a, x)):
  L.le.less(x, lo, Nat.sub(a, x), (%Equal.sym(Nat, Nat.add(x, lo), at, ex) : Sp.Le(_, Nat.add(x, Nat.sub(a, x)));
    %Equal.sym(Nat, Nat.add(x, Nat.sub(a, x)), a, K.le.sub(x, a, K.le.trans(x, at, a, (%ex : Sp.Le(x, _); K.le.add(x, lo)), from))) : Sp.Le(at, _); from : Sp.Le(Nat.add(x, lo), Nat.add(x, Nat.sub(a, x)))))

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

# the cells qs with those that stay, rest: from lo on, all of them are young
def Young(+qs: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +base: Nat, +end: Nat, +lo: Nat, +hi: Nat, +at: Nat) -> Data:
  Sp.And(Sp.Spots.fit(qs, base, end), Sm.Spots.out(rest, lo, hi, at))

def young.at(+qs: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +base: Nat, +end: Nat, +lo: Nat, +hi: Nat, +at: Nat, +b: Nat, y: Young(qs, rest, base, end, lo, hi, at), le: Sp.Le(at, b)) -> {Sp.Spots.below(Kp.app(qs, rest), b) == False{} : Bool}:
  (f, o) = y
  Equal.trans(Bool, Sp.Spots.below(Kp.app(qs, rest), b), Sp.Spots.below(rest, b), False{}, Wr.below.app(qs, rest, base, end, b, f), Sm.out.below(rest, lo, hi, at, o, b, le))

def places.down(ps: List<&2, Sp.Spot>, +hi: Nat, +qs: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +base: Nat, +end: Nat, +l0: Nat, +h0: Nat, +n: Nat, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +m3: List<&2, Nt.Wd>, +ex: {Nat.add(x, lo) == at : Nat}, +sum: {Nat.add(n, at) == top : Nat},
  +h: Sp.Spots.fit(ps, at, hi), +le: Sp.Le(hi, top), +more: Hp.Spots.more(Shift.spots(x, ps), qs), +y: Young(qs, rest, base, end, l0, h0, lo), +mv: Sm.Moves(n, at, top, Dw.Marks.mem(n, x, at), m, at, m3, lo)) -> Sm.Places(ps, at, top, Dw.Marks.mem(n, x, at), m, m3, Kp.app(qs, rest)):
  match ps h more:
    case Nil{} _ _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +more1} Tuple{some, Tuple{e, f}} +mo:
      +b = Nat.sub(a, x)
      +from = Wr.fit.le(more1, at, a, f)
      +to = K.le.trans(Nat.add(k, a), hi, top, e, le)
      (Inr{(b, (Dw.mark.at(n, x, at, top, a, sum, from, K.le.trans(1n+a, Nat.add(k, a), top, L.le.right(1n, k, a, some), to)),
          (Dn.has.left(qs, rest, b, k, Kp.has.more(Con{Sp.Spot{b, k}, Shift.spots(x, more1)}, qs, mo, b, k, Inl{({==}, {==})})), (young.at(qs, rest, base, end, l0, h0, lo, b, y, sub.low(x, lo, at, a, ex, from)), part.down(n, x, lo, at, top, m, m3, a, k, ex, sum, from, to, mv)))))},
        places.down(more1, a, qs, rest, base, end, l0, h0, n, x, lo, at, top, m, m3, ex, sum, f, K.le.trans(a, Nat.add(k, a), top, L.le.up(k, a), to),
          Kp.more.trans(Shift.spots(x, more1), Con{Sp.Spot{b, k}, Shift.spots(x, more1)}, qs, Kp.more.con(Sp.Spot{b, k}, Shift.spots(x, more1)), mo), y, mv))

# The slide
# ---------

# the memory after a slide of n words from at to lo, by x
def Slid(+n: Nat, +x: Nat, +lo: Nat, +at: Nat, +m: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Nt.Mem.put(Sl.Shift.words(x, at, Hp.Mem.words(n, m, at)), m, lo)

def shift.len(ws: List<&2, Nt.Wd>, +x: Nat, +to: Nat) -> {Nv.Wds.length(Sl.Shift.words(x, to, ws)) == Nv.Wds.length(ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, Nv.Wds.length(Sl.Shift.words(x, to, rest)), Nv.Wds.length(rest), shift.len(rest, x, to))

def slid.words(+n: Nat, +x: Nat, +lo: Nat, +at: Nat, +m: List<&2, Nt.Wd>) -> {Hp.Mem.words(n, Slid(n, x, lo, at, m), lo) == Sl.Shift.words(x, at, Hp.Mem.words(n, m, at)) : List<&2, Nt.Wd>}:
  +ws = Hp.Mem.words(n, m, at)
  +vs = Sl.Shift.words(x, at, ws)
  %Equal.trans(Nat, Nv.Wds.length(vs), Nv.Wds.length(ws), n, shift.len(ws, x, at), Li.len.words(n, m, at)) : {Hp.Mem.words(_, Nt.Mem.put(vs, m, lo), lo) == vs : List<&2, Nt.Wd>}
  Hp.put.words(vs, m, lo)

# all lists at at are now at lo; zs are all the words from at to top. The cells rest below lo
# stay
def slid.list(+xs: Sp.Tree, +zs: Sp.Tree, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +lo0: Nat, +four: Sp.Le(4n, lo), +ex: {Nat.add(x, lo) == at : Nat}, +fit: Sp.Spots.fit(ns, at, top), +shut: Yo.Shut(rest, lo0, lo),
  +hz: Sp.Holds.list(zs, m, Nil{}, Kp.app(ns, rest), at), +sum: {Nat.add(Sp.Tree.count(zs), at) == top : Nat}, +hx: Sp.Holds.list(xs, m, Nil{}, Kp.app(ns, rest), at), +le: Sp.Le(Sp.Tree.count(xs), Sp.Tree.count(zs))) ->
  Sp.Holds.list(xs, Slid(Sp.Tree.count(zs), x, lo, at, m), Nil{}, Kp.app(Shift.spots(x, ns), rest), lo):
  +n = Sp.Tree.count(zs)
  +vs = Sl.Shift.words(x, at, Hp.Mem.words(n, m, at))
  +m3 = Slid(n, x, lo, at, m)
  +qs = Shift.spots(x, ns)
  +cs = Kp.app(qs, rest)
  +f = Dw.Marks.mem(n, x, at)
  +la = {(%ex : Sp.Le(lo, _); L.le.up(x, lo)) : Sp.Le(lo, at)}
  +fa = K.le.trans(4n, lo, at, four, la)
  +tt = Wr.fit.le(ns, at, top, fit)
  +fo = Yo.shut.out(rest, lo0, lo, at, top, top, shut, la, K.le.trans(lo, at, top, la, tt))
  +xl = {(%ex : Sp.Le(x, _); K.le.add(x, lo)) : Sp.Le(x, at)}
  +fq = fit.shift(ns, x, at, top, xl, K.le.trans(x, at, top, xl, tt), fit)
  +keeps = Dn.keeps.wide(qs, rest, m, m3, Hp.put(m, Nil{}, rest, vs, lo, four, Unit{}, Sm.out.apart(rest, lo, lo, lo, Yo.shut.out(rest, lo0, lo, lo, lo, lo, shut, K.le.refl(lo), K.le.refl(lo)), lo, Nv.Wds.length(vs), K.le.refl(lo))))
  +mv = Dw.moves.of(n, n, x, at, top, sum, m, at, m3, lo, slid.words(n, x, lo, at, m), Dw.words.of(zs, x, at, top, m, ns, rest, at, fit, fo, fa, hz))
  +sim = {(fa, (fit, (Sm.off.out(rest, at, top, top, fo), (places.down(ns, top, qs, rest, Nat.sub(at, x), Nat.sub(top, x), lo, lo, n, x, lo, at, top, m, m3, ex, sum, fit, K.le.refl(top), Kp.more.refl(qs), (fq, Yo.shut.out(rest, lo0, lo, lo, lo, lo, shut, K.le.refl(lo), K.le.refl(lo))), mv), keeps)))) : Sm.Sim(at, top, top, f, m, m3, ns, rest, cs)}
  Sm.sim.at(xs, at, top, top, f, m, m3, ns, rest, cs, sim, Sp.At.list{at}, Sp.At.list{lo}, W.moves.take(n, Sp.Tree.count(xs), at, top, f, m, at, m3, lo, le, mv), Yo.turn(xs, m, ns, rest, lo0, lo, top, fit.down(ns, lo, at, top, la, fit), shut, Sp.At.list{at}, hx))
