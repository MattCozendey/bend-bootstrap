# collector of a lane: what the heap holds after a slide
# ======================================================
#
# The cells ns lie between at and top, and go down so that at is lo. The cells rest stay: each ends at lo or below, or starts at top
# or later, in the memory of another lane.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_ops.bend as O
import ./gc_held.bend as Hd
import ./gc_sim.bend as Sm
import ./gc_words.bend as W
import ./gc_list.bend as Li
import ./gc_down.bend as Dw
import ./gc_done.bend as Dn
import ./gc_low.bend as Lw
import ./gc_went.bend as Gw
import ./lane_slide.bend as Ls

# Cells that stay
# ---------------

def side.one(+c: Nat, +k: Nat, +at: Nat, +ens: Nat, +some: Sp.Le(1n, k), h: Sp.Alt(Sp.Le(Nat.add(k, c), at), Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(ens, c), {Nt.Nat.fits(c) == True{} : Bool})))) -> Sp.Alt(Sp.Le(1n+c, at), Sp.And(Sp.Le(ens, c), {Nt.Nat.fits(c) == True{} : Bool})):
  match h:
    case Inl{e}:
      Inl{K.le.trans(1n+c, Nat.add(k, c), at, L.le.right(1n, k, c, some), e)}
    case Inr{(_, g)}:
      Inr{g}

def far.side(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +a: Nat, +k: Nat, +some: Sp.Le(1n, k), h: Sm.Spots.far(ps, lo, hi, at, ens), g: Sp.Spots.has(ps, a, k)) -> Sp.Alt(Sp.Le(1n+a, at), Sp.And(Sp.Le(ens, a), {Nt.Nat.fits(a) == True{} : Bool})):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+c, +n}, _} Tuple{_, Tuple{o, _}} Inl{Tuple{e, f}}:
      %e : Sp.Alt(Sp.Le(1n+_, at), Sp.And(Sp.Le(ens, _), {Nt.Nat.fits(_) == True{} : Bool}))
      side.one(c, n, at, ens, (%Equal.sym(Nat, n, k, f) : Sp.Le(1n, _); some : Sp.Le(1n, n)), o)
    case Con{Sp.Spot{+c, +n}, +rest} Tuple{_, Tuple{_, t}} Inr{g1}:
      far.side(rest, lo, hi, at, ens, a, k, some, t, g1)

def off.up(ps: List<&2, Sp.Spot>, +lo: Nat, +at: Nat, +hi: Nat, +le: Sp.Le(lo, at), h: Sm.Spots.off(ps, lo, hi)) -> Sm.Spots.off(ps, at, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{Inl{e}, t}:
      (Inl{K.le.trans(Nat.add(k, c), lo, at, e, le)}, off.up(rest, lo, at, hi, le, t))
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{Inr{e}, t}:
      (Inr{e}, off.up(rest, lo, at, hi, le, t))

# The words of a slide
# --------------------

# a word that is no pointer stays as it is
def plain.shift(+x: Nat, +to: Nat, +top: Nat, w: Nt.Wd, h: {Sp.Wd.is_plain(w) == True{} : Bool}) -> {Ls.Shift.word(x, to, top, w) == w : Nt.Wd}:
  match w:
    case Nt.Wd.ctor{+x1}:
      {==}
    case Nt.Wd.odd{+x1}:
      {==}
    case Nt.Wd.lab{+x1}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{+x1}:
      {==}
    case Nt.Wd.word{+x1, +x2}:
      {==}
    case Nt.Wd.u32{+x1}:
      {==}
    case Nt.Wd.fun{+x1}:
      {==}
    case Nt.Wd.exp{+x1}:
      {==}
    case Nt.Wd.hdr{+x1, +x2}:
      {==}
    case Nt.Wd.ptr{+x1, +x2, +x3, +uw1729}:
      K.ff({Ls.Shift.word(x, to, top, Nt.Wd.ptr{x1, x2, x3, uw1729}) == Nt.Wd.ptr{x1, x2, x3, uw1729} : Nt.Wd}, h)
    case Nt.Wd.none{}:
      K.ff({Ls.Shift.word(x, to, top, Nt.Wd.none{}) == Nt.Wd.none{} : Nt.Wd}, h)
    case Nt.Wd.fwd{+x1}:
      K.ff({Ls.Shift.word(x, to, top, Nt.Wd.fwd{x1}) == Nt.Wd.fwd{x1} : Nt.Wd}, h)
    case Nt.Wd.adr{+x1}:
      K.ff({Ls.Shift.word(x, to, top, Nt.Wd.adr{x1}) == Nt.Wd.adr{x1} : Nt.Wd}, h)
    case Nt.Wd.num{+x1}:
      K.ff({Ls.Shift.word(x, to, top, Nt.Wd.num{x1}) == Nt.Wd.num{x1} : Nt.Wd}, h)
    case Nt.Wd.slot{+x1, +x2}:
      K.ff({Ls.Shift.word(x, to, top, Nt.Wd.slot{x1, x2}) == Nt.Wd.slot{x1, x2} : Nt.Wd}, h)
    case Nt.Wd.raw{+x1}:
      K.ff({Ls.Shift.word(x, to, top, Nt.Wd.raw{x1}) == Nt.Wd.raw{x1} : Nt.Wd}, h)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Ls.Shift.word(x, to, top, Nt.Wd.flat{ws, pg}) == Nt.Wd.flat{ws, pg} : Nt.Wd}, h)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1730}:
      {==}

def side.rest(+lo: Nat, +to: Nat, +top: Nat, +a: Nat, +lt: Sp.Le(lo, to), h: Sp.Alt(Sp.Le(1n+a, lo), Sp.And(Sp.Le(top, a), {Nt.Nat.fits(a) == True{} : Bool}))) -> Ls.Side(a, to, top):
  match h:
    case Inl{e}:
      Inl{K.le.trans(1n+a, lo, to, e, lt)}
    case Inr{e}:
      Inr{Inr{e}}

# where a cell of ns or rest is
def cell.side(+lo: Nat, +to: Nat, +top: Nat, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +fit: Sp.Spots.fit(ns, to, top), +fr: Sm.Spots.far(rest, lo, top, lo, top), +lt: Sp.Le(lo, to), h: Sp.Alt(Sp.Spots.has(ns, a, k), Sp.Spots.has(rest, a, k))) -> Ls.Side(a, to, top):
  match h:
    case Inl{+g}:
      Inr{Inl{(Wr.has.start(ns, to, top, a, k, fit, g), Wr.has.below(ns, to, top, a, k, fit, g))}}
    case Inr{+g}:
      side.rest(lo, to, top, a, lt, far.side(rest, lo, top, lo, top, a, k, some, fr, g))

def word.cell(+x: Nat, +lo: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +t: Nt.Cell, +d: Bool, +ks: Sp.Tree, +w: Nt.Wd, +fit: Sp.Spots.fit(ns, to, top), +fr: Sm.Spots.far(rest, lo, top, lo, top), +lt: Sp.Le(lo, to), +low: Sp.Le(4n, to),
  c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, ks, m, ns, rest, a))))) -> Ls.Slides.word(x, to, top, w):
  (+a, (+o, (+e, (_, (+some, wh))))) = c
  match wh:
    case Inl{(+has, _)}:
      Inr{(t, (d, (a, (o, (e, cell.side(lo, to, top, ns, rest, a, Sp.Tree.count(ks), some, fit, fr, lt, Inl{has}))))))}
    case Inr{Inl{(+has, _)}}:
      Inr{(t, (d, (a, (o, (e, cell.side(lo, to, top, ns, rest, a, Sp.Tree.count(ks), some, fit, fr, lt, Inr{has}))))))}
    case Inr{Inr{(_, (+g, _))}}:
      Inr{(t, (d, (a, (o, (e, Inl{(%Equal.sym(Nat, a, Rt.Bottom.frame(), g) : Sp.Le(1n+_, to); K.le.trans(3n, 4n, to, {==}, low) : Sp.Le(1n+a, to))})))))}

# a word that holds a tree
def word.of(x0: Sp.Tree, +x: Nat, +lo: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +w: Nt.Wd, +fit: Sp.Spots.fit(ns, to, top), +fr: Sm.Spots.far(rest, lo, top, lo, top), +lt: Sp.Le(lo, to), +low: Sp.Le(4n, to), +h: Sp.Holds(x0, m, ns, rest, w)) -> Ls.Slides.word(x, to, top, w):
  match x0:
    case Sp.Tree.leaf{+v}:
      +p = L.snd({v == w : Nt.Wd}, {Sp.Wd.is_plain(w) == True{} : Bool}, h)
      Inl{(Hd.plain.still(to, top, w, p), plain.shift(x, to, top, w, p))}
    case Sp.Tree.cell{+t, +d, +ks}:
      word.cell(x, lo, to, top, m, ns, rest, t, d, ks, w, fit, fr, lt, low, Kp.cell.inv(t, d, ks, m, ns, rest, w, h))
    case Sp.Tree.nil{}:
      match h:
    case Sp.Tree.con{_, _}:
      match h:

def words.of(zs: Sp.Tree, +x: Nat, +lo: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +a: Nat, +fit: Sp.Spots.fit(ns, to, top), +fr: Sm.Spots.far(rest, lo, top, lo, top), +lt: Sp.Le(lo, to), +low: Sp.Le(4n, to), h: Sp.Holds.list(zs, m, ns, rest, a)) -> Ls.Slides(Sp.Tree.count(zs), x, to, top, m, a):
  match zs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+z, +more} Tuple{g, t}:
      (word.of(z, x, lo, to, top, m, ns, rest, Nt.Mem.get(m, a), fit, fr, lt, low, g), words.of(more, x, lo, to, top, m, ns, rest, 1n+a, fit, fr, lt, low, t))
    case Sp.Tree.leaf{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} g:
      match g:

# The slide as a move of all cells
# --------------------------------

def moved.of(+n: Nat, +x: Nat, +at: Nat, +top: Nat, +tt: Sp.Le(at, top), +sum: {Nat.add(n, at) == top : Nat}, +w: Nt.Wd, h: Ls.Slides.word(x, at, top, w)) -> Sm.Moved(at, top, Dw.Marks.mem(n, x, at), w, Ls.Shift.word(x, at, top, w)):
  match h:
    case Inl{((_, s), e)}:
      Inl{(e, s)}
    case Inr{(+t, (+d, (+a, (+o, (+e, Inl{+low})))))}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sm.Moved(at, top, Dw.Marks.mem(n, x, at), _, Ls.Shift.word(x, at, top, _))
      %Equal.sym(Bool, Nat.is_lt(a, at), True{}, K.le.lt(a, at, low)) : Sm.Moved(at, top, Dw.Marks.mem(n, x, at), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o})
      Inl{({==}, Inl{low})}
    case Inr{(+t, (+d, (+a, (+o, (+e, Inr{Inl{+r}})))))}:
      +from = L.fst(Sp.Le(at, a), Sp.Le(1n+a, top), r)
      +to = L.snd(Sp.Le(at, a), Sp.Le(1n+a, top), r)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sm.Moved(at, top, Dw.Marks.mem(n, x, at), _, Ls.Shift.word(x, at, top, _))
      %Equal.sym(Bool, Nat.is_lt(a, at), False{}, O.not.lt(a, at, from)) : Sm.Moved(at, top, Dw.Marks.mem(n, x, at), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o})
      %Equal.sym(Bool, Nat.is_lt(a, top), True{}, K.le.lt(a, top, to)) : Sm.Moved(at, top, Dw.Marks.mem(n, x, at), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, Nat.sub(a, x), a), o})
      Inr{(t, (d, (a, (Nat.sub(a, x), (o, ({==}, ({==}, (Dw.mark.at(n, x, at, top, a, sum, from, to), (from, to)))))))))}
    case Inr{(+t, (+d, (+a, (+o, (+e, Inr{Inr{(+high, _)}})))))}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sm.Moved(at, top, Dw.Marks.mem(n, x, at), _, Ls.Shift.word(x, at, top, _))
      %Equal.sym(Bool, Nat.is_lt(a, at), False{}, O.not.lt(a, at, K.le.trans(at, top, a, tt, high))) : Sm.Moved(at, top, Dw.Marks.mem(n, x, at), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o})
      %Equal.sym(Bool, Nat.is_lt(a, top), False{}, O.not.lt(a, top, high)) : Sm.Moved(at, top, Dw.Marks.mem(n, x, at), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, Nat.sub(a, x), a), o})
      Inl{({==}, Inr{high})}

def moves.of(k: Nat, +n: Nat, +x: Nat, +at: Nat, +top: Nat, +tt: Sp.Le(at, top), +sum: {Nat.add(n, at) == top : Nat}, +m: List<&2, Nt.Wd>, +a: Nat, +m2: List<&2, Nt.Wd>, +b: Nat, +e: {Hp.Mem.words(k, m2, b) == Ls.Shift.words(x, at, top, Hp.Mem.words(k, m, a)) : List<&2, Nt.Wd>},
  h: Ls.Slides(k, x, at, top, m, a)) -> Sm.Moves(k, at, top, Dw.Marks.mem(n, x, at), m, a, m2, b):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{w, t}:
      +v = Ls.Shift.word(x, at, top, Nt.Mem.get(m, a))
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, b), v, Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => Dw.head(ws), Hp.Mem.words(1n+p, m2, b), Ls.Shift.words(x, at, top, Hp.Mem.words(1n+p, m, a)), e)) : Sm.Moved(at, top, Dw.Marks.mem(n, x, at), Nt.Mem.get(m, a), _);
          moved.of(n, x, at, top, tt, sum, Nt.Mem.get(m, a), w) : Sm.Moved(at, top, Dw.Marks.mem(n, x, at), Nt.Mem.get(m, a), Nt.Mem.get(m2, b))),
        moves.of(p, n, x, at, top, tt, sum, m, 1n+a, m2, 1n+b, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Kp.tail(ws), Hp.Mem.words(1n+p, m2, b), Ls.Shift.words(x, at, top, Hp.Mem.words(1n+p, m, a)), e), t))

# The cells after it
# ------------------

# the cells qs with those that stay: from lo on, all of them are young
def Young(+qs: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +base: Nat, +end: Nat, +lo: Nat, +top: Nat) -> Data:
  Sp.And(Sp.Spots.fit(qs, base, end), Sm.Spots.far(rest, lo, top, lo, top))

def young.at(+qs: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +base: Nat, +end: Nat, +lo: Nat, +top: Nat, +b: Nat, y: Young(qs, rest, base, end, lo, top), le: Sp.Le(lo, b)) -> {Sp.Spots.below(Kp.app(qs, rest), b) == False{} : Bool}:
  (f, o) = y
  Equal.trans(Bool, Sp.Spots.below(Kp.app(qs, rest), b), Sp.Spots.below(rest, b), False{}, Wr.below.app(qs, rest, base, end, b, f), Sm.far.below(rest, lo, top, lo, top, o, b, le))

def places.down(ps: List<&2, Sp.Spot>, +hi: Nat, +qs: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +base: Nat, +end: Nat, +n: Nat, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +m3: List<&2, Nt.Wd>, +ex: {Nat.add(x, lo) == at : Nat}, +sum: {Nat.add(n, at) == top : Nat},
  +h: Sp.Spots.fit(ps, at, hi), +le: Sp.Le(hi, top), +more: Hp.Spots.more(Lw.Shift.spots(x, ps), qs), +y: Young(qs, rest, base, end, lo, top), +mv: Sm.Moves(n, at, top, Dw.Marks.mem(n, x, at), m, at, m3, lo)) -> Sm.Places(ps, at, top, Dw.Marks.mem(n, x, at), m, m3, Kp.app(qs, rest)):
  match ps h more:
    case Nil{} _ _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +more1} Tuple{some, Tuple{e, f}} +mo:
      +b = Nat.sub(a, x)
      +from = Wr.fit.le(more1, at, a, f)
      +to = K.le.trans(Nat.add(k, a), hi, top, e, le)
      (Inr{(b, (Dw.mark.at(n, x, at, top, a, sum, from, K.le.trans(1n+a, Nat.add(k, a), top, L.le.right(1n, k, a, some), to)),
          (Dn.has.left(qs, rest, b, k, Kp.has.more(Con{Sp.Spot{b, k}, Lw.Shift.spots(x, more1)}, qs, mo, b, k, Inl{({==}, {==})})), (young.at(qs, rest, base, end, lo, top, b, y, Lw.sub.low(x, lo, at, a, ex, from)), Lw.part.down(n, x, lo, at, top, m, m3, a, k, ex, sum, from, to, mv)))))},
        places.down(more1, a, qs, rest, base, end, n, x, lo, at, top, m, m3, ex, sum, f, K.le.trans(a, Nat.add(k, a), top, L.le.up(k, a), to),
          Kp.more.trans(Lw.Shift.spots(x, more1), Con{Sp.Spot{b, k}, Lw.Shift.spots(x, more1)}, qs, Kp.more.con(Sp.Spot{b, k}, Lw.Shift.spots(x, more1)), mo), y, mv))

# The slide
# ---------

# the memory after a slide of n words from at to lo, by x
def Slid(+n: Nat, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  Nt.Mem.put(Ls.Shift.words(x, at, top, Hp.Mem.words(n, m, at)), m, lo)

def shift.len(ws: List<&2, Nt.Wd>, +x: Nat, +to: Nat, +top: Nat) -> {Nv.Wds.length(Ls.Shift.words(x, to, top, ws)) == Nv.Wds.length(ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, Nv.Wds.length(Ls.Shift.words(x, to, top, rest)), Nv.Wds.length(rest), shift.len(rest, x, to, top))

def slid.len(+n: Nat, +x: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>) -> {Nv.Wds.length(Ls.Shift.words(x, at, top, Hp.Mem.words(n, m, at))) == n : Nat}:
  Equal.trans(Nat, Nv.Wds.length(Ls.Shift.words(x, at, top, Hp.Mem.words(n, m, at))), Nv.Wds.length(Hp.Mem.words(n, m, at)), n, shift.len(Hp.Mem.words(n, m, at), x, at, top), Li.len.words(n, m, at))

def slid.words(+n: Nat, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>) -> {Hp.Mem.words(n, Slid(n, x, lo, at, top, m), lo) == Ls.Shift.words(x, at, top, Hp.Mem.words(n, m, at)) : List<&2, Nt.Wd>}:
  +vs = Ls.Shift.words(x, at, top, Hp.Mem.words(n, m, at))
  %slid.len(n, x, at, top, m) : {Hp.Mem.words(_, Nt.Mem.put(vs, m, lo), lo) == vs : List<&2, Nt.Wd>}
  Hp.put.words(vs, m, lo)

# the cells that stay have the same words, and the bottom frame too
def slid.keeps(+n: Nat, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +rest: List<&2, Sp.Spot>, +four: Sp.Le(4n, lo), +la: Sp.Le(lo, at), +sum: {Nat.add(n, at) == top : Nat}, +fr: Sm.Spots.far(rest, lo, top, lo, top)) -> Hp.Keeps(m, Nil{}, rest, Slid(n, x, lo, at, top, m), Nil{}, rest):
  +vs = Ls.Shift.words(x, at, top, Hp.Mem.words(n, m, at))
  +up = L.lin([n, lo, at, top], L.P{L.V{0n}, L.V{1n}}, L.V{3n}, [L.F{L.V{1n}, L.V{2n}}, L.F{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}], (la, (L.le.eq(Nat.add(n, at), top, sum), Unit{})), {==})
  Hp.put(m, Nil{}, rest, vs, lo, four, Unit{}, Sm.far.apart(rest, lo, top, lo, top, fr, lo, Nv.Wds.length(vs), K.le.refl(lo), (%Equal.sym(Nat, Nv.Wds.length(vs), n, slid.len(n, x, at, top, m)) : Sp.Le(Nat.add(_, lo), top); up : Sp.Le(Nat.add(Nv.Wds.length(vs), lo), top))))

# all that the slide asks of the words from at to top, which hold the trees zs
def slides.of(+zs: Sp.Tree, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +four: Sp.Le(4n, lo), +la: Sp.Le(lo, at), +fit: Sp.Spots.fit(ns, at, top), +fr: Sm.Spots.far(rest, lo, top, lo, top), +hz: Sp.Holds.list(zs, m, ns, rest, at)) -> Ls.Slides(Sp.Tree.count(zs), x, at, top, m, at):
  words.of(zs, x, lo, at, top, m, ns, rest, at, fit, fr, la, K.le.trans(4n, lo, at, four, la), hz)

# all lists at at are now at lo; zs are all the words from at to top. No cell of rest points to one of ns
def slid.list(+xs: Sp.Tree, +zs: Sp.Tree, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +four: Sp.Le(4n, lo), +ex: {Nat.add(x, lo) == at : Nat}, +fit: Sp.Spots.fit(ns, at, top), +fr: Sm.Spots.far(rest, lo, top, lo, top),
  +hz: Sp.Holds.list(zs, m, ns, rest, at), +sum: {Nat.add(Sp.Tree.count(zs), at) == top : Nat}, +hx: Sp.Holds.list(xs, m, ns, rest, at), +le: Sp.Le(Sp.Tree.count(xs), Sp.Tree.count(zs))) ->
  Sp.Holds.list(xs, Slid(Sp.Tree.count(zs), x, lo, at, top, m), Nil{}, Kp.app(Lw.Shift.spots(x, ns), rest), lo):
  +n = Sp.Tree.count(zs)
  +m3 = Slid(n, x, lo, at, top, m)
  +qs = Lw.Shift.spots(x, ns)
  +cs = Kp.app(qs, rest)
  +f = Dw.Marks.mem(n, x, at)
  +la = {(%ex : Sp.Le(lo, _); L.le.up(x, lo)) : Sp.Le(lo, at)}
  +fa = K.le.trans(4n, lo, at, four, la)
  +tt = Wr.fit.le(ns, at, top, fit)
  +fo = off.up(rest, lo, at, top, la, Sm.off.far(rest, lo, top, lo, top, fr))
  +xl = {(%ex : Sp.Le(x, _); K.le.add(x, lo)) : Sp.Le(x, at)}
  +fq = Lw.fit.shift(ns, x, at, top, xl, K.le.trans(x, at, top, xl, tt), fit)
  +keeps = Dn.keeps.wide(qs, rest, m, m3, slid.keeps(n, x, lo, at, top, m, rest, four, la, sum, fr))
  +mv = moves.of(n, n, x, at, top, tt, sum, m, at, m3, lo, slid.words(n, x, lo, at, top, m), slides.of(zs, x, lo, at, top, m, ns, rest, four, la, fit, fr, hz))
  +sim = {(fa, (fit, (fo, (places.down(ns, top, qs, rest, Nat.sub(at, x), Nat.sub(top, x), n, x, lo, at, top, m, m3, ex, sum, fit, K.le.refl(top), Kp.more.refl(qs), (fq, fr), mv), keeps)))) : Sm.Sim(at, top, top, f, m, m3, ns, rest, cs)}
  Sm.sim.at(xs, at, top, top, f, m, m3, ns, rest, cs, sim, Sp.At.list{at}, Sp.At.list{lo}, W.moves.take(n, Sp.Tree.count(xs), at, top, f, m, at, m3, lo, le, mv), hx)

# and each pointer that the roots reach went where the marks say
def slid.went(+xs: Sp.Tree, +zs: Sp.Tree, +x: Nat, +lo: Nat, +at: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +four: Sp.Le(4n, lo), +ex: {Nat.add(x, lo) == at : Nat}, +fit: Sp.Spots.fit(ns, at, top), +fr: Sm.Spots.far(rest, lo, top, lo, top),
  +hz: Sp.Holds.list(zs, m, ns, rest, at), +sum: {Nat.add(Sp.Tree.count(zs), at) == top : Nat}, +hx: Sp.Holds.list(xs, m, ns, rest, at), +le: Sp.Le(Sp.Tree.count(xs), Sp.Tree.count(zs))) ->
  Gw.Went(xs, m, at, Slid(Sp.Tree.count(zs), x, lo, at, top, m), lo):
  +n = Sp.Tree.count(zs)
  +m3 = Slid(n, x, lo, at, top, m)
  +qs = Lw.Shift.spots(x, ns)
  +cs = Kp.app(qs, rest)
  +f = Dw.Marks.mem(n, x, at)
  +la = {(%ex : Sp.Le(lo, _); L.le.up(x, lo)) : Sp.Le(lo, at)}
  +fa = K.le.trans(4n, lo, at, four, la)
  +tt = Wr.fit.le(ns, at, top, fit)
  +fo = off.up(rest, lo, at, top, la, Sm.off.far(rest, lo, top, lo, top, fr))
  +xl = {(%ex : Sp.Le(x, _); K.le.add(x, lo)) : Sp.Le(x, at)}
  +fq = Lw.fit.shift(ns, x, at, top, xl, K.le.trans(x, at, top, xl, tt), fit)
  +keeps = Dn.keeps.wide(qs, rest, m, m3, slid.keeps(n, x, lo, at, top, m, rest, four, la, sum, fr))
  +mv = moves.of(n, n, x, at, top, tt, sum, m, at, m3, lo, slid.words(n, x, lo, at, top, m), slides.of(zs, x, lo, at, top, m, ns, rest, four, la, fit, fr, hz))
  +sim = {(fa, (fit, (fo, (places.down(ns, top, qs, rest, Nat.sub(at, x), Nat.sub(top, x), n, x, lo, at, top, m, m3, ex, sum, fit, K.le.refl(top), Kp.more.refl(qs), (fq, fr), mv), keeps)))) : Sm.Sim(at, top, top, f, m, m3, ns, rest, cs)}
  Gw.sim(xs, at, top, top, f, m, m3, ns, rest, cs, sim, at, lo, W.moves.take(n, Sp.Tree.count(xs), at, top, f, m, at, m3, lo, le, mv), hx)
