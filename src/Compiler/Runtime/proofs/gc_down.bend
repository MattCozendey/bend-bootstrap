# collector: the heap after a slide
# =================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_ops.bend as O
import ./gc_held.bend as Hd
import ./gc_sim.bend as Sm
import ./gc_words.bend as W
import ./gc_list.bend as Li
import ./gc_slide.bend as Sl
import ./gc_young.bend as Yo

# The words of a slide
# --------------------

# a word that is no pointer stays as it is
def plain.shift(+x: Nat, +to: Nat, w: Nt.Wd, h: {Sp.Wd.is_plain(w) == True{} : Bool}) -> {Sl.Shift.word(x, to, w) == w : Nt.Wd}:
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
      K.ff({Sl.Shift.word(x, to, Nt.Wd.ptr{x1, x2, x3, uw1729}) == Nt.Wd.ptr{x1, x2, x3, uw1729} : Nt.Wd}, h)
    case Nt.Wd.none{}:
      K.ff({Sl.Shift.word(x, to, Nt.Wd.none{}) == Nt.Wd.none{} : Nt.Wd}, h)
    case Nt.Wd.fwd{+x1}:
      K.ff({Sl.Shift.word(x, to, Nt.Wd.fwd{x1}) == Nt.Wd.fwd{x1} : Nt.Wd}, h)
    case Nt.Wd.adr{+x1}:
      K.ff({Sl.Shift.word(x, to, Nt.Wd.adr{x1}) == Nt.Wd.adr{x1} : Nt.Wd}, h)
    case Nt.Wd.num{+x1}:
      K.ff({Sl.Shift.word(x, to, Nt.Wd.num{x1}) == Nt.Wd.num{x1} : Nt.Wd}, h)
    case Nt.Wd.slot{+x1, +x2}:
      K.ff({Sl.Shift.word(x, to, Nt.Wd.slot{x1, x2}) == Nt.Wd.slot{x1, x2} : Nt.Wd}, h)
    case Nt.Wd.raw{+x1}:
      K.ff({Sl.Shift.word(x, to, Nt.Wd.raw{x1}) == Nt.Wd.raw{x1} : Nt.Wd}, h)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff({Sl.Shift.word(x, to, Nt.Wd.flat{ws, pg}) == Nt.Wd.flat{ws, pg} : Nt.Wd}, h)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1730}:
      {==}

def side.out(-to: Nat, +top: Nat, +a: Nat, h: Sp.Alt(Sp.Le(1n+a, to), Sp.Le(top, a)), +e: Sp.Le(1n+a, top)) -> Sp.Alt(Sp.Le(1n+a, to), Sp.And(Sp.Le(to, a), Sp.Le(1n+a, top))):
  match h:
    case Inl{g}:
      Inl{g}
    case Inr{g}:
      Sm.no.both(Sp.Alt(Sp.Le(1n+a, to), Sp.And(Sp.Le(to, a), Sp.Le(1n+a, top))), a, top, e, g)

# the cells ns move and the cells rest stay
def cell.side(+to: Nat, +top: Nat, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +fit: Sp.Spots.fit(ns, to, top), +fo: Sm.Spots.out(rest, to, top, top), h: Sp.Alt(Sp.Spots.has(ns, a, k), Sp.Spots.has(rest, a, k))) ->
  Sp.Alt(Sp.Le(1n+a, to), Sp.And(Sp.Le(to, a), Sp.Le(1n+a, top))):
  match h:
    case Inl{+g}:
      Inr{(Wr.has.start(ns, to, top, a, k, fit, g), Wr.has.below(ns, to, top, a, k, fit, g))}
    case Inr{+g}:
      side.out(to, top, a, Sm.out.first(to, top, a, k, some, Sm.out.has(rest, to, top, top, a, k, fo, g)), K.le.trans(1n+a, Nat.add(k, a), top, L.le.right(1n, k, a, some), Sm.out.end(rest, to, top, top, a, k, fo, g)))

def word.cell(+x: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +t: Nt.Cell, +d: Bool, +ks: Sp.Tree, +w: Nt.Wd, +fit: Sp.Spots.fit(ns, to, top), +fo: Sm.Spots.out(rest, to, top, top), +low: Sp.Le(4n, to),
  c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, ks, m, Nil{}, Kp.app(ns, rest), a))))) -> Sl.Slides.word(x, to, top, w):
  (+a, (+o, (+e, (_, (+some, wh))))) = c
  match wh:
    case Inl{(f, _)}:
      match f:
    case Inr{Inl{(+has, _)}}:
      Inr{(t, (d, (a, (o, (e, cell.side(to, top, ns, rest, a, Sp.Tree.count(ks), some, fit, fo, Yo.has.either(ns, rest, a, Sp.Tree.count(ks), has)))))))}
    case Inr{Inr{(_, (+g, _))}}:
      Inr{(t, (d, (a, (o, (e, Inl{(%Equal.sym(Nat, a, Rt.Bottom.frame(), g) : Sp.Le(1n+_, to); K.le.trans(3n, 4n, to, {==}, low) : Sp.Le(1n+a, to))})))))}

# a word that holds a tree
def word.of(x0: Sp.Tree, +x: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +w: Nt.Wd, +fit: Sp.Spots.fit(ns, to, top), +fo: Sm.Spots.out(rest, to, top, top), +low: Sp.Le(4n, to), +h: Sp.Holds(x0, m, Nil{}, Kp.app(ns, rest), w)) -> Sl.Slides.word(x, to, top, w):
  match x0:
    case Sp.Tree.leaf{+v}:
      +p = K.p2.snd({v == w : Nt.Wd}, {Sp.Wd.is_plain(w) == True{} : Bool}, h)
      Inl{(Hd.plain.still(to, top, w, p), plain.shift(x, to, w, p))}
    case Sp.Tree.cell{+t, +d, +ks}:
      word.cell(x, to, top, m, ns, rest, t, d, ks, w, fit, fo, low, Kp.cell.inv(t, d, ks, m, Nil{}, Kp.app(ns, rest), w, h))
    case Sp.Tree.nil{}:
      match h:
    case Sp.Tree.con{_, _}:
      match h:

def words.of(zs: Sp.Tree, +x: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +a: Nat, +fit: Sp.Spots.fit(ns, to, top), +fo: Sm.Spots.out(rest, to, top, top), +low: Sp.Le(4n, to), h: Sp.Holds.list(zs, m, Nil{}, Kp.app(ns, rest), a)) -> Sl.Slides(Sp.Tree.count(zs), x, to, top, m, a):
  match zs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{+z, +more} Tuple{g, t}:
      (word.of(z, x, to, top, m, ns, rest, Nt.Mem.get(m, a), fit, fo, low, g), words.of(more, x, to, top, m, ns, rest, 1n+a, fit, fo, low, t))
    case Sp.Tree.leaf{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} g:
      match g:

# The marks
# ---------

# for each address, the one that it goes down to
def Marks(n: Nat, +x: Nat, +a: Nat) -> List<&2, Nt.Wd>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Nt.Wd.fwd{Nat.sub(a, x)}, Marks(p, x, 1n+a)}

def marks.len(n: Nat, +x: Nat, +a: Nat) -> {List.length(&2, Nt.Wd, Marks(n, x, a)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Wd, Marks(p, x, 1n+a)), p, marks.len(p, x, 1n+a))

def Marks.mem(+n: Nat, +x: Nat, +at: Nat) -> List<&2, Nt.Wd>:
  Nt.Mem.put(Marks(n, x, at), Nil{}, at)

def marks.words(+n: Nat, +x: Nat, +at: Nat) -> {Hp.Mem.words(n, Marks.mem(n, x, at), at) == Marks(n, x, at) : List<&2, Nt.Wd>}:
  %marks.len(n, x, at) : {Hp.Mem.words(_, Marks.mem(n, x, at), at) == Marks(n, x, at) : List<&2, Nt.Wd>}
  Hp.put.words(Marks(n, x, at), Nil{}, at)

def head(ws: List<&2, Nt.Wd>) -> Nt.Wd:
  Nt.Mem.get(ws, 0n)

def marks.get(n: Nat, c: Nat, +x: Nat, +f: List<&2, Nt.Wd>, +a: Nat, le: Sp.Le(1n+c, n), +e: {Hp.Mem.words(n, f, a) == Marks(n, x, a) : List<&2, Nt.Wd>}) -> {Nt.Mem.get(f, Nat.add(c, a)) == Nt.Wd.fwd{Nat.sub(Nat.add(c, a), x)} : Nt.Wd}:
  match n c:
    case 0n +c0:
      K.ff({Nt.Mem.get(f, Nat.add(c0, a)) == Nt.Wd.fwd{Nat.sub(Nat.add(c0, a), x)} : Nt.Wd}, le)
    case 1n+(+p) 0n:
      Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => head(ws), Hp.Mem.words(1n+p, f, a), Marks(1n+p, x, a), e)
    case 1n+(+p) 1n+(+q):
      %K.add.succ(q, a) : {Nt.Mem.get(f, _) == Nt.Wd.fwd{Nat.sub(_, x)} : Nt.Wd}
      marks.get(p, q, x, f, 1n+a, le, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Kp.tail(ws), Hp.Mem.words(1n+p, f, a), Marks(1n+p, x, a), e))

# the mark of an address between at and top
def mark.at(+n: Nat, +x: Nat, +at: Nat, +top: Nat, +a: Nat, sum: {Nat.add(n, at) == top : Nat}, +from: Sp.Le(at, a), +to: Sp.Le(1n+a, top)) -> {Nt.Mem.get(Marks.mem(n, x, at), a) == Nt.Wd.fwd{Nat.sub(a, x)} : Nt.Wd}:
  +c = Nat.sub(a, at)
  +s = Equal.trans(Nat, Nat.add(c, at), Nat.add(at, c), a, K.add.comm(c, at), K.le.sub(at, a, from))
  %s : {Nt.Mem.get(Marks.mem(n, x, at), _) == Nt.Wd.fwd{Nat.sub(_, x)} : Nt.Wd}
  marks.get(n, c, x, Marks.mem(n, x, at), at, L.le.cancel(at, 1n+c, n, L.le([at, c, n, a, top], [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{4n}}, L.F{L.V{4n}, L.P{L.V{2n}, L.V{0n}}}], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.V{0n}, L.V{2n}}, (L.eq.le(Nat.add(c, at), a, s), (to, (L.le.rev(top, Nat.add(n, at), sum), {==}))))), marks.words(n, x, at))

# The slide as a move of all cells
# --------------------------------

def moved.of(+n: Nat, +x: Nat, +at: Nat, +top: Nat, +sum: {Nat.add(n, at) == top : Nat}, +w: Nt.Wd, h: Sl.Slides.word(x, at, top, w)) -> Sm.Moved(at, top, Marks.mem(n, x, at), w, Sl.Shift.word(x, at, w)):
  match h:
    case Inl{((_, s), e)}:
      Inl{(e, s)}
    case Inr{(+t, (+d, (+a, (+o, (+e, Inl{+low})))))}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sm.Moved(at, top, Marks.mem(n, x, at), _, Sl.Shift.word(x, at, _))
      %Equal.sym(Bool, Nat.is_lt(a, at), True{}, K.le.lt(a, at, low)) : Sm.Moved(at, top, Marks.mem(n, x, at), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Nat.sub(a, x)), o})
      Inl{({==}, Inl{low})}
    case Inr{(+t, (+d, (+a, (+o, (+e, Inr{+r})))))}:
      +from = K.p2.fst(Sp.Le(at, a), Sp.Le(1n+a, top), r)
      +to = K.p2.snd(Sp.Le(at, a), Sp.Le(1n+a, top), r)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sm.Moved(at, top, Marks.mem(n, x, at), _, Sl.Shift.word(x, at, _))
      %Equal.sym(Bool, Nat.is_lt(a, at), False{}, O.not.lt(a, at, from)) : Sm.Moved(at, top, Marks.mem(n, x, at), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Nat.sub(a, x)), o})
      Inr{(t, (d, (a, (Nat.sub(a, x), (o, ({==}, ({==}, (mark.at(n, x, at, top, a, sum, from, to), (from, to)))))))))}

def moves.of(k: Nat, +n: Nat, +x: Nat, +at: Nat, +top: Nat, +sum: {Nat.add(n, at) == top : Nat}, +m: List<&2, Nt.Wd>, +a: Nat, +m2: List<&2, Nt.Wd>, +b: Nat, +e: {Hp.Mem.words(k, m2, b) == Sl.Shift.words(x, at, Hp.Mem.words(k, m, a)) : List<&2, Nt.Wd>},
  h: Sl.Slides(k, x, at, top, m, a)) -> Sm.Moves(k, at, top, Marks.mem(n, x, at), m, a, m2, b):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{w, t}:
      +v = Sl.Shift.word(x, at, Nt.Mem.get(m, a))
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, b), v, Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => head(ws), Hp.Mem.words(1n+p, m2, b), Sl.Shift.words(x, at, Hp.Mem.words(1n+p, m, a)), e)) : Sm.Moved(at, top, Marks.mem(n, x, at), Nt.Mem.get(m, a), _);
          moved.of(n, x, at, top, sum, Nt.Mem.get(m, a), w) : Sm.Moved(at, top, Marks.mem(n, x, at), Nt.Mem.get(m, a), Nt.Mem.get(m2, b))),
        moves.of(p, n, x, at, top, sum, m, 1n+a, m2, 1n+b, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Kp.tail(ws), Hp.Mem.words(1n+p, m2, b), Sl.Shift.words(x, at, Hp.Mem.words(1n+p, m, a)), e), t))
