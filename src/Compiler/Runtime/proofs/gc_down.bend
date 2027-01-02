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
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.ptr{_, _, _, _}:
      K.ff({Sl.Shift.word(x, to, w) == w : Nt.Wd}, h)
    case Nt.Wd.none{}:
      K.ff({Sl.Shift.word(x, to, w) == w : Nt.Wd}, h)
    case Nt.Wd.fwd{_}:
      K.ff({Sl.Shift.word(x, to, w) == w : Nt.Wd}, h)
    case Nt.Wd.adr{_}:
      K.ff({Sl.Shift.word(x, to, w) == w : Nt.Wd}, h)
    case Nt.Wd.num{_}:
      K.ff({Sl.Shift.word(x, to, w) == w : Nt.Wd}, h)
    case Nt.Wd.slot{_, _}:
      K.ff({Sl.Shift.word(x, to, w) == w : Nt.Wd}, h)
    case Nt.Wd.raw{_}:
      K.ff({Sl.Shift.word(x, to, w) == w : Nt.Wd}, h)
    case Nt.Wd.flat{_, _}:
      K.ff({Sl.Shift.word(x, to, w) == w : Nt.Wd}, h)
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def word.cell(+x: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +t: Nt.Cell, +d: Bool, +ks: Sp.Tree, +w: Nt.Wd, +fit: Sp.Spots.fit(ns, to, top), +fo: Sm.Spots.out(rest, to, top, top), +low: Sp.Le(4n, to),
  c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, ks, m, Nil{}, Kp.app(ns, rest), a))))) -> Sl.Slides.word(x, to, top, w):
  (+a, (+o, (+e, (_, (+some, wh))))) = c
  match wh:
    case Inl{(f, _)}:
      match f:
    case Inr{Inl{(+has, _)}}:
      Inr{(t, (d, (a, (o, (e, {\{Inl: +g3 => Inr{(Wr.has.start(ns, to, top, a, Sp.Tree.count(ks), fit, g3), Wr.has.below(ns, to, top, a, Sp.Tree.count(ks), fit, g3))}; \{Inr: +g3 => {\{Inl: +w1052 => Inl{w1052}; \{Inr: g2 => Sm.no.both(Sp.Alt(Sp.Le(1n+a, to), Sp.And(Sp.Le(to, a), Sp.Le(1n+a, top))), a, top, K.le.trans(1n+a, Nat.add(Sp.Tree.count(ks), a), top, L.le.right(1n, Sp.Tree.count(ks), a, some), Sm.out.end(rest, to, top, top, a, Sp.Tree.count(ks), fo, g3)), g2); \{}}} : @h2: Sp.Alt(Sp.Le(1n+a, to), Sp.Le(top, a)) -> Sp.Alt(Sp.Le(1n+a, to), Sp.And(Sp.Le(to, a), Sp.Le(1n+a, top)))}(Sm.out.first(to, top, a, Sp.Tree.count(ks), some, Sm.out.has(rest, to, top, top, a, Sp.Tree.count(ks), fo, g3))); \{}}} : @h3: Sp.Alt(Sp.Spots.has(ns, a, Sp.Tree.count(ks)), Sp.Spots.has(rest, a, Sp.Tree.count(ks))) -> Sp.Alt(Sp.Le(1n+a, to), Sp.And(Sp.Le(to, a), Sp.Le(1n+a, top)))}(Yo.has.either(ns, rest, a, Sp.Tree.count(ks), has)))))))}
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
  marks.get(n, c, x, Marks.mem(n, x, at), at, L.le.cancel(at, 1n+c, n, L.le([at, c, n, a, top], [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.P{L.C{1n}, L.V{3n}}, L.V{4n}}, L.F{L.V{4n}, L.P{L.V{2n}, L.V{0n}}}], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.V{0n}, L.V{2n}}, (L.eq.le(Nat.add(c, at), a, s), (to, (L.le.rev(top, Nat.add(n, at), sum), {==}))))), (%marks.len(n, x, at) : {Hp.Mem.words(_, Marks.mem(n, x, at), at) == Marks(n, x, at) : List<&2, Nt.Wd>}; Hp.put.words(Marks(n, x, at), Nil{}, at)))

def moves.of(k: Nat, +n: Nat, +x: Nat, +at: Nat, +top: Nat, +sum: {Nat.add(n, at) == top : Nat}, +m: List<&2, Nt.Wd>, +a: Nat, +m2: List<&2, Nt.Wd>, +b: Nat, +e: {Hp.Mem.words(k, m2, b) == Sl.Shift.words(x, at, Hp.Mem.words(k, m, a)) : List<&2, Nt.Wd>},
  h: Sl.Slides(k, x, at, top, m, a)) -> Sm.Moves(k, at, top, Marks.mem(n, x, at), m, a, m2, b):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{w, t}:
      +v = Sl.Shift.word(x, at, Nt.Mem.get(m, a))
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, b), v, Equal.cong(List<&2, Nt.Wd>, Nt.Wd, ws => head(ws), Hp.Mem.words(1n+p, m2, b), Sl.Shift.words(x, at, Hp.Mem.words(1n+p, m, a)), e)) : Sm.Moved(at, top, Marks.mem(n, x, at), Nt.Mem.get(m, a), _);
          {\{Inl: \{Tuple: \{Tuple: _ => s => e2 => Inl{(e2, s)}; \{}}; \{}}; \{Inr: \{Tuple: +t2 => \{Tuple: +d => \{Tuple: +a2 => \{Tuple: +o => \{Tuple: +e2 => \{Inl: +low => (%Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t2, d, a2, o}, e2) : Sm.Moved(at, top, Marks.mem(n, x, at), _, Sl.Shift.word(x, at, _)); %Equal.sym(Bool, Nat.is_lt(a2, at), True{}, K.le.lt(a2, at, low)) : Sm.Moved(at, top, Marks.mem(n, x, at), Nt.Wd.ptr{t2, d, a2, o}, Nt.Wd.ptr{t2, d, Bool.pick(Nat, _, a2, Nat.sub(a2, x)), o}); Inl{({==}, Inl{low})}); \{Inr: +r => (+from = K.p2.fst(Sp.Le(at, a2), Sp.Le(1n+a2, top), r); +to = K.p2.snd(Sp.Le(at, a2), Sp.Le(1n+a2, top), r); %Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t2, d, a2, o}, e2) : Sm.Moved(at, top, Marks.mem(n, x, at), _, Sl.Shift.word(x, at, _)); %Equal.sym(Bool, Nat.is_lt(a2, at), False{}, O.not.lt(a2, at, from)) : Sm.Moved(at, top, Marks.mem(n, x, at), Nt.Wd.ptr{t2, d, a2, o}, Nt.Wd.ptr{t2, d, Bool.pick(Nat, _, a2, Nat.sub(a2, x)), o}); Inr{(t2, (d, (a2, (Nat.sub(a2, x), (o, ({==}, ({==}, (mark.at(n, x, at, top, a2, sum, from, to), (from, to)))))))))}); \{}}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: Sl.Slides.word(x, at, top, Nt.Mem.get(m, a)) -> Sm.Moved(at, top, Marks.mem(n, x, at), Nt.Mem.get(m, a), Sl.Shift.word(x, at, Nt.Mem.get(m, a)))}(w) : Sm.Moved(at, top, Marks.mem(n, x, at), Nt.Mem.get(m, a), Nt.Mem.get(m2, b))),
        moves.of(p, n, x, at, top, sum, m, 1n+a, m2, 1n+b, Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, ws => Kp.tail(ws), Hp.Mem.words(1n+p, m2, b), Sl.Shift.words(x, at, Hp.Mem.words(1n+p, m, a)), e), t))
