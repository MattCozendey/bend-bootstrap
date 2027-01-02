# collector: cells that have moved hold the same trees
# ====================================================
#
# The one induction over trees that a collection needs. The cells between the addresses
# lo and hi of a memory h have moved: a memory f has the mark fwd{b} at the first
# word of each that is now at b. When each word of h has become the word that points
# to the new places, what a word of h holds, the word that it became holds. The proofs
# of a collection use this three times: for the nursery, for the old space, and for the
# slide, where f is a memory that only the proof has.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_held.bend as Hd
import ./gc_ops.bend as O
import ./gc_mem.bend as M

# Cells that stay
# ---------------

# the cells ps end below lo, or they start past hi; and they end below at
def Spots.out(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +k}, rest}:
      Sp.And(Sp.Alt(Sp.Le(Nat.add(k, a), lo), Sp.Le(hi, a)), Sp.And(Sp.Le(Nat.add(k, a), at), Spots.out(rest, lo, hi, at)))

def out.has(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +a: Nat, +k: Nat, h: Spots.out(ps, lo, hi, at), g: Sp.Spots.has(ps, a, k)) -> Sp.Alt(Sp.Le(Nat.add(k, a), lo), Sp.Le(hi, a)):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+c, _}, _} Tuple{o, _} Inl{Tuple{e, f}}:
      %e : Sp.Alt(Sp.Le(Nat.add(k, _), lo), Sp.Le(hi, _))
      %f : Sp.Alt(Sp.Le(Nat.add(_, c), lo), Sp.Le(hi, c))
      o
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, Tuple{_, t}} Inr{g1}:
      out.has(rest, lo, hi, at, a, k, t, g1)

def out.end(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +a: Nat, +k: Nat, h: Spots.out(ps, lo, hi, at), g: Sp.Spots.has(ps, a, k)) -> Sp.Le(Nat.add(k, a), at):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+c, _}, _} Tuple{_, Tuple{o, _}} Inl{Tuple{e, f}}:
      %e : Sp.Le(Nat.add(k, _), at)
      %f : Sp.Le(Nat.add(_, c), at)
      o
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, Tuple{_, t}} Inr{g1}:
      out.end(rest, lo, hi, at, a, k, t, g1)

def out.mark(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, h: Spots.out(ps, lo, hi, at), +a: Nat, +from: Sp.Le(lo, a), +to: Sp.Le(1n+a, hi)) -> Hp.Spots.apart(ps, a, 1n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{o, Tuple{_, t}}:
      ({\{Inl: e => Inr{K.le.trans(Nat.add(k, c), lo, a, e, from)}; \{Inr: e => Inl{K.le.trans(1n+a, hi, c, to, e)}; \{}}} : @h2: Sp.Alt(Sp.Le(Nat.add(k, c), lo), Sp.Le(hi, c)) -> Sp.Alt(Sp.Le(1n+a, c), Sp.Le(Nat.add(k, c), a))}(o), out.mark(rest, lo, hi, at, t, a, from, to))

# words from at on are in none of them
def out.apart(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, h: Spots.out(ps, lo, hi, at), +a: Nat, +n: Nat, +le: Sp.Le(at, a)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{_, Tuple{e, t}}:
      (Inr{K.le.trans(Nat.add(k, c), at, a, e, le)}, out.apart(rest, lo, hi, at, t, a, n, le))

# a cell from at on is not below their mark
def out.below(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, h: Spots.out(ps, lo, hi, at), +a: Nat, +le: Sp.Le(at, a)) -> {Sp.Spots.below(ps, a) == False{} : Bool}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+c, 0n}, _} Tuple{_, Tuple{e, _}}:
      O.not.lt(a, c, K.le.trans(c, at, a, e, le))
    case Con{Sp.Spot{_, 1n+_}, +rest} Tuple{_, Tuple{_, t}}:
      out.below(rest, lo, hi, at, t, a, le)

# Words
# -----

# the word w has become v
def Moved(+lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd) -> Data:
  Sp.Alt(Sp.And({v == w : Nt.Wd}, Hd.Still(lo, hi, w)),
    Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Nat, b => Hp.Ex(Bool, o =>
      Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Sp.And({v == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, Sp.And({Nt.Mem.get(f, a) == Nt.Wd.fwd{b} : Nt.Wd},
        Sp.And(Sp.Le(lo, a), Sp.Le(1n+a, hi)))))))))))

# the n words from a on in h have become those from b on in m
def Moves(n: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +a: Nat, +m: List<&2, Nt.Wd>, +b: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Sp.And(Moved(lo, hi, f, Nt.Mem.get(h, a), Nt.Mem.get(m, b)), Moves(p, lo, hi, f, h, 1n+a, m, 1n+b))

# the cell of k words at a in h is one of the cells cs of m now, a young one; or it has no
# mark: then its first word is still there. A cell that nothing points to can have any words
def Place(+a: Nat, +k: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>) -> Data:
  Sp.Alt({Nt.Mem.get(f, a) == Nt.Mem.get(h, a) : Nt.Wd},
    Hp.Ex(Nat, b => Sp.And({Nt.Mem.get(f, a) == Nt.Wd.fwd{b} : Nt.Wd}, Sp.And(Sp.Spots.has(cs, b, k), Sp.And({Sp.Spots.below(cs, b) == False{} : Bool}, Moves(k, lo, hi, f, h, a, m, b))))))

def Places(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +k}, rest}:
      Sp.And(Place(a, k, lo, hi, f, h, m, cs), Places(rest, lo, hi, f, h, m, cs))

# what the theorem asks: the cells new lie between lo and hi, and the others, the cells
# old, do not. Those have not moved
def Sim(+lo: Nat, +hi: Nat, +top: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +cs: List<&2, Sp.Spot>) -> Data:
  Sp.And(Sp.Le(4n, lo), Sp.And(Sp.Spots.fit(new, lo, hi), Sp.And(Spots.out(old, lo, hi, top),
    Sp.And(Places(new, lo, hi, f, h, m, cs), Hp.Keeps(h, Nil{}, old, m, Nil{}, cs)))))

# Pointers
# --------

def ptr.kind(w: Nt.Wd) -> Nt.Cell:
  match w:
    case Nt.Wd.ptr{t, _, _, _}:
      t
    case _:
      Nt.Cell.con{}

def ptr.flag(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, d, _, _}:
      d
    case _:
      False{}

def ptr.adr(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case Nt.Wd.fwd{a}:
      a
    case _:
      0n

def size.moved(+t: Nt.Cell, -lo: Nat, -hi: Nat, -f: List<&2, Nt.Wd>, -w: Nt.Wd, -v: Nt.Wd, h: Moved(lo, hi, f, w, v)) -> {Nt.Op.size.of(t, w) == Nt.Op.size.of(t, v) : Maybe<&2, Nt.Wd>}:
  match h:
    case Inl{(e, _)}:
      %Equal.sym(Nt.Wd, v, w, e) : {Nt.Op.size.of(t, w) == Nt.Op.size.of(t, _) : Maybe<&2, Nt.Wd>}
      {==}
    case Inr{(+u, (+d, (+a, (+b, (+o, (e, (g, _)))))))}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{u, d, a, o}, e) : {Nt.Op.size.of(t, _) == Nt.Op.size.of(t, v) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{u, d, b, o}, g) : {Nt.Op.size.of(t, Nt.Wd.ptr{u, d, a, o}) == Nt.Op.size.of(t, _) : Maybe<&2, Nt.Wd>}
      {\{Nt.Cell.ctor: _ => _ => {==}; \{Nt.Cell.pair: _ => {==}; \{Nt.Cell.con: {==}; \{Nt.Cell.fun: {==}; \{Nt.Cell.exp: {==}; \{Nt.Cell.frame: {==}; \{}}}}}}} : @t2: Nt.Cell -> {Nt.Op.size.of(t2, Nt.Wd.ptr{u, d, a, o}) == Nt.Op.size.of(t2, Nt.Wd.ptr{u, d, b, o}) : Maybe<&2, Nt.Wd>}}(t)

# Lookups
# -------

def no.both(-G: Type, a: Nat, b: Nat, h: Sp.Le(1n+a, b), g: Sp.Le(b, a)) -> G:
  match a b:
    case 0n 0n:
      K.ff(G, h)
    case 0n 1n+_:
      K.ff(G, g)
    case 1n+_ 0n:
      K.ff(G, h)
    case 1n+p 1n+q:
      no.both(G, p, q, h, g)

# a word of a cell that lies between lo and hi is there too
def still.no(-G: Type, +lo: Nat, +hi: Nat, +a: Nat, k: Nat, some: Sp.Le(1n, k), still: Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a)), from: Sp.Le(lo, a), to: Sp.Le(Nat.add(k, a), hi)) -> G:
  match k still:
    case 0n _:
      K.ff(G, some)
    case 1n+_ Inl{e}:
      no.both(G, a, lo, e, from)
    case 1n+(+p) Inr{e}:
      no.both(G, Nat.add(p, a), hi, to, K.le.trans(hi, a, Nat.add(p, a), e, L.le.up(p, a)))

# the first word of a cell is outside when the cell is
def out.first(+lo: Nat, +hi: Nat, +a: Nat, +k: Nat, +some: Sp.Le(1n, k), h: Sp.Alt(Sp.Le(Nat.add(k, a), lo), Sp.Le(hi, a))) -> Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a)):
  match h:
    case Inl{e}:
      Inl{K.le.trans(1n+a, Nat.add(k, a), lo, L.le.right(1n, k, a, some), e)}
    case Inr{_}:
      h

def place.at(ps: List<&2, Sp.Spot>, +a: Nat, +k: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>,
  places: Places(ps, lo, hi, f, h, m, cs), has: Sp.Spots.has(ps, a, k)) -> Place(a, k, lo, hi, f, h, m, cs):
  match ps places has:
    case Nil{} _ h0:
      match h0:
    case Con{Sp.Spot{+b, _}, _} Tuple{p, _} Inl{Tuple{e, g}}:
      %e : Place(_, k, lo, hi, f, h, m, cs)
      %g : Place(b, _, lo, hi, f, h, m, cs)
      p
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, q} Inr{t}:
      place.at(rest, a, k, lo, hi, f, h, m, cs, q, t)

# Cells
# -----

# the lists of a cell's trees go from h to m
def Goes(+xs: Sp.Tree, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +cs: List<&2, Sp.Spot>) -> Type:
  @+a: Nat -> @+b: Nat -> Moves(Sp.Tree.count(xs), lo, hi, f, h, a, m, b) -> Sp.Holds.list(xs, h, new, old, a) -> Sp.Holds.list(xs, m, Nil{}, cs, b)

# Trees
# -----

# the place p of x in h, and its place q in m
def Link(+x: Sp.Tree, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, p: Sp.At, q: Sp.At) -> Data:
  match p q:
    case Sp.At.word{+w} Sp.At.word{+v}:
      Moved(lo, hi, f, w, v)
    case Sp.At.list{+a} Sp.At.list{+b}:
      Moves(Sp.Tree.count(x), lo, hi, f, h, a, m, b)
    case Sp.At.word{_} Sp.At.list{_}:
      Empty
    case Sp.At.list{_} Sp.At.word{_}:
      Empty

def sim.at(x: Sp.Tree, +lo: Nat, +hi: Nat, +top: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +cs: List<&2, Sp.Spot>,
  +sim: Sim(lo, hi, top, f, h, m, new, old, cs), p: Sp.At, q: Sp.At, link: Link(x, lo, hi, f, h, m, p, q), holds: Sp.Holds.at(x, h, new, old, p)) -> Sp.Holds.at(x, m, Nil{}, cs, q):
  match x p q link holds:
    case Sp.Tree.leaf{+v0} Sp.At.word{+w} Sp.At.word{+v} l h0:
      {\{Inl: \{Tuple: e3 => _ => (%Equal.sym(Nt.Wd, v, w, e3) : Sp.And({v0 == _ : Nt.Wd}, {Sp.Wd.is_plain(_) == True{} : Bool}); h0); \{}}; \{Inr: \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: e3 => _ => K.ff(Sp.And({v0 == v : Nt.Wd}, {Sp.Wd.is_plain(v) == True{} : Bool}), (%e3 : {Sp.Wd.is_plain(_) == True{} : Bool}; K.p2.snd({v0 == w : Nt.Wd}, {Sp.Wd.is_plain(w) == True{} : Bool}, h0) : {False{} == True{} : Bool})); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @link3: Moved(lo, hi, f, w, v) -> Sp.And({v0 == v : Nt.Wd}, {Sp.Wd.is_plain(v) == True{} : Bool})}(l)
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} Sp.At.word{+v} l h0:
      {\{Inl: \{Tuple: e => s => \{Tuple: +a3 => \{Tuple: +o => \{Tuple: +g4 => c0 => (%Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, d, a3, o}, Equal.trans(Nt.Wd, v, w, Nt.Wd.ptr{t, d, a3, o}, e, g4)) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, _); {\{Tuple: _ => \{Tuple: fn2 => \{Tuple: _ => \{Tuple: _ => keeps => \{Tuple: +size2 => \{Tuple: +some3 => \{Inl: \{Tuple: +has3 => _ => still.no(Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, a3, o}), lo, hi, a3, Sp.Tree.count(xs), some3, (%g4 : Hd.Still(lo, hi, _); s : Hd.Still(lo, hi, Nt.Wd.ptr{t, d, a3, o})), Wr.has.start(new, lo, hi, a3, Sp.Tree.count(xs), fn2, has3), Wr.has.end(new, lo, hi, a3, Sp.Tree.count(xs), fn2, has3)); \{}}; \{Inr: +w1712 => Hp.keep(Sp.Tree.cell{t, d, xs}, h, Nil{}, old, m, Nil{}, cs, keeps, Nt.Wd.ptr{t, d, a3, o}, Kp.cell.out(t, d, xs, h, Nil{}, old, a3, o, (size2, (some3, Inr{w1712})))); \{}}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+sim3: Sim(lo, hi, top, f, h, m, new, old, cs) -> @c4: Kp.Cell.in(t, xs, h, new, old, a3) -> Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, a3, o})}(sim, c0)); \{}}; \{}}; \{}}; \{}}; \{Inr: \{Tuple: +u => \{Tuple: +e => \{Tuple: +a3 => \{Tuple: +b2 => \{Tuple: +o => \{Tuple: +i => \{Tuple: j => \{Tuple: +mark => \{Tuple: +from => to => \{Tuple: +a2 => \{Tuple: +o2 => \{Tuple: +g4 => c0 => (+same = Equal.trans(Nt.Wd, Nt.Wd.ptr{u, e, a3, o}, w, Nt.Wd.ptr{t, d, a2, o2}, Equal.sym(Nt.Wd, w, Nt.Wd.ptr{u, e, a3, o}, i), g4); %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{u, e, b2, o}, j) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, _); %Equal.sym(Nt.Cell, u, t, Equal.cong(Nt.Wd, Nt.Cell, w2 => ptr.kind(w2), Nt.Wd.ptr{u, e, a3, o}, Nt.Wd.ptr{t, d, a2, o2}, same)) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{_, e, b2, o}); %Equal.sym(Bool, e, d, Equal.cong(Nt.Wd, Bool, w3 => ptr.flag(w3), Nt.Wd.ptr{u, e, a3, o}, Nt.Wd.ptr{t, d, a2, o2}, same)) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, _, b2, o}); {\{Tuple: +low => \{Tuple: fn => \{Tuple: fo => \{Tuple: pl => _ => \{Tuple: +size => \{Tuple: +some => \{Inl: \{Tuple: +has => kids => {\{Inl: e2 => (+g2 = Equal.trans(Nt.Wd, Nt.Mem.get(h, a3), Nt.Mem.get(f, a3), Nt.Wd.fwd{b2}, Equal.sym(Nt.Wd, Nt.Mem.get(f, a3), Nt.Mem.get(h, a3), e2), mark); K.ft(Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, b2, o}), (%g2 : {Hd.Wd.is_fwd(_) == False{} : Bool}; K.p2.fst({Hd.Wd.is_fwd(Nt.Mem.get(h, a3)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(h, a3), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.first.quiet(xs, h, new, old, a3, some, kids)) : {True{} == False{} : Bool}))); \{Inr: \{Tuple: +c2 => \{Tuple: mark2 => \{Tuple: has2 => \{Tuple: young => mv => (+k = Sp.Tree.count(xs); %Equal.cong(Nt.Wd, Nat, w5 => ptr.adr(w5), Nt.Wd.fwd{c2}, Nt.Wd.fwd{b2}, Equal.trans(Nt.Wd, Nt.Wd.fwd{c2}, Nt.Mem.get(f, a3), Nt.Wd.fwd{b2}, Equal.sym(Nt.Wd, Nt.Mem.get(f, a3), Nt.Wd.fwd{c2}, mark2), mark)) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, _, o}); Kp.cell.out(t, d, xs, m, Nil{}, cs, c2, o, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(m, c2)), Nt.Op.size.of(t, Nt.Mem.get(h, a3)), Some{Nt.Wd.num{k}}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(h, a3)), Nt.Op.size.of(t, Nt.Mem.get(m, c2)), size.moved(t, lo, hi, f, Nt.Mem.get(h, a3), Nt.Mem.get(m, c2), {\{Zero: some2 => _ => K.ff(Moved(lo, hi, f, Nt.Mem.get(h, a3), Nt.Mem.get(m, c2)), some2); \{Succ: _ => some2 => \{Tuple: p2 => _ => p2; \{}}; \{}}} : @k2: Nat -> @some2: Sp.Le(1n, k2) -> @mv2: Moves(k2, lo, hi, f, h, a3, m, c2) -> Moved(lo, hi, f, Nt.Mem.get(h, a3), Nt.Mem.get(m, c2))}(k, some, mv))), size), (some, Inr{Inl{(has2, (%Equal.sym(List<&2, Sp.Spot>, Sp.Spots.gen(cs, c2), cs, Wr.gen.all(cs, c2, young)) : Sp.Holds.list(xs, m, Nil{}, _, c2); sim.at(xs, lo, hi, top, f, h, m, new, old, cs, sim, Sp.At.list{a3}, Sp.At.list{c2}, mv, kids) : Sp.Holds.list(xs, m, Nil{}, Sp.Spots.gen(cs, c2), c2)))}})))); \{}}; \{}}; \{}}; \{}}; \{}}} : @+pl2: Place(a3, Sp.Tree.count(xs), lo, hi, f, h, m, cs) -> Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, b2, o})}(place.at(new, a3, Sp.Tree.count(xs), lo, hi, f, h, m, cs, pl, has)); \{}}; \{Inr: \{Inl: \{Tuple: +has => _ => still.no(Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, b2, o}), lo, hi, a3, 1n, {==}, out.first(lo, hi, a3, Sp.Tree.count(xs), some, out.has(old, lo, hi, top, a3, Sp.Tree.count(xs), fo, has)), from, to); \{}}; \{Inr: \{Tuple: _ => \{Tuple: +g3 => _ => K.ff(Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, b2, o}), K.le.trans(4n, lo, Rt.Bottom.frame(), low, (%g3 : Sp.Le(lo, _); from : Sp.Le(lo, Rt.Bottom.frame())))); \{}}; \{}}; \{}}}; \{}}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+sim2: Sim(lo, hi, top, f, h, m, new, old, cs) -> @c3: Kp.Cell.in(t, xs, h, new, old, a3) -> Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, b2, o})}(sim, (%Equal.sym(Nat, a3, a2, Equal.cong(Nt.Wd, Nat, w4 => ptr.adr(w4), Nt.Wd.ptr{u, e, a3, o}, Nt.Wd.ptr{t, d, a2, o2}, same)) : Kp.Cell.in(t, xs, h, new, old, _); c0 : Kp.Cell.in(t, xs, h, new, old, a3)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}} : @link2: Moved(lo, hi, f, w, v) -> @c5: Hp.Ex(Nat, a4 => Hp.Ex(Bool, o3 => Sp.And({w == Nt.Wd.ptr{t, d, a4, o3} : Nt.Wd}, Kp.Cell.in(t, xs, h, new, old, a4)))) -> Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, v)}(l, Kp.cell.inv(t, d, xs, h, new, old, w, h0))
    case Sp.Tree.nil{} Sp.At.list{_} Sp.At.list{_} _ _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Sp.At.list{+b} Tuple{l, ls} Tuple{g, gs}:
      (sim.at(z, lo, hi, top, f, h, m, new, old, cs, sim, Sp.At.word{Nt.Mem.get(h, a)}, Sp.At.word{Nt.Mem.get(m, b)}, l, g),
        sim.at(xs, lo, hi, top, f, h, m, new, old, cs, sim, Sp.At.list{1n+a}, Sp.At.list{1n+b}, ls, gs))
    case _ Sp.At.word{_} Sp.At.list{_} l _:
      match l:
    case _ Sp.At.list{_} Sp.At.word{_} l _:
      match l:
    case Sp.Tree.nil{} Sp.At.word{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.con{_, _} Sp.At.word{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.leaf{_} Sp.At.list{_} Sp.At.list{_} _ h0:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} Sp.At.list{_} _ h0:
      match h0:
