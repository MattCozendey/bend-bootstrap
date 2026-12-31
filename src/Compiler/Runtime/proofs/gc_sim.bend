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
import ../../Native/proofs/view.bend as Vn
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_held.bend as Hd
import ./gc_ops.bend as O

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
    case Con{Sp.Spot{+c, +n}, _} Tuple{o, _} Inl{Tuple{e, f}}:
      %e : Sp.Alt(Sp.Le(Nat.add(k, _), lo), Sp.Le(hi, _))
      %f : Sp.Alt(Sp.Le(Nat.add(_, c), lo), Sp.Le(hi, c))
      o
    case Con{Sp.Spot{+c, +n}, +rest} Tuple{_, Tuple{_, t}} Inr{g1}:
      out.has(rest, lo, hi, at, a, k, t, g1)

def out.end(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +a: Nat, +k: Nat, h: Spots.out(ps, lo, hi, at), g: Sp.Spots.has(ps, a, k)) -> Sp.Le(Nat.add(k, a), at):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+c, +n}, _} Tuple{_, Tuple{o, _}} Inl{Tuple{e, f}}:
      %e : Sp.Le(Nat.add(k, _), at)
      %f : Sp.Le(Nat.add(_, c), at)
      o
    case Con{Sp.Spot{+c, +n}, +rest} Tuple{_, Tuple{_, t}} Inr{g1}:
      out.end(rest, lo, hi, at, a, k, t, g1)

# nor is a word between lo and hi
def word.apart(+c: Nat, +k: Nat, +lo: Nat, +hi: Nat, +a: Nat, h: Sp.Alt(Sp.Le(Nat.add(k, c), lo), Sp.Le(hi, c)), from: Sp.Le(lo, a), to: Sp.Le(1n+a, hi)) -> Sp.Alt(Sp.Le(1n+a, c), Sp.Le(Nat.add(k, c), a)):
  match h:
    case Inl{e}:
      Inr{K.le.trans(Nat.add(k, c), lo, a, e, from)}
    case Inr{e}:
      Inl{K.le.trans(1n+a, hi, c, to, e)}

def out.mark(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, h: Spots.out(ps, lo, hi, at), +a: Nat, +from: Sp.Le(lo, a), +to: Sp.Le(1n+a, hi)) -> Hp.Spots.apart(ps, a, 1n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{o, Tuple{_, t}}:
      (word.apart(c, k, lo, hi, a, o, from, to), out.mark(rest, lo, hi, at, t, a, from, to))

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
    case Con{Sp.Spot{+c, 1n+_}, +rest} Tuple{_, Tuple{_, t}}:
      out.below(rest, lo, hi, at, t, a, le)

# the same, but they may also start at ens or later: then nobody but another lane writes them
def Spots.far(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +k}, rest}:
      Sp.And(Sp.Alt(Sp.Le(Nat.add(k, a), lo), Sp.Le(hi, a)), Sp.And(Sp.Alt(Sp.Le(Nat.add(k, a), at), Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(ens, a), {Nt.Nat.fits(a) == True{} : Bool}))), Spots.far(rest, lo, hi, at, ens)))

# where they end does not count
def Spots.off(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +k}, rest}:
      Sp.And(Sp.Alt(Sp.Le(Nat.add(k, a), lo), Sp.Le(hi, a)), Spots.off(rest, lo, hi))

def far.of(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, h: Spots.out(ps, lo, hi, at)) -> Spots.far(ps, lo, hi, at, ens):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{o, Tuple{e, t}}:
      (o, (Inl{e}, far.of(rest, lo, hi, at, ens, t)))

def off.far(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, h: Spots.far(ps, lo, hi, at, ens)) -> Spots.off(ps, lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{o, Tuple{_, t}}:
      (o, off.far(rest, lo, hi, at, ens, t))

def off.out(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, h: Spots.out(ps, lo, hi, at)) -> Spots.off(ps, lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{o, Tuple{_, t}}:
      (o, off.out(rest, lo, hi, at, t))

def off.has(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, h: Spots.off(ps, lo, hi), g: Sp.Spots.has(ps, a, k)) -> Sp.Alt(Sp.Le(Nat.add(k, a), lo), Sp.Le(hi, a)):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+c, +n}, _} Tuple{o, _} Inl{Tuple{e, f}}:
      %e : Sp.Alt(Sp.Le(Nat.add(k, _), lo), Sp.Le(hi, _))
      %f : Sp.Alt(Sp.Le(Nat.add(_, c), lo), Sp.Le(hi, c))
      o
    case Con{Sp.Spot{+c, +n}, +rest} Tuple{_, t} Inr{g1}:
      off.has(rest, lo, hi, a, k, t, g1)

def far.start(+c: Nat, +n: Nat, +at: Nat, +ens: Nat, h: Sp.Alt(Sp.Le(Nat.add(n, c), at), Sp.And(Sp.Le(1n, n), Sp.And(Sp.Le(ens, c), {Nt.Nat.fits(c) == True{} : Bool})))) -> Sp.Alt(Sp.Le(c, at), {Nt.Nat.fits(c) == True{} : Bool}):
  match h:
    case Inl{e}:
      Inl{K.le.trans(c, Nat.add(n, c), at, L.le.up(n, c), e)}
    case Inr{(_, (_, f))}:
      Inr{f}

# the address of each of them is below at, or it has 32 bits
def far.end(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +a: Nat, +k: Nat, h: Spots.far(ps, lo, hi, at, ens), g: Sp.Spots.has(ps, a, k)) -> Sp.Alt(Sp.Le(a, at), {Nt.Nat.fits(a) == True{} : Bool}):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+c, +n}, _} Tuple{_, Tuple{o, _}} Inl{Tuple{e, _}}:
      %e : Sp.Alt(Sp.Le(_, at), {Nt.Nat.fits(_) == True{} : Bool})
      far.start(c, n, at, ens, o)
    case Con{Sp.Spot{+c, +n}, +rest} Tuple{_, Tuple{_, t}} Inr{g1}:
      far.end(rest, lo, hi, at, ens, a, k, t, g1)

def far.mark(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, h: Spots.far(ps, lo, hi, at, ens), +a: Nat, +from: Sp.Le(lo, a), +to: Sp.Le(1n+a, hi)) -> Hp.Spots.apart(ps, a, 1n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{o, Tuple{_, t}}:
      (word.apart(c, k, lo, hi, a, o, from, to), far.mark(rest, lo, hi, at, ens, t, a, from, to))

def far.one(+c: Nat, +k: Nat, +at: Nat, +ens: Nat, +a: Nat, +n: Nat, h: Sp.Alt(Sp.Le(Nat.add(k, c), at), Sp.And(Sp.Le(1n, k), Sp.And(Sp.Le(ens, c), {Nt.Nat.fits(c) == True{} : Bool}))), +le: Sp.Le(at, a), +up: Sp.Le(Nat.add(n, a), ens)) -> Sp.Alt(Sp.Le(Nat.add(n, a), c), Sp.Le(Nat.add(k, c), a)):
  match h:
    case Inl{e}:
      Inr{K.le.trans(Nat.add(k, c), at, a, e, le)}
    case Inr{(_, (e, _))}:
      Inl{K.le.trans(Nat.add(n, a), ens, c, up, e)}

# words between at and ens are in none of them
def far.apart(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, h: Spots.far(ps, lo, hi, at, ens), +a: Nat, +n: Nat, +le: Sp.Le(at, a), +up: Sp.Le(Nat.add(n, a), ens)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{_, Tuple{e, t}}:
      (far.one(c, k, at, ens, a, n, e, le, up), far.apart(rest, lo, hi, at, ens, t, a, n, le, up))

# a cell from at on is not below their mark, which is no cell and ends below at
def far.mark.low(+c: Nat, +at: Nat, +ens: Nat, h: Sp.Alt(Sp.Le(c, at), Sp.And(Sp.Le(1n, 0n), Sp.And(Sp.Le(ens, c), {Nt.Nat.fits(c) == True{} : Bool})))) -> Sp.Le(c, at):
  match h:
    case Inl{e}:
      e
    case Inr{(e, _)}:
      K.ff(Sp.Le(c, at), e)

def far.below(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, h: Spots.far(ps, lo, hi, at, ens), +a: Nat, +le: Sp.Le(at, a)) -> {Sp.Spots.below(ps, a) == False{} : Bool}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+c, 0n}, _} Tuple{_, Tuple{e, _}}:
      O.not.lt(a, c, K.le.trans(c, at, a, far.mark.low(c, at, ens, e), le))
    case Con{Sp.Spot{+c, 1n+_}, +rest} Tuple{_, Tuple{_, t}}:
      far.below(rest, lo, hi, at, ens, t, a, le)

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
  Sp.And(Sp.Le(4n, lo), Sp.And(Sp.Spots.fit(new, lo, hi), Sp.And(Spots.off(old, lo, hi),
    Sp.And(Places(new, lo, hi, f, h, m, cs), Hp.Keeps(h, Nil{}, old, m, Nil{}, cs)))))

# Pointers
# --------

def ptr.kind(w: Nt.Wd) -> Nt.Cell:
  match w:
    case Nt.Wd.ptr{t, _, _, uw1742}:
      t
    case _:
      Nt.Cell.con{}

def ptr.flag(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, d, _, uw1743}:
      d
    case _:
      False{}

def ptr.adr(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, uw1744}:
      a
    case Nt.Wd.fwd{a}:
      a
    case _:
      0n

def same.kind(-t: Nt.Cell, -d: Bool, -a: Nat, -o: Bool, -u: Nt.Cell, -e: Bool, -b: Nat, -p: Bool, h: {Nt.Wd.ptr{t, d, a, o} == Nt.Wd.ptr{u, e, b, p} : Nt.Wd}) -> {t == u : Nt.Cell}:
  Equal.cong(Nt.Wd, Nt.Cell, w => ptr.kind(w), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{u, e, b, p}, h)

def same.flag(-t: Nt.Cell, -d: Bool, -a: Nat, -o: Bool, -u: Nt.Cell, -e: Bool, -b: Nat, -p: Bool, h: {Nt.Wd.ptr{t, d, a, o} == Nt.Wd.ptr{u, e, b, p} : Nt.Wd}) -> {d == e : Bool}:
  Equal.cong(Nt.Wd, Bool, w => ptr.flag(w), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{u, e, b, p}, h)

def same.adr(-t: Nt.Cell, -d: Bool, -a: Nat, -o: Bool, -u: Nt.Cell, -e: Bool, -b: Nat, -p: Bool, h: {Nt.Wd.ptr{t, d, a, o} == Nt.Wd.ptr{u, e, b, p} : Nt.Wd}) -> {a == b : Nat}:
  Equal.cong(Nt.Wd, Nat, w => ptr.adr(w), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{u, e, b, p}, h)

def same.fwd(-a: Nat, -b: Nat, h: {Nt.Wd.fwd{a} == Nt.Wd.fwd{b} : Nt.Wd}) -> {a == b : Nat}:
  Equal.cong(Nt.Wd, Nat, w => ptr.adr(w), Nt.Wd.fwd{a}, Nt.Wd.fwd{b}, h)

# the kind of the first word of a cell does not change, so its size neither
def size.ptr(t: Nt.Cell, -u: Nt.Cell, -d: Bool, -a: Nat, -b: Nat, -o: Bool) -> {Nt.Op.size.of(t, Nt.Wd.ptr{u, d, a, o}) == Nt.Op.size.of(t, Nt.Wd.ptr{u, d, b, o}) : Maybe<&2, Nt.Wd>}:
  Vn.cell.eq(Maybe<&2, Nt.Wd>, t,
    t => Nt.Op.size.of(t, Nt.Wd.ptr{u, d, a, o}),
    t => Nt.Op.size.of(t, Nt.Wd.ptr{u, d, b, o}), {==})

def size.moved(+t: Nt.Cell, -lo: Nat, -hi: Nat, -f: List<&2, Nt.Wd>, -w: Nt.Wd, -v: Nt.Wd, h: Moved(lo, hi, f, w, v)) -> {Nt.Op.size.of(t, w) == Nt.Op.size.of(t, v) : Maybe<&2, Nt.Wd>}:
  match h:
    case Inl{(e, _)}:
      %Equal.sym(Nt.Wd, v, w, e) : {Nt.Op.size.of(t, w) == Nt.Op.size.of(t, _) : Maybe<&2, Nt.Wd>}
      {==}
    case Inr{(+u, (+d, (+a, (+b, (+o, (e, (g, _)))))))}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{u, d, a, o}, e) : {Nt.Op.size.of(t, _) == Nt.Op.size.of(t, v) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{u, d, b, o}, g) : {Nt.Op.size.of(t, Nt.Wd.ptr{u, d, a, o}) == Nt.Op.size.of(t, _) : Maybe<&2, Nt.Wd>}
      size.ptr(t, u, d, a, b, o)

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
    case Inr{e}:
      Inr{e}

def place.at(ps: List<&2, Sp.Spot>, +a: Nat, +k: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>,
  places: Places(ps, lo, hi, f, h, m, cs), has: Sp.Spots.has(ps, a, k)) -> Place(a, k, lo, hi, f, h, m, cs):
  match ps places has:
    case Nil{} _ h0:
      match h0:
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{p, _} Inl{Tuple{e, g}}:
      %e : Place(_, k, lo, hi, f, h, m, cs)
      %g : Place(b, _, lo, hi, f, h, m, cs)
      p
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{_, q} Inr{t}:
      place.at(rest, a, k, lo, hi, f, h, m, cs, q, t)

def moves.first(k: Nat, -lo: Nat, -hi: Nat, -f: List<&2, Nt.Wd>, -h: List<&2, Nt.Wd>, -a: Nat, -m: List<&2, Nt.Wd>, -b: Nat, some: Sp.Le(1n, k), mv: Moves(k, lo, hi, f, h, a, m, b)) ->
  Moved(lo, hi, f, Nt.Mem.get(h, a), Nt.Mem.get(m, b)):
  match k mv:
    case 0n _:
      K.ff(Moved(lo, hi, f, Nt.Mem.get(h, a), Nt.Mem.get(m, b)), some)
    case 1n+_ Tuple{p, _}:
      p

# Cells
# -----

# the lists of a cell's trees go from h to m
def Goes(+xs: Sp.Tree, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +cs: List<&2, Sp.Spot>) -> Type:
  @+a: Nat -> @+b: Nat -> Moves(Sp.Tree.count(xs), lo, hi, f, h, a, m, b) -> Sp.Holds.list(xs, h, new, old, a) -> Sp.Holds.list(xs, m, Nil{}, cs, b)

def cell.marked(+t: Nt.Cell, +d: Bool, +o: Bool, +xs: Sp.Tree, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +cs: List<&2, Sp.Spot>,
  +a: Nat, +b: Nat, +mark: {Nt.Mem.get(f, a) == Nt.Wd.fwd{b} : Nt.Wd}, +size: {Nt.Op.size.of(t, Nt.Mem.get(h, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  kids: Sp.Holds.list(xs, h, new, old, a), +pl: Place(a, Sp.Tree.count(xs), lo, hi, f, h, m, cs), ih: Goes(xs, lo, hi, f, h, m, new, old, cs)) ->
  Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, b, o}):
  match pl:
    case Inl{e}:
      +g = Equal.trans(Nt.Wd, Nt.Mem.get(h, a), Nt.Mem.get(f, a), Nt.Wd.fwd{b}, Equal.sym(Nt.Wd, Nt.Mem.get(f, a), Nt.Mem.get(h, a), e), mark)
      K.ft(Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, b, o}), (%g : {Hd.Wd.is_fwd(_) == False{} : Bool};
        L.fst({Hd.Wd.is_fwd(Nt.Mem.get(h, a)) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, Nt.Mem.get(h, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, Hd.first.quiet(xs, h, new, old, a, some, kids)) : {True{} == False{} : Bool}))
    case Inr{(+c, (mark2, (has, (young, mv))))}:
      +k = Sp.Tree.count(xs)
      %same.fwd(c, b, Equal.trans(Nt.Wd, Nt.Wd.fwd{c}, Nt.Mem.get(f, a), Nt.Wd.fwd{b}, Equal.sym(Nt.Wd, Nt.Mem.get(f, a), Nt.Wd.fwd{c}, mark2), mark)) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, _, o})
      Kp.cell.out(t, d, xs, m, Nil{}, cs, c, o, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(m, c)), Nt.Op.size.of(t, Nt.Mem.get(h, a)), Some{Nt.Wd.num{k}},
          Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(h, a)), Nt.Op.size.of(t, Nt.Mem.get(m, c)), size.moved(t, lo, hi, f, Nt.Mem.get(h, a), Nt.Mem.get(m, c), moves.first(k, lo, hi, f, h, a, m, c, some, mv))), size),
        (some, Inr{Inl{(has, (%Equal.sym(List<&2, Sp.Spot>, Sp.Spots.gen(cs, c), cs, Wr.gen.all(cs, c, young)) : Sp.Holds.list(xs, m, Nil{}, _, c); ih(a, c, mv, kids) : Sp.Holds.list(xs, m, Nil{}, Sp.Spots.gen(cs, c), c)))}})))

def cell.moved(+t: Nt.Cell, +d: Bool, +o: Bool, +xs: Sp.Tree, +lo: Nat, +hi: Nat, +top: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +cs: List<&2, Sp.Spot>,
  +sim: Sim(lo, hi, top, f, h, m, new, old, cs), +a: Nat, +b: Nat, +mark: {Nt.Mem.get(f, a) == Nt.Wd.fwd{b} : Nt.Wd}, +from: Sp.Le(lo, a), +to: Sp.Le(1n+a, hi),
  c: Kp.Cell.in(t, xs, h, new, old, a), ih: Goes(xs, lo, hi, f, h, m, new, old, cs)) -> Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, b, o}):
  (+low, (fn, (fo, (pl, _)))) = sim
  (+size, (+some, wh)) = c
  match wh:
    case Inl{(+has, kids)}:
      cell.marked(t, d, o, xs, lo, hi, f, h, m, new, old, cs, a, b, mark, size, some, kids, place.at(new, a, Sp.Tree.count(xs), lo, hi, f, h, m, cs, pl, has), ih)
    case Inr{Inl{(+has, _)}}:
      still.no(Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, b, o}), lo, hi, a, 1n, {==}, out.first(lo, hi, a, Sp.Tree.count(xs), some, off.has(old, lo, hi, a, Sp.Tree.count(xs), fo, has)), from, to)
    case Inr{Inr{(_, (+g, _))}}:
      K.ff(Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, b, o}), K.le.trans(4n, lo, Rt.Bottom.frame(), low, (%g : Sp.Le(lo, _); from : Sp.Le(lo, Rt.Bottom.frame()))))

# a cell that has not moved
def cell.still(+t: Nt.Cell, +d: Bool, +o: Bool, +xs: Sp.Tree, +lo: Nat, +hi: Nat, +top: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +cs: List<&2, Sp.Spot>,
  +sim: Sim(lo, hi, top, f, h, m, new, old, cs), +a: Nat, +still: Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a)), c: Kp.Cell.in(t, xs, h, new, old, a)) -> Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, a, o}):
  (_, (fn, (_, (_, keeps)))) = sim
  (+size, (+some, wh)) = c
  match wh:
    case Inl{(+has, _)}:
      still.no(Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, d, a, o}), lo, hi, a, Sp.Tree.count(xs), some, still, Wr.has.start(new, lo, hi, a, Sp.Tree.count(xs), fn, has), Wr.has.end(new, lo, hi, a, Sp.Tree.count(xs), fn, has))
    case Inr{wh2}:
      Hp.keep(Sp.Tree.cell{t, d, xs}, h, Nil{}, old, m, Nil{}, cs, keeps, Nt.Wd.ptr{t, d, a, o}, Kp.cell.out(t, d, xs, h, Nil{}, old, a, o, (size, (some, Inr{wh2}))))

def cell.sim(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +lo: Nat, +hi: Nat, +top: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +cs: List<&2, Sp.Spot>,
  +sim: Sim(lo, hi, top, f, h, m, new, old, cs), +w: Nt.Wd, +v: Nt.Wd, link: Moved(lo, hi, f, w, v), c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, h, new, old, a)))),
  ih: Goes(xs, lo, hi, f, h, m, new, old, cs)) -> Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, v):
  match link c:
    case Inl{Tuple{e, s}} Tuple{+a, Tuple{+o, Tuple{+g, c0}}}:
      %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{t, d, a, o}, Equal.trans(Nt.Wd, v, w, Nt.Wd.ptr{t, d, a, o}, e, g)) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, _)
      cell.still(t, d, o, xs, lo, hi, top, f, h, m, new, old, cs, sim, a, (%g : Hd.Still(lo, hi, _); s : Hd.Still(lo, hi, Nt.Wd.ptr{t, d, a, o})), c0)
    case Inr{Tuple{+u, Tuple{+e, Tuple{+a, Tuple{+b, Tuple{+o, Tuple{+i, Tuple{j, Tuple{mark, Tuple{from, to}}}}}}}}}} Tuple{+a2, Tuple{+o2, Tuple{+g, c0}}}:
      +same = Equal.trans(Nt.Wd, Nt.Wd.ptr{u, e, a, o}, w, Nt.Wd.ptr{t, d, a2, o2}, Equal.sym(Nt.Wd, w, Nt.Wd.ptr{u, e, a, o}, i), g)
      %Equal.sym(Nt.Wd, v, Nt.Wd.ptr{u, e, b, o}, j) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, _)
      %Equal.sym(Nt.Cell, u, t, same.kind(u, e, a, o, t, d, a2, o2, same)) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{_, e, b, o})
      %Equal.sym(Bool, e, d, same.flag(u, e, a, o, t, d, a2, o2, same)) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Nil{}, cs, Nt.Wd.ptr{t, _, b, o})
      cell.moved(t, d, o, xs, lo, hi, top, f, h, m, new, old, cs, sim, a, b, mark, from, to,
        (%Equal.sym(Nat, a, a2, same.adr(u, e, a, o, t, d, a2, o2, same)) : Kp.Cell.in(t, xs, h, new, old, _); c0 : Kp.Cell.in(t, xs, h, new, old, a)), ih)

# a word that is a value with no cell stays as it is
def leaf.sim(+v0: Nt.Wd, -lo: Nat, -hi: Nat, -f: List<&2, Nt.Wd>, -w: Nt.Wd, -v: Nt.Wd, link: Moved(lo, hi, f, w, v), h: Sp.And({v0 == w : Nt.Wd}, {Sp.Wd.is_plain(w) == True{} : Bool})) ->
  Sp.And({v0 == v : Nt.Wd}, {Sp.Wd.is_plain(v) == True{} : Bool}):
  match link:
    case Inl{(e, _)}:
      %Equal.sym(Nt.Wd, v, w, e) : Sp.And({v0 == _ : Nt.Wd}, {Sp.Wd.is_plain(_) == True{} : Bool})
      h
    case Inr{(_, (_, (_, (_, (_, (e, _))))))}:
      K.ff(Sp.And({v0 == v : Nt.Wd}, {Sp.Wd.is_plain(v) == True{} : Bool}), (%e : {Sp.Wd.is_plain(_) == True{} : Bool}; L.snd({v0 == w : Nt.Wd}, {Sp.Wd.is_plain(w) == True{} : Bool}, h) : {False{} == True{} : Bool}))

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
      leaf.sim(v0, lo, hi, f, w, v, l, h0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} Sp.At.word{+v} l h0:
      cell.sim(t, d, xs, lo, hi, top, f, h, m, new, old, cs, sim, w, v, l, Kp.cell.inv(t, d, xs, h, new, old, w, h0),
        +a => +b => l0 => g0 => sim.at(xs, lo, hi, top, f, h, m, new, old, cs, sim, Sp.At.list{a}, Sp.At.list{b}, l0, g0))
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
