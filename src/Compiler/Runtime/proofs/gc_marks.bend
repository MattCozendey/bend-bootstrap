# collector: the cells that move, and their marks
# ===============================================
#
# During a collection, a memory m has the marks, and h is the memory as it would be
# without them: h has each cell that has moved at both places, with the same words. So
# what the words of h hold does not change.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_held.bend as Hd
import ./gc_sim.bend as Sm

# Words that have become others
# -----------------------------

# the marks lie below hi: so words from there on may change
def marks.put(+lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd, +vs: List<&2, Nt.Wd>, +z: Nat, +le: Sp.Le(hi, z), +h: Sm.Moved(lo, hi, f, w, v)) -> Sm.Moved(lo, hi, Nt.Mem.put(vs, f, z), w, v):
  match h:
    case Inl{s}:
      Inl{s}
    case Inr{(+t, (+d, (+a, (+b, (+o, (e, (g, (mark, (from, to)))))))))}:
      Inr{(t, (d, (a, (b, (o, (e, (g, (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, f, z), a), Nt.Mem.get(f, a), Nt.Wd.fwd{b}, M.get.low(vs, f, z, a, K.le.trans(1n+a, hi, z, to, le)), mark), (from, to)))))))))}

# a word that is no mark may become one
def marks.set.go(+c: Nat, +a: Nat, +b: Nat, +f: List<&2, Nt.Wd>, +u: Nt.Wd, q: {Hd.Wd.is_fwd(Nt.Mem.get(f, c)) == False{} : Bool}, +mark: {Nt.Mem.get(f, a) == Nt.Wd.fwd{b} : Nt.Wd}, eq: Bool, +e: {Nat.is_eq(c, a) == eq : Bool}) ->
  {Nt.Mem.get(Nt.Wds.set(f, c, u), a) == Nt.Wd.fwd{b} : Nt.Wd}:
  match eq:
    case True{}:
      K.ft({Nt.Mem.get(Nt.Wds.set(f, c, u), a) == Nt.Wd.fwd{b} : Nt.Wd}, (%mark : {Hd.Wd.is_fwd(_) == False{} : Bool}; %K.eq.nat(c, a, e) : {Hd.Wd.is_fwd(Nt.Mem.get(f, _)) == False{} : Bool}; q : {True{} == False{} : Bool}))
    case False{}:
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(f, c, u), a), Nt.Mem.get(f, a), Nt.Wd.fwd{b}, M.get.other(f, c, a, u, e), mark)

def marks.set(+lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +w: Nt.Wd, +v: Nt.Wd, +c: Nat, +u: Nt.Wd, q: {Hd.Wd.is_fwd(Nt.Mem.get(f, c)) == False{} : Bool}, h: Sm.Moved(lo, hi, f, w, v)) -> Sm.Moved(lo, hi, Nt.Wds.set(f, c, u), w, v):
  match h:
    case Inl{s}:
      Inl{s}
    case Inr{(+t, (+d, (+a, (+b, (+o, (e, (g, (mark, r))))))))}:
      Inr{(t, (d, (a, (b, (o, (e, (g, (marks.set.go(c, a, b, f, u, q, mark, Nat.is_eq(c, a), {==}), r))))))))}

def moves.put(n: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +a: Nat, +m: List<&2, Nt.Wd>, +b: Nat, +vs: List<&2, Nt.Wd>, +z: Nat, +le: Sp.Le(hi, z), mv: Sm.Moves(n, lo, hi, f, h, a, m, b)) ->
  Sm.Moves(n, lo, hi, Nt.Mem.put(vs, f, z), h, a, m, b):
  match n mv:
    case 0n _:
      Unit{}
    case 1n+p Tuple{w, ws}:
      (marks.put(lo, hi, f, Nt.Mem.get(h, a), Nt.Mem.get(m, b), vs, z, le, w), moves.put(p, lo, hi, f, h, 1n+a, m, 1n+b, vs, z, le, ws))

def moves.set(n: Nat, +lo: Nat, +hi: Nat, +f: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +a: Nat, +m: List<&2, Nt.Wd>, +b: Nat, +c: Nat, +u: Nt.Wd, +q: {Hd.Wd.is_fwd(Nt.Mem.get(f, c)) == False{} : Bool}, mv: Sm.Moves(n, lo, hi, f, h, a, m, b)) ->
  Sm.Moves(n, lo, hi, Nt.Wds.set(f, c, u), h, a, m, b):
  match n mv:
    case 0n _:
      Unit{}
    case 1n+p Tuple{w, ws}:
      (marks.set(lo, hi, f, Nt.Mem.get(h, a), Nt.Mem.get(m, b), c, u, q, w), moves.set(p, lo, hi, f, h, 1n+a, m, 1n+b, c, u, q, ws))

# Cells
# -----

# the cell of k words at a has the words of h; or it has moved to b
def Cell.at(+a: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>) -> Data:
  Sp.Alt({Hp.Mem.words(k, m, a) == Hp.Mem.words(k, h, a) : List<&2, Nt.Wd>},
    Hp.Ex(Nat, b => Sp.And({Nt.Mem.get(m, a) == Nt.Wd.fwd{b} : Nt.Wd}, Sp.And(Sp.Spots.has(ns, b, k), {Hp.Mem.words(k, h, b) == Hp.Mem.words(k, h, a) : List<&2, Nt.Wd>}))))

def Cells(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +k}, rest}:
      Sp.And(Cell.at(a, k, m, h, ns), Cells(rest, m, h, ns))

def cells.at(ps: List<&2, Sp.Spot>, +a: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, cells: Cells(ps, m, h, ns), has: Sp.Spots.has(ps, a, k)) -> Cell.at(a, k, m, h, ns):
  match ps cells has:
    case Nil{} _ h0:
      match h0:
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{c, _} Inl{Tuple{e, g}}:
      %e : Cell.at(_, k, m, h, ns)
      %g : Cell.at(b, _, m, h, ns)
      c
    case Con{Sp.Spot{+b, +n}, +rest} Tuple{_, cs} Inr{t}:
      cells.at(rest, a, k, m, h, ns, cs, t)

# at first no cell has moved
def cells.start(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>) -> Cells(ps, m, m, ns):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Sp.Spot{+a, +k}, rest}:
      (Inl{{==}}, cells.start(rest, m, ns))

# a cell below z and top, after writes from z on in m and from top on in h
def cell.put(+a: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +vs: List<&2, Nt.Wd>, +z: Nat, +us: List<&2, Nt.Wd>, +base: Nat, +top: Nat, +ns2: List<&2, Sp.Spot>, +some: Sp.Le(1n, k),
  +lz: Sp.Le(Nat.add(k, a), z), +lt: Sp.Le(Nat.add(k, a), top), +fit: Sp.Spots.fit(ns, base, top), +more: Hp.Spots.more(ns, ns2), c: Cell.at(a, k, m, h, ns)) -> Cell.at(a, k, Nt.Mem.put(vs, m, z), Nt.Mem.put(us, h, top), ns2):
  match c:
    case Inl{e}:
      +same = M.put.low(us, k, h, top, a, lt)
      +g = M.put.low(vs, k, m, z, a, lz)
      Inl{Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Nt.Mem.put(vs, m, z), a), Hp.Mem.words(k, m, a), Hp.Mem.words(k, Nt.Mem.put(us, h, top), a), g,
        Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, m, a), Hp.Mem.words(k, h, a), Hp.Mem.words(k, Nt.Mem.put(us, h, top), a), e, Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(k, Nt.Mem.put(us, h, top), a), Hp.Mem.words(k, h, a), same)))}
    case Inr{(+b, (mark, (+has, w)))}:
      +same = M.put.low(us, k, h, top, a, lt)
      Inr{(b, (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, m, z), a), Nt.Mem.get(m, a), Nt.Wd.fwd{b},
          M.get.low(vs, m, z, a, K.le.trans(1n+a, Nat.add(k, a), z, L.le.right(1n, k, a, some), lz)), mark), (Kp.has.more(ns, ns2, more, b, k, has),
        Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Nt.Mem.put(us, h, top), b), Hp.Mem.words(k, h, b), Hp.Mem.words(k, Nt.Mem.put(us, h, top), a), M.put.low(us, k, h, top, b, Wr.has.end(ns, base, top, b, k, fit, has)),
          Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, h, b), Hp.Mem.words(k, h, a), Hp.Mem.words(k, Nt.Mem.put(us, h, top), a), w, Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(k, Nt.Mem.put(us, h, top), a), Hp.Mem.words(k, h, a), same))))))}

def cells.put(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +m: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +vs: List<&2, Nt.Wd>, +z: Nat, +us: List<&2, Nt.Wd>, +base: Nat, +top: Nat, +ns2: List<&2, Sp.Spot>,
  fits: Sp.Spots.fit(ps, lo, hi), +lz: Sp.Le(hi, z), +lt: Sp.Le(hi, top), +fit: Sp.Spots.fit(ns, base, top), +more: Hp.Spots.more(ns, ns2), cells: Cells(ps, m, h, ns)) -> Cells(ps, Nt.Mem.put(vs, m, z), Nt.Mem.put(us, h, top), ns2):
  match ps fits cells:
    case Nil{} _ _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{some, Tuple{+b, f}} Tuple{c, cs}:
      +la = K.le.trans(a, Nat.add(k, a), hi, L.le.up(k, a), b)
      (cell.put(a, k, m, h, ns, vs, z, us, base, top, ns2, some, K.le.trans(Nat.add(k, a), hi, z, b, lz), K.le.trans(Nat.add(k, a), hi, top, b, lt), fit, more, c),
        cells.put(rest, lo, a, m, h, ns, vs, z, us, base, top, ns2, f, K.le.trans(a, hi, z, la, lz), K.le.trans(a, hi, top, la, lt), fit, more, cs))

# the cell at c after a write to a word below it
def cell.above(+c: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +a: Nat, +u: Nt.Wd, +lt: Sp.Le(1n+a, c), h0: Cell.at(c, k, m, h, ns)) -> Cell.at(c, k, Nt.Wds.set(m, a, u), h, ns):
  match h0:
    case Inl{e}:
      Inl{Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(k, Nt.Wds.set(m, a, u), c), Hp.Mem.words(k, m, c), Hp.Mem.words(k, h, c), M.words.high(k, m, a, u, c, lt), e)}
    case Inr{(+b, (mark, r))}:
      Inr{(b, (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, a, u), c), Nt.Mem.get(m, c), Nt.Wd.fwd{b}, M.get.other(m, a, c, u, M.ne.lt(a, c, lt)), mark), r))}

# the cell at a, one of ps, has moved to b
def cells.mark(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +m: List<&2, Nt.Wd>, +h: List<&2, Nt.Wd>, +ns: List<&2, Sp.Spot>, +base: Nat, +top: Nat, +a: Nat, +k: Nat, +b: Nat,
  +fits: Sp.Spots.fit(ps, lo, hi), +lt: Sp.Le(hi, top), +fit: Sp.Spots.fit(ns, base, top), cells: Cells(ps, m, h, ns), +has: Sp.Spots.has(ps, a, k),
  +new: Sp.Spots.has(ns, b, k), +same: {Hp.Mem.words(k, h, b) == Hp.Mem.words(k, h, a) : List<&2, Nt.Wd>}) -> Cells(ps, Nt.Wds.set(m, a, Nt.Wd.fwd{b}), h, ns):
  match ps fits cells has:
    case Nil{} _ _ h0:
      match h0:
    case Con{Sp.Spot{+c, +l}, +rest} Tuple{_, Tuple{e, f}} Tuple{_, cs} Inl{Tuple{g, i}}:
      +lc = K.le.trans(c, Nat.add(l, c), hi, L.le.up(l, c), e)
      %Equal.sym(Nat, c, a, g) : Sp.And(Cell.at(_, l, Nt.Wds.set(m, a, Nt.Wd.fwd{b}), h, ns), Cells(rest, Nt.Wds.set(m, a, Nt.Wd.fwd{b}), h, ns))
      %Equal.sym(Nat, l, k, i) : Sp.And(Cell.at(a, _, Nt.Wds.set(m, a, Nt.Wd.fwd{b}), h, ns), Cells(rest, Nt.Wds.set(m, a, Nt.Wd.fwd{b}), h, ns))
      (Inr{(b, (M.get.same(m, a, Nt.Wd.fwd{b}), (new, same)))},
        cells.put(rest, lo, c, m, h, ns, [Nt.Wd.fwd{b}], a, Nil{}, base, top, ns, f, (%g : Sp.Le(c, _); K.le.refl(c) : Sp.Le(c, a)), K.le.trans(c, hi, top, lc, lt), fit, Kp.more.refl(ns), cs))
    case Con{Sp.Spot{+c, +l}, +rest} Tuple{_, Tuple{e, f}} Tuple{c0, cs} Inr{t}:
      +lc = K.le.trans(c, Nat.add(l, c), hi, L.le.up(l, c), e)
      (cell.above(c, l, m, h, ns, a, Nt.Wd.fwd{b}, Wr.has.below(rest, lo, c, a, k, f, t), c0),
        cells.mark(rest, lo, c, m, h, ns, base, top, a, k, b, f, K.le.trans(c, hi, top, lc, lt), fit, cs, t, new, same))

# Words to move
# -------------

# the words of the cells ps that have not moved
def Left(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Sp.Spot{a, k}, rest}:
      Nat.add(Bool.pick(Nat, Hd.Wd.is_fwd(Nt.Mem.get(m, a)), 0n, k), Left(rest, m))

def pick.zero(b: Bool, +k: Nat) -> Sp.Le(Bool.pick(Nat, b, 0n, k), k):
  match b:
    case True{}:
      K.le.of_zero(k)
    case False{}:
      K.le.refl(k)

def left.le(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +m: List<&2, Nt.Wd>, fits: Sp.Spots.fit(ps, lo, hi)) -> Sp.Le(Nat.add(Left(ps, m), lo), hi):
  match ps fits:
    case Nil{} e:
      e
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{_, Tuple{e, f}}:
      +x = Bool.pick(Nat, Hd.Wd.is_fwd(Nt.Mem.get(m, a)), 0n, k)
      +z = Left(rest, m)
      L.lin([x, z, lo, k, a, hi], L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{5n}, [L.F{L.V{0n}, L.V{3n}}, L.F{L.P{L.V{1n}, L.V{2n}}, L.V{4n}}, L.F{L.P{L.V{3n}, L.V{4n}}, L.V{5n}}],
        (pick.zero(Hd.Wd.is_fwd(Nt.Mem.get(m, a)), k), (left.le(rest, lo, a, m, f), (e, Unit{}))), {==})

def pick.eq(-w: Nt.Wd, -v: Nt.Wd, +k: Nat, e: {w == v : Nt.Wd}) -> {Bool.pick(Nat, Hd.Wd.is_fwd(w), 0n, k) == Bool.pick(Nat, Hd.Wd.is_fwd(v), 0n, k) : Nat}:
  %e : {Bool.pick(Nat, Hd.Wd.is_fwd(w), 0n, k) == Bool.pick(Nat, Hd.Wd.is_fwd(_), 0n, k) : Nat}
  {==}

def add.eq(-a: Nat, -b: Nat, -c: Nat, -d: Nat, e: {a == c : Nat}, g: {b == d : Nat}) -> {Nat.add(a, b) == Nat.add(c, d) : Nat}:
  %e : {Nat.add(a, b) == Nat.add(_, d) : Nat}
  %g : {Nat.add(a, b) == Nat.add(a, _) : Nat}
  {==}

# the words of the cells ps
def Size(ps: List<&2, Sp.Spot>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Sp.Spot{_, k}, rest}:
      Nat.add(k, Size(rest))

def left.size(ps: List<&2, Sp.Spot>, +m: List<&2, Nt.Wd>) -> Sp.Le(Left(ps, m), Size(ps)):
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{+a, +k}, +rest}:
      L.le.both(Bool.pick(Nat, Hd.Wd.is_fwd(Nt.Mem.get(m, a)), 0n, k), k, Left(rest, m), Size(rest), pick.zero(Hd.Wd.is_fwd(Nt.Mem.get(m, a)), k), left.size(rest, m))

def size.le(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, fits: Sp.Spots.fit(ps, lo, hi)) -> Sp.Le(Nat.add(Size(ps), lo), hi):
  match ps fits:
    case Nil{} e:
      e
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{_, Tuple{e, f}}:
      L.lin([k, Size(rest), lo, a, hi], L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.V{4n}, [L.F{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.F{L.P{L.V{0n}, L.V{3n}}, L.V{4n}}], (size.le(rest, lo, a, f), (e, Unit{})), {==})

# writes past the cells
def left.put(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +m: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +z: Nat, fits: Sp.Spots.fit(ps, lo, hi), +lz: Sp.Le(hi, z)) -> {Left(ps, Nt.Mem.put(vs, m, z)) == Left(ps, m) : Nat}:
  match ps fits:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{some, Tuple{+e, f}}:
      add.eq(Bool.pick(Nat, Hd.Wd.is_fwd(Nt.Mem.get(Nt.Mem.put(vs, m, z), a)), 0n, k), Left(rest, Nt.Mem.put(vs, m, z)), Bool.pick(Nat, Hd.Wd.is_fwd(Nt.Mem.get(m, a)), 0n, k), Left(rest, m),
        pick.eq(Nt.Mem.get(Nt.Mem.put(vs, m, z), a), Nt.Mem.get(m, a), k, M.get.low(vs, m, z, a, K.le.trans(1n+a, hi, z, K.le.trans(1n+a, Nat.add(k, a), hi, L.le.right(1n, k, a, some), e), lz))),
        left.put(rest, lo, a, m, vs, z, f, K.le.trans(a, hi, z, K.le.trans(a, Nat.add(k, a), hi, L.le.up(k, a), e), lz)))

# a cell that moves has k words less
def left.mark(ps: List<&2, Sp.Spot>, +lo: Nat, +hi: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat, +b: Nat, +fits: Sp.Spots.fit(ps, lo, hi), +has: Sp.Spots.has(ps, a, k), +q: {Hd.Wd.is_fwd(Nt.Mem.get(m, a)) == False{} : Bool}) ->
  {Nat.add(k, Left(ps, Nt.Wds.set(m, a, Nt.Wd.fwd{b}))) == Left(ps, m) : Nat}:
  match ps fits has:
    case Nil{} _ h0:
      match h0:
    case Con{Sp.Spot{+c, +l}, +rest} Tuple{_, Tuple{_, f}} Inl{Tuple{g, i}}:
      +m2 = Nt.Wds.set(m, a, Nt.Wd.fwd{b})
      %Equal.sym(Nat, c, a, g) : {Nat.add(k, Nat.add(Bool.pick(Nat, Hd.Wd.is_fwd(Nt.Mem.get(m2, _)), 0n, l), Left(rest, m2))) == Nat.add(Bool.pick(Nat, Hd.Wd.is_fwd(Nt.Mem.get(m, _)), 0n, l), Left(rest, m)) : Nat}
      %Equal.sym(Nt.Wd, Nt.Mem.get(m2, a), Nt.Wd.fwd{b}, M.get.same(m, a, Nt.Wd.fwd{b})) : {Nat.add(k, Nat.add(Bool.pick(Nat, Hd.Wd.is_fwd(_), 0n, l), Left(rest, m2))) == Nat.add(Bool.pick(Nat, Hd.Wd.is_fwd(Nt.Mem.get(m, a)), 0n, l), Left(rest, m)) : Nat}
      %Equal.sym(Bool, Hd.Wd.is_fwd(Nt.Mem.get(m, a)), False{}, q) : {Nat.add(k, Left(rest, m2)) == Nat.add(Bool.pick(Nat, _, 0n, l), Left(rest, m)) : Nat}
      add.eq(k, Left(rest, m2), l, Left(rest, m), Equal.sym(Nat, l, k, i), left.put(rest, lo, c, m, [Nt.Wd.fwd{b}], a, f, (%g : Sp.Le(c, _); K.le.refl(c) : Sp.Le(c, a))))
    case Con{Sp.Spot{+c, +l}, +rest} Tuple{_, Tuple{_, f}} Inr{t}:
      +m2 = Nt.Wds.set(m, a, Nt.Wd.fwd{b})
      +x = Bool.pick(Nat, Hd.Wd.is_fwd(Nt.Mem.get(m, c)), 0n, l)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m2, c), Nt.Mem.get(m, c), M.get.other(m, a, c, Nt.Wd.fwd{b}, M.ne.lt(a, c, Wr.has.below(rest, lo, c, a, k, f, t)))) :
        {Nat.add(k, Nat.add(Bool.pick(Nat, Hd.Wd.is_fwd(_), 0n, l), Left(rest, m2))) == Nat.add(x, Left(rest, m)) : Nat}
      Equal.trans(Nat, Nat.add(k, Nat.add(x, Left(rest, m2))), Nat.add(x, Nat.add(k, Left(rest, m2))), Nat.add(x, Left(rest, m)), K.add.swap(x, k, Left(rest, m2)),
        Equal.cong(Nat, Nat, n => Nat.add(x, n), Nat.add(k, Left(rest, m2)), Left(rest, m), left.mark(rest, lo, c, m, a, k, b, f, t, q)))
