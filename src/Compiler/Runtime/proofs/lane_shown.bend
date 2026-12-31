# collector of a lane: shown cells are cells that stay
# ====================================================
#
# A word of a lane may point to a shown cell, which no lane moves or changes (S.Holds.at of ../../../Targets/Spirv/Build/proofs/lanes_state.bend: Sees.at
# has the same text). For the collector, a shown cell is one more cell of the old space that stays: sees.gc. It does not know that such a cell points
# to shown ones only. But what a word holds is what the memory says, so this comes back after a collection: gc.sees.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ../../Native/proofs/view.bend as Nv
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_young.bend as Yo

def Spots() -> Data:
  List<&2, Sp.Spot>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# no word of x is one of an array
def Tree.is_bare(x: Sp.Tree) -> Bool:
  match x:
    case Sp.Tree.leaf{w}:
      Bool.not(Sp.Wd.is_arr(w))
    case Sp.Tree.cell{_, _, xs}:
      Tree.is_bare(xs)
    case Sp.Tree.nil{}:
      True{}
    case Sp.Tree.con{y, rest}:
      Bool.and(Tree.is_bare(y), Tree.is_bare(rest))

# as Sp.Holds.at, with the shown cells ks too
def Sees.at(x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), p: Sp.At) -> Data:
  match x p:
    case Sp.Tree.leaf{v} Sp.At.word{+u}:
      Sp.And({v == u : Nt.Wd}, {Sp.Wd.is_plain(u) == True{} : Bool})
    case Sp.Tree.cell{t, d, +xs} Sp.At.word{Nt.Wd.ptr{+u, e, +a, +more}}:
      +n = Sp.Tree.count(xs)
      Sp.And({t == u : Nt.Cell}, Sp.And({d == e : Bool}, Sp.And({Nt.Op.size.of(u, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, Sp.And(Sp.Le(1n, n),
        Sp.Alt(Sp.And(Sp.Spots.has(new, a, n), Sees.at(xs, m, new, old, ks, Sp.At.list{a})),
          Sp.Alt(Sp.And(Sp.Spots.has(old, a, n), Sees.at(xs, m, Nil{}, Sp.Spots.gen(old, a), ks, Sp.At.list{a})),
            Sp.Alt(Sp.And(Sp.Spots.has(ks, a, n), Sp.And(Yes(Tree.is_bare(xs)), Sees.at(xs, m, Nil{}, Nil{}, ks, Sp.At.list{a}))),
              Sp.And({u == Nt.Cell.frame{} : Nt.Cell}, Sp.And({a == Rt.Bottom.frame() : Nat}, Sp.And({n == 2n : Nat}, Sp.Holds.leaves(xs, m, a)))))))))))
    case Sp.Tree.nil{} Sp.At.list{_}:
      Unit
    case Sp.Tree.con{z, xs} Sp.At.list{+a}:
      Sp.And(Sees.at(z, m, new, old, ks, Sp.At.word{Nt.Mem.get(m, a)}), Sees.at(xs, m, new, old, ks, Sp.At.list{1n+a}))
    case _ _:
      Empty

def Sees.list(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat) -> Data:
  Sees.at(xs, m, new, old, ks, Sp.At.list{a})

# each of ks is a cell, and no mark
def Cells(ks: Spots()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Sp.Spot{_, 0n}, _}:
      Empty
    case Con{Sp.Spot{_, 1n+_}, rest}:
      Cells(rest)

# no cell of ps is at the bottom
def High(ps: Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{a, _}, rest}:
      Sp.And(Sp.Le(4n, a), High(rest))

# each of vs is a cell whose words point to cells of ks only
def Closed(vs: Spots(), +ks: Spots(), +m: List<&2, Nt.Wd>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +n}, rest}:
      Sp.And(Hp.Ex(Sp.Tree, xs => Sp.And({Sp.Tree.count(xs) == n : Nat}, Sp.And(Yes(Tree.is_bare(xs)), Sees.at(xs, m, Nil{}, Nil{}, ks, Sp.At.list{a})))), Closed(rest, ks, m))

# Lists of cells
# --------------

def below.none(ks: Spots(), +a: Nat, c: Cells(ks)) -> {Sp.Spots.below(ks, a) == False{} : Bool}:
  match ks c:
    case Nil{} _:
      {==}
    case Con{Sp.Spot{_, 0n}, _} c0:
      match c0:
    case Con{Sp.Spot{_, 1n+_}, rest} c0:
      below.none(rest, a, c0)

def below.app(ps: Spots(), +ks: Spots(), +a: Nat, c: Cells(ks)) -> {Sp.Spots.below(Kp.app(ps, ks), a) == Sp.Spots.below(ps, a) : Bool}:
  match ps:
    case Nil{}:
      below.none(ks, a, c)
    case Con{Sp.Spot{_, 0n}, _}:
      {==}
    case Con{Sp.Spot{_, 1n+_}, rest}:
      below.app(rest, ks, a, c)

def past.app(ps: Spots(), +ks: Spots(), +a: Nat, +b: {Sp.Spots.below(ps, a) == True{} : Bool}) -> {Sp.Spots.past(Kp.app(ps, ks)) == Kp.app(Sp.Spots.past(ps), ks) : Spots()}:
  match ps:
    case Nil{}:
      K.ft({Sp.Spots.past(ks) == ks : Spots()}, Equal.sym(Bool, False{}, True{}, b))
    case Con{Sp.Spot{_, 0n}, _}:
      {==}
    case Con{Sp.Spot{_, 1n+_}, rest}:
      past.app(rest, ks, a, b)

def gen.pick(b: Bool, +ps: Spots(), +ks: Spots(), +a: Nat, +e: {Sp.Spots.below(ps, a) == b : Bool}) -> {Bool.pick(Spots(), b, Sp.Spots.past(Kp.app(ps, ks)), Kp.app(ps, ks)) == Kp.app(Bool.pick(Spots(), b, Sp.Spots.past(ps), ps), ks) : Spots()}:
  match b:
    case True{}:
      past.app(ps, ks, a, e)
    case False{}:
      {==}

# what a cell may point to, when the cells ks come after the others
def gen.app(+ps: Spots(), +ks: Spots(), +a: Nat, c: Cells(ks)) -> {Sp.Spots.gen(Kp.app(ps, ks), a) == Kp.app(Sp.Spots.gen(ps, a), ks) : Spots()}:
  %Equal.sym(Bool, Sp.Spots.below(Kp.app(ps, ks), a), Sp.Spots.below(ps, a), below.app(ps, ks, a, c)) : {Bool.pick(Spots(), _, Sp.Spots.past(Kp.app(ps, ks)), Kp.app(ps, ks)) == Kp.app(Sp.Spots.gen(ps, a), ks) : Spots()}
  gen.pick(Sp.Spots.below(ps, a), ps, ks, a, {==})

def has.left(ps: Spots(), +ks: Spots(), +a: Nat, +n: Nat, h: Sp.Spots.has(ps, a, n)) -> Sp.Spots.has(Kp.app(ps, ks), a, n):
  match ps h:
    case Nil{} g:
      match g:
    case Con{Sp.Spot{_, _}, _} Inl{e}:
      Inl{e}
    case Con{Sp.Spot{_, _}, rest} Inr{g}:
      Inr{has.left(rest, ks, a, n, g)}

def high.has(ps: Spots(), +a: Nat, +n: Nat, h: High(ps), g: Sp.Spots.has(ps, a, n)) -> Sp.Le(4n, a):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{_, _}, _} Tuple{h0, _} Inl{Tuple{e, _}}:
      %e : Sp.Le(4n, _)
      h0
    case Con{Sp.Spot{_, _}, rest} Tuple{_, t} Inr{g0}:
      high.has(rest, a, n, t, g0)

def high.past(ps: Spots(), h: High(ps)) -> High(Sp.Spots.past(ps)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{_, 0n}, _} Tuple{_, t}:
      t
    case Con{Sp.Spot{_, 1n+_}, rest} Tuple{_, t}:
      high.past(rest, t)

def high.pick(b: Bool, +ps: Spots(), h: High(ps)) -> High(Bool.pick(Spots(), b, Sp.Spots.past(ps), ps)):
  match b:
    case True{}:
      high.past(ps, h)
    case False{}:
      h

def high.gen(+ps: Spots(), +a: Nat, h: High(ps)) -> High(Sp.Spots.gen(ps, a)):
  high.pick(Sp.Spots.below(ps, a), ps, h)

# no cell is at the bottom
def bottom.no(-G: Type, +ps: Spots(), +a: Nat, +n: Nat, h: High(ps), g: Sp.Spots.has(ps, a, n), e: {a == Rt.Bottom.frame() : Nat}) -> G:
  K.ff(G, (%e : Sp.Le(4n, _); high.has(ps, a, n, h, g) : Sp.Le(4n, Rt.Bottom.frame())))

# The word of a cell
# ------------------

def Where(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat) -> Data:
  +n = Sp.Tree.count(xs)
  Sp.Alt(Sp.And(Sp.Spots.has(new, a, n), Sees.list(xs, m, new, old, ks, a)),
    Sp.Alt(Sp.And(Sp.Spots.has(old, a, n), Sees.list(xs, m, Nil{}, Sp.Spots.gen(old, a), ks, a)),
      Sp.Alt(Sp.And(Sp.Spots.has(ks, a, n), Sp.And(Yes(Tree.is_bare(xs)), Sees.list(xs, m, Nil{}, Nil{}, ks, a))),
        Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, Sp.And({a == Rt.Bottom.frame() : Nat}, Sp.And({n == 2n : Nat}, Sp.Holds.leaves(xs, m, a)))))))

def Cell.in(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat) -> Data:
  Sp.And({Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, Sp.And(Sp.Le(1n, Sp.Tree.count(xs)), Where(t, xs, m, new, old, ks, a)))

def Cell.of(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Cell.in(t, xs, m, new, old, ks, a))))

def cell.inv.go(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +u: Nt.Cell, +e: Bool, +a: Nat, +o: Bool,
  +h: {t == u : Nt.Cell}, g: {d == e : Bool}, c: Cell.in(u, xs, m, new, old, ks, a)) -> Cell.of(t, d, xs, m, new, old, ks, Nt.Wd.ptr{u, e, a, o}):
  (a, (o, ((%Equal.sym(Nt.Cell, t, u, h) : {Nt.Wd.ptr{u, e, a, o} == Nt.Wd.ptr{_, d, a, o} : Nt.Wd}; %Equal.sym(Bool, d, e, g) : {Nt.Wd.ptr{u, e, a, o} == Nt.Wd.ptr{u, _, a, o} : Nt.Wd}; {==}
      : {Nt.Wd.ptr{u, e, a, o} == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}),
    (%Equal.sym(Nt.Cell, t, u, h) : Cell.in(_, xs, m, new, old, ks, a); c : Cell.in(t, xs, m, new, old, ks, a)))))

def cell.inv(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), w: Nt.Wd, h: Sees.at(Sp.Tree.cell{t, d, xs}, m, new, old, ks, Sp.At.word{w})) -> Cell.of(t, d, xs, m, new, old, ks, w):
  Nv.wd.at.f(0n, Data, w,
    u => Sees.at(Sp.Tree.cell{t, d, xs}, m, new, old, ks, Sp.At.word{u}), _ => Empty,
    u => R => R -> Cell.of(t, d, xs, m, new, old, ks, u),
    +u => e0 => Empty.absurd(Cell.of(t, d, xs, m, new, old, ks, u), e0),
    {==},
    +u => +e => +a => +o => \{Tuple: p => \{Tuple: q => c => cell.inv.go(t, d, xs, m, new, old, ks, u, e, a, o, p, q, c); \{}}; \{}})(h)

def cell.out(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, +o: Bool, +w: Nt.Wd, e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, c: Cell.in(t, xs, m, new, old, ks, a)) ->
  Sees.at(Sp.Tree.cell{t, d, xs}, m, new, old, ks, Sp.At.word{w}):
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sees.at(Sp.Tree.cell{t, d, xs}, m, new, old, ks, Sp.At.word{_})
  ({==}, ({==}, c))

# A shown cell as one of the old space
# ------------------------------------

# the cells ks may point to more
def more.old(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ps: Spots(), +ks: Spots(), +a: Nat, h: Sp.Holds.list(xs, m, Nil{}, ks, a)) -> Sp.Holds.list(xs, m, Nil{}, Kp.app(ps, ks), a):
  Hp.keep.list(xs, m, Nil{}, ks, m, Nil{}, Kp.app(ps, ks), (Unit{}, (Kp.same.refl(ks, m), (Kp.more.refl(Nil{}), ((ps, {==}), {==})))), a, {==}, h)

def Gcs(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ks: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+a: Nat -> Sees.list(xs, m, new, old, ks, a) -> Sp.Holds.list(xs, m, new, Kp.app(old, ks), a)

def gc.where(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, +c: Cells(ks), wh: Where(t, xs, m, new, old, ks, a), ih: Gcs(xs, m, ks)) -> Kp.Where(t, xs, m, new, Kp.app(old, ks), a):
  match wh:
    case Inl{(has, kids)}:
      Inl{(has, ih(new, old, a, kids))}
    case Inr{Inl{(has, kids)}}:
      Inr{Inl{(has.left(old, ks, a, Sp.Tree.count(xs), has), (%Equal.sym(Spots(), Sp.Spots.gen(Kp.app(old, ks), a), Kp.app(Sp.Spots.gen(old, a), ks), gen.app(old, ks, a, c)) : Sp.Holds.list(xs, m, Nil{}, _, a); ih(Nil{}, Sp.Spots.gen(old, a), a, kids)))}}
    case Inr{Inr{Inl{(has, (_, kids))}}}:
      Inr{Inl{(Kp.has.app(old, ks, a, Sp.Tree.count(xs), has), (%Equal.sym(Spots(), Sp.Spots.gen(Kp.app(old, ks), a), Kp.app(Sp.Spots.gen(old, a), ks), gen.app(old, ks, a, c)) : Sp.Holds.list(xs, m, Nil{}, _, a);
        more.old(xs, m, Sp.Spots.gen(old, a), ks, a, ih(Nil{}, Nil{}, a, kids))))}}
    case Inr{Inr{Inr{f}}}:
      Inr{Inr{f}}

def gc.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +c: Cells(ks), +w: Nt.Wd, h: Cell.of(t, d, xs, m, new, old, ks, w), ih: Gcs(xs, m, ks)) -> Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, Kp.app(old, ks), w):
  (+a, (+o, (e, (size, (some, wh))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, Kp.app(old, ks), _)
  Kp.cell.out(t, d, xs, m, new, Kp.app(old, ks), a, o, (size, (some, gc.where(t, xs, m, new, old, ks, a, c, wh, ih))))

# LEMMA: what a word of a lane holds, it holds for the collector, for which the shown cells are old ones
def sees.gc(x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +c: Cells(ks), p: Sp.At, h: Sees.at(x, m, new, old, ks, p)) -> Sp.Holds.at(x, m, new, Kp.app(old, ks), p):
  match x p h:
    case Sp.Tree.leaf{_} Sp.At.word{_} g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} g:
      gc.cell(t, d, xs, m, new, old, ks, c, w, cell.inv(t, d, xs, m, new, old, ks, w, g), +new1 => +old1 => +a => h0 => sees.gc(xs, m, new1, old1, ks, c, Sp.At.list{a}, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{g, gs}:
      (sees.gc(z, m, new, old, ks, c, Sp.At.word{Nt.Mem.get(m, a)}, g), sees.gc(xs, m, new, old, ks, c, Sp.At.list{1n+a}, gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} g:
      match g:

# The memory says the tree
# ------------------------

def Wd.cell(w: Nt.Wd) -> Nt.Cell:
  match w:
    case Nt.Wd.ptr{t, _, _, _}:
      t
    case _:
      Nt.Cell.frame{}

def Wd.data(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, d, _, _}:
      d
    case _:
      False{}

def Wd.at(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case _:
      0n

def Size.of(w: Maybe<&2, Nt.Wd>) -> Nat:
  match w:
    case Some{Nt.Wd.num{n}}:
      n
    case _:
      0n

def size.eq(+t: Nt.Cell, +m: List<&2, Nt.Wd>, +a: Nat, +n: Nat, +k: Nat, e: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, f: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}) -> {n == k : Nat}:
  Equal.cong(Maybe<&2, Nt.Wd>, Nat, w => Size.of(w), Some{Nt.Wd.num{n}}, Some{Nt.Wd.num{k}}, Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{n}}, Nt.Op.size.of(t, Nt.Mem.get(m, a)), Some{Nt.Wd.num{k}}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(m, a)), Some{Nt.Wd.num{n}}, e), f))

def con.eq(-x: Sp.Tree, -y: Sp.Tree, -xs: Sp.Tree, -ys: Sp.Tree, e: {x == y : Sp.Tree}, f: {xs == ys : Sp.Tree}) -> {Sp.Tree.con{x, xs} == Sp.Tree.con{y, ys} : Sp.Tree}:
  K.cong2(Sp.Tree, Sp.Tree, Sp.Tree, a => b => Sp.Tree.con{a, b}, x, y, xs, ys, e, f)

def leaves.eq(xs: Sp.Tree, ys: Sp.Tree, +m: List<&2, Nt.Wd>, +a: Nat, n: {Sp.Tree.count(xs) == Sp.Tree.count(ys) : Nat}, h: Sp.Holds.leaves(xs, m, a), g: Sp.Holds.leaves(ys, m, a)) -> {xs == ys : Sp.Tree}:
  match xs ys n h g:
    case Sp.Tree.nil{} Sp.Tree.nil{} _ _ _:
      {==}
    case Sp.Tree.con{Sp.Tree.leaf{+v}, +r} Sp.Tree.con{Sp.Tree.leaf{+w}, +s} n0 Tuple{e, Tuple{_, t}} Tuple{f, Tuple{_, u}}:
      +k = Nt.Mem.get(m, a)
      con.eq(Sp.Tree.leaf{v}, Sp.Tree.leaf{w}, r, s, Equal.cong(Nt.Wd, Sp.Tree, z => Sp.Tree.leaf{z}, v, w, Equal.trans(Nt.Wd, v, k, w, e, Equal.sym(Nt.Wd, w, k, f))), leaves.eq(r, s, m, 1n+a, K.succ.inj(Sp.Tree.count(r), Sp.Tree.count(s), n0), t, u))
    case Sp.Tree.nil{} Sp.Tree.con{+y, +s} n0 _ _:
      K.zero.succ({Sp.Tree.nil{} == Sp.Tree.con{y, s} : Sp.Tree}, Sp.Tree.count(s), n0)
    case Sp.Tree.con{+x, +r} Sp.Tree.nil{} n0 _ _:
      K.zero.succ({Sp.Tree.con{x, r} == Sp.Tree.nil{} : Sp.Tree}, Sp.Tree.count(r), Equal.sym(Nat, 1n+Sp.Tree.count(r), 0n, n0))
    case Sp.Tree.leaf{_} _ _ h0 _:
      match h0:
    case Sp.Tree.cell{_, _, _} _ _ h0 _:
      match h0:
    case Sp.Tree.con{Sp.Tree.cell{_, _, _}, _} _ _ h0 _:
      match h0:
    case Sp.Tree.con{Sp.Tree.nil{}, _} _ _ h0 _:
      match h0:
    case Sp.Tree.con{Sp.Tree.con{_, _}, _} _ _ h0 _:
      match h0:
    case Sp.Tree.nil{} Sp.Tree.leaf{_} _ _ g0:
      match g0:
    case Sp.Tree.nil{} Sp.Tree.cell{_, _, _} _ _ g0:
      match g0:
    case Sp.Tree.con{Sp.Tree.leaf{_}, _} Sp.Tree.leaf{_} _ _ g0:
      match g0:
    case Sp.Tree.con{Sp.Tree.leaf{_}, _} Sp.Tree.cell{_, _, _} _ _ g0:
      match g0:
    case Sp.Tree.con{Sp.Tree.leaf{_}, _} Sp.Tree.con{Sp.Tree.cell{_, _, _}, _} _ _ g0:
      match g0:
    case Sp.Tree.con{Sp.Tree.leaf{_}, _} Sp.Tree.con{Sp.Tree.nil{}, _} _ _ g0:
      match g0:
    case Sp.Tree.con{Sp.Tree.leaf{_}, _} Sp.Tree.con{Sp.Tree.con{_, _}, _} _ _ g0:
      match g0:

# two trees of one place in the memory are one: the first one is what the collector knows, with cells od that are not at the bottom
def Dets(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ks: Spots()) -> Type:
  @+ys: Sp.Tree -> @+od: Spots() -> @+a: Nat -> High(od) -> {Sp.Tree.count(xs) == Sp.Tree.count(ys) : Nat} -> Sp.Holds.list(xs, m, Nil{}, od, a) -> Sees.list(ys, m, Nil{}, Nil{}, ks, a) -> {xs == ys : Sp.Tree}

def det.where(+t: Nt.Cell, +xs: Sp.Tree, +ys: Sp.Tree, +m: List<&2, Nt.Wd>, +od: Spots(), +ks: Spots(), +a: Nat, +ho: High(od), +hk: High(ks), +n: {Sp.Tree.count(xs) == Sp.Tree.count(ys) : Nat}, wx: Kp.Where(t, xs, m, Nil{}, od, a), wy: Where(t, ys, m, Nil{}, Nil{}, ks, a),
  ih: Dets(xs, m, ks)) -> {xs == ys : Sp.Tree}:
  match wx wy:
    case Inl{Tuple{f, _}} _:
      match f:
    case Inr{_} Inl{Tuple{f, _}}:
      match f:
    case Inr{_} Inr{Inl{Tuple{f, _}}}:
      match f:
    case Inr{Inl{Tuple{+has, kids}}} Inr{Inr{Inl{Tuple{_, Tuple{_, see}}}}}:
      ih(ys, Sp.Spots.gen(od, a), a, high.gen(od, a, ho), n, kids, see)
    case Inr{Inl{Tuple{+has, _}}} Inr{Inr{Inr{Tuple{_, Tuple{e, _}}}}}:
      bottom.no({xs == ys : Sp.Tree}, od, a, Sp.Tree.count(xs), ho, has, e)
    case Inr{Inr{Tuple{_, Tuple{e, _}}}} Inr{Inr{Inl{Tuple{+has, _}}}}:
      bottom.no({xs == ys : Sp.Tree}, ks, a, Sp.Tree.count(ys), hk, has, e)
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{_, lx}}}}} Inr{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, ly}}}}}}:
      leaves.eq(xs, ys, m, a, n, lx, ly)

def det.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +u: Nt.Cell, +e: Bool, +ys: Sp.Tree, +m: List<&2, Nt.Wd>, +od: Spots(), +ks: Spots(), +ho: High(od), +hk: High(ks), +w: Nt.Wd,
  h: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, Nil{}, od, a)))), g: Cell.of(u, e, ys, m, Nil{}, Nil{}, ks, w), ih: Dets(xs, m, ks)) -> {Sp.Tree.cell{t, d, xs} == Sp.Tree.cell{u, e, ys} : Sp.Tree}:
  (+a, (+o, (+ex, (+sx, (_, wx))))) = h
  (+b, (+q, (+ey, (+sy, (_, wy))))) = g
  +ptr = {Equal.trans(Nt.Wd, Nt.Wd.ptr{t, d, a, o}, w, Nt.Wd.ptr{u, e, b, q}, Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, ex), ey) : {Nt.Wd.ptr{t, d, a, o} == Nt.Wd.ptr{u, e, b, q} : Nt.Wd}}
  +et = Equal.cong(Nt.Wd, Nt.Cell, z => Wd.cell(z), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{u, e, b, q}, ptr)
  +ed = Equal.cong(Nt.Wd, Bool, z => Wd.data(z), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{u, e, b, q}, ptr)
  +ea = Equal.cong(Nt.Wd, Nat, z => Wd.at(z), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{u, e, b, q}, ptr)
  +sz = {(%Equal.sym(Nt.Cell, t, u, et) : {Nt.Op.size.of(_, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}; %Equal.sym(Nat, a, b, ea) : {Nt.Op.size.of(u, Nt.Mem.get(m, _)) == Some{Nt.Wd.num{Sp.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}; sy
    : {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}) : {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}}
  +wy2 = {(%Equal.sym(Nt.Cell, t, u, et) : Where(_, ys, m, Nil{}, Nil{}, ks, a); %Equal.sym(Nat, a, b, ea) : Where(u, ys, m, Nil{}, Nil{}, ks, _); wy : Where(t, ys, m, Nil{}, Nil{}, ks, a)) : Where(t, ys, m, Nil{}, Nil{}, ks, a)}
  +es = det.where(t, xs, ys, m, od, ks, a, ho, hk, size.eq(t, m, a, Sp.Tree.count(xs), Sp.Tree.count(ys), sx, sz), wx, wy2, ih)
  %et : {Sp.Tree.cell{t, d, xs} == Sp.Tree.cell{_, e, ys} : Sp.Tree}
  %ed : {Sp.Tree.cell{t, d, xs} == Sp.Tree.cell{t, _, ys} : Sp.Tree}
  %es : {Sp.Tree.cell{t, d, xs} == Sp.Tree.cell{t, d, _} : Sp.Tree}
  {==}

# a plain word is no pointer
def plain.no(-G: Type, +w: Nt.Wd, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, p: {Sp.Wd.is_plain(w) == True{} : Bool}, e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}) -> G:
  K.ff(G, (%e : {Sp.Wd.is_plain(_) == True{} : Bool}; p : {Sp.Wd.is_plain(Nt.Wd.ptr{t, d, a, o}) == True{} : Bool}))

def leaf.cell(+v: Nt.Wd, +t: Nt.Cell, +d: Bool, +ys: Sp.Tree, +m: List<&2, Nt.Wd>, +ks: Spots(), +w: Nt.Wd, p: {Sp.Wd.is_plain(w) == True{} : Bool}, g: Cell.of(t, d, ys, m, Nil{}, Nil{}, ks, w)) -> {Sp.Tree.leaf{v} == Sp.Tree.cell{t, d, ys} : Sp.Tree}:
  (+a, (+o, (e, _))) = g
  plain.no({Sp.Tree.leaf{v} == Sp.Tree.cell{t, d, ys} : Sp.Tree}, w, t, d, a, o, p, e)

def cell.leaf(+v: Nt.Wd, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +od: Spots(), +w: Nt.Wd, p: {Sp.Wd.is_plain(w) == True{} : Bool}, g: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, Nil{}, od, a))))) -> {Sp.Tree.cell{t, d, xs} == Sp.Tree.leaf{v} : Sp.Tree}:
  (+a, (+o, (e, _))) = g
  plain.no({Sp.Tree.cell{t, d, xs} == Sp.Tree.leaf{v} : Sp.Tree}, w, t, d, a, o, p, e)

# the trees have as many words, when they are lists
def Even(+x: Sp.Tree, +y: Sp.Tree, p: Sp.At) -> Data:
  match p:
    case Sp.At.word{_}:
      Unit
    case Sp.At.list{_}:
      {Sp.Tree.count(x) == Sp.Tree.count(y) : Nat}

def det(x: Sp.Tree, y: Sp.Tree, +m: List<&2, Nt.Wd>, +od: Spots(), +ks: Spots(), +ho: High(od), +hk: High(ks), p: Sp.At, n: Even(x, y, p), h: Sp.Holds.at(x, m, Nil{}, od, p), g: Sees.at(y, m, Nil{}, Nil{}, ks, p)) -> {x == y : Sp.Tree}:
  match x y p n h g:
    case Sp.Tree.leaf{+v} Sp.Tree.leaf{+u} Sp.At.word{+w} _ Tuple{e, _} Tuple{f, _}:
      Equal.cong(Nt.Wd, Sp.Tree, z => Sp.Tree.leaf{z}, v, u, Equal.trans(Nt.Wd, v, w, u, e, Equal.sym(Nt.Wd, u, w, f)))
    case Sp.Tree.leaf{+v} Sp.Tree.cell{+t, +d, +ys} Sp.At.word{+w} _ Tuple{_, pl} g0:
      leaf.cell(v, t, d, ys, m, ks, w, pl, cell.inv(t, d, ys, m, Nil{}, Nil{}, ks, w, g0))
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{+v} Sp.At.word{+w} _ h0 Tuple{_, pl}:
      cell.leaf(v, t, d, xs, m, od, w, pl, Kp.cell.inv(t, d, xs, m, Nil{}, od, w, h0))
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.cell{+u, +e, +ys} Sp.At.word{+w} _ h0 g0:
      det.cell(t, d, xs, u, e, ys, m, od, ks, ho, hk, w, Kp.cell.inv(t, d, xs, m, Nil{}, od, w, h0), cell.inv(u, e, ys, m, Nil{}, Nil{}, ks, w, g0), +zs => +od1 => +a => h1 => n1 => h2 => h3 => det(xs, zs, m, od1, ks, h1, hk, Sp.At.list{a}, n1, h2, h3))
    case Sp.Tree.nil{} Sp.Tree.nil{} Sp.At.list{_} _ _ _:
      {==}
    case Sp.Tree.con{+z, +xs} Sp.Tree.con{+v, +ys} Sp.At.list{+a} n0 Tuple{h0, h1} Tuple{g0, g1}:
      con.eq(z, v, xs, ys, det(z, v, m, od, ks, ho, hk, Sp.At.word{Nt.Mem.get(m, a)}, Unit{}, h0, g0), det(xs, ys, m, od, ks, ho, hk, Sp.At.list{1n+a}, K.succ.inj(Sp.Tree.count(xs), Sp.Tree.count(ys), n0), h1, g1))
    case Sp.Tree.nil{} Sp.Tree.con{+v, +ys} Sp.At.list{_} n0 _ _:
      K.zero.succ({Sp.Tree.nil{} == Sp.Tree.con{v, ys} : Sp.Tree}, Sp.Tree.count(ys), n0)
    case Sp.Tree.con{+z, +xs} Sp.Tree.nil{} Sp.At.list{_} n0 _ _:
      K.zero.succ({Sp.Tree.con{z, xs} == Sp.Tree.nil{} : Sp.Tree}, Sp.Tree.count(xs), Equal.sym(Nat, 1n+Sp.Tree.count(xs), 0n, n0))
    case Sp.Tree.leaf{_} _ Sp.At.list{_} _ h0 _:
      match h0:
    case Sp.Tree.cell{_, _, _} _ Sp.At.list{_} _ h0 _:
      match h0:
    case Sp.Tree.nil{} _ Sp.At.word{_} _ h0 _:
      match h0:
    case Sp.Tree.con{_, _} _ Sp.At.word{_} _ h0 _:
      match h0:
    case Sp.Tree.leaf{_} Sp.Tree.nil{} Sp.At.word{_} _ _ g0:
      match g0:
    case Sp.Tree.leaf{_} Sp.Tree.con{_, _} Sp.At.word{_} _ _ g0:
      match g0:
    case Sp.Tree.cell{_, _, _} Sp.Tree.nil{} Sp.At.word{_} _ _ g0:
      match g0:
    case Sp.Tree.cell{_, _, _} Sp.Tree.con{_, _} Sp.At.word{_} _ _ g0:
      match g0:
    case Sp.Tree.nil{} Sp.Tree.leaf{_} Sp.At.list{_} _ _ g0:
      match g0:
    case Sp.Tree.nil{} Sp.Tree.cell{_, _, _} Sp.At.list{_} _ _ g0:
      match g0:
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} Sp.At.list{_} _ _ g0:
      match g0:
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} Sp.At.list{_} _ _ g0:
      match g0:

# The way back
# ------------

def closed.at(vs: Spots(), +ks: Spots(), +m: List<&2, Nt.Wd>, +a: Nat, +n: Nat, c: Closed(vs, ks, m), h: Sp.Spots.has(vs, a, n)) -> Hp.Ex(Sp.Tree, xs => Sp.And({Sp.Tree.count(xs) == n : Nat}, Sp.And(Yes(Tree.is_bare(xs)), Sees.at(xs, m, Nil{}, Nil{}, ks, Sp.At.list{a})))):
  match vs c h:
    case Nil{} _ g:
      match g:
    case Con{Sp.Spot{+b, _}, _} Tuple{c0, _} Inl{Tuple{e, f}}:
      %e : Hp.Ex(Sp.Tree, xs => Sp.And({Sp.Tree.count(xs) == n : Nat}, Sp.And(Yes(Tree.is_bare(xs)), Sees.at(xs, m, Nil{}, Nil{}, ks, Sp.At.list{_}))))
      %f : Hp.Ex(Sp.Tree, xs => Sp.And({Sp.Tree.count(xs) == _ : Nat}, Sp.And(Yes(Tree.is_bare(xs)), Sees.at(xs, m, Nil{}, Nil{}, ks, Sp.At.list{b}))))
      c0
    case Con{Sp.Spot{_, _}, rest} Tuple{_, t} Inr{g}:
      closed.at(rest, ks, m, a, n, t, g)

# the tree at a shown cell is the one that Closed says, so it points to shown cells only
def shown.tree(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +od: Spots(), +ks: Spots(), +a: Nat, +ho: High(od), +hk: High(ks), kids: Sp.Holds.list(xs, m, Nil{}, od, a),
  c: Hp.Ex(Sp.Tree, ys => Sp.And({Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, Sp.And(Yes(Tree.is_bare(ys)), Sees.at(ys, m, Nil{}, Nil{}, ks, Sp.At.list{a}))))) -> Sp.And(Yes(Tree.is_bare(xs)), Sees.list(xs, m, Nil{}, Nil{}, ks, a)):
  (+ys, (+n, (+b, +see))) = c
  %Equal.sym(Sp.Tree, xs, ys, det(xs, ys, m, od, ks, ho, hk, Sp.At.list{a}, Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), n), kids, see)) : Sp.And(Yes(Tree.is_bare(_)), Sees.list(_, m, Nil{}, Nil{}, ks, a))
  (b, see)

def Backs(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ks: Spots()) -> Type:
  @+old: Spots() -> @+a: Nat -> High(Kp.app(old, ks)) -> Sp.Holds.list(xs, m, Nil{}, Kp.app(old, ks), a) -> Sees.list(xs, m, Nil{}, old, ks, a)

def back.old(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +old: Spots(), +ks: Spots(), +a: Nat, +c: Cells(ks), +cl: Closed(ks, ks, m), +ho: High(Kp.app(old, ks)), +hk: High(ks), has: Sp.Alt(Sp.Spots.has(old, a, Sp.Tree.count(xs)), Sp.Spots.has(ks, a, Sp.Tree.count(xs))),
  kids: Sp.Holds.list(xs, m, Nil{}, Sp.Spots.gen(Kp.app(old, ks), a), a), ih: Backs(xs, m, ks)) -> Where(t, xs, m, Nil{}, old, ks, a):
  match has:
    case Inl{g}:
      +e = gen.app(old, ks, a, c)
      Inr{Inl{(g, ih(Sp.Spots.gen(old, a), a, (%e : High(_); high.gen(Kp.app(old, ks), a, ho)), (%e : Sp.Holds.list(xs, m, Nil{}, _, a); kids)))}}
    case Inr{+g}:
      Inr{Inr{Inl{(g, shown.tree(xs, m, Sp.Spots.gen(Kp.app(old, ks), a), ks, a, high.gen(Kp.app(old, ks), a, ho), hk, kids, closed.at(ks, ks, m, a, Sp.Tree.count(xs), cl, g)))}}}

def back.where(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +old: Spots(), +ks: Spots(), +a: Nat, +c: Cells(ks), +cl: Closed(ks, ks, m), +ho: High(Kp.app(old, ks)), +hk: High(ks), wh: Kp.Where(t, xs, m, Nil{}, Kp.app(old, ks), a), ih: Backs(xs, m, ks)) -> Where(t, xs, m, Nil{}, old, ks, a):
  match wh:
    case Inl{(f, _)}:
      match f:
    case Inr{Inl{(has, kids)}}:
      back.old(t, xs, m, old, ks, a, c, cl, ho, hk, Yo.has.either(old, ks, a, Sp.Tree.count(xs), has), kids, ih)
    case Inr{Inr{f}}:
      Inr{Inr{Inr{f}}}

def back.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +old: Spots(), +ks: Spots(), +c: Cells(ks), +cl: Closed(ks, ks, m), +ho: High(Kp.app(old, ks)), +hk: High(ks), +w: Nt.Wd,
  h: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, Nil{}, Kp.app(old, ks), a)))), ih: Backs(xs, m, ks)) -> Sees.at(Sp.Tree.cell{t, d, xs}, m, Nil{}, old, ks, Sp.At.word{w}):
  (+a, (+o, (e, (size, (some, wh))))) = h
  cell.out(t, d, xs, m, Nil{}, old, ks, a, o, w, e, (size, (some, back.where(t, xs, m, old, ks, a, c, cl, ho, hk, wh, ih))))

# LEMMA: and back again, when the shown cells are closed
def gc.sees(x: Sp.Tree, +m: List<&2, Nt.Wd>, +old: Spots(), +ks: Spots(), +c: Cells(ks), +cl: Closed(ks, ks, m), +ho: High(Kp.app(old, ks)), +hk: High(ks), p: Sp.At, h: Sp.Holds.at(x, m, Nil{}, Kp.app(old, ks), p)) -> Sees.at(x, m, Nil{}, old, ks, p):
  match x p h:
    case Sp.Tree.leaf{_} Sp.At.word{_} g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} g:
      back.cell(t, d, xs, m, old, ks, c, cl, ho, hk, w, Kp.cell.inv(t, d, xs, m, Nil{}, Kp.app(old, ks), w, g), +old1 => +a => h1 => h0 => gc.sees(xs, m, old1, ks, c, cl, h1, hk, Sp.At.list{a}, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{g, gs}:
      (gc.sees(z, m, old, ks, c, cl, ho, hk, Sp.At.word{Nt.Mem.get(m, a)}, g), gc.sees(xs, m, old, ks, c, cl, ho, hk, Sp.At.list{1n+a}, gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} g:
      match g:

# The shown cells that some words need
# ------------------------------------

# each cell of js is one of ks
def Sub(js: Spots(), +ks: Spots()) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +n}, rest}:
      Sp.And(Sp.Spots.has(ks, a, n), Sub(rest, ks))

def sub.has(js: Spots(), +ks: Spots(), +a: Nat, +n: Nat, s: Sub(js, ks), h: Sp.Spots.has(js, a, n)) -> Sp.Spots.has(ks, a, n):
  match js s h:
    case Nil{} _ g:
      match g:
    case Con{Sp.Spot{+b, _}, _} Tuple{g, _} Inl{Tuple{e, f}}:
      %e : Sp.Spots.has(ks, _, n)
      %f : Sp.Spots.has(ks, b, _)
      g
    case Con{Sp.Spot{_, _}, rest} Tuple{_, t} Inr{g}:
      sub.has(rest, ks, a, n, t, g)

def sub.right(js: Spots(), +ps: Spots(), +ks: Spots(), s: Sub(js, ks)) -> Sub(js, Kp.app(ps, ks)):
  match js s:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, rest} Tuple{g, t}:
      (Kp.has.app(ps, ks, a, n, g), sub.right(rest, ps, ks, t))

def sub.refl(js: Spots()) -> Sub(js, js):
  match js:
    case Nil{}:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest}:
      (Inl{({==}, {==})}, sub.right(rest, [Sp.Spot{a, n}], rest, sub.refl(rest)))

def sub.left(js: Spots(), +ks: Spots(), +ps: Spots(), s: Sub(js, ks)) -> Sub(js, Kp.app(ks, ps)):
  match js s:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, rest} Tuple{g, t}:
      (has.left(ks, ps, a, n, g), sub.left(rest, ks, ps, t))

def sub.app(qs: Spots(), +js: Spots(), +ks: Spots(), a: Sub(qs, ks), b: Sub(js, ks)) -> Sub(Kp.app(qs, js), ks):
  match qs a:
    case Nil{} _:
      b
    case Con{Sp.Spot{_, _}, rest} Tuple{g, t}:
      (g, sub.app(rest, js, ks, t, b))

def cells.app(qs: Spots(), +js: Spots(), a: Cells(qs), b: Cells(js)) -> Cells(Kp.app(qs, js)):
  match qs a:
    case Nil{} _:
      b
    case Con{Sp.Spot{_, 0n}, _} a0:
      match a0:
    case Con{Sp.Spot{_, 1n+_}, rest} a0:
      cells.app(rest, js, a0, b)

def high.sub(js: Spots(), +ks: Spots(), +h: High(ks), s: Sub(js, ks)) -> High(js):
  match js s:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, rest} Tuple{g, t}:
      (high.has(ks, a, n, h, g), high.sub(rest, ks, h, t))

def same.sub(js: Spots(), +ks: Spots(), +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +h: Hp.Spots.same(ks, m, n), s: Sub(js, ks)) -> Hp.Spots.same(js, m, n):
  match js s:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, rest} Tuple{g, t}:
      (Kp.same.at(ks, m, n, a, k, h, g), same.sub(rest, ks, m, n, h, t))

def Wides(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +js: Spots(), +ks: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+a: Nat -> Sees.list(xs, m, new, old, js, a) -> Sees.list(xs, m, new, old, ks, a)

def widen.where(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +js: Spots(), +ks: Spots(), +a: Nat, +s: Sub(js, ks), wh: Where(t, xs, m, new, old, js, a), ih: Wides(xs, m, js, ks)) -> Where(t, xs, m, new, old, ks, a):
  match wh:
    case Inl{(has, kids)}:
      Inl{(has, ih(new, old, a, kids))}
    case Inr{Inl{(has, kids)}}:
      Inr{Inl{(has, ih(Nil{}, Sp.Spots.gen(old, a), a, kids))}}
    case Inr{Inr{Inl{(has, (b, kids))}}}:
      Inr{Inr{Inl{(sub.has(js, ks, a, Sp.Tree.count(xs), s, has), (b, ih(Nil{}, Nil{}, a, kids)))}}}
    case Inr{Inr{Inr{f}}}:
      Inr{Inr{Inr{f}}}

def widen.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +js: Spots(), +ks: Spots(), +s: Sub(js, ks), +w: Nt.Wd, h: Cell.of(t, d, xs, m, new, old, js, w), ih: Wides(xs, m, js, ks)) -> Sees.at(Sp.Tree.cell{t, d, xs}, m, new, old, ks, Sp.At.word{w}):
  (+a, (+o, (e, (size, (some, wh))))) = h
  cell.out(t, d, xs, m, new, old, ks, a, o, w, e, (size, (some, widen.where(t, xs, m, new, old, js, ks, a, s, wh, ih))))

# with more shown cells, a word holds what it held
def widen(x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +js: Spots(), +ks: Spots(), +s: Sub(js, ks), p: Sp.At, h: Sees.at(x, m, new, old, js, p)) -> Sees.at(x, m, new, old, ks, p):
  match x p h:
    case Sp.Tree.leaf{_} Sp.At.word{_} g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} g:
      widen.cell(t, d, xs, m, new, old, js, ks, s, w, cell.inv(t, d, xs, m, new, old, js, w, g), +new1 => +old1 => +a => h0 => widen(xs, m, new1, old1, js, ks, s, Sp.At.list{a}, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{g, gs}:
      (widen(z, m, new, old, js, ks, s, Sp.At.word{Nt.Mem.get(m, a)}, g), widen(xs, m, new, old, js, ks, s, Sp.At.list{1n+a}, gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} g:
      match g:

def closed.wide(vs: Spots(), +js: Spots(), +ks: Spots(), +m: List<&2, Nt.Wd>, +s: Sub(js, ks), h: Closed(vs, js, m)) -> Closed(vs, ks, m):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, rest} Tuple{Tuple{+xs, Tuple{e, Tuple{b, g}}}, t}:
      ((xs, (e, (b, widen(xs, m, Nil{}, Nil{}, js, ks, s, Sp.At.list{a}, g)))), closed.wide(rest, js, ks, m, s, t))

def closed.app(us: Spots(), +vs: Spots(), +ks: Spots(), +m: List<&2, Nt.Wd>, a: Closed(us, ks, m), b: Closed(vs, ks, m)) -> Closed(Kp.app(us, vs), ks, m):
  match us a:
    case Nil{} _:
      b
    case Con{Sp.Spot{_, _}, rest} Tuple{g, t}:
      (g, closed.app(rest, vs, ks, m, t, b))

# js are shown cells, closed, and enough for x
def Reached(+x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +p: Sp.At) -> Data:
  Hp.Ex(Spots(), js => Sp.And(Cells(js), Sp.And(Closed(js, js, m), Sp.And(Sub(js, ks), Sees.at(x, m, new, old, js, p)))))

def Reaches(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ks: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+a: Nat -> Sees.list(xs, m, new, old, ks, a) -> Reached(xs, m, new, old, ks, Sp.At.list{a})

# the cells at a that a word points to, with those that they need
def Reach.in(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat) -> Data:
  Hp.Ex(Spots(), js => Sp.And(Cells(js), Sp.And(Closed(js, js, m), Sp.And(Sub(js, ks), Where(t, xs, m, new, old, js, a)))))

def one.cell(+a: Nat, n: Nat, +js: Spots(), some: Sp.Le(1n, n), c: Cells(js)) -> Cells(Con{Sp.Spot{a, n}, js}):
  match n:
    case 0n:
      K.ff(Cells(Con{Sp.Spot{a, 0n}, js}), some)
    case 1n+_:
      c

def reach.shown(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, some: Sp.Le(1n, Sp.Tree.count(xs)), has: Sp.Spots.has(ks, a, Sp.Tree.count(xs)), +b: Yes(Tree.is_bare(xs)), r: Reached(xs, m, Nil{}, Nil{}, ks, Sp.At.list{a})) -> Reach.in(t, xs, m, new, old, ks, a):
  (+js, (c, (cl, (s, +see)))) = r
  +n = Sp.Tree.count(xs)
  +ls = {Con{Sp.Spot{a, n}, js} : Spots()}
  +up = {sub.right(js, [Sp.Spot{a, n}], js, sub.refl(js)) : Sub(js, ls)}
  +kids = widen(xs, m, Nil{}, Nil{}, js, ls, up, Sp.At.list{a}, see)
  (ls, (one.cell(a, n, js, some, c), (((xs, ({==}, (b, kids))), closed.wide(js, js, ls, m, up, cl)), ((has, s), Inr{Inr{Inl{(Inl{({==}, {==})}, (b, kids))}}}))))

def reach.new(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, has: Sp.Spots.has(new, a, Sp.Tree.count(xs)), r: Reached(xs, m, new, old, ks, Sp.At.list{a})) -> Reach.in(t, xs, m, new, old, ks, a):
  (+js, (c, (cl, (s, see)))) = r
  (js, (c, (cl, (s, Inl{(has, see)}))))

def reach.old(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, has: Sp.Spots.has(old, a, Sp.Tree.count(xs)), r: Reached(xs, m, Nil{}, Sp.Spots.gen(old, a), ks, Sp.At.list{a})) -> Reach.in(t, xs, m, new, old, ks, a):
  (+js, (c, (cl, (s, see)))) = r
  (js, (c, (cl, (s, Inr{Inl{(has, see)}}))))

def reach.where(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, some: Sp.Le(1n, Sp.Tree.count(xs)), wh: Where(t, xs, m, new, old, ks, a), ih: Reaches(xs, m, ks)) -> Reach.in(t, xs, m, new, old, ks, a):
  match wh:
    case Inl{(has, kids)}:
      reach.new(t, xs, m, new, old, ks, a, has, ih(new, old, a, kids))
    case Inr{Inl{(has, kids)}}:
      reach.old(t, xs, m, new, old, ks, a, has, ih(Nil{}, Sp.Spots.gen(old, a), a, kids))
    case Inr{Inr{Inl{(has, (+b, kids))}}}:
      reach.shown(t, xs, m, new, old, ks, a, some, has, b, ih(Nil{}, Nil{}, a, kids))
    case Inr{Inr{Inr{f}}}:
      (Nil{}, (Unit{}, (Unit{}, (Unit{}, Inr{Inr{Inr{f}}}))))

def reach.out(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, +a: Nat, +o: Bool, e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd},
  size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, some: Sp.Le(1n, Sp.Tree.count(xs)), r: Reach.in(t, xs, m, new, old, ks, a)) -> Reached(Sp.Tree.cell{t, d, xs}, m, new, old, ks, Sp.At.word{w}):
  (+js, (c, (cl, (s, wh)))) = r
  (js, (c, (cl, (s, cell.out(t, d, xs, m, new, old, js, a, o, w, e, (size, (some, wh)))))))

def reach.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, h: Cell.of(t, d, xs, m, new, old, ks, w), ih: Reaches(xs, m, ks)) -> Reached(Sp.Tree.cell{t, d, xs}, m, new, old, ks, Sp.At.word{w}):
  (+a, (+o, (e, (size, (+some, wh))))) = h
  reach.out(t, d, xs, m, new, old, ks, w, a, o, e, size, some, reach.where(t, xs, m, new, old, ks, a, some, wh, ih))

def reach.con(+z: Sp.Tree, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, r: Reached(z, m, new, old, ks, Sp.At.word{Nt.Mem.get(m, a)}), q: Reached(xs, m, new, old, ks, Sp.At.list{1n+a})) -> Reached(Sp.Tree.con{z, xs}, m, new, old, ks, Sp.At.list{a}):
  (+qs, (c1, (cl1, (s1, see1)))) = r
  (+js, (c2, (cl2, (s2, see2)))) = q
  +ls = Kp.app(qs, js)
  +u1 = {sub.left(qs, qs, js, sub.refl(qs)) : Sub(qs, ls)}
  +u2 = {sub.right(js, qs, js, sub.refl(js)) : Sub(js, ls)}
  (ls, (cells.app(qs, js, c1, c2), (closed.app(qs, js, ls, m, closed.wide(qs, qs, ls, m, u1, cl1), closed.wide(js, js, ls, m, u2, cl2)), (sub.app(qs, js, ks, s1, s2),
    (widen(z, m, new, old, qs, ls, u1, Sp.At.word{Nt.Mem.get(m, a)}, see1), widen(xs, m, new, old, js, ls, u2, Sp.At.list{1n+a}, see2))))))

# LEMMA: some shown cells are enough for x, and they are closed
def reach(x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), p: Sp.At, h: Sees.at(x, m, new, old, ks, p)) -> Reached(x, m, new, old, ks, p):
  match x p h:
    case Sp.Tree.leaf{_} Sp.At.word{_} g:
      (Nil{}, (Unit{}, (Unit{}, (Unit{}, g))))
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} g:
      reach.cell(t, d, xs, m, new, old, ks, w, cell.inv(t, d, xs, m, new, old, ks, w, g), +new1 => +old1 => +a => h0 => reach(xs, m, new1, old1, ks, Sp.At.list{a}, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _:
      (Nil{}, (Unit{}, (Unit{}, (Unit{}, Unit{}))))
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{g, gs}:
      reach.con(z, xs, m, new, old, ks, a, reach(z, m, new, old, ks, Sp.At.word{Nt.Mem.get(m, a)}, g), reach(xs, m, new, old, ks, Sp.At.list{1n+a}, gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} g:
      match g:

# Another memory
# --------------

# n has the words of m in the cells ks, and in the frame at the bottom
def Stays(+ks: Spots(), +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  Sp.And(Hp.Spots.same(ks, m, n), {Hp.Mem.words(2n, n, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : List<&2, Nt.Wd>})

def Stay(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +ks: Spots()) -> Type:
  @+a: Nat -> Kp.Same(xs, m, n, Sp.At.list{a}) -> Sees.list(xs, m, Nil{}, Nil{}, ks, a) -> Sees.list(xs, n, Nil{}, Nil{}, ks, a)

def stay.in(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +ks: Spots(), +a: Nat, +same: Hp.Spots.same(ks, m, n), +bot: {Hp.Mem.words(2n, n, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : List<&2, Nt.Wd>}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  wh: Where(t, xs, m, Nil{}, Nil{}, ks, a), ih: Stay(xs, m, n, ks)) -> Cell.in(t, xs, n, Nil{}, Nil{}, ks, a):
  match wh:
    case Inl{(f, _)}:
      match f:
    case Inr{Inl{(f, _)}}:
      match f:
    case Inr{Inr{Inl{(+has, (b, kids))}}}:
      +w = Kp.same.at(ks, m, n, a, Sp.Tree.count(xs), same, has)
      (Kp.size.keep(t, Sp.Tree.count(xs), m, n, a, some, w, size), (some, Inr{Inr{Inl{(has, (b, ih(a, w, kids)))}}}))
    case Inr{Inr{Inr{(f, (+e, (+c, ls)))}}}:
      +w = Kp.bottom.same(Sp.Tree.count(xs), a, m, n, c, e, bot)
      (Kp.size.keep(t, Sp.Tree.count(xs), m, n, a, some, w, size), (some, Inr{Inr{Inr{(f, (e, (c, Kp.leaves.keep(xs, m, n, a, w, ls))))}}}))

def stay.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +ks: Spots(), +st: Stays(ks, m, n), +w: Nt.Wd, h: Cell.of(t, d, xs, m, Nil{}, Nil{}, ks, w), ih: Stay(xs, m, n, ks)) -> Sees.at(Sp.Tree.cell{t, d, xs}, n, Nil{}, Nil{}, ks, Sp.At.word{w}):
  (+same, +bot) = st
  (+a, (+o, (e, (size, (some, wh))))) = h
  cell.out(t, d, xs, n, Nil{}, Nil{}, ks, a, o, w, e, stay.in(t, xs, m, n, ks, a, same, bot, size, some, wh, ih))

# LEMMA: shown cells hold what they held, when their words stay
def stay(x: Sp.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +ks: Spots(), +st: Stays(ks, m, n), p: Sp.At, sm: Kp.Same(x, m, n, p), h: Sees.at(x, m, Nil{}, Nil{}, ks, p)) -> Sees.at(x, n, Nil{}, Nil{}, ks, p):
  match x p sm h:
    case Sp.Tree.leaf{_} Sp.At.word{_} _ g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} _ g:
      stay.cell(t, d, xs, m, n, ks, st, w, cell.inv(t, d, xs, m, Nil{}, Nil{}, ks, w, g), +a => s0 => h0 => stay(xs, m, n, ks, st, Sp.At.list{a}, s0, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _ _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} +s0 Tuple{g, gs}:
      +k = Sp.Tree.count(xs)
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), Kp.words.first(1n+k, m, n, a, K.le.of_zero(k), s0)) : Sees.at(z, n, Nil{}, Nil{}, ks, Sp.At.word{_}); stay(z, m, n, ks, st, Sp.At.word{Nt.Mem.get(m, a)}, Unit{}, g)),
        stay(xs, m, n, ks, st, Sp.At.list{1n+a}, Kp.words.rest(k, m, n, a, s0), gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} _ g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} _ g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} _ g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} _ g:
      match g:

def closed.stay(vs: Spots(), +ks: Spots(), +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +st: Stays(ks, m, n), sv: Hp.Spots.same(vs, m, n), h: Closed(vs, ks, m)) -> Closed(vs, ks, n):
  match vs sv h:
    case Nil{} _ _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, rest} Tuple{s0, s1} Tuple{Tuple{+xs, Tuple{+e, Tuple{b, g}}}, t}:
      ((xs, (e, (b, stay(xs, m, n, ks, st, Sp.At.list{a}, (%Equal.sym(Nat, Sp.Tree.count(xs), k, e) : {Hp.Mem.words(_, n, a) == Hp.Mem.words(_, m, a) : List<&2, Nt.Wd>}; s0), g)))), closed.stay(rest, ks, m, n, st, s1, t))

# The cells that move, and the others
# -----------------------------------

def Turns(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ns: Spots(), +ps: Spots(), +ks: Spots()) -> Type:
  @+a: Nat -> Sees.list(xs, m, Nil{}, Kp.app(ns, ps), ks, a) -> Sees.list(xs, m, ns, ps, ks, a)

def turn.old(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ns: Spots(), +ps: Spots(), +ks: Spots(), +lo: Nat, +b: Nat, +hi: Nat, +fit: Sp.Spots.fit(ns, b, hi), +shut: Yo.Shut(ps, lo, b), +a: Nat, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  has: Sp.Alt(Sp.Spots.has(ns, a, Sp.Tree.count(xs)), Sp.Spots.has(ps, a, Sp.Tree.count(xs))), kids: Sees.list(xs, m, Nil{}, Sp.Spots.gen(Kp.app(ns, ps), a), ks, a), ih: Turns(xs, m, ns, ps, ks)) -> Where(t, xs, m, ns, ps, ks, a):
  match has:
    case Inl{+g}:
      Inl{(g, ih(a, (%Yo.gen.over(ns, ps, lo, b, b, hi, a, fit, shut, Wr.has.start(ns, b, hi, a, Sp.Tree.count(xs), fit, g)) : Sees.list(xs, m, Nil{}, _, ks, a); kids)))}
    case Inr{+g}:
      Inr{Inl{(g, (%Yo.gen.under(ns, ps, b, hi, a, fit, Yo.shut.below(ps, lo, b, a, Sp.Tree.count(xs), some, shut, g)) : Sees.list(xs, m, Nil{}, _, ks, a); kids))}}

def turn.where(+t: Nt.Cell, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ns: Spots(), +ps: Spots(), +ks: Spots(), +lo: Nat, +b: Nat, +hi: Nat, +fit: Sp.Spots.fit(ns, b, hi), +shut: Yo.Shut(ps, lo, b), +a: Nat, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  wh: Where(t, xs, m, Nil{}, Kp.app(ns, ps), ks, a), ih: Turns(xs, m, ns, ps, ks)) -> Where(t, xs, m, ns, ps, ks, a):
  match wh:
    case Inl{(f, _)}:
      match f:
    case Inr{Inl{(has, kids)}}:
      turn.old(t, xs, m, ns, ps, ks, lo, b, hi, fit, shut, a, some, Yo.has.either(ns, ps, a, Sp.Tree.count(xs), has), kids, ih)
    case Inr{Inr{f}}:
      Inr{Inr{f}}

def turn.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +ns: Spots(), +ps: Spots(), +ks: Spots(), +lo: Nat, +b: Nat, +hi: Nat, +fit: Sp.Spots.fit(ns, b, hi), +shut: Yo.Shut(ps, lo, b), +w: Nt.Wd,
  h: Cell.of(t, d, xs, m, Nil{}, Kp.app(ns, ps), ks, w), ih: Turns(xs, m, ns, ps, ks)) -> Sees.at(Sp.Tree.cell{t, d, xs}, m, ns, ps, ks, Sp.At.word{w}):
  (+a, (+o, (e, (size, (+some, wh))))) = h
  cell.out(t, d, xs, m, ns, ps, ks, a, o, w, e, (size, (some, turn.where(t, xs, m, ns, ps, ks, lo, b, hi, fit, shut, a, some, wh, ih))))

# LEMMA: ns are the cells that move, and ps those of the lane that do not. None of these, and no shown cell, points to one of ns (as gc_young.bend: turn)
def turn(x: Sp.Tree, +m: List<&2, Nt.Wd>, +ns: Spots(), +ps: Spots(), +ks: Spots(), +lo: Nat, +b: Nat, +hi: Nat, +fit: Sp.Spots.fit(ns, b, hi), +shut: Yo.Shut(ps, lo, b), p: Sp.At, h: Sees.at(x, m, Nil{}, Kp.app(ns, ps), ks, p)) -> Sees.at(x, m, ns, ps, ks, p):
  match x p h:
    case Sp.Tree.leaf{_} Sp.At.word{_} g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} g:
      turn.cell(t, d, xs, m, ns, ps, ks, lo, b, hi, fit, shut, w, cell.inv(t, d, xs, m, Nil{}, Kp.app(ns, ps), ks, w, g), +a => h0 => turn(xs, m, ns, ps, ks, lo, b, hi, fit, shut, Sp.At.list{a}, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{g, gs}:
      (turn(z, m, ns, ps, ks, lo, b, hi, fit, shut, Sp.At.word{Nt.Mem.get(m, a)}, g), turn(xs, m, ns, ps, ks, lo, b, hi, fit, shut, Sp.At.list{1n+a}, gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} g:
      match g:
