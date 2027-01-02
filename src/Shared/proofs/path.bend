# A tree by the path to a place
# =============================
#
# Many tables of the program are a binary tree with an optional value in each node, where the key says at each node to end
# there or to go on to one of its two sides. Such a key is a path. The laws of a table (a value that was set is found; the
# others stay; the last of two sets counts; sets of two places commute) are laws of paths, and each is one induction. A
# table gets them by two facts: its get and set are those of Tree at the path of the key (a view), and two keys of one path
# are equal. For numbers that end at 0 and go on by the bits of k - 1, the path is Path.of.

import Base
import ./split.bend as By
import ./kit.bend as K
import ./num.bend as N
import ./numop.bend as Q

# Paths
# -----

# Cut: the walk ends before the place, so nothing is set
type Path is Data:
  End{}
  Cut{}
  Go{b: Bool, p: Path}

def Bool.same(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} b:
      b
    case False{} b:
      Bool.not(b)

def same(p: Path, q: Path) -> Bool:
  match p q:
    case End{} End{}:
      True{}
    case Go{a, p} Go{b, q}:
      Bool.and(Bool.same(a, b), same(p, q))
    case _ _:
      False{}

def whole(p: Path) -> Bool:
  match p:
    case End{}:
      True{}
    case Cut{}:
      False{}
    case Go{_, p}:
      whole(p)

def same.refl(p: Path, h: K.Yes(whole(p))) -> K.Yes(same(p, p)):
  match p:
    case End{}:
      {==}
    case Cut{}:
      h
    case Go{True{}, p}:
      same.refl(p, h)
    case Go{False{}, p}:
      same.refl(p, h)

def same.eq(p: Path, q: Path, h: K.Yes(same(p, q))) -> {p == q : Path}:
  match p q:
    case End{} End{}:
      {==}
    case Go{True{}, +p} Go{True{}, +q}:
      Equal.cong(Path, Path, r => Go{True{}, r}, p, q, same.eq(p, q, h))
    case Go{False{}, +p} Go{False{}, +q}:
      Equal.cong(Path, Path, r => Go{False{}, r}, p, q, same.eq(p, q, h))
    case Go{True{}, +p} Go{False{}, +q}:
      K.ff({Go{True{}, p} == Go{False{}, q} : Path}, h)
    case Go{False{}, +p} Go{True{}, +q}:
      K.ff({Go{False{}, p} == Go{True{}, q} : Path}, h)
    case End{} Cut{}:
      K.ff({End{} == Cut{} : Path}, h)
    case End{} Go{+b, +q}:
      K.ff({End{} == Go{b, q} : Path}, h)
    case Cut{} +q:
      K.ff({Cut{} == q : Path}, h)
    case Go{+b, +p} End{}:
      K.ff({Go{b, p} == End{} : Path}, h)
    case Go{+b, +p} Cut{}:
      K.ff({Go{b, p} == Cut{} : Path}, h)

# Trees
# -----

type Tree<-V: Data> is Data:
  Tip{}
  Bin{v: Maybe<&2, V>, l: Tree<V>, r: Tree<V>}

def val(-V: Data, t: Tree<V>) -> Maybe<&2, V>:
  match t:
    case Tip{}:
      None{}
    case Bin{v, _, _}:
      v

def side(-V: Data, b: Bool, t: Tree<V>) -> Tree<V>:
  match b t:
    case _ Tip{}:
      Tip{}
    case False{} Bin{_, l, _}:
      l
    case True{} Bin{_, _, r}:
      r

def get(-V: Data, p: Path, t: Tree<V>) -> Maybe<&2, V>:
  match p:
    case End{}:
      val(V, t)
    case Cut{}:
      None{}
    case Go{b, p}:
      get(V, p, side(V, b, t))

def set(-V: Data, p: Path, +t: Tree<V>, x: Maybe<&2, V>) -> Tree<V>:
  match p:
    case Cut{}:
      t
    case End{}:
      Bin{x, side(V, False{}, t), side(V, True{}, t)}
    case Go{False{}, p}:
      Bin{val(V, t), set(V, p, side(V, False{}, t), x), side(V, True{}, t)}
    case Go{True{}, p}:
      Bin{val(V, t), side(V, False{}, t), set(V, p, side(V, True{}, t), x)}

def get.tip(-V: Data, p: Path) -> {get(V, p, Tip{}) == None{} : Maybe<&2, V>}:
  match p:
    case End{}: {==}
    case Cut{}: {==}
    case Go{True{}, p}: get.tip(V, p)
    case Go{False{}, p}: get.tip(V, p)

# what is at q after the set of p
def get.set(-V: Data, p: Path, q: Path, +t: Tree<V>, +x: Maybe<&2, V>)
  -> {get(V, q, set(V, p, t, x)) == Bool.pick(Maybe<&2, V>, same(p, q), x, get(V, q, t)) : Maybe<&2, V>}:
  match p q:
    case Cut{} _: {==}
    case End{} End{}: {==}
    case End{} Cut{}: {==}
    case End{} Go{True{}, _}: {==}
    case End{} Go{False{}, _}: {==}
    case Go{True{}, _} End{}: {==}
    case Go{False{}, _} End{}: {==}
    case Go{True{}, _} Cut{}: {==}
    case Go{False{}, _} Cut{}: {==}
    case Go{True{}, _} Go{False{}, _}: {==}
    case Go{False{}, _} Go{True{}, _}: {==}
    case Go{True{}, p} Go{True{}, q}: get.set(V, p, q, side(V, True{}, t), x)
    case Go{False{}, p} Go{False{}, q}: get.set(V, p, q, side(V, False{}, t), x)

def set.set(-V: Data, p: Path, +t: Tree<V>, +x: Maybe<&2, V>, +y: Maybe<&2, V>) -> {set(V, p, set(V, p, t, x), y) == set(V, p, t, y) : Tree<V>}:
  match p:
    case End{}: {==}
    case Cut{}: {==}
    case Go{True{}, +p}:
      %set.set(V, p, side(V, True{}, t), x, y) : {Bin{val(V, t), side(V, False{}, t), set(V, p, set(V, p, side(V, True{}, t), x), y)} == Bin{val(V, t), side(V, False{}, t), _} : Tree<V>}
      {==}
    case Go{False{}, +p}:
      %set.set(V, p, side(V, False{}, t), x, y) : {Bin{val(V, t), set(V, p, set(V, p, side(V, False{}, t), x), y), side(V, True{}, t)} == Bin{val(V, t), _, side(V, True{}, t)} : Tree<V>}
      {==}

def set.comm(-V: Data, p: Path, q: Path, +t: Tree<V>, +x: Maybe<&2, V>, +y: Maybe<&2, V>, h: K.No(same(p, q)))
  -> {set(V, q, set(V, p, t, x), y) == set(V, p, set(V, q, t, y), x) : Tree<V>}:
  match p q:
    case Cut{} _: {==}
    case End{} End{}: K.ft({Bin{y, side(V, False{}, t), side(V, True{}, t)} == Bin{x, side(V, False{}, t), side(V, True{}, t)} : Tree<V>}, h)
    case End{} Cut{}: {==}
    case End{} Go{True{}, _}: {==}
    case End{} Go{False{}, _}: {==}
    case Go{True{}, _} End{}: {==}
    case Go{False{}, _} End{}: {==}
    case Go{True{}, _} Cut{}: {==}
    case Go{False{}, _} Cut{}: {==}
    case Go{True{}, _} Go{False{}, _}: {==}
    case Go{False{}, _} Go{True{}, _}: {==}
    case Go{True{}, +p} Go{True{}, +q}:
      %set.comm(V, p, q, side(V, True{}, t), x, y, h) : {Bin{val(V, t), side(V, False{}, t), set(V, q, set(V, p, side(V, True{}, t), x), y)} == Bin{val(V, t), side(V, False{}, t), _} : Tree<V>}
      {==}
    case Go{False{}, +p} Go{False{}, +q}:
      %set.comm(V, p, q, side(V, False{}, t), x, y, h) : {Bin{val(V, t), set(V, q, set(V, p, side(V, False{}, t), x), y), side(V, True{}, t)} == Bin{val(V, t), _, side(V, True{}, t)} : Tree<V>}
      {==}

# The path of a number: 0 is at the top, and the bits of n - 1 say where n is
# --------------------------------------------------------------------------

# d: how many nodes the walk may see
def Path.of(d: Nat, n: Nat) -> Path:
  match d n:
    case 0n _:
      Cut{}
    case 1n+_ 0n:
      End{}
    case 1n+d 1n++m:
      Go{Q.odd(m), Path.of(d, Q.half(m))}

def Path.num(p: Path) -> Nat:
  match p:
    case Go{b, p}:
      1n+Q.bit(b, Path.num(p))
    case _:
      0n

# a number of w bits has a path of at most w steps
def whole.of(w: Nat, n: Nat, +h: K.Yes(N.fits(w, n))) -> K.Yes(whole(Path.of(1n+w, n))):
  match w n:
    case _ 0n:
      {==}
    case 0n 1n+_:
      K.ff(K.Yes(False{}), h)
    case 1n++w 1n++m:
      whole.of(w, Q.half(m), Q.fits.half(m, w, N.fits.pred(1n+w, m, h)))

def num.of(d: Nat, n: Nat, h: K.Yes(whole(Path.of(d, n)))) -> {Path.num(Path.of(d, n)) == n : Nat}:
  match d n:
    case 0n +n:
      K.ff({0n == n : Nat}, h)
    case 1n+_ 0n:
      {==}
    case 1n++d 1n++m:
      %Equal.sym(Nat, Path.num(Path.of(d, Q.half(m))), Q.half(m), num.of(d, Q.half(m), h)) : {1n+Q.bit(Q.odd(m), _) == 1n+m : Nat}
      %Q.halves(m) : {1n+Q.bit(Q.odd(m), Q.half(m)) == 1n+_ : Nat}
      {==}

def same.of(+w: Nat, +m: Nat, +n: Nat, +hm: K.Yes(N.fits(w, m)), +hn: K.Yes(N.fits(w, n)))
  -> {same(Path.of(1n+w, m), Path.of(1n+w, n)) == Nat.is_eq(m, n) : Bool}:
  +t1 = Path.of(1n+w, m)
  By.bool.of(same(t1, Path.of(1n+w, n)), c => {c == Nat.is_eq(m, n) : Bool},
    s => (%{(%num.of(1n+w, m, whole.of(w, m, hm)) : {_ == n : Nat}; %num.of(1n+w, n, whole.of(w, n, hn)) : {Path.num(t1) == _ : Nat}; %same.eq(t1, Path.of(1n+w, n), s) : {Path.num(t1) == Path.num(_) : Nat}; {==}) : {m == n : Nat}} : {True{} == Nat.is_eq(m, _) : Bool}; Equal.sym(Bool, Nat.is_eq(m, m), True{}, K.eq.refl(m))),
    s => By.bool.of(Nat.is_eq(m, n), c => {False{} == c : Bool},
      e => (%s : {_ == True{} : Bool}; (%K.eq.nat(m, n, e) : K.Yes(same(t1, Path.of(1n+w, _))); same.refl(t1, whole.of(w, m, hm)))),
      _ => {==}))
