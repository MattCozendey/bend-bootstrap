# Drive: the index of an environment
# ==================================
#
# In a long run Drive.fast has the environment as an index of its levels. The index gives
# what the list of the symbols gives.

import Base
import ../../Code/impl.bend as Cd
import ../impl.bend as Dr
import ./rel.bend as R
import ./tab_kit.bend as K
import ./code_kit.bend as Ki

# Numbers
# -------

def le.no(m: Nat, i: Nat, h: {Nat.is_le(m, i) == False{} : Bool}) -> R.True(Nat.is_lt(i, m)):
  match m i:
    case 0n 0n:
      K.ft(R.True(Nat.is_lt(0n, 0n)), h)
    case 0n 1n+i1:
      K.ft(R.True(Nat.is_lt(1n+i1, 0n)), h)
    case 1n+_ 0n:
      {==}
    case 1n+m1 1n+i1:
      le.no(m1, i1, h)

def lt.zero(-G: Type, i: Nat, h: R.True(Nat.is_lt(i, 0n))) -> G:
  match i:
    case 0n:
      K.ff(G, h)
    case 1n+_:
      K.ff(G, h)

# i is l when it is from l on and before the next number
def le.only(l: Nat, i: Nat, a: R.True(Nat.is_le(l, i)), b: R.True(Nat.is_lt(i, 1n+l))) -> {l == i : Nat}:
  match l i:
    case 0n 0n:
      {==}
    case 0n 1n+i1:
      lt.zero({0n == 1n+i1 : Nat}, i1, b)
    case 1n+l1 0n:
      K.ff({1n+l1 == 0n : Nat}, a)
    case 1n+l1 1n+i1:
      %le.only(l1, i1, a, b) : {1n+l1 == 1n+_ : Nat}
      {==}

def lt.s(l: Nat, n: Nat, h: R.True(Nat.is_lt(l, n))) -> R.True(Nat.is_lt(l, 1n+n)):
  match l n:
    case 0n _:
      {==}
    case 1n+l1 0n:
      K.ff(R.True(Nat.is_lt(1n+l1, 1n)), h)
    case 1n+l1 1n+n1:
      lt.s(l1, n1, h)

def lt.next(n: Nat) -> R.True(Nat.is_lt(n, 1n+n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.next(p)

# Lists of symbols
# ----------------

def Len(ss: List<&2, Dr.Sym>) -> Nat:
  List.length(&2, Dr.Sym, ss)

# the symbols of E from the level l on
def From(l: Nat, E: List<&2, Dr.Sym>) -> List<&2, Dr.Sym>:
  match l E:
    case 1n+p Con{_, rest}:
      From(p, rest)
    case _ E0:
      E0

def from.at(l: Nat, E: List<&2, Dr.Sym>, h: R.True(Nat.is_lt(l, Len(E)))) -> {From(l, E) == Con{Dr.Syms.at(E, l), From(1n+l, E)} : List<&2, Dr.Sym>}:
  match l E:
    case 0n Nil{}:
      K.ff({Nil{} == Con{Dr.Syms.at(Nil{}, 0n), Nil{}} : List<&2, Dr.Sym>}, h)
    case 0n Con{_, _}:
      {==}
    case 1n+p Nil{}:
      K.ff({Nil{} == Con{Dr.Syms.at(Nil{}, 1n+p), Nil{}} : List<&2, Dr.Sym>}, h)
    case 1n+p Con{_, rest}:
      from.at(p, rest, h)

def from.end(E: List<&2, Dr.Sym>) -> {From(Len(E), E) == Nil{} : List<&2, Dr.Sym>}:
  match E:
    case Nil{}:
      {==}
    case Con{_, rest}:
      from.end(rest)

def at.end(E: List<&2, Dr.Sym>, i: Nat, h: {Nat.is_lt(i, Len(E)) == False{} : Bool}) -> {Dr.Sym.nil() == Dr.Syms.at(E, i) : Dr.Sym}:
  match E i:
    case Nil{} _:
      {==}
    case Con{s, rest} 0n:
      K.ft({Dr.Sym.nil() == s : Dr.Sym}, h)
    case Con{_, rest} 1n+p:
      at.end(rest, p, h)

def snoc.length(E: List<&2, Dr.Sym>, -s: Dr.Sym) -> {Len(Dr.Syms.snoc(E, s)) == 1n+Len(E) : Nat}:
  match E:
    case Nil{}:
      {==}
    case Con{_, rest}:
      %Equal.sym(Nat, Len(Dr.Syms.snoc(rest, s)), 1n+Len(rest), snoc.length(rest, s)) : {1n+_ == 2n+Len(rest) : Nat}
      {==}

def snoc.at(E: List<&2, Dr.Sym>, l: Nat, -s: Dr.Sym, h: R.True(Nat.is_lt(l, Len(E)))) -> {Dr.Syms.at(Dr.Syms.snoc(E, s), l) == Dr.Syms.at(E, l) : Dr.Sym}:
  match E l:
    case Nil{} +l0:
      lt.zero({Dr.Syms.at([s], l0) == Dr.Sym.nil() : Dr.Sym}, l0, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      snoc.at(rest, p, s, h)

def snoc.last(E: List<&2, Dr.Sym>, -s: Dr.Sym) -> {Dr.Syms.at(Dr.Syms.snoc(E, s), Len(E)) == s : Dr.Sym}:
  match E:
    case Nil{}:
      {==}
    case Con{_, rest}:
      snoc.last(rest, s)

def append.snoc(E: List<&2, Dr.Sym>, +s: Dr.Sym, +ss: List<&2, Dr.Sym>) -> {Dr.Syms.append(Dr.Syms.snoc(E, s), ss) == Dr.Syms.append(E, Con{s, ss}) : List<&2, Dr.Sym>}:
  match E:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(List<&2, Dr.Sym>, Dr.Syms.append(Dr.Syms.snoc(rest, s), ss), Dr.Syms.append(rest, Con{s, ss}), append.snoc(rest, s, ss)) : {Con{x, _} == Con{x, Dr.Syms.append(rest, Con{s, ss})} : List<&2, Dr.Sym>}
      {==}

def append.nil(E: List<&2, Dr.Sym>) -> {Dr.Syms.append(E, Nil{}) == E : List<&2, Dr.Sym>}:
  match E:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(List<&2, Dr.Sym>, Dr.Syms.append(rest, Nil{}), rest, append.nil(rest)) : {Con{x, _} == Con{x, rest} : List<&2, Dr.Sym>}
      {==}

# The index
# ---------

# t has the symbols of E from the level lo on, up to hi
def Tree.has(t: Dr.Tree, +lo: Nat, hi: Nat, -E: List<&2, Dr.Sym>) -> Data:
  match t:
    case Dr.Tree.leaf{s}:
      R.P3({hi == 1n+lo : Nat}, R.True(Nat.is_lt(lo, Len(E))), {Dr.Syms.at(E, lo) == s : Dr.Sym})
    case Dr.Tree.node{+m, l, r}:
      R.P2(Tree.has(l, lo, m, E), Tree.has(r, m, hi, E))

# ps has those before the level hi
def Parts.has(ps: List<&2, Dr.Part>, hi: Nat, -E: List<&2, Dr.Sym>) -> Data:
  match ps:
    case Nil{}:
      {hi == 0n : Nat}
    case Con{Dr.Part{_, +b, t}, rest}:
      R.P2(Tree.has(t, b, hi, E), Parts.has(rest, b, E))

# the index e has the symbols E
def Env.has(e: Dr.Env, -E: List<&2, Dr.Sym>) -> Data:
  match e:
    case Dr.Env{+n, ps}:
      R.P2({n == Len(E) : Nat}, Parts.has(ps, n, E))

# Reading
# -------

def pick.is(~A: Data, z: Bool, -x: A, -y: A, -v: A, a: @e: {z == True{} : Bool} -> {x == v : A}, b: @e: {z == False{} : Bool} -> {y == v : A}) -> {Dr.Bit.pick(~A, z, u => x, u => y) == v : A}:
  match z:
    case True{}:
      a({==})
    case False{}:
      b({==})

def tree.at(t: Dr.Tree, +lo: Nat, +hi: Nat, -E: List<&2, Dr.Sym>, +i: Nat, h: Tree.has(t, lo, hi, E), +a: R.True(Nat.is_le(lo, i)), +b: R.True(Nat.is_lt(i, hi))) -> {Dr.Tree.at(t, i) == Dr.Syms.at(E, i) : Dr.Sym}:
  match t:
    case Dr.Tree.leaf{s}:
      Ki.p3.use({hi == 1n+lo : Nat}, R.True(Nat.is_lt(lo, Len(E))), {Dr.Syms.at(E, lo) == s : Dr.Sym}, {s == Dr.Syms.at(E, i) : Dr.Sym}, h, e => _ => g =>
        (%le.only(lo, i, a, (%e : R.True(Nat.is_lt(i, _)); b)) : {s == Dr.Syms.at(E, _) : Dr.Sym}; Equal.sym(Dr.Sym, Dr.Syms.at(E, lo), s, g)))
    case Dr.Tree.node{+m, +l, +r}:
      Ki.p2.use(Tree.has(l, lo, m, E), Tree.has(r, m, hi, E), {Dr.Tree.at(Dr.Tree.node{m, l, r}, i) == Dr.Syms.at(E, i) : Dr.Sym}, h, g => k =>
        pick.is(~Dr.Sym, Nat.is_le(m, i), Dr.Tree.at(r, i), Dr.Tree.at(l, i), Dr.Syms.at(E, i),
          e => tree.at(r, m, hi, E, i, k, e, b),
          e => tree.at(l, lo, m, E, i, g, a, le.no(m, i, e))))

def parts.at(ps: List<&2, Dr.Part>, +hi: Nat, -E: List<&2, Dr.Sym>, +i: Nat, h: Parts.has(ps, hi, E), +b: R.True(Nat.is_lt(i, hi))) -> {Dr.Parts.at(ps, i) == Dr.Syms.at(E, i) : Dr.Sym}:
  match ps:
    case Nil{}:
      lt.zero({Dr.Sym.nil() == Dr.Syms.at(E, i) : Dr.Sym}, i, (%h : R.True(Nat.is_lt(i, _)); b))
    case Con{Dr.Part{z, +lo, +t}, +rest}:
      Ki.p2.use(Tree.has(t, lo, hi, E), Parts.has(rest, lo, E), {Dr.Parts.at(Con{Dr.Part{z, lo, t}, rest}, i) == Dr.Syms.at(E, i) : Dr.Sym}, h, g => k =>
        pick.is(~Dr.Sym, Nat.is_le(lo, i), Dr.Tree.at(t, i), Dr.Parts.at(rest, i), Dr.Syms.at(E, i),
          e => tree.at(t, lo, hi, E, i, g, e, b),
          e => parts.at(rest, lo, E, i, k, le.no(lo, i, e))))

def env.at(e: Dr.Env, +E: List<&2, Dr.Sym>, +i: Nat, h: Env.has(e, E)) -> {Dr.Env.at(e, i) == Dr.Syms.at(E, i) : Dr.Sym}:
  match e:
    case Dr.Env{+n, +ps}:
      Ki.p2.use({n == Len(E) : Nat}, Parts.has(ps, n, E), {Dr.Env.at(Dr.Env{n, ps}, i) == Dr.Syms.at(E, i) : Dr.Sym}, h, q => g =>
        pick.is(~Dr.Sym, Nat.is_lt(i, n), Dr.Parts.at(ps, i), Dr.Sym.nil(), Dr.Syms.at(E, i),
          e => parts.at(ps, n, E, i, g, e),
          e => at.end(E, i, (%q : {Nat.is_lt(i, _) == False{} : Bool}; e))))

def env.sym(+e: Dr.Env, +E: List<&2, Dr.Sym>, a: Cd.Atom, h: Env.has(e, E)) -> {Dr.Env.sym(e, a) == Dr.Atom.sym(E, a) : Dr.Sym}:
  match a:
    case Cd.Atom.loc{+i}:
      env.at(e, E, i, h)
    case Cd.Atom.lab{_}:
      {==}
    case Cd.Atom.rfl{}:
      {==}
    case Cd.Atom.opq{}:
      {==}
    case Cd.Atom.nil{}:
      {==}
    case Cd.Atom.glo{_}:
      {==}
    case Cd.Atom.bad{}:
      {==}

# Adding
# ------

def tree.more(t: Dr.Tree, +lo: Nat, -hi: Nat, +E: List<&2, Dr.Sym>, -s: Dr.Sym, h: Tree.has(t, lo, hi, E)) -> Tree.has(t, lo, hi, Dr.Syms.snoc(E, s)):
  match t:
    case Dr.Tree.leaf{x}:
      Ki.p3.use({hi == 1n+lo : Nat}, R.True(Nat.is_lt(lo, Len(E))), {Dr.Syms.at(E, lo) == x : Dr.Sym}, Tree.has(Dr.Tree.leaf{x}, lo, hi, Dr.Syms.snoc(E, s)), h, e => l => g =>
        (e, ((%Equal.sym(Nat, Len(Dr.Syms.snoc(E, s)), 1n+Len(E), snoc.length(E, s)) : R.True(Nat.is_lt(lo, _)); lt.s(lo, Len(E), l)),
          (%Equal.sym(Dr.Sym, Dr.Syms.at(Dr.Syms.snoc(E, s), lo), Dr.Syms.at(E, lo), snoc.at(E, lo, s, l)) : {_ == x : Dr.Sym}; g))))
    case Dr.Tree.node{+m, l, r}:
      (a, b) = h
      (tree.more(l, lo, m, E, s, a), tree.more(r, m, hi, E, s, b))

def parts.more(ps: List<&2, Dr.Part>, -hi: Nat, +E: List<&2, Dr.Sym>, -s: Dr.Sym, h: Parts.has(ps, hi, E)) -> Parts.has(ps, hi, Dr.Syms.snoc(E, s)):
  match ps:
    case Nil{}:
      h
    case Con{Dr.Part{_, +b, t}, rest}:
      (a, c) = h
      (tree.more(t, b, hi, E, s, a), parts.more(rest, b, E, s, c))

def pick.parts(z: Bool, -a: List<&2, Dr.Part>, -b: List<&2, Dr.Part>, -hi: Nat, -E: List<&2, Dr.Sym>, x: Parts.has(a, hi, E), y: Parts.has(b, hi, E)) -> Parts.has(Dr.Bit.pick(~List<&2, Dr.Part>, z, u => a, u => b), hi, E):
  match z:
    case True{}:
      x
    case False{}:
      y

def parts.add(ps: List<&2, Dr.Part>, +z: Nat, +b: Nat, +t: Dr.Tree, -hi: Nat, -E: List<&2, Dr.Sym>, h: Parts.has(ps, b, E), +g: Tree.has(t, b, hi, E)) -> Parts.has(Dr.Parts.add(ps, z, b, t), hi, E):
  match ps:
    case Nil{}:
      (g, h)
    case Con{Dr.Part{+y, +a, +s}, +rest}:
      Ki.p2.use(Tree.has(s, a, b, E), Parts.has(rest, a, E), Parts.has(Dr.Parts.add(Con{Dr.Part{y, a, s}, rest}, z, b, t), hi, E), h, k => q =>
        pick.parts(Nat.is_eq(y, z), Dr.Parts.add(rest, Nat.add(y, z), a, Dr.Tree.node{b, s, t}), Con{Dr.Part{z, b, t}, Con{Dr.Part{y, a, s}, rest}}, hi, E,
          parts.add(rest, Nat.add(y, z), a, Dr.Tree.node{b, s, t}, hi, E, q, (k, g)),
          (g, (k, q))))

def env.add(e: Dr.Env, +E: List<&2, Dr.Sym>, +s: Dr.Sym, h: Env.has(e, E)) -> Env.has(Dr.Env.add(e, s), Dr.Syms.snoc(E, s)):
  match e:
    case Dr.Env{+n, +ps}:
      Ki.p2.use({n == Len(E) : Nat}, Parts.has(ps, n, E), Env.has(Dr.Env.add(Dr.Env{n, ps}, s), Dr.Syms.snoc(E, s)), h, q => g =>
        ((%Equal.sym(Nat, Len(Dr.Syms.snoc(E, s)), 1n+Len(E), snoc.length(E, s)) : {1n+n == _ : Nat}; (%q : {1n+n == 1n+_ : Nat}; {==})),
          parts.add(ps, 1n, n, Dr.Tree.leaf{s}, 1n+n, Dr.Syms.snoc(E, s), parts.more(ps, n, E, s, g),
            ({==}, ((%Equal.sym(Nat, Len(Dr.Syms.snoc(E, s)), 1n+Len(E), snoc.length(E, s)) : R.True(Nat.is_lt(n, _)); (%q : R.True(Nat.is_lt(n, 1n+_)); lt.next(n))),
              (%Equal.sym(Nat, n, Len(E), q) : {Dr.Syms.at(Dr.Syms.snoc(E, s), _) == s : Dr.Sym}; snoc.last(E, s)))))))

def env.adds(ss: List<&2, Dr.Sym>, +e: Dr.Env, +E: List<&2, Dr.Sym>, h: Env.has(e, E)) -> Env.has(Dr.Env.adds(ss, e), Dr.Syms.append(E, ss)):
  match ss:
    case Nil{}:
      %Equal.sym(List<&2, Dr.Sym>, Dr.Syms.append(E, Nil{}), E, append.nil(E)) : Env.has(e, _)
      h
    case Con{+s, +rest}:
      %append.snoc(E, s, rest) : Env.has(Dr.Env.adds(rest, Dr.Env.add(e, s)), _)
      env.adds(rest, Dr.Env.add(e, s), Dr.Syms.snoc(E, s), env.add(e, E, s, h))

# The list again
# --------------

def tree.syms(t: Dr.Tree, +lo: Nat, +hi: Nat, +E: List<&2, Dr.Sym>, h: Tree.has(t, lo, hi, E)) -> {Dr.Tree.syms(t, From(hi, E)) == From(lo, E) : List<&2, Dr.Sym>}:
  match t:
    case Dr.Tree.leaf{+s}:
      Ki.p3.use({hi == 1n+lo : Nat}, R.True(Nat.is_lt(lo, Len(E))), {Dr.Syms.at(E, lo) == s : Dr.Sym}, {Con{s, From(hi, E)} == From(lo, E) : List<&2, Dr.Sym>}, h, e => l => g =>
        (%Equal.sym(Nat, hi, 1n+lo, e) : {Con{s, From(_, E)} == From(lo, E) : List<&2, Dr.Sym>};
          (%g : {Con{_, From(1n+lo, E)} == From(lo, E) : List<&2, Dr.Sym>};
            Equal.sym(List<&2, Dr.Sym>, From(lo, E), Con{Dr.Syms.at(E, lo), From(1n+lo, E)}, from.at(lo, E, l)))))
    case Dr.Tree.node{+m, +l, +r}:
      (a, b) = h
      %Equal.sym(List<&2, Dr.Sym>, Dr.Tree.syms(r, From(hi, E)), From(m, E), tree.syms(r, m, hi, E, b)) : {Dr.Tree.syms(l, _) == From(lo, E) : List<&2, Dr.Sym>}
      tree.syms(l, lo, m, E, a)

def from.zero(E: List<&2, Dr.Sym>) -> {From(0n, E) == E : List<&2, Dr.Sym>}:
  match E:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def parts.syms(ps: List<&2, Dr.Part>, +hi: Nat, +E: List<&2, Dr.Sym>, h: Parts.has(ps, hi, E)) -> {Dr.Parts.syms(ps, From(hi, E)) == E : List<&2, Dr.Sym>}:
  match ps:
    case Nil{}:
      %Equal.sym(Nat, hi, 0n, h) : {From(_, E) == E : List<&2, Dr.Sym>}
      from.zero(E)
    case Con{Dr.Part{_, +b, +t}, +rest}:
      (a, c) = h
      %Equal.sym(List<&2, Dr.Sym>, Dr.Tree.syms(t, From(hi, E)), From(b, E), tree.syms(t, b, hi, E, a)) : {Dr.Parts.syms(rest, _) == E : List<&2, Dr.Sym>}
      parts.syms(rest, b, E, c)

def env.syms(e: Dr.Env, +E: List<&2, Dr.Sym>, h: Env.has(e, E)) -> {Dr.Env.syms(e) == E : List<&2, Dr.Sym>}:
  match e:
    case Dr.Env{+n, +ps}:
      Ki.p2.use({n == Len(E) : Nat}, Parts.has(ps, n, E), {Dr.Env.syms(Dr.Env{n, ps}) == E : List<&2, Dr.Sym>}, h, q => g =>
        (%from.end(E) : {Dr.Parts.syms(ps, _) == E : List<&2, Dr.Sym>}; (%q : {Dr.Parts.syms(ps, From(_, E)) == E : List<&2, Dr.Sym>}; parts.syms(ps, n, E, g))))

def env.none() -> Env.has(Dr.Env{0n, Nil{}}, Nil{}):
  ({==}, {==})
