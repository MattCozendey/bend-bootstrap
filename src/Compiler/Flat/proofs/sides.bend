# flat: the blocks of a def are good
# ==================================

import Base
import ../../../Book/impl.bend as Bk
import ../../shared/wasm/kit.bend as K
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Fa
import ./plain.bend as Pl
import ./good.bend as G
import ./calm.bend as C

def Sigs() -> Data:
  Nm.Trie<Nv.Sig>

def Infos() -> Data:
  Nm.Trie<Fc.Info>

# Lists
# -----

def goods.rev(bs: List<&2, Fl.Block>, +next: List<&2, Fl.Block>, +sg: Sigs(), +ns: Infos(), h: G.Goods(bs, sg, ns), g: G.Goods(next, sg, ns)) -> G.Goods(Fa.Blocks.rev(bs, next), sg, ns):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (i, j) = h
      goods.rev(rest, Con{Fl.Block{f, w, n, c}, next}, sg, ns, j, (i, g))

def goods.app(bs: List<&2, Fl.Block>, +next: List<&2, Fl.Block>, +sg: Sigs(), +ns: Infos(), h: G.Goods(bs, sg, ns), g: G.Goods(next, sg, ns)) -> G.Goods(List.append(&2, Fl.Block, bs, next), sg, ns):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{+f, +w, +n, +c}, +rest}:
      (i, j) = h
      (i, goods.app(rest, next, sg, ns, j, g))

# the blocks of a code, of which the first one takes few values
def blocks.good(r: Fa.Flat, -f: Nt.Fn, +n: Nat, +then: List<&2, Fl.Block>, +sg: Sigs(), +ns: Infos(), h: G.Nice(r, sg, ns), g: G.Goods(then, sg, ns), k: G.Ok(Nat.is_le(n, 23n))) -> G.Goods(Fa.Flat.blocks(r, f, n, then), sg, ns):
  match r:
    case Fa.Flat{_, +bs, _}:
      (i, j) = h
      ((k, i), goods.app(then, Fa.Blocks.rev(bs, Nil{}), sg, ns, g, goods.rev(bs, Nil{}, sg, ns, j, {==})))

def levels.fit(n: Nat, -i: Nat) -> G.Ok(Fl.Atoms.fit(Fa.Atoms.levels(n, i))):
  match n:
    case 0n:
      {==}
    case 1n+p:
      levels.fit(p, 1n+i)

def levels.length(n: Nat, -i: Nat) -> {List.length(&2, Fl.Atom, Fa.Atoms.levels(n, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Fl.Atom, Fa.Atoms.levels(p, 1n+i)), p, levels.length(p, 1n+i))

def app.fit(as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Atom>, h: G.Ok(Fl.Atoms.fit(as)), g: G.Ok(Fl.Atoms.fit(bs))) -> G.Ok(Fl.Atoms.fit(List.append(&2, Fl.Atom, as, bs))):
  match as:
    case Nil{}:
      g
    case Con{+a, +rest}:
      +i = h
      K.and.i(Fl.Atom.fits(a), Fl.Atoms.fit(List.append(&2, Fl.Atom, rest, bs)), K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), i), app.fit(rest, bs, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), i), g))

def app.length(as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Atom>) -> {List.length(&2, Fl.Atom, List.append(&2, Fl.Atom, as, bs)) == Nat.add(List.length(&2, Fl.Atom, as), List.length(&2, Fl.Atom, bs)) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Fl.Atom, List.append(&2, Fl.Atom, rest, bs)), Nat.add(List.length(&2, Fl.Atom, rest), List.length(&2, Fl.Atom, bs)), app.length(rest, bs))

def zip.fit(ds: List<&2, Bool>, xs: List<&2, Fl.Atom>, h: G.Ok(Fl.Atoms.fit(xs))) -> G.Ok(Fl.Atoms.fit(Fa.Args.zip(ds, xs))):
  match ds xs:
    case Con{_, +ds2} Con{+x, +xs2}:
      +i = h
      K.and.i(Fl.Atom.fits(x), Fl.Atoms.fit(Fa.Args.zip(ds2, xs2)), K.and.l(Fl.Atom.fits(x), Fl.Atoms.fit(xs2), i), zip.fit(ds2, xs2, K.and.r(Fl.Atom.fits(x), Fl.Atoms.fit(xs2), i)))
    case Con{_, _} Nil{}:
      {==}
    case Nil{} _:
      {==}

# the first 1 + i arguments: they fit, and how many they are
def atoms.fit(+i: Nat) -> G.Ok(Fl.Atoms.fit(Fa.Vals.atoms(i))):
  app.fit(Fa.Atoms.levels(i, 1n), [Fl.Atom.loc{0n}], levels.fit(i, 1n), {==})

def atoms.length(+i: Nat) -> {List.length(&2, Fl.Atom, Fa.Vals.atoms(i)) == 1n+i : Nat}:
  +n = List.length(&2, Fl.Atom, Fa.Atoms.levels(i, 1n))
  Equal.trans(Nat, List.length(&2, Fl.Atom, Fa.Vals.atoms(i)), Nat.add(n, 1n), 1n+i, app.length(Fa.Atoms.levels(i, 1n), [Fl.Atom.loc{0n}]),
    %Equal.sym(Nat, n, i, levels.length(i, 1n)) : {Nat.add(_, 1n) == 1n+i : Nat}
    Equal.trans(Nat, Nat.add(i, 1n), 1n+Nat.add(i, 0n), 1n+i, K.add.succ(i, 0n), Equal.cong(Nat, Nat, m => 1n+m, Nat.add(i, 0n), i, K.add.zero(i))))
