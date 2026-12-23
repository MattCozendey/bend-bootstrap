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
  G.Sigs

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

# Values
# ------

# a cell holds the function and up to 15 of its arguments. (Case by case, see good.bend)
def held.way(n: Nat, h: G.Ok(Nat.is_le(n, 16n))) -> G.Ok(Fl.Held.fits(n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n+(+p):
      K.zero.succ(G.Ok(Fl.Held.fits(17n+p)), p, Equal.sym(Nat, 1n+p, 0n, K.le.zero(1n+p, h)))

def fun.way(-d: Bool, +n: Nat, h: G.Ok(Nat.is_le(n, 16n))) -> G.Ok(Fl.Way.fits(Fl.Way.fun{d}, n)):
  held.way(n, h)

# the last of the functions that the def k is: it calls k with its n arguments
def last.good(+k: List<&2, Word(8n)>, +i: Nat, +n: Nat, -sg: Sigs(), -ns: Infos(), +e: {1n+i == n : Nat}, l: G.Known(Nt.Fn.call(k), n, sg, ns)) -> G.Good(Fl.Code.jump{Nt.Fn.call(k), Fa.Vals.atoms(i)}, sg, ns):
  (atoms.fit(i),
    %Equal.sym(Nat, List.length(&2, Fl.Atom, Fa.Vals.atoms(i)), 1n+i, atoms.length(i)) : G.Known(Nt.Fn.call(k), _, sg, ns)
    %Equal.sym(Nat, 1n+i, n, e) : G.Known(Nt.Fn.call(k), _, sg, ns)
    l)

def add.one(i: Nat) -> {Nat.add(i, 1n) == 1n+i : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, m => 1n+m, Nat.add(p, 1n), 1n+p, add.one(p))

# 1 + i is no more than i, 1 and m
def one.more(+i: Nat, +m: Nat, +n: Nat, e: {Nat.add(i, 1n+m) == n : Nat}, few: G.Ok(Nat.is_le(n, 16n))) -> G.Ok(Nat.is_le(1n+i, 16n)):
  K.le.trans(1n+i, n, 16n, %e : G.Ok(Nat.is_le(1n+i, _)); %Equal.sym(Nat, Nat.add(i, 1n+m), 1n+Nat.add(i, m), K.add.succ(i, m)) : G.Ok(Nat.is_le(1n+i, _)); K.le.add(i, m), few)

def values.good(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, +sg: Sigs(), +ns: Infos(), +e: {Nat.add(i, List.length(&2, Bool, ds)) == List.length(&2, Bool, all) : Nat},
  +few: G.Ok(Nat.is_le(List.length(&2, Bool, all), 16n)), +f: G.Fun(k, sg), l: G.Known(Nt.Fn.call(k), List.length(&2, Bool, all), sg, ns)) -> G.Goods(Fa.Vals.blocks(ds, k, i, all), sg, ns):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, Nil{}}:
      +n = List.length(&2, Bool, all)
      ((fun.way(d, 1n+i, one.more(i, 0n, n, e, few)), last.good(k, i, n, sg, ns, Equal.trans(Nat, 1n+i, Nat.add(i, 1n), n, Equal.sym(Nat, Nat.add(i, 1n), 1n+i, add.one(i)), e), l)), {==})
    case Con{+d, Con{+d2, +rest}}:
      +m = List.length(&2, Bool, rest)
      +n = List.length(&2, Bool, all)
      ((fun.way(d, 1n+i, one.more(i, 1n+m, n, e, few)), G.tree.good(k, Fa.Args.zip(all, Fa.Vals.atoms(i)), 1n+i, sg, ns, zip.fit(all, Fa.Vals.atoms(i), atoms.fit(i)), f)),
        values.good(Con{d2, rest}, k, 1n+i, all, sg, ns, Equal.trans(Nat, 1n+Nat.add(i, 1n+m), Nat.add(i, 2n+m), n, Equal.sym(Nat, Nat.add(i, 2n+m), 1n+Nat.add(i, 1n+m), K.add.succ(i, 1n+m)), e), few, f, l))

# Codes
# -----

def One(b: Fl.Block, +sg: Sigs(), +ns: Infos()) -> Data:
  match b:
    case Fl.Block{_, w, n, c}:
      K.P2(G.Ok(Fl.Way.fits(w, n)), G.Good(c, sg, ns))

# the function that captured the list of the first arguments of k
def pap.good(+k: List<&2, Word(8n)>, +d: Bool, sg: Sigs(), -ns: Infos()) -> One(Fa.Block.pap(k, d), sg, ns):
  match sg:
    case G.Sigs{+any, +g}:
      ({==}, ({==}, G.list.good([Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(d)}}, Fl.Atom.loc{0n}], 2n, p => n => Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{1n}, Fl.Atom.imm{Fl.Val.nil{}}, p]}, G.Sigs{any, g}, ns, {==},
        +p => +m => h => (K.and.i(Fl.Atom.fits(p), True{}, h, {==}), G.or.r(any, True{}, {==})))))

def tree.good(+k: List<&2, Word(8n)>, +sg: Sigs(), +ns: Infos(), +f: G.Fun(k, sg)) ->
  G.Goods([Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}], sg, ns):
  (pap.good(k, False{}, sg, ns), (pap.good(k, True{}, sg, ns), (({==}, ({==}, G.known.tree(k, sg, ns, f))), {==})))

# what the signature of the def d says
def Self(d: Cd.Def, sg: Sigs()) -> Data:
  match d:
    case Cd.Def.fun{k, _, _}:
      G.Fun(k, sg)
    case Cd.Def.run{_, _}:
      G.Ok(True{})

# the values of the def d jump to its calls, when it has some
def Last(s: Nt.Side, ds: List<&2, Bool>, d: Cd.Def, sg: Sigs(), ns: Infos()) -> Data:
  match s ds d:
    case Nt.Side.value{} Con{x, rest} Cd.Def.fun{k, _, _}:
      G.Known(Nt.Fn.call(k), 1n+List.length(&2, Bool, rest), sg, ns)
    case Nt.Side.value{} Con{_, _} Cd.Def.run{_, _}:
      G.Ok(False{})
    case _ _ _:
      G.Ok(True{})

def value.good(ds: List<&2, Bool>, d: Cd.Def, +sg: Sigs(), +ns: Infos(), f: Self(d, sg), few: G.Ok(Nat.is_le(List.length(&2, Bool, ds), 16n)), l: Last(Nt.Side.value{}, ds, d, sg, ns)) -> G.Goods(Fa.Def.value(ds, d), sg, ns):
  match ds d:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Cd.Def.fun{+k, _, _}:
      values.good(Con{x, rest}, k, 0n, Con{x, rest}, sg, ns, {==}, few, f, l)
    case Con{+x, +rest} Cd.Def.run{+k, +c}:
      K.ff(G.Goods(Fa.Def.value(Con{x, rest}, Cd.Def.run{k, c}), sg, ns), l)

def side.good(s: Nt.Side, d: Cd.Def, +ds: List<&2, Bool>, +sg: Sigs(), +ns: Infos(), h: C.Def.calm(d, sg), f: Self(d, sg), +few: G.Ok(Nat.is_le(List.length(&2, Bool, ds), 16n)), l: Last(s, ds, d, sg, ns)) -> G.Goods(Pl.Side.blocks(s, ns, ds, d), sg, ns):
  match s d:
    case Nt.Side.call{} Cd.Def.fun{+k, _, _}:
      +n = List.length(&2, Bool, ds)
      ((K.le.trans(n, 16n, 23n, few, {==}), G.tree.good(k, Fa.Args.zip(ds, Fa.Atoms.levels(n, 0n)), n, sg, ns, zip.fit(ds, Fa.Atoms.levels(n, 0n), levels.fit(n, 0n)), f)), {==})
    case Nt.Side.call{} Cd.Def.run{+k, +c}:
      +o = {Nt.Home.def{Nt.Side.call{}, k} : Nt.Home}
      +env = Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}])
      blocks.good(Fa.Code.flat(c, Fa.Place{o, ns}, env, 0n, Nil{}, 1n), Nt.Fn.call(k), 0n, Nil{}, sg, ns, G.flat.nice(c, o, sg, ns, env, 0n, Nil{}, 1n, h, G.of.fits([Fl.Atom.imm{Fl.Val.nil{}}], {==}), {==}), {==}, {==})
    case Nt.Side.tree{} Cd.Def.fun{+k, _, +c}:
      +o = {Nt.Home.def{Nt.Side.tree{}, k} : Nt.Home}
      +env = Fa.Env.of([Fl.Atom.loc{0n}])
      blocks.good(Fa.Code.flat(c, Fa.Place{o, ns}, env, 1n, Nil{}, 4n), Nt.Fn.tree(k), 1n, [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}],
        sg, ns, G.flat.nice(c, o, sg, ns, env, 1n, Nil{}, 4n, h, G.of.fits([Fl.Atom.loc{0n}], {==}), {==}), tree.good(k, sg, ns, f), {==})
    case Nt.Side.tree{} Cd.Def.run{_, _}:
      {==}
    case Nt.Side.value{} +e:
      value.good(ds, e, sg, ns, f, few, l)

# Defs
# ----

def take.few(n: Nat, ds: List<&2, Bool>) -> G.Ok(Nat.is_le(List.length(&2, Bool, Fc.Flags.take(n, ds)), n)):
  match n ds:
    case 1n+(+p) Con{_, +rest}:
      take.few(p, rest)
    case 1n+_ Nil{}:
      {==}
    case 0n _:
      {==}

def first.few(-d: Bool, r: Maybe<&2, List<&2, Bool>>) -> G.Ok(Nat.is_le(List.length(&2, Bool, Fc.Flags.first(d, r)), 16n)):
  match r:
    case Some{Con{_, +rest}}:
      take.few(15n, rest)
    case Some{Nil{}}:
      {==}
    case None{}:
      {==}

# the calls of a def give at most 16 arguments at once
def args.few(takes: Bool, +v: Bk.Term) -> G.Ok(Nat.is_le(List.length(&2, Bool, Fc.Def.args(takes, v)), 16n)):
  match takes:
    case True{}:
      first.few(Nv.Term.is_dead_fun(v), Fc.Term.flags(v))
    case False{}:
      {==}

# the def k is a function (Self), and its values can call it (Last), when no jump is checked
def self.any(g: Nv.Sig, -sg: Nm.Trie<Nv.Sig>, -k: List<&2, Word(8n)>, -v: Bk.Term) -> Self(Nv.Def.code.of(g, sg, k, v), G.Sigs{True{}, sg}):
  match g:
    case Nv.Sig.fun{_}:
      {==}
    case Nv.Sig.run{}:
      {==}

def last.fun(s: Nt.Side, ds: List<&2, Bool>, -n: Nat, -sg: Nm.Trie<Nv.Sig>, -ns: Infos(), -k: List<&2, Word(8n)>, -v: Bk.Term) -> Last(s, ds, Nv.Def.code.of(Nv.Sig.fun{n}, sg, k, v), G.Sigs{True{}, sg}, ns):
  match s ds:
    case Nt.Side.value{} Con{_, _}:
      {==}
    case Nt.Side.value{} Nil{}:
      {==}
    case Nt.Side.call{} _:
      {==}
    case Nt.Side.tree{} _:
      {==}

def last.run(s: Nt.Side, -d: Cd.Def, -sg: Sigs(), -ns: Infos()) -> Last(s, Nil{}, d, sg, ns):
  match s:
    case Nt.Side.value{}:
      {==}
    case Nt.Side.call{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def last.any(takes: Bool, n: Maybe<&2, Nat>, +s: Nt.Side, -sg: Nm.Trie<Nv.Sig>, -ns: Infos(), -k: List<&2, Word(8n)>, +v: Bk.Term) -> Last(s, Fc.Def.args(takes, v), Nv.Def.code.of(Nv.Sig.of(takes, n), sg, k, v), G.Sigs{True{}, sg}, ns):
  match takes n:
    case True{} Some{1n+(+m)}:
      last.fun(s, Fc.Def.args(True{}, v), Nat.min(1n+m, Nv.Sig.limit()), sg, ns, k, v)
    case True{} Some{0n}:
      last.fun(s, Fc.Def.args(True{}, v), 1n, sg, ns, k, v)
    case True{} None{}:
      last.fun(s, Fc.Def.args(True{}, v), 1n, sg, ns, k, v)
    case False{} _:
      last.run(s, Nv.Def.code.of(Nv.Sig.run{}, sg, k, v), G.Sigs{True{}, sg}, ns)

# the plain blocks of any def, of any size: each value, constant and capture fits in a
# word or a cell, and each block gets few enough values. (No jump is checked.)
def plain.goods(+s: Nt.Side, +sg: Nm.Trie<Nv.Sig>, +ns: Infos(), d: Bk.Def) -> G.Goods(Pl.Plain.blocks(s, sg, ns, d), G.Sigs{True{}, sg}, ns):
  match d:
    case Bk.Def{+k, _, +v, _}:
      +takes = Nv.Term.is_fun(v)
      +n = Nv.Term.arity(v)
      +g = Nv.Sig.of(takes, n)
      side.good(s, Nv.Def.code.of(g, sg, k, v), Fc.Def.args(takes, v), G.Sigs{True{}, sg}, ns, C.def.of(True{}, g, sg, k, v), self.any(g, sg, k, v), args.few(takes, v), last.any(takes, n, s, sg, ns, k, v))
