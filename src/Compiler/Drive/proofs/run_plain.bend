# Drive: the templates of the plain code in the program
# =====================================================
#
# The list of a side (../../Flat/proofs/specs.bend) has the names of its home, from 0 or 1
# on. So each of its entries is what the program says of the block: the premise of the laws
# on the plain blocks (../../Flat/proofs/run_spec.bend: Has).

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flat/proofs/specs.bend as Ps
import ../../Flat/proofs/run_flags.bend as Pf
import ../../Flat/proofs/run_spec.bend as Pr
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_find.bend as F
import ./run_lists.bend as Li
import ../../Flow/spec.bend as Fs

# Names
# -----

def site.up(s: Ps.Site, +h: Nt.Home, +u: Nat, -rest: List<&2, D.Spec>, k: Li.Up(rest, h, 1n+u)) -> Li.Up(Con{Ps.Site.spec(s, Nt.Home.fn(h, u)), rest}, h, u):
  match s:
    case Ps.Site{_, _, _, _, _}:
      ({==}, k)

def sites.up(ss: List<&2, Ps.Site>, +h: Nt.Home, +u: Nat) -> Li.Up(Ps.Sites.specs(ss, h, u), h, u):
  match ss:
    case Nil{}:
      Unit{}
    case Con{s, rest}:
      site.up(s, h, u, Ps.Sites.specs(rest, h, 1n+u), sites.up(rest, h, 1n+u))

# the number of the first block that is not the same for each program
def Side.first(s: Nt.Side) -> Nat:
  match s:
    case Nt.Side.call{}:
      1n
    case _:
      0n

def side.up(s: Nt.Side, -ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, d: Cd.Def) -> Li.Up(Ps.Side.specs(s, ns, as, d), Nt.Home.def{s, Cd.Def.name(d)}, Side.first(s)):
  match s d:
    case Nt.Side.call{} Cd.Def.run{+k, +c}:
      sites.up(Ps.Code.sites(c, [Ps.Lv.list{Fl.Atom.imm{Fl.Val.nil{}}, 0n}], 0n), Nt.Home.def{Nt.Side.call{}, k}, 1n)
    case Nt.Side.call{} Cd.Def.fun{_, _, _}:
      Unit{}
    case Nt.Side.value{} Cd.Def.run{_, _}:
      Unit{}
    case Nt.Side.value{} Cd.Def.fun{_, _, _}:
      Unit{}
    case Nt.Side.tree{} Cd.Def.run{_, _}:
      Unit{}
    case Nt.Side.tree{} Cd.Def.fun{+k, _, +c}:
      ({==}, ({==}, ({==}, ({==}, sites.up(Ps.Code.sites(c, [Ps.Lv.args()], 1n), Nt.Home.def{Nt.Side.tree{}, k}, 4n)))))

def start.up(+u: Nat, -ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> Li.Up(Ps.Start.specs(u, ns, c), Nt.Home.rt{}, u):
  ({==}, sites.up(Ps.Code.sites(c, Ps.Lvs.terms(1n, 0n), 1n), Nt.Home.rt{}, 1n+u))

# What the program says
# ---------------------

def gives.of(t: Dr.Tpl, -b: Unit -> Bool, -g: Bool, e: {b(Unit{}) == g : Bool}, f: Li.Flag(R.Tpl.way(t), g)) -> {N.Tpl.gives(Some{t}, b) == g : Bool}:
  match t:
    case Dr.Tpl{Fl.Way.fun{_}, _, _, _}:
      Equal.sym(Bool, g, False{}, f)
    case Dr.Tpl{Fl.Way.exp{}, _, _, _}:
      Equal.sym(Bool, g, False{}, f)
    case Dr.Tpl{Fl.Way.run{}, _, _, _}:
      e
    case Dr.Tpl{Fl.Way.frame{}, _, _, _}:
      e

# what the laws on the plain blocks ask of one entry
def One(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -g: Bool) -> Data:
  R.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, f) == l : D.Fit}, {N.Fn.gives(E, f) == g : Bool})

def one.call(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, -l: D.Fit, -g: Bool, h: F.At(ts, Nt.Fn.def{Nt.Side.call{}, k, u}, t, l, g), f: Li.Flag(R.Tpl.way(t), g)) -> One(D.Env{ds, ts}, Nt.Fn.def{Nt.Side.call{}, k, u}, t, l, g):
  (+a, (b, c)) = h
  +j = {Nt.Fn.def{Nt.Side.call{}, k, u} : Nt.Fn}
  (a, (b, (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.find(ts, j), Some{t}, a) : {N.Tpl.gives(_, z => N.Specs.gives(ts, j)) == g : Bool}; gives.of(t, z => N.Specs.gives(ts, j), g, c, f))))

# v: the template that a def with arguments has for this number is the same, if any
def one.tree(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, -l: D.Fit, -g: Bool, h: F.At(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}, t, l, g), f: Li.Flag(R.Tpl.way(t), g),
  v: {D.Tpl.or(D.Tree.tpl(Fc.Info.args(D.Info.of(~limits, ds, k)), k, u), z => Some{t}) == Some{t} : Maybe<&2, Dr.Tpl>}) -> One(D.Env{ds, ts}, Nt.Fn.def{Nt.Side.tree{}, k, u}, t, l, g):
  (a, (b, c)) = h
  +j = {Nt.Fn.def{Nt.Side.tree{}, k, u} : Nt.Fn}
  +a2 = {(%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.find(ts, j), Some{t}, a) : {D.Tpl.or(D.Tree.tpl(Fc.Info.args(D.Info.of(~limits, ds, k)), k, u), z => _) == Some{t} : Maybe<&2, Dr.Tpl>}; v) : {D.Spec.at(D.Env{ds, ts}, j) == Some{t} : Maybe<&2, Dr.Tpl>}}
  (a2, (b, (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(D.Env{ds, ts}, j), Some{t}, a2) : {N.Tpl.gives(_, z => N.Specs.gives(ts, j)) == g : Bool}; gives.of(t, z => N.Specs.gives(ts, j), g, c, f))))

def one.start(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +u: Nat, +t: Dr.Tpl, -l: D.Fit, -g: Bool, h: F.At(ts, Nt.Fn.rt{Nat.add(Fs.Prog.start(), u)}, t, l, g), f: Li.Flag(R.Tpl.way(t), g)) -> One(D.Env{ds, ts}, Nt.Fn.rt{Nat.add(Fs.Prog.start(), u)}, t, l, g):
  (+a, (b, c)) = h
  +j = {Nt.Fn.rt{Nat.add(Fs.Prog.start(), u)} : Nt.Fn}
  (a, (b, (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.find(ts, j), Some{t}, a) : {N.Tpl.gives(_, z => N.Specs.gives(ts, j)) == g : Bool}; gives.of(t, z => N.Specs.gives(ts, j), g, c, f))))

# but for the first three entries
def rest3(ss: List<&2, D.Spec>) -> List<&2, D.Spec>:
  match ss:
    case Con{_, Con{_, Con{_, r}}}:
      r
    case _:
      Nil{}

def flags.tree(ss: List<&2, D.Spec>, f: Li.Flags(ss)) -> Li.Flags(rest3(ss)):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{_, _, _, _}, Nil{}}:
      Unit{}
    case Con{D.Spec{_, _, _, _}, Con{D.Spec{_, _, _, _}, Nil{}}}:
      Unit{}
    case Con{D.Spec{_, _, _, _}, Con{D.Spec{_, _, _, _}, Con{D.Spec{_, _, _, _}, r}}}:
      (_, (_, (_, g))) = f
      g

def has.call(ss: List<&2, D.Spec>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +m: Nat, a: Li.All(ss, ts), n: Li.Up(ss, Nt.Home.def{Nt.Side.call{}, k}, m), f: Li.Flags(ss)) -> Pr.Has(ss, D.Env{ds, ts}):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+j, +t, +l, +g}, +rest}:
      (a1, a2) = a
      (+e, n2) = n
      (f1, f2) = f
      ((%Equal.sym(Nt.Fn, j, Nt.Fn.def{Nt.Side.call{}, k, m}, e) : One(D.Env{ds, ts}, _, t, l, g);
        one.call(ds, ts, k, m, t, l, g, (%e : F.At(ts, _, t, l, g); a1), f1)), has.call(rest, ds, ts, k, 1n+m, a2, n2, f2))

# only the numbers 1 and 2 have a template that each def with arguments has
def tree.none(ds: List<&2, Bool>, -k: List<&2, Word(8n)>, -u: Nat, -t: Dr.Tpl) -> {D.Tpl.or(D.Tree.tpl(ds, k, 3n+u), z => Some{t}) == Some{t} : Maybe<&2, Dr.Tpl>}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def tree.zero(ds: List<&2, Bool>, -k: List<&2, Word(8n)>, -t: Dr.Tpl) -> {D.Tpl.or(D.Tree.tpl(ds, k, 0n), z => Some{t}) == Some{t} : Maybe<&2, Dr.Tpl>}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def tree.one(ds: List<&2, Bool>, -k: List<&2, Word(8n)>) -> {D.Tpl.or(D.Tree.tpl(ds, k, 1n), z => Some{D.Tree.fun(k, False{})}) == Some{D.Tree.fun(k, False{})} : Maybe<&2, Dr.Tpl>}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def tree.two(ds: List<&2, Bool>, -k: List<&2, Word(8n)>) -> {D.Tpl.or(D.Tree.tpl(ds, k, 2n), z => Some{D.Tree.fun(k, True{})}) == Some{D.Tree.fun(k, True{})} : Maybe<&2, Dr.Tpl>}:
  match ds:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# the blocks of the code of a def, from the number 3 on
def has.tree(~limits: Cfg.Limits, ss: List<&2, D.Spec>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +m: Nat, a: Li.All(ss, ts), n: Li.Up(ss, Nt.Home.def{Nt.Side.tree{}, k}, 3n+m), f: Li.Flags(ss)) -> Pr.Has(ss, D.Env{ds, ts}):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+j, +t, +l, +g}, +rest}:
      (a1, a2) = a
      (+e, n2) = n
      (f1, f2) = f
      ((%Equal.sym(Nt.Fn, j, Nt.Fn.def{Nt.Side.tree{}, k, 3n+m}, e) : One(D.Env{ds, ts}, _, t, l, g);
        one.tree(~limits, ds, ts, k, 3n+m, t, l, g, (%e : F.At(ts, _, t, l, g); a1), f1, tree.none(Fc.Info.args(D.Info.of(~limits, ds, k)), k, m, t))), has.tree(~limits, rest, ds, ts, k, 1n+m, a2, n2, f2))

# the blocks that start a program
def has.start(ss: List<&2, D.Spec>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +m: Nat, a: Li.All(ss, ts), n: Li.Up(ss, Nt.Home.rt{}, Nat.add(Fs.Prog.start(), m)), f: Li.Flags(ss)) -> Pr.Has(ss, D.Env{ds, ts}):
  match ss:
    case Nil{}:
      Unit{}
    case Con{D.Spec{+j, +t, +l, +g}, +rest}:
      (a1, a2) = a
      (+e, n2) = n
      (f1, f2) = f
      ((%Equal.sym(Nt.Fn, j, Nt.Fn.rt{Nat.add(Fs.Prog.start(), m)}, e) : One(D.Env{ds, ts}, _, t, l, g);
        one.start(ds, ts, m, t, l, g, (%e : F.At(ts, _, t, l, g); a1), f1)), has.start(rest, ds, ts, 1n+m, a2, n2, f2))

# each entry of the list of a side is what the program says
def side.has(~limits: Cfg.Limits, s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +as: List<&2, Bool>, d: Cd.Def, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, a: Li.All(Ps.Side.specs(s, ns, as, d), ts)) -> Pr.Has(Ps.Side.specs(s, ns, as, d), D.Env{ds, ts}):
  match s d:
    case Nt.Side.call{} Cd.Def.run{+k, +c}:
      has.call(Ps.Side.specs(Nt.Side.call{}, ns, as, Cd.Def.run{k, c}), ds, ts, k, 1n, a, side.up(Nt.Side.call{}, ns, as, Cd.Def.run{k, c}), Pf.side.flags(Nt.Side.call{}, ns, as, Cd.Def.run{k, c}))
    case Nt.Side.call{} Cd.Def.fun{_, _, _}:
      Unit{}
    case Nt.Side.value{} Cd.Def.run{_, _}:
      Unit{}
    case Nt.Side.value{} Cd.Def.fun{_, _, _}:
      Unit{}
    case Nt.Side.tree{} Cd.Def.run{_, _}:
      Unit{}
    case Nt.Side.tree{} Cd.Def.fun{+k, +x, +c}:
      (a0, (a1, (a2, r))) = a
      +xs = Fc.Info.args(D.Info.of(~limits, ds, k))
      +w = Ps.Way.tpl(Fl.Way.run{}, c, [Ps.Lv.args()])
      +rest = {Con{Ps.Site.spec(Ps.Site{Fl.Way.frame{}, c, Nil{}, True{}, False{}}, Nt.Fn.def{Nt.Side.tree{}, k, 3n}), Ps.Sites.specs(Ps.Code.sites(c, [Ps.Lv.args()], 1n), Nt.Home.def{Nt.Side.tree{}, k}, 4n)} : List<&2, D.Spec>}
      (one.tree(~limits, ds, ts, k, 0n, w, D.Fit.of{False{}, Ps.Held.sizes([Ps.Lv.args()])}, False{}, a0, Unit{}, tree.zero(xs, k, w)),
        (one.tree(~limits, ds, ts, k, 1n, D.Tree.fun(k, False{}), D.Fit.of{False{}, [1n]}, False{}, a1, {==}, tree.one(xs, k)),
        (one.tree(~limits, ds, ts, k, 2n, D.Tree.fun(k, True{}), D.Fit.of{False{}, [1n]}, False{}, a2, {==}, tree.two(xs, k)),
          has.tree(~limits, rest, ds, ts, k, 0n, r, ({==}, sites.up(Ps.Code.sites(c, [Ps.Lv.args()], 1n), Nt.Home.def{Nt.Side.tree{}, k}, 4n)), flags.tree(Ps.Side.specs(Nt.Side.tree{}, ns, as, Cd.Def.fun{k, x, c}), Pf.side.flags(Nt.Side.tree{}, ns, as, Cd.Def.fun{k, x, c}))))))
