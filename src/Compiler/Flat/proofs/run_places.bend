# flat: the blocks of a side and their templates
# ==============================================
#
# A side of a def has its first block, those that Flat writes itself, and then one for each
# site of the code (specs.bend: Code.sites), at the same place and with the same number.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/made_names.bend as Mn
import ../../Drive/proofs/tab_nat.bend as W
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_spec.bend as Pr
import ./run_code.bend as C
import ./run_sites.bend as St
import ./run_shapes.bend as F
import ./run_flat.bend as Ff
# the laws of run_kind.bend are filled there
import ./run_defs.bend as Rd
import ../../../Shared/proofs/split.bend as By

# What a side is
# --------------

# the first block, then the other ones of the side, then those of the sites
def all.of(+c: Cd.Code, +o: Fa.Place, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +f: Nt.Fn, +then: List<&2, Fl.Block>, h: F.Fit(c, kd, ls, False{})) ->
  {Fa.Flat.blocks(Fa.Code.flat(c, o, Ff.Env.is(ls), n, Nil{}, u), f, n, then) == Con{Fl.Block{f, Fl.Way.run{}, n, C.Code.plain(c, o, ls, n, u)}, List.append(&2, Fl.Block, then, St.Code.blocks(c, o, ls, n, u))} : List<&2, Fl.Block>}:
  +bs = St.Code.blocks(c, o, ls, n, u)
  +b = {Fl.Block{f, Fl.Way.run{}, n, C.Code.plain(c, o, ls, n, u)} : Fl.Block}
  %Equal.sym(Fa.Flat, Fa.Code.flat(c, o, Ff.Env.is(ls), n, Nil{}, u), Ff.Out(c, o, ls, n, Nil{}, u), Ff.flat.is(c, o, kd, ls, n, False{}, h, Nil{}, u)) : {Fa.Flat.blocks(_, f, n, then) == Con{b, List.append(&2, Fl.Block, then, bs)} : List<&2, Fl.Block>}
  Equal.cong(List<&2, Fl.Block>, List<&2, Fl.Block>, xs => Con{b, List.append(&2, Fl.Block, then, xs)}, Fa.Blocks.rev(Fa.Blocks.rev(bs, Nil{}), Nil{}), bs, Ff.rev.back(bs))

# the levels of the first block: K has no arguments yet, the list of them, or the input
def Call.levels() -> List<&2, Ps.Lv>:
  [Ps.Lv.list{Fl.Atom.imm{Fl.Val.nil{}}, 0n}]

def Tree.levels() -> List<&2, Ps.Lv>:
  [Ps.Lv.args()]

def Start.levels() -> List<&2, Ps.Lv>:
  Ps.Lvs.terms(1n, 0n)

def run.fit(-k: List<&2, Word(8n)>, -c: Cd.Code, -kd: List<&2, Cd.Def>, h: K.Df(Cd.Def.run{k, c}, kd)) -> F.Fit(c, kd, Call.levels(), False{}):
  (_, k0) = h
  ((({==}, {==}), Unit{}), k0)

def fun.fit(-k: List<&2, Word(8n)>, -x: Bool, -c: Cd.Code, -kd: List<&2, Cd.Def>, h: K.Df(Cd.Def.fun{k, x, c}, kd)) -> F.Fit(c, kd, Tree.levels(), False{}):
  (_, k0) = h
  ((Unit{}, Unit{}), k0)

def start.fit(-c: Cd.Code, -kd: List<&2, Cd.Def>, h: K.Root(c, kd, K.Sh.term{})) -> F.Fit(c, kd, Start.levels(), False{}):
  (_, k0) = h
  ((Unit{}, Unit{}), k0)

def call.all(+k: List<&2, Word(8n)>, +c: Cd.Code, +ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, +kd: List<&2, Cd.Def>, h: K.Df(Cd.Def.run{k, c}, kd)) ->
  {Fa.Def.call(ns, as, Cd.Def.run{k, c}) == Con{Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Call.levels(), 0n, 1n)}, St.Code.blocks(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Call.levels(), 0n, 1n)} : List<&2, Fl.Block>}:
  all.of(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, kd, Call.levels(), 0n, 1n, Nt.Fn.call(k), Nil{}, run.fit(k, c, kd, h))

# the blocks that Flat writes for the arguments of a function
def Tree.own(+k: List<&2, Word(8n)>) -> List<&2, Fl.Block>:
  [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Pr.Joined.block(k)]

def tree.all(+k: List<&2, Word(8n)>, -x: Bool, +c: Cd.Code, +ns: Nm.Trie<Fc.Info>, +kd: List<&2, Cd.Def>, h: K.Df(Cd.Def.fun{k, x, c}, kd)) ->
  {Fa.Def.tree(ns, Cd.Def.fun{k, x, c}) == Con{Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Tree.levels(), 1n, 4n)}, List.append(&2, Fl.Block, Tree.own(k), St.Code.blocks(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Tree.levels(), 1n, 4n))} : List<&2, Fl.Block>}:
  all.of(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, kd, Tree.levels(), 1n, 4n, Nt.Fn.tree(k), Tree.own(k), fun.fit(k, x, c, kd, h))

def start.all(+c: Cd.Code, +u: Nat, +ns: Nm.Trie<Fc.Info>, +kd: List<&2, Cd.Def>, h: K.Root(c, kd, K.Sh.term{})) ->
  {Fa.Start.flat(u, ns, c) == Con{Fl.Block{Nt.Fn.rt{u}, Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.rt{}, ns}, Start.levels(), 1n, 1n+u)}, St.Code.blocks(c, Fa.Place{Nt.Home.rt{}, ns}, Start.levels(), 1n, 1n+u)} : List<&2, Fl.Block>}:
  all.of(c, Fa.Place{Nt.Home.rt{}, ns}, kd, Start.levels(), 1n, 1n+u, Nt.Fn.rt{u}, Nil{}, start.fit(c, kd, h))

# Sites and blocks
# ----------------

def args.vals(r: Nat, t: Dr.Tab, +so: Dr.Sort, +up: Maybe<&2, Nat>) -> {Dr.Tab.vals(Dr.Tab.news(r, t, so, up)) == Nat.add(r, Dr.Tab.vals(t)) : Nat}:
  match r t:
    case 0n _:
      {==}
    case 1n+(+p) Dr.Tab{+es, +m, +n}:
      Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.news(p, Dr.Tab.new(t, Dr.Node.any{}, so, up), so, up)), Nat.add(p, 1n+n), 1n+Nat.add(p, n), args.vals(p, Dr.Tab.new(t, Dr.Node.any{}, so, up), so, up), W.add.succ(p, n))

# a table of n arguments has n values
def tab.vals(+n: Nat) -> {Dr.Tab.vals(Dr.Tab.args(n)) == n : Nat}:
  Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.args(n)), Nat.add(n, 0n), n, args.vals(n, Dr.Tab{Dr.Ix.tip{}, 0n, 0n}, Dr.Sort.any{}, None{}), W.add.zero(n))

# how many values the block of a site gets
def Site.count(w: Fl.Way, xs: List<&2, Ps.Lv>) -> Nat:
  match w:
    case Fl.Way.frame{}:
      1n+Ps.Held.count(xs)
    case Fl.Way.fun{_}:
      1n+Ps.Held.count(xs)
    case _:
      Ps.Held.count(xs)

def tpl.site(w: Fl.Way, -f: Cd.Code, +xs: List<&2, Ps.Lv>, -g: Nt.Fn, -c: Fl.Code) -> {Fl.Block{g, w, Site.count(w, xs), c} == Dr.Tpl.block(Ps.Way.tpl(w, f, xs), g, c) : Fl.Block}:
  match w:
    case Fl.Way.frame{}:
      Equal.cong(Nat, Fl.Block, m => Fl.Block{g, w, m, c}, 1n+Ps.Held.count(xs), Dr.Tab.vals(Dr.Tab.args(1n+Ps.Held.count(xs))), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(1n+Ps.Held.count(xs))), 1n+Ps.Held.count(xs), tab.vals(1n+Ps.Held.count(xs))))
    case Fl.Way.fun{+d}:
      Equal.cong(Nat, Fl.Block, m => Fl.Block{g, w, m, c}, 1n+Ps.Held.count(xs), Dr.Tab.vals(Dr.Tab.args(1n+Ps.Held.count(xs))), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(1n+Ps.Held.count(xs))), 1n+Ps.Held.count(xs), tab.vals(1n+Ps.Held.count(xs))))
    case Fl.Way.exp{}:
      Equal.cong(Nat, Fl.Block, m => Fl.Block{g, w, m, c}, Ps.Held.count(xs), Dr.Tab.vals(Dr.Tab.args(Ps.Held.count(xs))), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(Ps.Held.count(xs))), Ps.Held.count(xs), tab.vals(Ps.Held.count(xs))))
    case Fl.Way.run{}:
      Equal.cong(Nat, Fl.Block, m => Fl.Block{g, w, m, c}, Ps.Held.count(xs), Dr.Tab.vals(Dr.Tab.args(Ps.Held.count(xs))), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(Ps.Held.count(xs))), Ps.Held.count(xs), tab.vals(Ps.Held.count(xs))))

# the levels that the code of a site has: those that its block captured, then the value that it waits for
def Site.levels(w: Fl.Way, xs: List<&2, Ps.Lv>, l: Bool) -> List<&2, Ps.Lv>:
  match w:
    case Fl.Way.frame{}:
      Ps.Lvs.append(xs, [Ps.Lv.first(l)])
    # the argument of a function is a term
    case Fl.Way.fun{_}:
      Ps.Lvs.append(xs, [Ps.Lv.first(False{})])
    case _:
      xs

# the place of the first captured value
def Site.from(w: Fl.Way) -> Nat:
  match w:
    case Fl.Way.frame{}:
      1n
    case Fl.Way.fun{_}:
      1n
    case _:
      0n

# what E says of the block f: its template, what it gets and what it gives
def Said(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -g: Bool) -> Data:
  K.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, f) == l : D.Fit}, {N.Fn.gives(E, f) == g : Bool})

# b is the block v of the home h, for the site s, whose own sites have the numbers from u on. Its code is the plain code
# of a code that fits its levels, and E has what it says of it and of these sites
def Site.is(s: Ps.Site, -b: Fl.Block, -v: Nat, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -E: D.Env, -kd: List<&2, Cd.Def>) -> Data:
  match s:
    case Ps.Site{+w, +f, +xs, +l, _}:
      Sigma<&2, &2, Nat, u => R.P5({b == Fl.Block{Nt.Home.fn(h, v), w, Site.count(w, xs), C.Code.plain(f, Fa.Place{h, ns}, Site.levels(w, xs, l), Site.count(w, xs), u)} : Fl.Block},
        F.Fit(f, kd, Site.levels(w, xs, l), Ps.Code.gives(f)), Said(E, Nt.Home.fn(h, v), Ps.Way.tpl(w, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Code.gives(f)),
        Pr.Has(Ps.Sites.specs(Ps.Code.sites(f, Site.levels(w, xs, l), Site.count(w, xs)), h, u), E), F.Caught(xs, Site.from(w)))>

# the blocks bs, with the numbers from u on, are those of the sites ss
def Each(ss: List<&2, Ps.Site>, bs: List<&2, Fl.Block>, +u: Nat, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -E: D.Env, -kd: List<&2, Cd.Def>) -> Data:
  match ss bs:
    case Nil{} Nil{}:
      Unit
    case Con{s, ss2} Con{b, bs2}:
      K.P2(Site.is(s, b, u, h, ns, E, kd), Each(ss2, bs2, 1n+u, h, ns, E, kd))
    case _ _:
      Empty

def Owns(ss: List<&2, Ps.Site>, +h: Nt.Home, +u: Nat, -E: D.Env) -> Data:
  Pr.Has(Ps.Sites.specs(ss, h, u), E)

def owns.app(ss: List<&2, Ps.Site>, +ts: List<&2, Ps.Site>, +h: Nt.Home, +u: Nat, -E: D.Env, o: Owns(List.append(&2, Ps.Site, ss, ts), h, u, E)) -> K.P2(Owns(ss, h, u, E), Owns(ts, h, Nat.add(List.length(&2, Ps.Site, ss), u), E)):
  match ss:
    case Nil{}:
      (Unit{}, o)
    case Con{+s, +rest}:
      %W.add.succ(List.length(&2, Ps.Site, rest), u) : K.P2(Owns(ss, h, u, E), Owns(ts, h, _, E))
      {\{Ps.Site: +w => +f => +xs0 => +l => +g => \{Tuple: a => r2 => {\{Tuple: b => z => ((a, b), z); \{}} : @p2: K.P2(Pr.Has(Ps.Sites.specs(rest, h, 1n+u), E), Owns(ts, h, Nat.add(List.length(&2, Ps.Site, rest), 1n+u), E)) -> K.P2(K.P2(Said(E, Nt.Home.fn(h, u), Ps.Way.tpl(w, f, xs0), D.Fit.of{l, Ps.Held.sizes(xs0)}, Ps.Way.gives(w, g)), Pr.Has(Ps.Sites.specs(rest, h, 1n+u), E)), Owns(ts, h, Nat.add(List.length(&2, Ps.Site, rest), 1n+u), E))}(owns.app(rest, ts, h, 1n+u, E, r2)); \{}}; \{}} : @s2: Ps.Site -> @o2: Pr.Has(Con{Ps.Site.spec(s2, Nt.Home.fn(h, u)), Ps.Sites.specs(List.append(&2, Ps.Site, rest, ts), h, 1n+u)}, E) -> K.P2(Pr.Has(Con{Ps.Site.spec(s2, Nt.Home.fn(h, u)), Ps.Sites.specs(rest, h, 1n+u)}, E), Owns(ts, h, Nat.add(List.length(&2, Ps.Site, rest), 1n+u), E))}(s, o)

def each.app(ss: List<&2, Ps.Site>, bs: List<&2, Fl.Block>, -ts: List<&2, Ps.Site>, -cs: List<&2, Fl.Block>, +u: Nat, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -E: D.Env, -kd: List<&2, Cd.Def>, a: Each(ss, bs, u, h, ns, E, kd), b: Each(ts, cs, Nat.add(List.length(&2, Ps.Site, ss), u), h, ns, E, kd)) ->
  Each(List.append(&2, Ps.Site, ss, ts), List.append(&2, Fl.Block, bs, cs), u, h, ns, E, kd):
  match ss bs:
    case Nil{} Nil{}:
      b
    case Con{_, +ss2} Con{_, +bs2}:
      (a1, a2) = a
      (a1, each.app(ss2, bs2, ts, cs, 1n+u, h, ns, E, kd, a2, (%Equal.sym(Nat, Nat.add(List.length(&2, Ps.Site, ss2), 1n+u), 1n+Nat.add(List.length(&2, Ps.Site, ss2), u), W.add.succ(List.length(&2, Ps.Site, ss2), u)) : Each(ts, cs, _, h, ns, E, kd); b)))
    case Nil{} Con{_, _}:
      Empty.absurd(Each(ts, List.append(&2, Fl.Block, bs, cs), u, h, ns, E, kd), a)
    case Con{_, _} Nil{}:
      Empty.absurd(Each(List.append(&2, Ps.Site, ss, ts), cs, u, h, ns, E, kd), a)

# One site
# --------

# the site of the code f, the first after its own sites, and what comes after it. a: the number of its own sites
def Site.make(+w: Fl.Way, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, -g: Bool, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +kd: List<&2, Cd.Def>, +u: Nat, -ts: List<&2, Ps.Site>, -cs: List<&2, Fl.Block>, k: F.Fit(f, kd, Site.levels(w, xs, l), Ps.Code.gives(f)), e: {Ps.Way.gives(w, g) == Ps.Code.gives(f) : Bool}, c: F.Caught(xs, Site.from(w)),
  +own: Owns(Ps.Code.sites(f, Site.levels(w, xs, l), Site.count(w, xs)), h, u, E), +one: Said(E, Nt.Home.fn(h, Nat.add(C.Sites.count(f, Site.levels(w, xs, l), Site.count(w, xs)), u)), Ps.Way.tpl(w, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Way.gives(w, g)),
  a: Each(Ps.Code.sites(f, Site.levels(w, xs, l), Site.count(w, xs)), St.Code.blocks(f, Fa.Place{h, ns}, Site.levels(w, xs, l), Site.count(w, xs), u), u, h, ns, E, kd), b: Each(ts, cs, 1n+Nat.add(C.Sites.count(f, Site.levels(w, xs, l), Site.count(w, xs)), u), h, ns, E, kd)) ->
  Each(List.append(&2, Ps.Site, Ps.Code.sites(f, Site.levels(w, xs, l), Site.count(w, xs)), Con{Ps.Site{w, f, xs, l, g}, ts}),
    List.append(&2, Fl.Block, St.Code.blocks(f, Fa.Place{h, ns}, Site.levels(w, xs, l), Site.count(w, xs), u), Con{Fl.Block{Nt.Home.fn(h, Nat.add(C.Sites.count(f, Site.levels(w, xs, l), Site.count(w, xs)), u)), w, Site.count(w, xs), C.Code.plain(f, Fa.Place{h, ns}, Site.levels(w, xs, l), Site.count(w, xs), u)}, cs}), u, h, ns, E, kd):
  +ys = Site.levels(w, xs, l)
  +m = Site.count(w, xs)
  +v = Nat.add(C.Sites.count(f, ys, m), u)
  each.app(Ps.Code.sites(f, ys, m), St.Code.blocks(f, Fa.Place{h, ns}, ys, m, u), Con{Ps.Site{w, f, xs, l, g}, ts}, Con{Fl.Block{Nt.Home.fn(h, v), w, m, C.Code.plain(f, Fa.Place{h, ns}, ys, m, u)}, cs}, u, h, ns, E, kd, a,
    ((u, ({==}, (k, ((%e : Said(E, Nt.Home.fn(h, v), Ps.Way.tpl(w, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, _); one), (own, c))))), b))

# Codes
# -----

# the sites of the code c, with its levels, from the number u on
def Goal(+c: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, -E: D.Env, -kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat) -> Data:
  Each(Ps.Code.sites(c, ls, n), St.Code.blocks(c, Fa.Place{h, ns}, ls, n, u), u, h, ns, E, kd)

# what each part must have: it fits, and E has its sites
def Part(-c: Cd.Code, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -E: D.Env, -kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, -g: Bool) -> Type:
  @k: F.Fit(c, kd, ls, g) -> @o: Owns(Ps.Code.sites(c, ls, n), h, u, E) -> Goal(c, h, ns, E, kd, ls, n, u)

# a function (fun) or a thunk (exp): nothing comes after its site
def hold.fits(-f: Cd.Code, -c2: Cd.Code, -kd: List<&2, Cd.Def>, -ls: List<&2, Ps.Lv>, -ys: List<&2, Ps.Lv>, -g: Bool, p: K.P4(K.False(g), Ff.Ends(c2, ls), K.False(Ps.Code.gives(f)), F.Fit(f, kd, ys, False{}))) -> K.P2({False{} == Ps.Code.gives(f) : Bool}, F.Fit(f, kd, ys, Ps.Code.gives(f))):
  (_, (_, (e0, a))) = p
  +e = {e0 : {Ps.Code.gives(f) == False{} : Bool}}
  (Equal.sym(Bool, Ps.Code.gives(f), False{}, e), (%Equal.sym(Bool, Ps.Code.gives(f), False{}, e) : F.Fit(f, kd, ys, _); a))

# Tests
# -----

# the sites and the blocks of two ways
def both.go(+c1: Cd.Code, +c2: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, -E: D.Env, -kd: List<&2, Cd.Def>, +hs: List<&2, Ps.Lv>, +p: Nat, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, -g: Bool, k: K.P2(F.Fit(c1, kd, hs, g), F.Fit(c2, kd, ls, g)),
  o: K.P2(Owns(Ps.Code.sites(c1, hs, p), h, u, E), Owns(Ps.Code.sites(c2, ls, n), h, Nat.add(C.Sites.count(c1, hs, p), u), E)), h1: Part(c1, h, ns, E, kd, hs, p, u, g), h2: Part(c2, h, ns, E, kd, ls, n, Nat.add(C.Sites.count(c1, hs, p), u), g)) ->
  Each(List.append(&2, Ps.Site, Ps.Code.sites(c1, hs, p), Ps.Code.sites(c2, ls, n)), List.append(&2, Fl.Block, St.Code.blocks(c1, Fa.Place{h, ns}, hs, p, u), St.Code.blocks(c2, Fa.Place{h, ns}, ls, n, Nat.add(C.Sites.count(c1, hs, p), u))), u, h, ns, E, kd):
  (k1, k2) = k
  (o1, o2) = o
  each.app(Ps.Code.sites(c1, hs, p), St.Code.blocks(c1, Fa.Place{h, ns}, hs, p, u), Ps.Code.sites(c2, ls, n), St.Code.blocks(c2, Fa.Place{h, ns}, ls, n, Nat.add(C.Sites.count(c1, hs, p), u)), u, h, ns, E, kd, h1(k1, o1), h2(k2, o2))

# x, which a is, is taken apart: ss and bs come after it
def apart.each(x: Fl.Atom, -l: Fl.Atom, e: {l == x : Fl.Atom}, -ss: List<&2, Ps.Site>, -bs: List<&2, Fl.Block>, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -E: D.Env, -kd: List<&2, Cd.Def>, -u: Nat, o: Pr.Has(Ps.Sites.specs(Ps.Apart.sites(x, z => ss), h, u), E),
  k: @-i: Nat -> @e: {l == Fl.Atom.loc{i} : Fl.Atom} -> @o: Pr.Has(Ps.Sites.specs(ss, h, u), E) -> Each(ss, bs, u, h, ns, E, kd)) -> Each(Ps.Apart.sites(x, z => ss), St.Apart.blocks(x, z => bs), u, h, ns, E, kd):
  match x:
    case Fl.Atom.loc{+i}:
      k(i, e, o)
    case Fl.Atom.imm{_}:
      Unit{}

def test.each(x: Fl.Atom, -l: Fl.Atom, +e: {l == x : Fl.Atom}, ok: Fl.Val -> Bool, -ok2: Fl.Val -> Bool, g: @+v: Fl.Val -> {ok2(v) == ok(v) : Bool}, -ss: List<&2, Ps.Site>, -bs: List<&2, Fl.Block>, -h: Nt.Home, -ns: Nm.Trie<Fc.Info>, -E: D.Env, -kd: List<&2, Cd.Def>, -u: Nat,
  o: Pr.Has(Ps.Sites.specs(Ps.Test.sites(x, ok2, z => ss), h, u), E), k1: @-i: Nat -> @e: {l == Fl.Atom.loc{i} : Fl.Atom} -> @o: Pr.Has(Ps.Sites.specs(ss, h, u), E) -> Each(ss, bs, u, h, ns, E, kd),
  k2: @+v: Fl.Val -> @e: {l == Fl.Atom.imm{v} : Fl.Atom} -> @p: {ok(v) == True{} : Bool} -> @o: Pr.Has(Ps.Sites.specs(ss, h, u), E) -> Each(ss, bs, u, h, ns, E, kd)) -> Each(Ps.Test.sites(x, ok2, z => ss), St.Test.blocks(x, ok, z => bs), u, h, ns, E, kd):
  match x:
    case Fl.Atom.loc{+i}:
      k1(i, e, o)
    case Fl.Atom.imm{+v}:
      {\{True: +e2 => k3 => (+q = {Equal.trans(Bool, ok2(v), ok(v), True{}, g(v), e2) : {ok2(v) == True{} : Bool}}; %Equal.sym(Bool, ok2(v), True{}, q) : Each(Ps.Sites.if(_, z2 => ss, z2 => Nil{}), bs, u, h, ns, E, kd); k3(e2, (%q : Pr.Has(Ps.Sites.specs(Ps.Sites.if(_, z2 => ss, z2 => Nil{}), h, u), E); o))); \{False: +e2 => k3 => (%Equal.sym(Bool, ok2(v), False{}, Equal.trans(Bool, ok2(v), ok(v), False{}, g(v), e2)) : Each(Ps.Sites.if(_, z2 => ss, z2 => Nil{}), Nil{}, u, h, ns, E, kd); Unit{}); \{}}} : @b2: Bool -> @+e2: {ok(v) == b2 : Bool} -> @k3: (@e2: {ok(v) == True{} : Bool} -> @o2: Pr.Has(Ps.Sites.specs(ss, h, u), E) -> Each(ss, bs, u, h, ns, E, kd)) -> Each(Ps.Sites.if(ok2(v), z3 => ss, z3 => Nil{}), St.Blocks.if(b2, z3 => bs, z3 => Nil{}), u, h, ns, E, kd)}(ok(v), {==}, k2(v, e))

# LEMMA: each site of a code that fits its levels has its block
# -------------------------------------------------------------

def each.is(c: Cd.Code, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +kd: List<&2, Cd.Def>, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat, +g: Bool, +k: F.Fit(c, kd, ls, g), o: Owns(Ps.Code.sites(c, ls, n), h, u, E)) -> Goal(c, h, ns, E, kd, ls, n, u):
  match c:
    case Cd.Code.ret{_}:
      Unit{}
    case Cd.Code.lit{_}:
      Unit{}
    case Cd.Code.eval{_}:
      Unit{}
    case Cd.Code.app{_, _, _}:
      Unit{}
    case Cd.Code.apply{_, _, _}:
      Unit{}
    case Cd.Code.min{_, _}:
      Unit{}
    case Cd.Code.call{_, _}:
      Unit{}
    case Cd.Code.jump{_}:
      Unit{}
    case Cd.Code.stuck{}:
      Unit{}
    case Cd.Code.push{+f, +as, +c2}:
      +l = Ps.Code.gives(c2)
      +ys = Ff.Lvs.of(ls, as, l)
      +m = {1n+Ff.Lvs.count(ls, as, 1n) : Nat}
      +xs = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n)
      +l2 = Ps.Code.gives(c2)
      +ys2 = Ps.Lvs.append(xs, [Ps.Lv.first(l2)])
      +m2 = {1n+Ps.Held.count(xs) : Nat}
      {\{Tuple: +k12 => k22 => \{Tuple: +o12 => \{Tuple: one => o22 => (+v3 = Nat.add(C.Sites.count(f, Ps.Lvs.append(xs, [Ps.Lv.first(l2)]), 1n+Ps.Held.count(xs)), u); Site.make(Fl.Way.frame{}, f, xs, l2, Ps.Code.gives(f), h, ns, E, kd, u, Ps.Code.sites(c2, ls, n), St.Code.blocks(c2, Fa.Place{h, ns}, ls, n, 1n+v3), k12, {==}, F.push.caught(f, as, c2, kd, ls, g, k), o12, one, each.is(f, h, ns, E, kd, ys, m, u, Ps.Code.gives(f), k12, o12), each.is(c2, h, ns, E, kd, ls, n, 1n+Nat.add(C.Sites.count(f, ys, m), u), l, k22, o22))); \{}}; \{}}; \{}} : @k3: K.P2(F.Fit(f, kd, Ps.Lvs.append(xs, [Ps.Lv.first(l2)]), Ps.Code.gives(f)), F.Fit(c2, kd, ls, l2)) -> @o3: K.P2(Owns(Ps.Code.sites(f, Ps.Lvs.append(xs, [Ps.Lv.first(l2)]), 1n+Ps.Held.count(xs)), h, u, E), Owns(Con{Ps.Site{Fl.Way.frame{}, f, xs, l2, Ps.Code.gives(f)}, Ps.Code.sites(c2, ls, n)}, h, Nat.add(C.Sites.count(f, Ps.Lvs.append(xs, [Ps.Lv.first(l2)]), 1n+Ps.Held.count(xs)), u), E)) -> Each(List.append(&2, Ps.Site, Ps.Code.sites(f, Ps.Lvs.append(xs, [Ps.Lv.first(l2)]), 1n+Ps.Held.count(xs)), Con{Ps.Site{Fl.Way.frame{}, f, xs, l2, Ps.Code.gives(f)}, Ps.Code.sites(c2, ls, n)}), St.Site.blocks(f, Fa.Place{h, ns}, Fl.Way.frame{}, Ps.Lvs.append(xs, [Ps.Lv.first(l2)]), 1n+Ps.Held.count(xs), u, St.Code.blocks(f, Fa.Place{h, ns}, Ps.Lvs.append(xs, [Ps.Lv.first(l2)]), 1n+Ps.Held.count(xs), u), v2 => St.Code.blocks(c2, Fa.Place{h, ns}, ls, n, v2)), u, h, ns, E, kd)}({\{Tuple: e2 => \{Tuple: a2 => b2 => ((%Equal.sym(Bool, Ps.Code.gives(f), g, e2) : F.Fit(f, kd, ys2, _); a2), b2); \{}}; \{}} : @p2: K.P3({Ps.Code.gives(f) == g : Bool}, F.Fit(f, kd, ys2, g), F.Fit(c2, kd, ls, l2)) -> K.P2(F.Fit(f, kd, ys2, Ps.Code.gives(f)), F.Fit(c2, kd, ls, l2))}(F.push.fit(f, as, c2, kd, ls, g, k)), owns.app(Ps.Code.sites(f, ys2, m2), Con{Ps.Site{Fl.Way.frame{}, f, xs, l2, Ps.Code.gives(f)}, Ps.Code.sites(c2, ls, n)}, h, u, E, o))
    case Cd.Code.clo{+d, +f, +as, +c2}:
      +xs2 = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n)
      +ys3 = Ps.Lvs.append(xs2, [Ps.Lv.first(False{})])
      {\{Tuple: e3 => +k13 => \{Tuple: +o13 => \{Tuple: one2 => _ => Site.make(Fl.Way.fun{d}, f, xs2, False{}, False{}, h, ns, E, kd, u, Nil{}, Nil{}, k13, e3, F.clo.caught(d, f, as, c2, kd, ls, g, k), o13, one2, each.is(f, h, ns, E, kd, Ff.Lvs.of(ls, as, False{}), 1n+Ff.Lvs.count(ls, as, 1n), u, Ps.Code.gives(f), k13, o13), Unit{}); \{}}; \{}}; \{}} : @k23: K.P2({False{} == Ps.Code.gives(f) : Bool}, F.Fit(f, kd, Ps.Lvs.append(xs2, [Ps.Lv.first(False{})]), Ps.Code.gives(f))) -> @o23: K.P2(Owns(Ps.Code.sites(f, Ps.Lvs.append(xs2, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs2)), h, u, E), Owns([Ps.Site{Fl.Way.fun{d}, f, xs2, False{}, False{}}], h, Nat.add(C.Sites.count(f, Ps.Lvs.append(xs2, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs2)), u), E)) -> Each(List.append(&2, Ps.Site, Ps.Code.sites(f, Ps.Lvs.append(xs2, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs2)), [Ps.Site{Fl.Way.fun{d}, f, xs2, False{}, False{}}]), St.Site.blocks(f, Fa.Place{h, ns}, Fl.Way.fun{d}, Ps.Lvs.append(xs2, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs2), u, St.Code.blocks(f, Fa.Place{h, ns}, Ps.Lvs.append(xs2, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs2), u), v4 => Nil{}), u, h, ns, E, kd)}(hold.fits(f, c2, kd, ls, ys3, g, F.clo.fit(d, f, as, c2, kd, ls, g, k)), owns.app(Ps.Code.sites(f, ys3, 1n+Ps.Held.count(xs2)), [Ps.Site{Fl.Way.fun{d}, f, xs2, False{}, False{}}], h, u, E, o))
    case Cd.Code.exp{+f, +as, +c2}:
      +xs3 = Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n)
      {\{Tuple: e4 => +k14 => \{Tuple: +o14 => \{Tuple: one3 => _ => Site.make(Fl.Way.exp{}, f, xs3, False{}, False{}, h, ns, E, kd, u, Nil{}, Nil{}, k14, e4, F.exp.caught(f, as, c2, kd, ls, g, k), o14, one3, each.is(f, h, ns, E, kd, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), Ff.Lvs.count(ls, as, 0n), u, Ps.Code.gives(f), k14, o14), Unit{}); \{}}; \{}}; \{}} : @k24: K.P2({False{} == Ps.Code.gives(f) : Bool}, F.Fit(f, kd, xs3, Ps.Code.gives(f))) -> @o24: K.P2(Owns(Ps.Code.sites(f, xs3, Ps.Held.count(xs3)), h, u, E), Owns([Ps.Site{Fl.Way.exp{}, f, xs3, False{}, False{}}], h, Nat.add(C.Sites.count(f, xs3, Ps.Held.count(xs3)), u), E)) -> Each(List.append(&2, Ps.Site, Ps.Code.sites(f, xs3, Ps.Held.count(xs3)), [Ps.Site{Fl.Way.exp{}, f, xs3, False{}, False{}}]), St.Site.blocks(f, Fa.Place{h, ns}, Fl.Way.exp{}, xs3, Ps.Held.count(xs3), u, St.Code.blocks(f, Fa.Place{h, ns}, xs3, Ps.Held.count(xs3), u), v5 => Nil{}), u, h, ns, E, kd)}(hold.fits(f, c2, kd, ls, xs3, g, F.exp.fit(f, as, c2, kd, ls, g, k)), owns.app(Ps.Code.sites(f, xs3, Ps.Held.count(xs3)), [Ps.Site{Fl.Way.exp{}, f, xs3, False{}, False{}}], h, u, E, o))
    case Cd.Code.tup{+q, +a, +b, +c2}:
      each.is(c2, h, ns, E, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u, g, F.tup.fit(q, a, b, c2, kd, ls, n, g, k), o)
    case Cd.Code.con{+a, +b, +c2}:
      each.is(c2, h, ns, E, kd, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, u, g, F.con.fit(a, b, c2, kd, ls, n, g, k), o)
    case Cd.Code.pap{+j, +q, +a, +c2}:
      each.is(c2, h, ns, E, kd, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, u, g, F.pap.fit(j, q, a, c2, kd, ls, n, g, k), o)
    case Cd.Code.cut{+as, +c2}:
      each.is(c2, h, ns, E, kd, Ps.Atoms.lvs(ls, as), n, u, g, F.cut.fit(as, c2, kd, ls, g, k), o)
    case Cd.Code.more{+a, +c1, +c2}:
      +hs = Ps.Atom.fill(ls, a)
      {\{Ps.Lv.con: _ => _ => _ => k4 => o5 => each.is(c1, h, ns, E, kd, hs, n, u, g, k4, o5); \{Ps.Lv.list: \{Fl.Atom.imm: _ => _ => k4 => o5 => each.is(c2, h, ns, E, kd, ls, n, u, g, k4, o5); \{Fl.Atom.loc: _ => _ => k4 => o5 => both.go(c1, c2, h, ns, E, kd, hs, n, ls, n, u, g, k4, owns.app(Ps.Code.sites(c1, hs, n), Ps.Code.sites(c2, ls, n), h, u, E, o5), k1 => o1 => each.is(c1, h, ns, E, kd, hs, n, u, g, k1, o1), (k2 => o2 => each.is(c2, h, ns, E, kd, ls, n, Nat.add(C.Sites.count(c1, hs, n), u), g, k2, o2))); \{}}}; \{Ps.Lv.term: +w225 => k4 => o5 => Empty.absurd(Each(Ps.More.sites(Ps.Lv.term{w225}, z3 => Ps.Code.sites(c1, hs, n), z3 => Ps.Code.sites(c2, ls, n)), St.More.blocks(Ps.Lv.term{w225}, z3 => St.Code.blocks(c1, Fa.Place{h, ns}, hs, n, u), z3 => St.Code.blocks(c2, Fa.Place{h, ns}, ls, n, C.More.next(Ps.Lv.term{w225}, C.Sites.count(c1, hs, n), u))), u, h, ns, E, kd), k4); \{}}}} : @l3: Ps.Lv -> @k4: F.More.of(l3, F.Fit(c1, kd, hs, g), F.Fit(c2, kd, ls, g)) -> @o5: Pr.Has(Ps.Sites.specs(Ps.More.sites(l3, z4 => Ps.Code.sites(c1, hs, n), z4 => Ps.Code.sites(c2, ls, n)), h, u), E) -> Each(Ps.More.sites(l3, z4 => Ps.Code.sites(c1, hs, n), z4 => Ps.Code.sites(c2, ls, n)), St.More.blocks(l3, z4 => St.Code.blocks(c1, Fa.Place{h, ns}, hs, n, u), z4 => St.Code.blocks(c2, Fa.Place{h, ns}, ls, n, C.More.next(l3, C.Sites.count(c1, hs, n), u))), u, h, ns, E, kd)}(Ps.Atom.lv(ls, a), F.test.fit(a, c1, c2, kd, ls, g, k), o)
    case Cd.Code.open{+a, +c2}:
      +l = Ps.Atom.lv(ls, a)
      {\{Ps.Lv.con: _ => _ => _ => o6 => k5 => k5(o6); \{Ps.Lv.list: _ => _ => o6 => k5 => k5(o6); \{Ps.Lv.term: _ => o6 => k5 => k5(o6); \{}}}} : @l4: Ps.Lv -> @o6: Pr.Has(Ps.Sites.specs(Ps.Open.sites(l4, n, es => m4 => Ps.Code.sites(c2, Ps.Lvs.append(ls, es), m4)), h, u), E) -> @k5: (@o6: Owns(Ps.Code.sites(c2, Ps.Lvs.append(ls, F.Open.levels(l4, n)), Ff.Open.count(l4, n)), h, u, E) -> Goal(c2, h, ns, E, kd, Ps.Lvs.append(ls, F.Open.levels(l4, n)), Ff.Open.count(l4, n), u)) -> Each(Ps.Open.sites(l4, n, es => m4 => Ps.Code.sites(c2, Ps.Lvs.append(ls, es), m4)), St.Open.blocks(l4, n, es => m4 => St.Code.blocks(c2, Fa.Place{h, ns}, Ps.Lvs.append(ls, es), m4, u)), u, h, ns, E, kd)}(l, o, o2 => each.is(c2, h, ns, E, kd, Ps.Lvs.append(ls, F.Open.levels(l, n)), Ff.Open.count(l, n), u, g, F.open.fit(a, c2, kd, ls, n, g, k), o2))
    case Cd.Code.split{+q, +a, +c2}:
      +ys = Ps.Lvs.append(ls, Ps.Lvs.terms(2n, n))
      +x = C.Atom.at(ls, a)
      apart.each(x, x, {==}, Ps.Code.sites(c2, ys, 2n+n), St.Code.blocks(c2, Fa.Place{h, ns}, ys, 2n+n, u), h, ns, E, kd, u, o, i => e => o2 => each.is(c2, h, ns, E, kd, ys, 2n+n, u, g, F.split.fit(q, a, c2, kd, ls, n, i, g, e, k), o2))
    case Cd.Code.unpair{+a, +c2}:
      +ys = Ps.Lvs.append(ls, Ps.Lvs.terms(3n, n))
      +x = C.Atom.at(ls, a)
      apart.each(x, x, {==}, Ps.Code.sites(c2, ys, 3n+n), St.Code.blocks(c2, Fa.Place{h, ns}, ys, 3n+n, u), h, ns, E, kd, u, o, i => e => o2 => each.is(c2, h, ns, E, kd, ys, 3n+n, u, g, F.unpair.fit(a, c2, kd, ls, n, i, g, e, k), o2))
    case Cd.Code.data{+a, +c2}:
      +x = C.Atom.at(ls, a)
      test.each(x, x, {==}, v => Fl.Val.is_data(v), v => Fl.Val.is_data(v), v => {==}, Ps.Code.sites(c2, ls, n), St.Code.blocks(c2, Fa.Place{h, ns}, ls, n, u), h, ns, E, kd, u, o,
        i => e => o2 => each.is(c2, h, ns, E, kd, ls, n, u, g, F.data.loc(a, c2, kd, ls, i, g, e, k), o2), v => e => p => o2 => each.is(c2, h, ns, E, kd, ls, n, u, g, F.data.imm(a, c2, kd, ls, v, g, e, p, k), o2))
    case Cd.Code.rfl{+a, +c2}:
      +x = C.Atom.at(ls, a)
      test.each(x, x, {==}, v => Fa.Val.is_rfl(v), v => Ps.Val.is_rfl(v), v => Ff.rfl.same(v), Ps.Code.sites(c2, ls, n), St.Code.blocks(c2, Fa.Place{h, ns}, ls, n, u), h, ns, E, kd, u, o,
        i => e => o2 => each.is(c2, h, ns, E, kd, ls, n, u, g, F.rfl.loc(a, c2, kd, ls, i, g, e, k), o2), v => e => p => o2 => each.is(c2, h, ns, E, kd, ls, n, u, g, F.rfl.imm(a, c2, kd, ls, v, g, e, p, k), o2))
    case Cd.Code.mat{+a, +j, +c1, +c2}:
      {\{Fl.Atom.loc: +i2 => +e5 => o4 => (+v6 = Nat.add(C.Sites.count(c1, ls, n), u); both.go(c1, c2, h, ns, E, kd, ls, n, ls, n, u, g, F.mat.loc(a, j, c1, c2, kd, ls, i2, g, e5, k), owns.app(Ps.Code.sites(c1, ls, n), Ps.Code.sites(c2, ls, n), h, u, E, o4), k1 => o1 => each.is(c1, h, ns, E, kd, ls, n, u, g, k1, o1), (k2 => o2 => each.is(c2, h, ns, E, kd, ls, n, v6, g, k2, o2)))); \{Fl.Atom.imm: \{Fl.Val.lab: +q2 => +e5 => o4 => By.bool(Sd.Name.is_eq(q2, j), hit => @f2: K.Data.if(hit, F.Fit(c1, kd, ls, g), F.Fit(c2, kd, ls, g)) -> @o25: Pr.Has(Ps.Sites.specs(Ps.Sites.if(hit, z2 => Ps.Code.sites(c1, ls, n), z2 => Ps.Code.sites(c2, ls, n)), h, u), E) -> Each(Ps.Sites.if(hit, z2 => Ps.Code.sites(c1, ls, n), z2 => Ps.Code.sites(c2, ls, n)), St.Blocks.if(hit, z2 => St.Code.blocks(c1, Fa.Place{h, ns}, ls, n, u), z2 => St.Code.blocks(c2, Fa.Place{h, ns}, ls, n, u)), u, h, ns, E, kd), f2 => o25 => each.is(c1, h, ns, E, kd, ls, n, u, g, f2, o25), f2 => o25 => each.is(c2, h, ns, E, kd, ls, n, u, g, f2, o25))(F.mat.lab(a, j, c1, c2, kd, ls, q2, g, e5, k))(o4); \{Fl.Val.rfl: +e5 => o4 => Unit{}; \{Fl.Val.opq: +e5 => o4 => Unit{}; \{Fl.Val.tup: _ => _ => _ => +e5 => o4 => Unit{}; \{Fl.Val.ctor: _ => _ => +e5 => o4 => Unit{}; \{Fl.Val.nat: _ => +e5 => o4 => Unit{}; \{Fl.Val.u32: _ => +e5 => o4 => Unit{}; \{Fl.Val.word: _ => _ => +e5 => o4 => Unit{}; \{Fl.Val.odd: _ => +e5 => o4 => Unit{}; \{Fl.Val.fun: _ => _ => +e5 => o4 => Unit{}; \{Fl.Val.exp: _ => _ => +e5 => o4 => Unit{}; \{Fl.Val.nil: +e5 => o4 => Unit{}; \{Fl.Val.con: _ => _ => +e5 => o4 => Unit{}; \{}}}}}}}}}}}}}}; \{}}} : @x2: Fl.Atom -> @+e5: {C.Atom.at(ls, a) == x2 : Fl.Atom} -> @o4: Pr.Has(Ps.Sites.specs(Ps.Mat.sites(x2, j, z => Ps.Code.sites(c1, ls, n), z => Ps.Code.sites(c2, ls, n)), h, u), E) -> Each(Ps.Mat.sites(x2, j, z => Ps.Code.sites(c1, ls, n), z => Ps.Code.sites(c2, ls, n)), St.Mat.blocks(x2, j, z => St.Code.blocks(c1, Fa.Place{h, ns}, ls, n, u), z => St.Code.blocks(c2, Fa.Place{h, ns}, ls, n, C.Mat.next(x2, C.Sites.count(c1, ls, n), u))), u, h, ns, E, kd)}(C.Atom.at(ls, a), {==}, o)
    case Cd.Code.case{+a, +j, +r, +c1, +c2}:
      +hs = Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n))
      +p = Nat.add(r, 1n+n)
      {\{Fl.Atom.loc: +i3 => +e6 => o7 => (+hs2 = Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)); +p3 = Nat.add(r, 1n+n); both.go(c1, c2, h, ns, E, kd, hs2, p3, ls, 1n+n, u, g, F.case.fit(a, j, r, c1, c2, kd, ls, 1n+n, i3, g, e6, k), owns.app(Ps.Code.sites(c1, hs2, p3), Ps.Code.sites(c2, ls, 1n+n), h, u, E, o7), k1 => o1 => each.is(c1, h, ns, E, kd, hs, p, u, g, k1, o1), k2 => o2 => each.is(c2, h, ns, E, kd, ls, 1n+n, Nat.add(C.Sites.count(c1, hs, p), u), g, k2, o2))); \{Fl.Atom.imm: _ => +e6 => o7 => Unit{}; \{}}} : @x3: Fl.Atom -> @+e6: {C.Atom.at(ls, a) == x3 : Fl.Atom} -> @o7: Pr.Has(Ps.Sites.specs(Ps.Apart.sites(x3, z6 => List.append(&2, Ps.Site, Ps.Code.sites(c1, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), Nat.add(r, 1n+n)), Ps.Code.sites(c2, ls, 1n+n))), h, u), E) -> Each(Ps.Apart.sites(x3, z6 => List.append(&2, Ps.Site, Ps.Code.sites(c1, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), Nat.add(r, 1n+n)), Ps.Code.sites(c2, ls, 1n+n))), St.Apart.blocks(x3, z6 => St.Blocks.app(St.Code.blocks(c1, Fa.Place{h, ns}, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), Nat.add(r, 1n+n), u), St.Code.blocks(c2, Fa.Place{h, ns}, ls, 1n+n, Nat.add(C.Sites.count(c1, Ps.Lvs.append(ls, Ps.Lvs.terms(r, 1n+n)), Nat.add(r, 1n+n)), u)))), u, h, ns, E, kd)}(C.Atom.at(ls, a), {==}, o)
