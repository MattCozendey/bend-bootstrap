# flat: each plain block is right
# ===============================
#
# The blocks of a side of a def are the first one, those that Flat writes itself, and one for
# each site of the code (run_places.bend). Here all of them are joined to the laws of
# run_spec.bend.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Ktp
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/kit.bend as Kt
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Build/program.bend as Bp
import ../../Runtime/impl.bend as Rt
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/run_known.bend as Rn
import ../../Drive/proofs/prog_homes.bend as H
import ../../Drive/proofs/call_defs.bend as Df
import ../../Drive/proofs/made_last.bend as Ml
import ../../Drive/proofs/tab_kit.bend as B
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./plain.bend as Pl
import ./run_kind.bend as K
import ./run_spec.bend as Pr
import ./run_special.bend as Sp
import ./run_code.bend as C
import ./run_sites.bend as St
import ./run_shapes.bend as Sh
import ./run_places.bend as Pa
import ./run_here.bend as He
import ./run_done.bend as Do
# these files fill the laws of run_kind.bend and run_special.bend
import ./special_args.bend as Sa
import ../../Build/proofs/whole.bend as Bw

# Sites
# -----

def done.mk(-p: Fs.Prog, -E: D.Env, -f: Nt.Fn, -b: Fl.Block, +t: Dr.Tpl, +c: Fl.Code, at: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, e: {b == Dr.Tpl.block(t, f, c) : Fl.Block}, r: N.Block.right(p, E, f, t, c)) -> Pr.Done(p, E, f, b):
  (t, (c, ((at, e), r)))

def in.eq(-b: Fl.Block, -x: Fl.Block, -E: D.Env, -p: Fs.Prog, e: {b == x : Fl.Block}, h: Pr.Block.in(b, E, p)) -> Pr.Block.in(x, E, p):
  %e : Pr.Block.in(_, E, p)
  h

def said.tpl(-E: D.Env, -g: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -e: Bool, s: He.Said(E, g, t, l, e)) -> {D.Spec.at(E, g) == Some{t} : Maybe<&2, Dr.Tpl>}:
  (a, _) = s
  a

# the block of a site, by its way
def way.right(~limits: Cfg.Limits, w: Fl.Way, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat, hc: Sh.Caught(xs, Pa.Site.from(w)),
  s: He.Said(E, g, Ps.Way.tpl(w, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Code.gives(f)), k: Do.Known(f, E, p, h, ns, Pa.Site.levels(w, xs, l), Pa.Site.count(w, xs), u, Ps.Code.gives(f))) ->
  N.Block.right(p, E, g, Ps.Way.tpl(w, f, xs), C.Code.plain(f, Fa.Place{h, ns}, Pa.Site.levels(w, xs, l), Pa.Site.count(w, xs), u)):
  match w:
    case Fl.Way.frame{}:
      Do.frame.right(~limits, f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u, hc, s, k)
    case Fl.Way.fun{+q}:
      Do.fun.right(~limits, q, f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u, hc, s, k)
    case Fl.Way.exp{}:
      Do.exp.right(~limits, f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u, hc, s, k)
    case Fl.Way.run{}:
      Do.run.right(~limits, f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u, hc, s, k)

def site.done(~limits: Cfg.Limits, s: Ps.Site, +b: Fl.Block, +v: Nat, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), i: Pa.Site.is(s, b, v, h, ns, E, D.Env.defs(E)), within: Pr.Block.in(b, E, p)) ->
  Pr.Done(p, E, Nt.Home.fn(h, v), b):
  match s:
    case Ps.Site{+w, +f, +xs, +l, _}:
      (+u, (+e, (fit, (+said, (own, c))))) = i
      +g = Nt.Home.fn(h, v)
      +pc = C.Code.plain(f, Fa.Place{h, ns}, Pa.Site.levels(w, xs, l), Pa.Site.count(w, xs), u)
      +x = {Fl.Block{g, w, Pa.Site.count(w, xs), pc} : Fl.Block}
      done.mk(p, E, g, b, Ps.Way.tpl(w, f, xs), pc, said.tpl(E, g, Ps.Way.tpl(w, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Code.gives(f), said), Equal.trans(Fl.Block, b, x, Dr.Tpl.block(Ps.Way.tpl(w, f, xs), g, pc), e, Pa.tpl.site(w, f, xs, g, pc)),
        way.right(~limits, w, f, xs, l, g, p, E, h, ns, infos, calls, trees, u, c, said, (fit, (own, in.eq(b, x, E, p, e, within)))))

# the block i of those of the sites ss, which have the numbers from u on
def each.done(~limits: Cfg.Limits, ss: List<&2, Ps.Site>, bs: List<&2, Fl.Block>, i: Nat, +u: Nat, +b: Fl.Block, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E),
  a: Pa.Each(ss, bs, u, h, ns, E, D.Env.defs(E)), has: {List.get(&2, Fl.Block, bs, i) == Some{b} : Maybe<&2, Fl.Block>}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Home.fn(h, Nat.add(i, u)), b):
  match ss bs i:
    case Nil{} Nil{} +j:
      B.none.some(Fl.Block, Pr.Done(p, E, Nt.Home.fn(h, Nat.add(j, u)), b), b, has)
    case Nil{} Con{_, _} +j:
      Empty.absurd(Pr.Done(p, E, Nt.Home.fn(h, Nat.add(j, u)), b), a)
    case Con{_, _} Nil{} +j:
      Empty.absurd(Pr.Done(p, E, Nt.Home.fn(h, Nat.add(j, u)), b), a)
    case Con{s, _} Con{+x, _} 0n:
      (a1, _) = a
      +e = {B.some.inj(Fl.Block, x, b, has) : {x == b : Fl.Block}}
      site.done(~limits, s, b, u, h, ns, E, p, infos, calls, trees, (%e : Pa.Site.is(s, _, u, h, ns, E, D.Env.defs(E)); a1), within)
    case Con{_, ss2} Con{_, bs2} 1n+(+j):
      (_, a2) = a
      %Ktp.add.succ(j, u) : Pr.Done(p, E, Nt.Home.fn(h, _), b)
      each.done(~limits, ss2, bs2, j, 1n+u, b, h, ns, E, p, infos, calls, trees, a2, has, within)

# Homes
# -----

# E has a def for the name k
def Known.name(-E: D.Env, -k: List<&2, Word(8n)>) -> Data:
  R.True(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, S.Env.names(E))))

def at.known(-E: D.Env, -k: List<&2, Word(8n)>, -d: Bk.Def, at: S.Def.at(D.Env.book(E), k, d)) -> Known.name(E, k):
  Equal.cong(Maybe<&2, Bk.Def>, Bool, m => Maybe.is_some(&2, Bk.Def, m), Nm.Trie.get(Bk.Def, k, S.Env.names(E)), Some{d}, at)

def or.not(a: Bool, -b: Bool, t: R.True(a), h: R.True(Bool.or(Bool.not(a), b))) -> R.True(b):
  match a:
    case True{}:
      h
    case False{}:
      B.ff(R.True(b), t)

# a code that names a function of k can only do it when the program has its home
def fn.home(+s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +E: D.Env, +ps: List<&2, Fs.Part>, n: Known.name(E, k), h: R.True(H.Fn.in(Nt.Fn.def{s, k, u}, S.Env.names(E), ps))) -> R.True(Fs.Parts.has(ps, Nt.Home.def{s, k})):
  or.not(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, S.Env.names(E))), Fs.Parts.has(ps, Nt.Home.def{s, k}), n, h)

# the code that makes a list goes on to what comes after it
def list.in(as: List<&2, Fl.Atom>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, -Q: Type, f: @+a: Fl.Atom -> @+m: Nat -> @h: R.True(H.Code.in(go(a)(m), bk, ps)) -> Q, h: R.True(H.Code.in(Fa.Atoms.list(as, n, go), bk, ps))) -> Q:
  match as:
    case Nil{}:
      f(Fl.Atom.imm{Fl.Val.nil{}})(n)(h)
    case Con{+a, rest}:
      list.in(rest, n, q => +m => Fl.Code.op{Fl.Op.con{a, q}, go(Fl.Atom.loc{m})(1n+m)}, bk, ps, Q,
        q => m => i => f(Fl.Atom.loc{m})(1n+m)(B.and.r(H.Op.in(Fl.Op.con{a, q}, bk, ps), H.Code.in(go(Fl.Atom.loc{m})(1n+m), bk, ps), i)), h)

# the code that gives the arguments of k to its tree names this tree
def args.home(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +n: Nat, +E: D.Env, +ps: List<&2, Fs.Part>, e: Known.name(E, k), h: R.True(H.Code.in(Fa.Args.code(k, ds, xs, n), S.Env.names(E), ps))) -> R.True(Fs.Parts.has(ps, Nt.Home.def{Nt.Side.tree{}, k})):
  list.in(Fa.Args.zip(ds, xs), n, q => m => Fl.Code.jump{Nt.Fn.tree(k), [q]}, S.Env.names(E), ps, R.True(Fs.Parts.has(ps, Nt.Home.def{Nt.Side.tree{}, k})),
    q => m => i => fn.home(Nt.Side.tree{}, k, 0n, E, ps, e, B.and.l(H.Fn.in(Nt.Fn.tree(k), S.Env.names(E), ps), H.Atoms.in([q], S.Env.names(E), ps), i)), h)

# Calls
# -----

# a def that is no function: its block has the code of K
def run.first(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +c: Cd.Code, +b: Fl.Block, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == Nil{} : List<&2, Bool>},
  first: R.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(Cd.Def.run{k, c}, E, k)} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(E, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}),
  fit: Sh.Fit(c, D.Env.defs(E), He.none.levels(), False{}), own: Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, He.none.levels(), 0n), Nt.Home.def{Nt.Side.call{}, k}, 1n), E),
  +e: {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, He.none.levels(), 0n, 1n)} == b : Fl.Block}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.call(k), b):
  (at, (ev, eg)) = first
  +o = {Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns} : Fa.Place}
  +pc = C.Code.plain(c, o, He.none.levels(), 0n, 1n)
  +x = {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, pc} : Fl.Block}
  +t = Dr.Def.entry(Nil{}, c)
  +a2 = {(%na : {D.Spec.at(E, Nt.Fn.call(k)) == Some{Dr.Def.entry(_, c)} : Maybe<&2, Dr.Tpl>}; at) : {D.Spec.at(E, Nt.Fn.call(k)) == Some{t} : Maybe<&2, Dr.Tpl>}}
  done.mk(p, E, Nt.Fn.call(k), b, t, pc, a2, Equal.sym(Fl.Block, x, b, e),
    Do.none.right(~limits, c, False{}, Nt.Fn.call(k), p, E, Nt.Home.def{Nt.Side.call{}, k}, ns, infos, calls, trees, 1n, (a2, (eg, ev)), (fit, (own, in.eq(b, x, E, p, Equal.sym(Fl.Block, x, b, e), within)))))

# what E says of the tree side of the function k, and the block tree(k,3) of p
def tree.of(-p: Fs.Prog, -E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, trees: Pr.Trees(p, E), hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, h: R.True(Fs.Parts.has(S.Prog.parts(p), Nt.Home.def{Nt.Side.tree{}, k}))) ->
  R.P2(Sp.Fun.tree(E, k, dead, c), Pr.Joined.in(p, k)):
  trees(k)(dead)(c)(hd)(h)

def tree.one(-p: Fs.Prog, -E: D.Env, -k: List<&2, Word(8n)>, -dead: Bool, -c: Cd.Code, h: R.P2(Sp.Fun.tree(E, k, dead, c), Pr.Joined.in(p, k))) -> Sp.Fun.tree(E, k, dead, c):
  (a, _) = h
  a

def tree.two(-p: Fs.Prog, -E: D.Env, -k: List<&2, Word(8n)>, -dead: Bool, -c: Cd.Code, h: R.P2(Sp.Fun.tree(E, k, dead, c), Pr.Joined.in(p, k))) -> Pr.Joined.in(p, k):
  (_, a) = h
  a

def some.args(-ds: List<&2, Bool>, -d: Bool, h: Df.Starts(ds, d)) -> R.True(Nat.is_lt(0n, List.length(&2, Bool, ds))):
  (rest, e) = h
  %Equal.sym(List<&2, Bool>, ds, Con{d, rest}, e) : R.True(Nat.is_lt(0n, List.length(&2, Bool, _)))
  {==}

# a function: its block makes the list of the arguments
def fun.first(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +b: Fl.Block, +ds: List<&2, Bool>, +E: D.Env, +p: Fs.Prog, calls: S.Entries(E), trees: Pr.Trees(p, E), +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, +kn: Known.name(E, k),
  +na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == ds : List<&2, Bool>}, at: {D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(Cd.Def.fun{k, dead, c}, E, k)} : Maybe<&2, Dr.Tpl>}, one: R.True(Nat.is_lt(0n, List.length(&2, Bool, ds))),
  +e: {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))} == b : Fl.Block}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.call(k), b):
  +n = List.length(&2, Bool, ds)
  +pc = Fa.Args.code(k, ds, Fa.Atoms.levels(n, 0n), n)
  +x = {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n, pc} : Fl.Block}
  +t = R.Call.tpl(Cd.Def.fun{k, dead, c}, E, k)
  +ex = Equal.sym(Fl.Block, x, b, e)
  +w = {in.eq(b, x, E, p, ex, within) : R.True(H.Code.in(pc, S.Env.names(E), S.Prog.parts(p)))}
  done.mk(p, E, Nt.Fn.call(k), b, t, pc, at,
    Equal.trans(Fl.Block, b, x, Dr.Tpl.block(t, Nt.Fn.call(k), pc), ex, (%Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)), ds, na) : {x == Dr.Tpl.block(Dr.Def.entry(_, c), Nt.Fn.call(k), pc) : Fl.Block};
      Equal.cong(Nat, Fl.Block, m => Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, m, pc}, n, Dr.Tab.vals(Dr.Tab.args(n)), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(n)), n, Pa.tab.vals(n))))),
    Sp.entry.right(E, k, dead, c, hd, tree.one(p, E, k, dead, c, tree.of(p, E, k, dead, c, trees, hd, args.home(k, ds, Fa.Atoms.levels(n, 0n), n, E, S.Prog.parts(p), kn, w))), ds, na, one, calls, p))

# Values
# ------

def Part(-ds: List<&2, Bool>, -k: List<&2, Word(8n)>, -j: Nat, -all: List<&2, Bool>, -u: Nat, -b: Fl.Block) -> Data:
  Sigma<&2, &2, Bool, d => Sigma<&2, &2, List<&2, Bool>, rest => R.P3({List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}, {List.length(&2, Bool, ds) == 1n+Nat.add(u, List.length(&2, Bool, rest)) : Nat},
    {Fl.Block{Nt.Fn.value(k, j), Fl.Way.fun{d}, 1n+j, Fa.Val.code(Fa.Bools.is_nil(rest), k, j, all)} == b : Fl.Block})>>

def part.next(+d: Bool, +rest: List<&2, Bool>, -k: List<&2, Word(8n)>, -j: Nat, -all: List<&2, Bool>, +u: Nat, -b: Fl.Block, h: Part(rest, k, j, all, u, b)) -> Part(Con{d, rest}, k, j, all, 1n+u, b):
  (e, (+r, (g, (ln, x)))) = h
  (e, (r, (g, (Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, rest), 1n+Nat.add(u, List.length(&2, Bool, r)), ln), x))))

# the block u of the value of k, after i others
def vals.get(ds: List<&2, Bool>, u: Nat, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, -b: Fl.Block, has: {List.get(&2, Fl.Block, Fa.Vals.blocks(ds, k, i, all), u) == Some{b} : Maybe<&2, Fl.Block>}) -> Part(ds, k, Nat.add(u, i), all, u, b):
  match ds u:
    case Nil{} +j:
      B.none.some(Fl.Block, Part(Nil{}, k, Nat.add(j, i), all, j, b), b, has)
    case Con{+d, +rest} 0n:
      (d, (rest, ({==}, ({==}, B.some.inj(Fl.Block, Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)}, b, has)))))
    case Con{+d, +rest} 1n+(+j):
      %Ktp.add.succ(j, i) : Part(Con{d, rest}, k, _, all, 1n+j, b)
      part.next(d, rest, k, Nat.add(j, 1n+i), all, j, b, vals.get(rest, j, k, 1n+i, all, b, has))

def last.lt(u: Nat, +m: Nat) -> R.True(Nat.is_lt(u, Nat.add(u, 1n+m))):
  match u:
    case 0n:
      {==}
    case 1n+p:
      last.lt(p, m)

# the template of such a block
def value.at(~limits: Cfg.Limits, E: D.Env, +k: List<&2, Word(8n)>, +u: Nat, +ds: List<&2, Bool>, +d: Bool, na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == ds : List<&2, Bool>}, g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}) ->
  {D.Spec.at(E, Nt.Fn.value(k, u)) == Some{Dr.Def.part(k, d, u, ds)} : Maybe<&2, Dr.Tpl>}:
  match E:
    case D.Env{+bk, +ts}:
      %Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(~limits, bk, k)), ds, na) : {D.Tpl.or(D.Value.tpl(_, k, u), z => D.Spec.find(ts, Nt.Fn.value(k, u))) == Some{Dr.Def.part(k, d, u, ds)} : Maybe<&2, Dr.Tpl>}
      %Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, ds, u), Some{d}, g) : {D.Tpl.or(D.Value.tpl.of(_, k, u, ds), z => D.Spec.find(ts, Nt.Fn.value(k, u))) == Some{Dr.Def.part(k, d, u, ds)} : Maybe<&2, Dr.Tpl>}
      {==}

def part.block(+k: List<&2, Word(8n)>, +d: Bool, +u: Nat, +ds: List<&2, Bool>, +pc: Fl.Code, -b: Fl.Block, e: {Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, 1n+u, pc} == b : Fl.Block}) -> {b == Dr.Tpl.block(Dr.Def.part(k, d, u, ds), Nt.Fn.value(k, u), pc) : Fl.Block}:
  +x = {Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, 1n+u, pc} : Fl.Block}
  Equal.trans(Fl.Block, b, x, Dr.Tpl.block(Dr.Def.part(k, d, u, ds), Nt.Fn.value(k, u), pc), Equal.sym(Fl.Block, x, b, e),
    Equal.cong(Nat, Fl.Block, m => Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, m, pc}, 1n+u, Dr.Tab.vals(Dr.Tab.args(1n+u)), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(1n+u)), 1n+u, Pa.tab.vals(1n+u))))

def part.done(~limits: Cfg.Limits, rest: List<&2, Bool>, +d: Bool, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +b: Fl.Block, +ds: List<&2, Bool>, +u: Nat, +E: D.Env, +p: Fs.Prog, calls: S.Entries(E), trees: Pr.Trees(p, E), +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, +kn: Known.name(E, k),
  +na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == ds : List<&2, Bool>}, +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}, +ln: {List.length(&2, Bool, ds) == 1n+Nat.add(u, List.length(&2, Bool, rest)) : Nat},
  +e: {Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, 1n+u, Fa.Val.code(Fa.Bools.is_nil(rest), k, u, ds)} == b : Fl.Block}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.value(k, u), b):
  match rest:
    case Nil{}:
      +pc = Fa.Val.code(True{}, k, u, ds)
      +t = Dr.Def.part(k, d, u, ds)
      done.mk(p, E, Nt.Fn.value(k, u), b, t, pc, value.at(~limits, E, k, u, ds, d, na, g), part.block(k, d, u, ds, pc, b, e),
        Ml.last.right(~limits, E, ds, k, d, u, Cd.Def.fun{k, dead, c}, p, ds, hd, na, g, (%Ktp.add.zero(u) : {List.length(&2, Bool, ds) == 1n+_ : Nat}; ln), calls))
    case Con{+r, +rest2}:
      +pc = Fa.Val.code(False{}, k, u, ds)
      +x = {Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, 1n+u, pc} : Fl.Block}
      +t = Dr.Def.part(k, d, u, ds)
      +w = {in.eq(b, x, E, p, Equal.sym(Fl.Block, x, b, e), within) : R.True(H.Code.in(pc, S.Env.names(E), S.Prog.parts(p)))}
      done.mk(p, E, Nt.Fn.value(k, u), b, t, pc, value.at(~limits, E, k, u, ds, d, na, g), part.block(k, d, u, ds, pc, b, e),
        Sp.part.right(E, k, dead, c, hd, tree.one(p, E, k, dead, c, tree.of(p, E, k, dead, c, trees, hd, args.home(k, ds, Fa.Vals.atoms(u), 1n+u, E, S.Prog.parts(p), kn, w))), ds, na, u, d, g,
          (%Equal.sym(Nat, List.length(&2, Bool, ds), 1n+Nat.add(u, 1n+List.length(&2, Bool, rest2)), ln) : R.True(Nat.is_lt(1n+u, _)); last.lt(u, List.length(&2, Bool, rest2))), p))

def value.of(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +b: Fl.Block, +ds: List<&2, Bool>, +u: Nat, +E: D.Env, +p: Fs.Prog, calls: S.Entries(E), trees: Pr.Trees(p, E), +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, +kn: Known.name(E, k),
  +na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == ds : List<&2, Bool>}, h: Part(ds, k, u, ds, u, b), within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.value(k, u), b):
  (+d, (+rest, (g, (ln, e)))) = h
  part.done(~limits, rest, d, k, dead, c, b, ds, u, E, p, calls, trees, hd, kn, na, g, ln, e, within)

# Trees
# -----

def tree.first(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +c: Cd.Code, +b: Fl.Block, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E),
  +s: He.Said(E, Nt.Fn.tree(k), Ps.Way.tpl(Fl.Way.run{}, c, Pa.Tree.levels()), D.Fit.of{False{}, [1n]}, False{}), fit: Sh.Fit(c, D.Env.defs(E), Pa.Tree.levels(), False{}), own: Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, Pa.Tree.levels(), 1n), Nt.Home.def{Nt.Side.tree{}, k}, 4n), E),
  +e: {Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Pa.Tree.levels(), 1n, 4n)} == b : Fl.Block}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.tree(k), b):
  +pc = C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Pa.Tree.levels(), 1n, 4n)
  +x = {Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, pc} : Fl.Block}
  +ex = Equal.sym(Fl.Block, x, b, e)
  done.mk(p, E, Nt.Fn.tree(k), b, Ps.Way.tpl(Fl.Way.run{}, c, Pa.Tree.levels()), pc, said.tpl(E, Nt.Fn.tree(k), Ps.Way.tpl(Fl.Way.run{}, c, Pa.Tree.levels()), D.Fit.of{False{}, [1n]}, False{}, s), ex,
    Do.run.right(~limits, c, Pa.Tree.levels(), False{}, False{}, Nt.Fn.tree(k), p, E, Nt.Home.def{Nt.Side.tree{}, k}, ns, infos, calls, trees, 4n, ({==}, ({==}, Unit{})), s, (fit, (own, in.eq(b, x, E, p, ex, within)))))

# a frame or a function that Flat writes itself
def own.done(+f: Nt.Fn, +t: Dr.Tpl, +x: Fl.Block, +b: Fl.Block, +E: D.Env, +p: Fs.Prog, at: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, q: {x == Dr.Tpl.block(t, f, Sp.Block.code(x)) : Fl.Block}, +e: {x == b : Fl.Block}, r: N.Block.right(p, E, f, t, Sp.Block.code(x))) -> Pr.Done(p, E, f, b):
  done.mk(p, E, f, b, t, Sp.Block.code(x), at, Equal.trans(Fl.Block, b, x, Dr.Tpl.block(t, f, Sp.Block.code(x)), Equal.sym(Fl.Block, x, b, e), q), r)

# tree(k,1) and tree(k,2) name tree(k,3)
def pap.home(+k: List<&2, Word(8n)>, +on: Bool, +b: Fl.Block, +E: D.Env, +p: Fs.Prog, +kn: Known.name(E, k), e: {Fa.Block.pap(k, on) == b : Fl.Block}, within: Pr.Block.in(b, E, p)) -> R.True(Fs.Parts.has(S.Prog.parts(p), Nt.Home.def{Nt.Side.tree{}, k})):
  +bk = S.Env.names(E)
  +ps = S.Prog.parts(p)
  +rest = Fa.Atoms.list([Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(on)}}, Fl.Atom.loc{0n}], 2n, q => n => Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{1n}, Fl.Atom.imm{Fl.Val.nil{}}, q]})
  fn.home(Nt.Side.tree{}, k, 3n, E, ps, kn, B.and.l(H.Fn.in(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, bk, ps), Bool.and(H.Atoms.in(Nil{}, bk, ps), H.Code.in(rest, bk, ps)), in.eq(b, Fa.Block.pap(k, on), E, p, Equal.sym(Fl.Block, Fa.Block.pap(k, on), b, e), within)))

def pap.done(+on: Bool, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +b: Fl.Block, +E: D.Env, +p: Fs.Prog, trees: Pr.Trees(p, E), +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, +kn: Known.name(E, k), own: Sp.Fun.tree(E, k, dead, c),
  at: {D.Spec.at(E, Fa.Fn.pap(k, on)) == Some{D.Tree.fun(k, on)} : Maybe<&2, Dr.Tpl>}, +e: {Fa.Block.pap(k, on) == b : Fl.Block}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Fa.Fn.pap(k, on), b):
  own.done(Fa.Fn.pap(k, on), D.Tree.fun(k, on), Fa.Block.pap(k, on), b, E, p, at, Sp.pap.block(k, on), e,
    Sp.pap.right(E, k, dead, c, hd, own, p, tree.two(p, E, k, dead, c, tree.of(p, E, k, dead, c, trees, hd, pap.home(k, on, b, E, p, kn, e, within))), on))

def some.block(-x: Fl.Block, -b: Fl.Block, h: {Some{x} == Some{b} : Maybe<&2, Fl.Block>}) -> {x == b : Fl.Block}:
  B.some.inj(Fl.Block, x, b, h)

# what E says of each of them
def tree.zero(-E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, h: Sp.Fun.tree(E, k, dead, c)) -> He.Said(E, Nt.Fn.tree(k), Ps.Way.tpl(Fl.Way.run{}, c, Pa.Tree.levels()), D.Fit.of{False{}, [1n]}, False{}):
  (a, _) = h
  a

def tree.pap(-E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, on: Bool, h: Sp.Fun.tree(E, k, dead, c)) -> {D.Spec.at(E, Fa.Fn.pap(k, on)) == Some{D.Tree.fun(k, on)} : Maybe<&2, Dr.Tpl>}:
  match on h:
    case False{} Tuple{_, Tuple{Tuple{a, _}, _}}:
      a
    case True{} Tuple{_, Tuple{_, Tuple{Tuple{a, _}, _}}}:
      a

def tree.three(-E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, h: Sp.Fun.tree(E, k, dead, c)) -> {D.Spec.at(E, Nt.Fn.def{Nt.Side.tree{}, k, 3n}) == Some{Ps.Way.tpl(Fl.Way.frame{}, c, Nil{})} : Maybe<&2, Dr.Tpl>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{a, _}, _}}}}:
      a

def tree.rest(-E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, h: Sp.Fun.tree(E, k, dead, c)) -> Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, Pa.Tree.levels(), 1n), Nt.Home.def{Nt.Side.tree{}, k}, 4n), E):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}:
      a

def add.back(i: Nat, +m: Nat) -> {Nat.add(i, m) == Nat.add(m, i) : Nat}:
  Ktp.add.comm(i, m)

# the blocks of the tree of a function
def tree.done(~limits: Cfg.Limits, u: Nat, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +b: Fl.Block, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, +kn: Known.name(E, k),
  +fit: Sh.Fit(c, D.Env.defs(E), Pa.Tree.levels(), False{}), +own: Sp.Fun.tree(E, k, dead, c),
  has: {List.get(&2, Fl.Block, Con{Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Pa.Tree.levels(), 1n, 4n)}, List.append(&2, Fl.Block, Pa.Tree.own(k), St.Code.blocks(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Pa.Tree.levels(), 1n, 4n))}, u) == Some{b} : Maybe<&2, Fl.Block>},
  within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.def{Nt.Side.tree{}, k, u}, b):
  match u:
    case 0n:
      +x = {Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Pa.Tree.levels(), 1n, 4n)} : Fl.Block}
      tree.first(~limits, k, c, b, ns, E, p, infos, calls, trees, tree.zero(E, k, dead, c, own), fit, tree.rest(E, k, dead, c, own), some.block(x, b, has), within)
    case 1n+0n:
      pap.done(False{}, k, dead, c, b, E, p, trees, hd, kn, own, tree.pap(E, k, dead, c, False{}, own), some.block(Fa.Block.pap(k, False{}), b, has), within)
    case 2n+0n:
      pap.done(True{}, k, dead, c, b, E, p, trees, hd, kn, own, tree.pap(E, k, dead, c, True{}, own), some.block(Fa.Block.pap(k, True{}), b, has), within)
    case 3n+0n:
      own.done(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Ps.Way.tpl(Fl.Way.frame{}, c, Nil{}), Pr.Joined.block(k), b, E, p, tree.three(E, k, dead, c, own), Sp.joined.block(k, c), some.block(Pr.Joined.block(k), b, has), Sp.joined.right(E, k, dead, c, hd, own, p))
    case 4n+(+i):
      %add.back(i, 4n) : Pr.Done(p, E, Nt.Fn.def{Nt.Side.tree{}, k, _}, b)
      each.done(~limits, Ps.Code.sites(c, Pa.Tree.levels(), 1n), St.Code.blocks(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Pa.Tree.levels(), 1n, 4n), i, 4n, b, Nt.Home.def{Nt.Side.tree{}, k}, ns, E, p, infos, calls, trees,
        Pa.each.is(c, Nt.Home.def{Nt.Side.tree{}, k}, ns, E, D.Env.defs(E), Pa.Tree.levels(), 1n, 4n, False{}, fit, tree.rest(E, k, dead, c, own)), has, within)

# the blocks for the calls of a def that is no function
def call.done(~limits: Cfg.Limits, u: Nat, +k: List<&2, Word(8n)>, +c: Cd.Code, +b: Fl.Block, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == Nil{} : List<&2, Bool>},
  first: R.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(Cd.Def.run{k, c}, E, k)} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(E, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}),
  +fit: Sh.Fit(c, D.Env.defs(E), Pa.Call.levels(), False{}), +own: Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, Pa.Call.levels(), 0n), Nt.Home.def{Nt.Side.call{}, k}, 1n), E),
  has: {List.get(&2, Fl.Block, Con{Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Pa.Call.levels(), 0n, 1n)}, St.Code.blocks(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Pa.Call.levels(), 0n, 1n)}, u) == Some{b} : Maybe<&2, Fl.Block>},
  within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.def{Nt.Side.call{}, k, u}, b):
  match u:
    case 0n:
      run.first(~limits, k, c, b, ns, E, p, infos, calls, trees, na, first, fit, own, some.block(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Pa.Call.levels(), 0n, 1n)}, b, has), within)
    case 1n+(+i):
      %add.back(i, 1n) : Pr.Done(p, E, Nt.Fn.def{Nt.Side.call{}, k, _}, b)
      each.done(~limits, Ps.Code.sites(c, Pa.Call.levels(), 0n), St.Code.blocks(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Pa.Call.levels(), 0n, 1n), i, 1n, b, Nt.Home.def{Nt.Side.call{}, k}, ns, E, p, infos, calls, trees,
        Pa.each.is(c, Nt.Home.def{Nt.Side.call{}, k}, ns, E, D.Env.defs(E), Pa.Call.levels(), 0n, 1n, False{}, fit, own), has, within)

# Sides
# -----

def get.eq(-xs: List<&2, Fl.Block>, -ys: List<&2, Fl.Block>, -u: Nat, -b: Fl.Block, e: {xs == ys : List<&2, Fl.Block>}, h: {List.get(&2, Fl.Block, xs, u) == Some{b} : Maybe<&2, Fl.Block>}) -> {List.get(&2, Fl.Block, ys, u) == Some{b} : Maybe<&2, Fl.Block>}:
  %e : {List.get(&2, Fl.Block, _, u) == Some{b} : Maybe<&2, Fl.Block>}
  h

# what the side s of the def k gives, when its code is d and its calls give the arguments as
def Side(-s: Nt.Side, -E: D.Env, -k: List<&2, Word(8n)>, -d: Cd.Def, -as: List<&2, Bool>, -ns: Nm.Trie<Fc.Info>, -p: Fs.Prog, -u: Nat, -b: Fl.Block) -> Type:
  @+hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>} -> @+df: K.Df(d, D.Env.defs(E)) -> @+own: Pr.Has(Ps.Side.specs(s, ns, as, d), E) ->
    @first: R.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(d, E, k)} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(E, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}) ->
    @has: {List.get(&2, Fl.Block, Pl.Side.blocks(s, ns, as, d), u) == Some{b} : Maybe<&2, Fl.Block>} -> Pr.Done(p, E, Nt.Fn.def{s, k, u}, b)

# the calls of a function have one block
def one.get(-x: Fl.Block, -b: Fl.Block, u: Nat, -Q: Nat -> Type, f: @e: {x == b : Fl.Block} -> Q(0n), h: {List.get(&2, Fl.Block, [x], u) == Some{b} : Maybe<&2, Fl.Block>}) -> Q(u):
  match u:
    case 0n:
      f(some.block(x, b, h))
    case 1n+(+i):
      B.none.some(Fl.Block, Q(1n+i), b, h)

def fun.starts(~limits: Cfg.Limits, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -dead: Bool, h: Kt.P2({k == k : List<&2, Word(8n)>}, Df.Starts(Fc.Info.args(D.Info.of(~limits, ds, k)), dead))) -> R.True(Nat.is_lt(0n, List.length(&2, Bool, Fc.Info.args(D.Info.of(~limits, ds, k))))):
  (_, a) = h
  some.args(Fc.Info.args(D.Info.of(~limits, ds, k)), dead, a)

def fun.one(~limits: Cfg.Limits, +E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +as: List<&2, Bool>, +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == as : List<&2, Bool>}) -> R.True(Nat.is_lt(0n, List.length(&2, Bool, as))):
  %na : R.True(Nat.is_lt(0n, List.length(&2, Bool, _)))
  fun.starts(~limits, D.Env.book(E), k, dead, Df.fun.flags(D.Env.book(E), k, k, dead, c, hd))

def first.at(-E: D.Env, -k: List<&2, Word(8n)>, -d: Cd.Def, h: R.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(d, E, k)} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(E, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit})) ->
  {D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(d, E, k)} : Maybe<&2, Dr.Tpl>}:
  (a, _) = h
  a

def fun.call(~limits: Cfg.Limits, +E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +as: List<&2, Bool>, +p: Fs.Prog, +u: Nat, +b: Fl.Block, calls: S.Entries(E), trees: Pr.Trees(p, E), +kn: Known.name(E, k), +na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == as : List<&2, Bool>}, within: Pr.Block.in(b, E, p),
  +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, first: R.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(Cd.Def.fun{k, dead, c}, E, k)} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(E, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}),
  has: {List.get(&2, Fl.Block, Fa.Def.call(Nm.Trie.empty{}, as, Cd.Def.fun{k, dead, c}), u) == Some{b} : Maybe<&2, Fl.Block>}) -> Pr.Done(p, E, Nt.Fn.def{Nt.Side.call{}, k, u}, b):
  +n = List.length(&2, Bool, as)
  one.get(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n, Fa.Args.code(k, as, Fa.Atoms.levels(n, 0n), n)}, b, u, v => Pr.Done(p, E, Nt.Fn.def{Nt.Side.call{}, k, v}, b),
    e => fun.first(~limits, k, dead, c, b, as, E, p, calls, trees, hd, kn, na, first.at(E, k, Cd.Def.fun{k, dead, c}, first), fun.one(~limits, E, k, dead, c, as, hd, na), e, within), has)

# a function
def fun.side(~limits: Cfg.Limits, s: Nt.Side, +E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +as: List<&2, Bool>, +ns: Nm.Trie<Fc.Info>, +p: Fs.Prog, +u: Nat, +b: Fl.Block, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +kn: Known.name(E, k),
  +na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == as : List<&2, Bool>}, within: Pr.Block.in(b, E, p)) -> Side(s, E, k, Cd.Def.fun{k, dead, c}, as, ns, p, u, b):
  match s:
    case Nt.Side.call{}:
      hd => df => own => first => has => fun.call(~limits, E, k, dead, c, as, p, u, b, calls, trees, kn, na, within, hd, first, has)
    case Nt.Side.value{}:
      hd => df => own => first => has => value.of(~limits, k, dead, c, b, as, u, E, p, calls, trees, hd, kn, na, (%Ktp.add.zero(u) : Part(as, k, _, as, u, b); vals.get(as, u, k, 0n, as, b, has)), within)
    case Nt.Side.tree{}:
      hd => df => own => first => has => tree.done(~limits, u, k, dead, c, b, ns, E, p, infos, calls, trees, hd, kn, Pa.fun.fit(k, dead, c, D.Env.defs(E), df), own,
        get.eq(Fa.Def.tree(ns, Cd.Def.fun{k, dead, c}), Con{Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Pa.Tree.levels(), 1n, 4n)}, List.append(&2, Fl.Block, Pa.Tree.own(k), St.Code.blocks(c, Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}, Pa.Tree.levels(), 1n, 4n))}, u, b,
          Pa.tree.all(k, dead, c, ns, D.Env.defs(E), df), has), within)

def no.args(~limits: Cfg.Limits, +E: D.Env, +k: List<&2, Word(8n)>, +c: Cd.Code, +as: List<&2, Bool>, hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.run{k, c}} : Maybe<&2, Cd.Def>}, na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == as : List<&2, Bool>}) -> {as == Nil{} : List<&2, Bool>}:
  +xs = Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k))
  Equal.trans(List<&2, Bool>, as, xs, Nil{}, Equal.sym(List<&2, Bool>, xs, as, na), Df.run.flags(D.Env.book(E), k, k, c, hd))

def no.vals(+as: List<&2, Bool>, -u: Nat, -k: List<&2, Word(8n)>, -b: Fl.Block, e: {as == Nil{} : List<&2, Bool>}, h: {List.get(&2, Fl.Block, Fa.Vals.blocks(as, k, 0n, as), u) == Some{b} : Maybe<&2, Fl.Block>}) -> {None{} == Some{b} : Maybe<&2, Fl.Block>}:
  %e : {List.get(&2, Fl.Block, Fa.Vals.blocks(_, k, 0n, _), u) == Some{b} : Maybe<&2, Fl.Block>}
  h

# a def that is no function
def run.side(~limits: Cfg.Limits, s: Nt.Side, +E: D.Env, +k: List<&2, Word(8n)>, +c: Cd.Code, +as: List<&2, Bool>, +ns: Nm.Trie<Fc.Info>, +p: Fs.Prog, +u: Nat, +b: Fl.Block, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E),
  +na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == as : List<&2, Bool>}, within: Pr.Block.in(b, E, p)) -> Side(s, E, k, Cd.Def.run{k, c}, as, ns, p, u, b):
  match s:
    case Nt.Side.call{}:
      hd => df => own => first => has => call.done(~limits, u, k, c, b, ns, E, p, infos, calls, trees, Df.run.flags(D.Env.book(E), k, k, c, hd), first, Pa.run.fit(k, c, D.Env.defs(E), df), own,
        get.eq(Fa.Def.call(ns, as, Cd.Def.run{k, c}), Con{Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Pa.Call.levels(), 0n, 1n)}, St.Code.blocks(c, Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}, Pa.Call.levels(), 0n, 1n)}, u, b,
          Pa.call.all(k, c, ns, as, D.Env.defs(E), df), has), within)
    case Nt.Side.value{}:
      hd => df => own => first => has => B.none.some(Fl.Block, Pr.Done(p, E, Nt.Fn.def{Nt.Side.value{}, k, u}, b), b, no.vals(as, u, k, b, no.args(~limits, E, k, c, as, hd, na), has))
    case Nt.Side.tree{}:
      hd => df => own => first => has => B.none.some(Fl.Block, Pr.Done(p, E, Nt.Fn.def{Nt.Side.tree{}, k, u}, b), b, has)

# the name in the code of a def is its own
def side.of(~limits: Cfg.Limits, d: Cd.Def, +s: Nt.Side, +E: D.Env, +k: List<&2, Word(8n)>, +as: List<&2, Bool>, +ns: Nm.Trie<Fc.Info>, +p: Fs.Prog, +u: Nat, +b: Fl.Block, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +kn: Known.name(E, k),
  +na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == as : List<&2, Bool>}, within: Pr.Block.in(b, E, p), nm: {k == Cd.Def.name(d) : List<&2, Word(8n)>}) -> Side(s, E, k, d, as, ns, p, u, b):
  match d:
    case Cd.Def.fun{+j, +dead, +c}:
      %nm : Side(s, E, k, Cd.Def.fun{_, dead, c}, as, ns, p, u, b)
      fun.side(~limits, s, E, k, dead, c, as, ns, p, u, b, infos, calls, trees, kn, na, within)
    case Cd.Def.run{+j, +c}:
      %nm : Side(s, E, k, Cd.Def.run{_, c}, as, ns, p, u, b)
      run.side(~limits, s, E, k, c, as, ns, p, u, b, infos, calls, trees, na, within)

def Pr.side.right(limits, E, k, d, at, s, ns, infos, own, calls, first, p, trees, u, b, has, within):
  +ds = D.Env.book(E)
  +at0 = {at : S.Def.at(ds, k, d)}
  +as = Dr.Info.ds(S.Def.info(~limits, ds, d))
  +cd = S.Def.code(ds, d)
  +nm = {Rn.name(~limits, ds, k, d, at0) : {k == Cd.Def.name(cd) : List<&2, Word(8n)>}}
  +hd = {Rn.code(~limits, ds, k, d, at0) : {Cd.Def.find(Bw.Book.made(ds), k) == Some{cd} : Maybe<&2, Cd.Def>}}
  side.of(~limits, cd, s, E, k, as, ns, p, u, b, infos, calls, trees, at.known(E, k, d, at0), Rn.args(~limits, ds, k, d, at0), within, nm)(hd)(K.def.kinds(ds, d, (%nm : {Cd.Def.find(Bw.Book.made(ds), _) == Some{cd} : Maybe<&2, Cd.Def>}; hd)))(own)(first)(has)

# The start of a program
# ----------------------

def Starts.own(-E: D.Env, +c: Cd.Code, +z: Nat) -> Data:
  R.P2(He.Said(E, Nt.Fn.rt{z}, Ps.Way.tpl(Fl.Way.run{}, c, Pa.Start.levels()), D.Fit.of{False{}, Ps.Held.sizes(Pa.Start.levels())}, False{}), Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, Pa.Start.levels(), 1n), Nt.Home.rt{}, 1n+z), E))

# its blocks, from the number z on
def start.done(~limits: Cfg.Limits, u: Nat, +z: Nat, +c: Cd.Code, +b: Fl.Block, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(~limits, ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +fit: Sh.Fit(c, D.Env.defs(E), Pa.Start.levels(), False{}), own: Starts.own(E, c, z),
  has: {List.get(&2, Fl.Block, Con{Fl.Block{Nt.Fn.rt{z}, Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)}, St.Code.blocks(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)}, u) == Some{b} : Maybe<&2, Fl.Block>},
  within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.rt{Nat.add(u, z)}, b):
  match u:
    case 0n:
      (+s, o) = own
      +pc = C.Code.plain(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)
      +x = {Fl.Block{Nt.Fn.rt{z}, Fl.Way.run{}, 1n, pc} : Fl.Block}
      +ex = Equal.sym(Fl.Block, x, b, some.block(x, b, has))
      done.mk(p, E, Nt.Fn.rt{z}, b, Ps.Way.tpl(Fl.Way.run{}, c, Pa.Start.levels()), pc, said.tpl(E, Nt.Fn.rt{z}, Ps.Way.tpl(Fl.Way.run{}, c, Pa.Start.levels()), D.Fit.of{False{}, Ps.Held.sizes(Pa.Start.levels())}, False{}, s), ex,
        Do.run.right(~limits, c, Pa.Start.levels(), False{}, False{}, Nt.Fn.rt{z}, p, E, Nt.Home.rt{}, ns, infos, calls, trees, 1n+z, ({==}, Unit{}), s, (fit, (o, in.eq(b, x, E, p, ex, within)))))
    case 1n+(+i):
      (_, o) = own
      %Ktp.add.succ(i, z) : Pr.Done(p, E, Nt.Fn.rt{_}, b)
      each.done(~limits, Ps.Code.sites(c, Pa.Start.levels(), 1n), St.Code.blocks(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z), i, 1n+z, b, Nt.Home.rt{}, ns, E, p, infos, calls, trees,
        Pa.each.is(c, Nt.Home.rt{}, ns, E, D.Env.defs(E), Pa.Start.levels(), 1n, 1n+z, False{}, fit, o), has, within)

def Pr.start.right(limits, E, ns, infos, own, calls, p, trees, u, b, has, within):
  +c = Pr.Start.code(E)
  +z = Rt.Rt.start()
  +kd = D.Env.defs(E)
  +h = K.start.kinds(D.Env.book(E), Pg.Program.name.main())
  start.done(~limits, u, z, c, b, ns, E, p, infos, calls, trees, Pa.start.fit(c, kd, h), own,
    get.eq(Fa.Start.flat(z, ns, c), Con{Fl.Block{Nt.Fn.rt{z}, Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)}, St.Code.blocks(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)}, u, b, Pa.start.all(c, z, ns, kd, h), has), within)
