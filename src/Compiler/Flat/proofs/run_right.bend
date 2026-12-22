# flat: each plain block is right
# ===============================
#
# The blocks of a side of a def are the first one, those that Flat writes itself, and one for
# each site of the code (run_places.bend). Here all of them are joined to the laws of
# run_spec.bend.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Build/program.bend as Bp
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
import ../../Drive/proofs/tab_nat.bend as W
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
# these files fill the laws of run_special.bend
import ./special_pap.bend as Sq
import ./special_tree.bend as Sr
import ./special_args.bend as Sa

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
def way.right(w: Fl.Way, +f: Cd.Code, +xs: List<&2, Ps.Lv>, +l: Bool, +g: Nt.Fn, +p: Fs.Prog, +E: D.Env, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +u: Nat, hc: Sh.Caught(xs, Pa.Site.from(w)),
  s: He.Said(E, g, Ps.Way.tpl(w, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Code.gives(f)), k: Do.Known(f, E, p, h, ns, Pa.Site.levels(w, xs, l), Pa.Site.count(w, xs), u, Ps.Code.gives(f))) ->
  N.Block.right(p, E, g, Ps.Way.tpl(w, f, xs), C.Code.plain(f, Fa.Place{h, ns}, Pa.Site.levels(w, xs, l), Pa.Site.count(w, xs), u)):
  match w:
    case Fl.Way.frame{}:
      Do.frame.right(f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u, hc, s, k)
    case Fl.Way.fun{+q}:
      Do.fun.right(q, f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u, hc, s, k)
    case Fl.Way.exp{}:
      Do.exp.right(f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u, hc, s, k)
    case Fl.Way.run{}:
      Do.run.right(f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u, hc, s, k)

def site.done(s: Ps.Site, +b: Fl.Block, +v: Nat, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), i: Pa.Site.is(s, b, v, h, ns, E, D.Env.defs(E)), within: Pr.Block.in(b, E, p)) ->
  Pr.Done(p, E, Nt.Home.fn(h, v), b):
  match s:
    case Ps.Site{+w, +f, +xs, +l, _}:
      (+u, (+e, (fit, (+said, (own, c))))) = i
      +g = Nt.Home.fn(h, v)
      +pc = C.Code.plain(f, Fa.Place{h, ns}, Pa.Site.levels(w, xs, l), Pa.Site.count(w, xs), u)
      +x = {Fl.Block{g, w, Pa.Site.count(w, xs), pc} : Fl.Block}
      done.mk(p, E, g, b, Ps.Way.tpl(w, f, xs), pc, said.tpl(E, g, Ps.Way.tpl(w, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Code.gives(f), said), Equal.trans(Fl.Block, b, x, Dr.Tpl.block(Ps.Way.tpl(w, f, xs), g, pc), e, Pa.tpl.site(w, f, xs, g, pc)),
        way.right(w, f, xs, l, g, p, E, h, ns, infos, calls, trees, u, c, said, (fit, (own, in.eq(b, x, E, p, e, within)))))

# the block i of those of the sites ss, which have the numbers from u on
def each.done(ss: List<&2, Ps.Site>, bs: List<&2, Fl.Block>, i: Nat, +u: Nat, +b: Fl.Block, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E),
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
      site.done(s, b, u, h, ns, E, p, infos, calls, trees, (%e : Pa.Site.is(s, _, u, h, ns, E, D.Env.defs(E)); a1), within)
    case Con{_, ss2} Con{_, bs2} 1n+(+j):
      (_, a2) = a
      %W.add.succ(j, u) : Pr.Done(p, E, Nt.Home.fn(h, _), b)
      each.done(ss2, bs2, j, 1n+u, b, h, ns, E, p, infos, calls, trees, a2, has, within)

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
def run.first(+k: List<&2, Word(8n)>, +c: Cd.Code, +b: Fl.Block, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == Nil{} : List<&2, Bool>},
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
    Do.none.right(c, False{}, Nt.Fn.call(k), p, E, Nt.Home.def{Nt.Side.call{}, k}, ns, infos, calls, trees, 1n, (a2, (eg, ev)), (fit, (own, in.eq(b, x, E, p, Equal.sym(Fl.Block, x, b, e), within)))))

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
def fun.first(+k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +b: Fl.Block, +ds: List<&2, Bool>, +E: D.Env, +p: Fs.Prog, calls: S.Entries(E), trees: Pr.Trees(p, E), +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, +kn: Known.name(E, k),
  +na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == ds : List<&2, Bool>}, at: {D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(Cd.Def.fun{k, dead, c}, E, k)} : Maybe<&2, Dr.Tpl>}, one: R.True(Nat.is_lt(0n, List.length(&2, Bool, ds))),
  +e: {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, List.length(&2, Bool, ds), Fa.Args.code(k, ds, Fa.Atoms.levels(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds))} == b : Fl.Block}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.call(k), b):
  +n = List.length(&2, Bool, ds)
  +pc = Fa.Args.code(k, ds, Fa.Atoms.levels(n, 0n), n)
  +x = {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n, pc} : Fl.Block}
  +t = R.Call.tpl(Cd.Def.fun{k, dead, c}, E, k)
  +ex = Equal.sym(Fl.Block, x, b, e)
  +w = {in.eq(b, x, E, p, ex, within) : R.True(H.Code.in(pc, S.Env.names(E), S.Prog.parts(p)))}
  done.mk(p, E, Nt.Fn.call(k), b, t, pc, at,
    Equal.trans(Fl.Block, b, x, Dr.Tpl.block(t, Nt.Fn.call(k), pc), ex, (%Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(D.Env.book(E), k)), ds, na) : {x == Dr.Tpl.block(Dr.Def.entry(_, c), Nt.Fn.call(k), pc) : Fl.Block};
      Equal.cong(Nat, Fl.Block, m => Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, m, pc}, n, Dr.Tab.vals(Dr.Tab.args(n)), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(n)), n, Pa.tab.vals(n))))),
    Sp.entry.right(E, k, dead, c, hd, tree.one(p, E, k, dead, c, tree.of(p, E, k, dead, c, trees, hd, args.home(k, ds, Fa.Atoms.levels(n, 0n), n, E, S.Prog.parts(p), kn, w))), ds, na, one, calls, p))
