# flat: each plain block is right
# ===============================
#
# The blocks of a side of a def are the first one, those that Flat writes itself, and one for
# each site of the code (run_places.bend). Here all of them are joined to the laws of
# run_spec.bend.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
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
import ./run_defs.bend as Rd
import ./special_pap.bend as Sq
import ./special_tree.bend as Sr
import ./special_args.bend as Sa
import ../../Build/proofs/whole.bend as Bw
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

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

# the block i of those of the sites ss, which have the numbers from u on
def each.done(ss: List<&2, Ps.Site>, bs: List<&2, Fl.Block>, i: Nat, +u: Nat, +b: Fl.Block, +h: Nt.Home, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E),
  a: Pa.Each(ss, bs, u, h, ns, E, D.Env.defs(E)), has: {List.get(&2, Fl.Block, bs, i) == Some{b} : Maybe<&2, Fl.Block>}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Home.fn(h, Nat.add(i, u)), b):
  match ss bs i:
    case Nil{} Nil{} +j:
      K1.none.some(Fl.Block, Pr.Done(p, E, Nt.Home.fn(h, Nat.add(j, u)), b), b, has)
    case Nil{} Con{_, _} +j:
      Empty.absurd(Pr.Done(p, E, Nt.Home.fn(h, Nat.add(j, u)), b), a)
    case Con{_, _} Nil{} +j:
      Empty.absurd(Pr.Done(p, E, Nt.Home.fn(h, Nat.add(j, u)), b), a)
    case Con{s, _} Con{+x, _} 0n:
      (a1, _) = a
      +e = {K1.some.inj(Fl.Block, x, b, has) : {x == b : Fl.Block}}
      {\{Ps.Site: +w => +f => +xs => +l => _ => \{Tuple: +u2 => \{Tuple: +e2 => \{Tuple: fit => \{Tuple: +said => \{Tuple: own => c => (+g = Nt.Home.fn(h, u); +pc = C.Code.plain(f, Fa.Place{h, ns}, Pa.Site.levels(w, xs, l), Pa.Site.count(w, xs), u2); +x2 = {Fl.Block{g, w, Pa.Site.count(w, xs), pc} : Fl.Block}; done.mk(p, E, g, b, Ps.Way.tpl(w, f, xs), pc, said.tpl(E, g, Ps.Way.tpl(w, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Code.gives(f), said), Equal.trans(Fl.Block, b, x2, Dr.Tpl.block(Ps.Way.tpl(w, f, xs), g, pc), e2, Pa.tpl.site(w, f, xs, g, pc)), {\{Fl.Way.frame: hc2 => s2 => k2 => Do.frame.right(f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u2, hc2, s2, k2); \{Fl.Way.fun: +q => hc2 => s2 => k2 => Do.fun.right(q, f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u2, hc2, s2, k2); \{Fl.Way.exp: hc2 => s2 => k2 => Do.exp.right(f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u2, hc2, s2, k2); \{Fl.Way.run: hc2 => s2 => k2 => Do.run.right(f, xs, l, Ps.Code.gives(f), g, p, E, h, ns, infos, calls, trees, u2, hc2, s2, k2); \{}}}}} : @w2: Fl.Way -> @hc2: Sh.Caught(xs, Pa.Site.from(w2)) -> @s2: He.Said(E, g, Ps.Way.tpl(w2, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Code.gives(f)) -> @k2: Do.Known(f, E, p, h, ns, Pa.Site.levels(w2, xs, l), Pa.Site.count(w2, xs), u2, Ps.Code.gives(f)) -> N.Block.right(p, E, g, Ps.Way.tpl(w2, f, xs), C.Code.plain(f, Fa.Place{h, ns}, Pa.Site.levels(w2, xs, l), Pa.Site.count(w2, xs), u2))}(w, c, said, (fit, (own, in.eq(b, x2, E, p, e2, within)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @s3: Ps.Site -> @i2: Pa.Site.is(s3, b, u, h, ns, E, D.Env.defs(E)) -> Pr.Done(p, E, Nt.Home.fn(h, u), b)}(s, (%e : Pa.Site.is(s, _, u, h, ns, E, D.Env.defs(E)); a1))
    case Con{_, ss2} Con{_, bs2} 1n+(+j):
      (_, a2) = a
      %K1.add.succ(j, u) : Pr.Done(p, E, Nt.Home.fn(h, _), b)
      each.done(ss2, bs2, j, 1n+u, b, h, ns, E, p, infos, calls, trees, a2, has, within)

# Homes
# -----

# E has a def for the name k
def Known.name(-E: D.Env, -k: List<&2, Word(8n)>) -> Data:
  K1.Yes(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, S.Env.names(E))))

def at.known(-E: D.Env, -k: List<&2, Word(8n)>, -d: Bk.Def, at: S.Def.at(D.Env.book(E), k, d)) -> Known.name(E, k):
  %at : {Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, S.Env.names(E))) == Maybe.is_some(&2, Bk.Def, _) : Bool}
  {==}

# a code that names a function of k can only do it when the program has its home
def fn.home(+s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +E: D.Env, +ps: List<&2, Fs.Part>, n: Known.name(E, k), h: K1.Yes(H.Fn.in(Nt.Fn.def{s, k, u}, S.Env.names(E), ps))) -> K1.Yes(Fs.Parts.has(ps, Nt.Home.def{s, k})):
  K1.or_no(Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, S.Env.names(E))), Fs.Parts.has(ps, Nt.Home.def{s, k}), h, n)

# the code that makes a list goes on to what comes after it
def list.in(as: List<&2, Fl.Atom>, +n: Nat, -go: Fl.Atom -> Nat -> Fl.Code, +bk: Nm.Trie<Bk.Def>, +ps: List<&2, Fs.Part>, -Q: Type, f: @+a: Fl.Atom -> @+m: Nat -> @h: K1.Yes(H.Code.in(go(a)(m), bk, ps)) -> Q, h: K1.Yes(H.Code.in(Fa.Atoms.list(as, n, go), bk, ps))) -> Q:
  match as:
    case Nil{}:
      f(Fl.Atom.imm{Fl.Val.nil{}})(n)(h)
    case Con{+a, rest}:
      list.in(rest, n, q => +m => Fl.Code.op{Fl.Op.con{a, q}, go(Fl.Atom.loc{m})(1n+m)}, bk, ps, Q,
        q => m => i => f(Fl.Atom.loc{m})(1n+m)(K1.and.r(H.Op.in(Fl.Op.con{a, q}, bk, ps), H.Code.in(go(Fl.Atom.loc{m})(1n+m), bk, ps), i)), h)

# the code that gives the arguments of k to its tree names this tree
def args.home(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +n: Nat, +E: D.Env, +ps: List<&2, Fs.Part>, e: Known.name(E, k), h: K1.Yes(H.Code.in(Fa.Args.code(k, ds, xs, n), S.Env.names(E), ps))) -> K1.Yes(Fs.Parts.has(ps, Te.def.tree2(k))):
  list.in(Fa.Args.zip(ds, xs), n, q => m => Te.jump.tree(k, q), S.Env.names(E), ps, K1.Yes(Fs.Parts.has(ps, Te.def.tree2(k))),
    q => m => i => fn.home(Nt.Side.tree{}, k, 0n, E, ps, e, K1.and.l(H.Fn.in(Nt.Fn.tree(k), S.Env.names(E), ps), H.Atoms.in([q], S.Env.names(E), ps), i)), h)

# Calls
# -----

# a def that is no function: its block has the code of K
def run.first(+k: List<&2, Word(8n)>, +c: Cd.Code, +b: Fl.Block, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == Nil{} : List<&2, Bool>},
  first: K1.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(Cd.Def.run{k, c}, E, k)} : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.gives(E, Nt.Fn.call(k))), {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}),
  fit: Sh.Fit(c, D.Env.defs(E), He.none.levels(), False{}), own: Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, He.none.levels(), 0n), Te.def.call(k), 1n), E),
  +e: {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{Te.def.call(k), ns}, He.none.levels(), 0n, 1n)} == b : Fl.Block}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.call(k), b):
  (at, (ev, eg)) = first
  +t1 = Dr.Def.entry(Nil{}, c)
  +o = {Fa.Place{Te.def.call(k), ns} : Fa.Place}
  +pc = C.Code.plain(c, o, He.none.levels(), 0n, 1n)
  +x = {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, pc} : Fl.Block}
  +t = t1
  +a2 = {(%na : {D.Spec.at(E, Nt.Fn.call(k)) == Some{Dr.Def.entry(_, c)} : Maybe<&2, Dr.Tpl>}; at) : {D.Spec.at(E, Nt.Fn.call(k)) == Some{t} : Maybe<&2, Dr.Tpl>}}
  done.mk(p, E, Nt.Fn.call(k), b, t, pc, a2, Equal.sym(Fl.Block, x, b, e),
    +x2 => +n => +env => +fs => kf => +i => b2 => r => Do.code.done(c, p, E, Te.def.call(k), ns, infos, calls, trees, He.none.levels(), 0n, 1n, False{}, (fit, (own, in.eq(b, x, E, p, Equal.sym(Fl.Block, x, b, e), within))), x2, i, r, n, N.Rank.of(Nt.Fn.call(k), t1), env, fs, He.none.here(c, False{}, x2, n, env, fs, kf, Nt.Fn.call(k), Do.said.at(E, x2, Nt.Fn.call(k), t1, D.Fit.terms{}, False{}, i, (a2, (eg, ev))), b2)))

# what E says of the tree side of the function k, and the block tree(k,3) of p
def tree.of(-p: Fs.Prog, -E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, trees: Pr.Trees(p, E), hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, h: S.Yes.has(p, k)) ->
  K1.P2(Sp.Fun.tree(E, k, dead, c), Pr.Joined.in(p, k)):
  trees(k)(dead)(c)(hd)(h)

def tree.one(-p: Fs.Prog, -E: D.Env, -k: List<&2, Word(8n)>, -dead: Bool, -c: Cd.Code, h: K1.P2(Sp.Fun.tree(E, k, dead, c), Pr.Joined.in(p, k))) -> Sp.Fun.tree(E, k, dead, c):
  (a, _) = h
  a

def some.args(-ds: List<&2, Bool>, -d: Bool, h: Df.Starts(ds, d)) -> K1.Yes(Nat.is_lt(0n, List.length(&2, Bool, ds))):
  (rest, e) = h
  %Equal.sym(List<&2, Bool>, ds, Con{d, rest}, e) : K1.Yes(Nat.is_lt(0n, List.length(&2, Bool, _)))
  {==}

# Values
# ------

def Part(-ds: List<&2, Bool>, -k: List<&2, Word(8n)>, -j: Nat, -all: List<&2, Bool>, -u: Nat, -b: Fl.Block) -> Data:
  Sigma<&2, &2, Bool, d => Sigma<&2, &2, List<&2, Bool>, rest => K1.P3({List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}, {List.length(&2, Bool, ds) == 1n+Nat.add(u, List.length(&2, Bool, rest)) : Nat}, {Te.Block.value(k, j, d, rest, all) == b : Fl.Block})>>

# the block u of the value of k, after i others
def vals.get(ds: List<&2, Bool>, u: Nat, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, -b: Fl.Block, has: {List.get(&2, Fl.Block, Fa.Vals.blocks(ds, k, i, all), u) == Some{b} : Maybe<&2, Fl.Block>}) -> Part(ds, k, Nat.add(u, i), all, u, b):
  match ds u:
    case Nil{} +j:
      K1.none.some(Fl.Block, Part(ds, k, Nat.add(j, i), all, j, b), b, has)
    case Con{+d, +rest} 0n:
      (d, (rest, ({==}, ({==}, K1.some.inj(Fl.Block, Te.Block.value(k, i, d, rest, all), b, has)))))
    case Con{+d, +rest} 1n+(+j):
      %K1.add.succ(j, i) : Part(ds, k, _, all, 1n+j, b)
      {\{Tuple: e => \{Tuple: +r => \{Tuple: g => \{Tuple: ln => x => (e, (r, (g, (Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Bool, rest), 1n+Nat.add(j, List.length(&2, Bool, r)), ln), x)))); \{}}; \{}}; \{}}; \{}} : @h2: Part(rest, k, Nat.add(j, 1n+i), all, j, b) -> Part(Con{d, rest}, k, Nat.add(j, 1n+i), all, 1n+j, b)}(vals.get(rest, j, k, 1n+i, all, b, has))

# the template of such a block
def value.at(E: D.Env, +k: List<&2, Word(8n)>, +u: Nat, +ds: List<&2, Bool>, +d: Bool, na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == ds : List<&2, Bool>}, g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}) ->
  {D.Spec.at(E, Nt.Fn.value(k, u)) == Some{Dr.Def.part(k, d, u, ds)} : Maybe<&2, Dr.Tpl>}:
  match E:
    case D.Env{+bk, +ts}:
      %Equal.sym(List<&2, Bool>, D.args.of(bk, k), ds, na) : {D.Tpl.or(D.Value.tpl(_, k, u), z => D.Spec.find(ts, Nt.Fn.value(k, u))) == Some{Dr.Def.part(k, d, u, ds)} : Maybe<&2, Dr.Tpl>}
      %Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, ds, u), Some{d}, g) : {D.Tpl.or(D.Value.tpl.of(_, k, u, ds), z => D.Spec.find(ts, Nt.Fn.value(k, u))) == Some{Dr.Def.part(k, d, u, ds)} : Maybe<&2, Dr.Tpl>}
      {==}

def part.block(+k: List<&2, Word(8n)>, +d: Bool, +u: Nat, +ds: List<&2, Bool>, +pc: Fl.Code, -b: Fl.Block, e: {Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, 1n+u, pc} == b : Fl.Block}) -> {b == Dr.Tpl.block(Dr.Def.part(k, d, u, ds), Nt.Fn.value(k, u), pc) : Fl.Block}:
  +x = {Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, 1n+u, pc} : Fl.Block}
  %e : {_ == Dr.Tpl.block(Dr.Def.part(k, d, u, ds), Nt.Fn.value(k, u), pc) : Fl.Block}
  Equal.cong(Nat, Fl.Block, m => Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, m, pc}, 1n+u, Dr.Tab.vals(Dr.Tab.args(1n+u)), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(1n+u)), 1n+u, Pa.tab.vals(1n+u)))

def part.done(rest: List<&2, Bool>, +d: Bool, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +b: Fl.Block, +ds: List<&2, Bool>, +u: Nat, +E: D.Env, +p: Fs.Prog, calls: S.Entries(E), trees: Pr.Trees(p, E), +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, +kn: Known.name(E, k),
  +na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == ds : List<&2, Bool>}, +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}, +ln: {List.length(&2, Bool, ds) == 1n+Nat.add(u, List.length(&2, Bool, rest)) : Nat},
  +e: {Te.Block.value(k, u, d, rest, ds) == b : Fl.Block}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.value(k, u), b):
  match rest:
    case Nil{}:
      +pc = Fa.Val.code(True{}, k, u, ds)
      +t = Dr.Def.part(k, d, u, ds)
      done.mk(p, E, Nt.Fn.value(k, u), b, t, pc, value.at(E, k, u, ds, d, na, g), part.block(k, d, u, ds, pc, b, e),
        Ml.last.right(E, ds, k, d, u, Cd.Def.fun{k, dead, c}, p, ds, hd, na, g, (%K1.add.zero(u) : {List.length(&2, Bool, ds) == 1n+_ : Nat}; ln), calls))
    case Con{_, +rest2}:
      +pc = Fa.Val.code(False{}, k, u, ds)
      +x = {Fl.Block{Nt.Fn.value(k, u), Fl.Way.fun{d}, 1n+u, pc} : Fl.Block}
      +t = Dr.Def.part(k, d, u, ds)
      +w = {in.eq(b, x, E, p, Equal.sym(Fl.Block, x, b, e), within) : K1.Yes(H.Code.in(pc, S.Env.names(E), S.Prog.parts(p)))}
      done.mk(p, E, Nt.Fn.value(k, u), b, t, pc, value.at(E, k, u, ds, d, na, g), part.block(k, d, u, ds, pc, b, e),
        Sp.part.right(E, k, dead, c, hd, tree.one(p, E, k, dead, c, tree.of(p, E, k, dead, c, trees, hd, args.home(k, ds, Fa.Vals.atoms(u), 1n+u, E, S.Prog.parts(p), kn, w))), ds, na, u, d, g,
          (%Equal.sym(Nat, List.length(&2, Bool, ds), 1n+Nat.add(u, 1n+List.length(&2, Bool, rest2)), ln) : K1.Yes(Nat.is_lt(1n+u, _)); A.lt.add(u, List.length(&2, Bool, rest2))), p))

def value.of(+k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +b: Fl.Block, +ds: List<&2, Bool>, +u: Nat, +E: D.Env, +p: Fs.Prog, calls: S.Entries(E), trees: Pr.Trees(p, E), +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, +kn: Known.name(E, k),
  +na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == ds : List<&2, Bool>}, h: Part(ds, k, u, ds, u, b), within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.value(k, u), b):
  (+d, (+rest, (g, (ln, e)))) = h
  part.done(rest, d, k, dead, c, b, ds, u, E, p, calls, trees, hd, kn, na, g, ln, e, within)

# a frame or a function that Flat writes itself
def own.done(+f: Nt.Fn, +t: Dr.Tpl, +x: Fl.Block, +b: Fl.Block, +E: D.Env, +p: Fs.Prog, at: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, q: {x == Dr.Tpl.block(t, f, Sp.Block.code(x)) : Fl.Block}, +e: {x == b : Fl.Block}, r: N.Block.right(p, E, f, t, Sp.Block.code(x))) -> Pr.Done(p, E, f, b):
  done.mk(p, E, f, b, t, Sp.Block.code(x), at, (%e : {_ == Dr.Tpl.block(t, f, Sp.Block.code(x)) : Fl.Block}; q), r)

def pap.done(+on: Bool, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +b: Fl.Block, +E: D.Env, +p: Fs.Prog, trees: Pr.Trees(p, E), +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, +kn: Known.name(E, k), own: Sp.Fun.tree(E, k, dead, c),
  at: {D.Spec.at(E, Fa.Fn.pap(k, on)) == Some{D.Tree.fun(k, on)} : Maybe<&2, Dr.Tpl>}, +e: {Fa.Block.pap(k, on) == b : Fl.Block}, within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Fa.Fn.pap(k, on), b):
  own.done(Fa.Fn.pap(k, on), D.Tree.fun(k, on), Fa.Block.pap(k, on), b, E, p, at, {==}, e,
    Sp.pap.right(E, k, dead, c, hd, own, p, {\{Tuple: _ => a => a; \{}} : @h2: K1.P2(Sp.Fun.tree(E, k, dead, c), Pr.Joined.in(p, k)) -> Pr.Joined.in(p, k)}(tree.of(p, E, k, dead, c, trees, hd, (+bk = S.Env.names(E); +ps = S.Prog.parts(p); +rest = Fa.Atoms.list([Fl.Atom.imm{Fl.Val.lab{Cd.Name.quan(on)}}, Fl.Atom.loc{0n}], 2n, q => n => Fl.Code.jump{Fl.Rt.spill(), [Fl.Atom.loc{1n}, Fl.Atom.imm{Fl.Val.nil{}}, q]}); fn.home(Nt.Side.tree{}, k, 3n, E, ps, kn, K1.and.l(H.Fn.in(Te.def.tree(k), bk, ps), Bool.and(H.Atoms.in(Nil{}, bk, ps), H.Code.in(rest, bk, ps)), in.eq(b, Fa.Block.pap(k, on), E, p, Equal.sym(Fl.Block, Fa.Block.pap(k, on), b, e), within)))))), on))

def some.block(-x: Fl.Block, -b: Fl.Block, h: {Some{x} == Some{b} : Maybe<&2, Fl.Block>}) -> {x == b : Fl.Block}:
  K1.some.inj(Fl.Block, x, b, h)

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

def tree.rest(-E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, h: Sp.Fun.tree(E, k, dead, c)) -> Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, Pa.Tree.levels(), 1n), Te.def.tree2(k), 4n), E):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}:
      a

# the blocks of the tree of a function
def tree.done(u: Nat, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +b: Fl.Block, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{Cd.Def.fun{k, dead, c}} : Maybe<&2, Cd.Def>}, +kn: Known.name(E, k),
  +fit: Sh.Fit(c, D.Env.defs(E), Pa.Tree.levels(), False{}), +own: Sp.Fun.tree(E, k, dead, c),
  has: {List.get(&2, Fl.Block, Con{Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Te.def.tree2(k), ns}, Pa.Tree.levels(), 1n, 4n)}, List.append(&2, Fl.Block, Pa.Tree.own(k), St.Code.blocks(c, Fa.Place{Te.def.tree2(k), ns}, Pa.Tree.levels(), 1n, 4n))}, u) == Some{b} : Maybe<&2, Fl.Block>},
  within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.def{Nt.Side.tree{}, k, u}, b):
  match u:
    case 0n:
      +t2 = Ps.Way.tpl(Fl.Way.run{}, c, Pa.Tree.levels())
      +t1 = C.Code.plain(c, Fa.Place{Te.def.tree2(k), ns}, Pa.Tree.levels(), 1n, 4n)
      +x = {Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, t1} : Fl.Block}
      +pc = t1
      +x2 = {Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, pc} : Fl.Block}
      +ex = Equal.sym(Fl.Block, x2, b, some.block(x, b, has))
      done.mk(p, E, Nt.Fn.tree(k), b, t2, pc, said.tpl(E, Nt.Fn.tree(k), t2, D.Fit.of{False{}, [1n]}, False{}, tree.zero(E, k, dead, c, own)), ex, Do.run.right(c, Pa.Tree.levels(), False{}, False{}, Nt.Fn.tree(k), p, E, Te.def.tree2(k), ns, infos, calls, trees, 4n, ({==}, ({==}, Unit{})), tree.zero(E, k, dead, c, own), (fit, (tree.rest(E, k, dead, c, own), in.eq(b, x2, E, p, ex, within)))))
    case 1n+0n:
      pap.done(False{}, k, dead, c, b, E, p, trees, hd, kn, own, tree.pap(E, k, dead, c, False{}, own), some.block(Fa.Block.pap(k, False{}), b, has), within)
    case 2n+0n:
      pap.done(True{}, k, dead, c, b, E, p, trees, hd, kn, own, tree.pap(E, k, dead, c, True{}, own), some.block(Fa.Block.pap(k, True{}), b, has), within)
    case 3n+0n:
      own.done(Te.def.tree(k), Ps.Way.tpl(Fl.Way.frame{}, c, Nil{}), Pr.Joined.block(k), b, E, p, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: \{Tuple: a => _ => _ => a; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Sp.Fun.tree(E, k, dead, c) -> {D.Spec.at(E, Te.def.tree(k)) == Some{Ps.Way.tpl(Fl.Way.frame{}, c, Nil{})} : Maybe<&2, Dr.Tpl>}}(own), {==}, some.block(Pr.Joined.block(k), b, has), Sp.joined.right(E, k, dead, c, hd, own, p))
    case 4n+(+i):
      %K1.add.comm(i, 4n) : Pr.Done(p, E, Nt.Fn.def{Nt.Side.tree{}, k, _}, b)
      each.done(Ps.Code.sites(c, Pa.Tree.levels(), 1n), St.Code.blocks(c, Fa.Place{Te.def.tree2(k), ns}, Pa.Tree.levels(), 1n, 4n), i, 4n, b, Te.def.tree2(k), ns, E, p, infos, calls, trees,
        Pa.each.is(c, Te.def.tree2(k), ns, E, D.Env.defs(E), Pa.Tree.levels(), 1n, 4n, False{}, fit, tree.rest(E, k, dead, c, own)), has, within)

# Sides
# -----

def get.eq(-xs: List<&2, Fl.Block>, -ys: List<&2, Fl.Block>, -u: Nat, -b: Fl.Block, e: {xs == ys : List<&2, Fl.Block>}, h: {List.get(&2, Fl.Block, xs, u) == Some{b} : Maybe<&2, Fl.Block>}) -> {List.get(&2, Fl.Block, ys, u) == Some{b} : Maybe<&2, Fl.Block>}:
  %e : {List.get(&2, Fl.Block, _, u) == Some{b} : Maybe<&2, Fl.Block>}
  h

# what the side s of the def k gives, when its code is d and its calls give the arguments as
def Side(-s: Nt.Side, -E: D.Env, -k: List<&2, Word(8n)>, -d: Cd.Def, -as: List<&2, Bool>, -ns: Nm.Trie<Fc.Info>, -p: Fs.Prog, -u: Nat, -b: Fl.Block) -> Type:
  @+hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>} -> @+df: K.Df(d, D.Env.defs(E)) -> @+own: Pr.Has(Ps.Side.specs(s, ns, as, d), E) ->
    @first: K1.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(d, E, k)} : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.gives(E, Nt.Fn.call(k))), {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}) ->
    @has: {List.get(&2, Fl.Block, Pl.Side.blocks(s, ns, as, d), u) == Some{b} : Maybe<&2, Fl.Block>} -> Pr.Done(p, E, Nt.Fn.def{s, k, u}, b)

def fun.starts(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -dead: Bool, h: K1.P2({k == k : List<&2, Word(8n)>}, Df.Starts(D.args.of(ds, k), dead))) -> K1.Yes(Nat.is_lt(0n, List.length(&2, Bool, D.args.of(ds, k)))):
  (_, a) = h
  some.args(D.args.of(ds, k), dead, a)

def first.at(-E: D.Env, -k: List<&2, Word(8n)>, -d: Cd.Def, h: K1.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(d, E, k)} : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.gives(E, Nt.Fn.call(k))), {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit})) ->
  {D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(d, E, k)} : Maybe<&2, Dr.Tpl>}:
  (a, _) = h
  a

# a function
def fun.side(s: Nt.Side, +E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +as: List<&2, Bool>, +ns: Nm.Trie<Fc.Info>, +p: Fs.Prog, +u: Nat, +b: Fl.Block, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +kn: Known.name(E, k),
  +na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == as : List<&2, Bool>}, within: Pr.Block.in(b, E, p)) -> Side(s, E, k, Cd.Def.fun{k, dead, c}, as, ns, p, u, b):
  match s:
    case Nt.Side.call{}:
      hd => df => own => first => has => (+n = List.length(&2, Bool, as); -t1: Fl.Block = Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n, Fa.Args.code(k, as, Fa.Atoms.levels(n, 0n), n)}; By.nat(u, u2 => @h: {List.get(&2, Fl.Block, [t1], u2) == Some{b} : Maybe<&2, Fl.Block>} -> Pr.Done(p, E, Nt.Fn.def{Nt.Side.call{}, k, u2}, b), h => (+n2 = List.length(&2, Bool, as); +pc = Fa.Args.code(k, as, Fa.Atoms.levels(n2, 0n), n2); +x = {Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, n2, pc} : Fl.Block}; +t = R.Call.tpl(Cd.Def.fun{k, dead, c}, E, k); +ex = Equal.sym(Fl.Block, x, b, some.block(t1, b, h)); +w = {in.eq(b, x, E, p, ex, within) : K1.Yes(H.Code.in(pc, S.Env.names(E), S.Prog.parts(p)))}; done.mk(p, E, Nt.Fn.call(k), b, t, pc, first.at(E, k, Cd.Def.fun{k, dead, c}, first), Equal.trans(Fl.Block, b, x, Dr.Tpl.block(t, Nt.Fn.call(k), pc), ex, (%Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(D.Env.book(E), k)), as, na) : {x == Dr.Tpl.block(Dr.Def.entry(_, c), Nt.Fn.call(k), pc) : Fl.Block}; Equal.cong(Nat, Fl.Block, m => Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, m, pc}, n2, Dr.Tab.vals(Dr.Tab.args(n2)), Equal.sym(Nat, Dr.Tab.vals(Dr.Tab.args(n2)), n2, Pa.tab.vals(n2))))), Sp.entry.right(E, k, dead, c, hd, tree.one(p, E, k, dead, c, tree.of(p, E, k, dead, c, trees, hd, args.home(k, as, Fa.Atoms.levels(n2, 0n), n2, E, S.Prog.parts(p), kn, w))), as, na, (%na : K1.Yes(Nat.is_lt(0n, List.length(&2, Bool, _))); fun.starts(D.Env.book(E), k, dead, Df.fun.flags(D.Env.book(E), k, k, dead, c, hd))), calls, p))), i => h => K1.none.some(Fl.Block, Pr.Done(p, E, Nt.Fn.def{Nt.Side.call{}, k, 1n+i}, b), b, h))(has))
    case Nt.Side.value{}:
      hd => df => own => first => has => value.of(k, dead, c, b, as, u, E, p, calls, trees, hd, kn, na, (%K1.add.zero(u) : Part(as, k, _, as, u, b); vals.get(as, u, k, 0n, as, b, has)), within)
    case Nt.Side.tree{}:
      hd => df => own => first => has => tree.done(u, k, dead, c, b, ns, E, p, infos, calls, trees, hd, kn, Pa.fun.fit(k, dead, c, D.Env.defs(E), df), own,
        get.eq(Fa.Def.tree(ns, Cd.Def.fun{k, dead, c}), Con{Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.def{s, k}, ns}, Pa.Tree.levels(), 1n, 4n)}, List.append(&2, Fl.Block, Pa.Tree.own(k), St.Code.blocks(c, Fa.Place{Nt.Home.def{s, k}, ns}, Pa.Tree.levels(), 1n, 4n))}, u, b,
          Pa.tree.all(k, dead, c, ns, D.Env.defs(E), df), has), within)

# a def that is no function
def run.side(s: Nt.Side, +E: D.Env, +k: List<&2, Word(8n)>, +c: Cd.Code, +as: List<&2, Bool>, +ns: Nm.Trie<Fc.Info>, +p: Fs.Prog, +u: Nat, +b: Fl.Block, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E),
  +na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == as : List<&2, Bool>}, within: Pr.Block.in(b, E, p)) -> Side(s, E, k, Cd.Def.run{k, c}, as, ns, p, u, b):
  match s:
    case Nt.Side.call{}:
      +t2 = Pa.Call.levels()
      +t3 = St.Code.blocks(c, Fa.Place{Te.def.call(k), ns}, t2, 0n, 1n)
      -t1: Fl.Block = Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{Te.def.call(k), ns}, t2, 0n, 1n)}
      hd => +df => +own => first => has => {\{Zero: has2 => run.first(k, c, b, ns, E, p, infos, calls, trees, Df.run.flags(D.Env.book(E), k, k, c, hd), first, Pa.run.fit(k, c, D.Env.defs(E), df), own, some.block(t1, b, has2), within); \{Succ: +i => has2 => (%K1.add.comm(i, 1n) : Pr.Done(p, E, Nt.Fn.def{Nt.Side.call{}, k, _}, b); each.done(Ps.Code.sites(c, t2, 0n), t3, i, 1n, b, Te.def.call(k), ns, E, p, infos, calls, trees, Pa.each.is(c, Te.def.call(k), ns, E, D.Env.defs(E), t2, 0n, 1n, False{}, Pa.run.fit(k, c, D.Env.defs(E), df), own), has2, within)); \{}}} : @u2: Nat -> @has2: {List.get(&2, Fl.Block, Con{t1, t3}, u2) == Some{b} : Maybe<&2, Fl.Block>} -> Pr.Done(p, E, Nt.Fn.def{Nt.Side.call{}, k, u2}, b)}(u, get.eq(Fa.Def.call(ns, as, Cd.Def.run{k, c}), Con{Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, C.Code.plain(c, Fa.Place{Nt.Home.def{s, k}, ns}, t2, 0n, 1n)}, St.Code.blocks(c, Fa.Place{Nt.Home.def{s, k}, ns}, t2, 0n, 1n)}, u, b, Pa.call.all(k, c, ns, as, D.Env.defs(E), df), has))
    case Nt.Side.value{}:
      hd => df => own => first => has => K1.none.some(Fl.Block, Pr.Done(p, E, Nt.Fn.def{s, k, u}, b), b, (%{(+xs = Fc.Info.args(D.Info.of(D.Env.book(E), k)); %na : {_ == Nil{} : List<&2, Bool>}; Df.run.flags(D.Env.book(E), k, k, c, hd)) : {as == Nil{} : List<&2, Bool>}} : {List.get(&2, Fl.Block, Fa.Vals.blocks(_, k, 0n, _), u) == Some{b} : Maybe<&2, Fl.Block>}; has))
    case Nt.Side.tree{}:
      hd => df => own => first => has => K1.none.some(Fl.Block, Pr.Done(p, E, Nt.Fn.def{s, k, u}, b), b, has)

# the name in the code of a def is its own
def side.of(d: Cd.Def, +s: Nt.Side, +E: D.Env, +k: List<&2, Word(8n)>, +as: List<&2, Bool>, +ns: Nm.Trie<Fc.Info>, +p: Fs.Prog, +u: Nat, +b: Fl.Block, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +kn: Known.name(E, k),
  +na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == as : List<&2, Bool>}, within: Pr.Block.in(b, E, p), nm: {k == Cd.Def.name(d) : List<&2, Word(8n)>}) -> Side(s, E, k, d, as, ns, p, u, b):
  match d:
    case Cd.Def.fun{_, +dead, +c}:
      %nm : Side(s, E, k, Cd.Def.fun{_, dead, c}, as, ns, p, u, b)
      fun.side(s, E, k, dead, c, as, ns, p, u, b, infos, calls, trees, kn, na, within)
    case Cd.Def.run{_, +c}:
      %nm : Side(s, E, k, Cd.Def.run{_, c}, as, ns, p, u, b)
      run.side(s, E, k, c, as, ns, p, u, b, infos, calls, trees, na, within)

def Pr.side.right(E, k, d, at, s, ns, infos, own, calls, first, p, trees, u, b, has, within):
  +ds = D.Env.book(E)
  +at0 = {at : S.Def.at(ds, k, d)}
  +as = Dr.Info.ds(S.Def.info(ds, d))
  +cd = S.Def.code(ds, d)
  +nm = {Rn.name(ds, k, d, at0) : {k == Cd.Def.name(cd) : List<&2, Word(8n)>}}
  +hd = {Rn.code(ds, k, d, at0) : {Cd.Def.find(Bw.Book.made(ds), k) == Some{cd} : Maybe<&2, Cd.Def>}}
  side.of(cd, s, E, k, as, ns, p, u, b, infos, calls, trees, at.known(E, k, d, at0), Rn.args(ds, k, d, at0), within, nm)(hd)(K.def.kinds(ds, d, (%nm : {Cd.Def.find(Bw.Book.made(ds), _) == Some{cd} : Maybe<&2, Cd.Def>}; hd)))(own)(first)(has)

# The start of a program
# ----------------------

def Starts.own(-E: D.Env, +c: Cd.Code, +z: Nat) -> Data:
  K1.P2(He.Said(E, Nt.Fn.rt{z}, Ps.Way.tpl(Fl.Way.run{}, c, Pa.Start.levels()), D.Fit.of{False{}, Ps.Held.sizes(Pa.Start.levels())}, False{}), Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, Pa.Start.levels(), 1n), Nt.Home.rt{}, 1n+z), E))

# its blocks, from the number z on
def start.done(u: Nat, +z: Nat, +c: Cd.Code, +b: Fl.Block, +ns: Nm.Trie<Fc.Info>, +E: D.Env, +p: Fs.Prog, infos: Pr.Infos.are_true(ns, E), calls: S.Entries(E), trees: Pr.Trees(p, E), +fit: Sh.Fit(c, D.Env.defs(E), Pa.Start.levels(), False{}), own: Starts.own(E, c, z),
  has: {List.get(&2, Fl.Block, Con{Fl.Block{Nt.Fn.rt{z}, Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)}, St.Code.blocks(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)}, u) == Some{b} : Maybe<&2, Fl.Block>},
  within: Pr.Block.in(b, E, p)) -> Pr.Done(p, E, Nt.Fn.rt{Nat.add(u, z)}, b):
  match u:
    case 0n:
      (+s, o) = own
      +t1 = Pa.Start.levels()
      +pc = C.Code.plain(c, Fa.Place{Nt.Home.rt{}, ns}, t1, 1n, 1n+z)
      +x = {Fl.Block{Nt.Fn.rt{z}, Fl.Way.run{}, 1n, pc} : Fl.Block}
      +ex = Equal.sym(Fl.Block, x, b, some.block(x, b, has))
      done.mk(p, E, Nt.Fn.rt{z}, b, Ps.Way.tpl(Fl.Way.run{}, c, t1), pc, said.tpl(E, Nt.Fn.rt{z}, Ps.Way.tpl(Fl.Way.run{}, c, t1), D.Fit.of{False{}, Ps.Held.sizes(t1)}, False{}, s), ex,
        Do.run.right(c, t1, False{}, False{}, Nt.Fn.rt{z}, p, E, Nt.Home.rt{}, ns, infos, calls, trees, 1n+z, ({==}, Unit{}), s, (fit, (o, in.eq(b, x, E, p, ex, within)))))
    case 1n+(+i):
      (_, o) = own
      %K1.add.succ(i, z) : Pr.Done(p, E, Nt.Fn.rt{_}, b)
      each.done(Ps.Code.sites(c, Pa.Start.levels(), 1n), St.Code.blocks(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z), i, 1n+z, b, Nt.Home.rt{}, ns, E, p, infos, calls, trees,
        Pa.each.is(c, Nt.Home.rt{}, ns, E, D.Env.defs(E), Pa.Start.levels(), 1n, 1n+z, False{}, fit, o), has, within)

def Pr.start.right(E, ns, infos, own, calls, p, trees, u, b, has, within):
  +c = Pr.Start.code(E)
  +z = Rt.Rt.start()
  +kd = D.Env.defs(E)
  +h = K.start.kinds(D.Env.book(E), Pg.Program.name.main())
  start.done(u, z, c, b, ns, E, p, infos, calls, trees, Pa.start.fit(c, kd, h), own,
    get.eq(Fa.Start.flat(z, ns, c), Con{Fl.Block{Nt.Fn.rt{z}, Fl.Way.run{}, 1n, C.Code.plain(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)}, St.Code.blocks(c, Fa.Place{Nt.Home.rt{}, ns}, Pa.Start.levels(), 1n, 1n+z)}, u, b, Pa.start.all(c, z, ns, kd, h), has), within)
