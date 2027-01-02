# flat: the plain code of a code of K
# ===================================
#
# The code that Flat writes for a code of K, as a function of what the levels of K's
# environment are in the block (specs.bend: Lv). It has the shape of Code.sites there: the
# sites get the numbers from u on, those in the code of a site before the site itself.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_spec.bend as S
import ../../Drive/proofs/prog_homes.bend as H
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_spec.bend as Pr
import ../../../Shared/proofs/kit.bend as K1
import ../../Drive/proofs/terms.bend as Te
import ./terms.bend as Te2

# Atoms
# -----

# where the block has the value of the atom a
def Atom.at(ls: List<&2, Ps.Lv>, a: Cd.Atom) -> Fl.Atom:
  Ps.Lv.at(Ps.Atom.lv(ls, a))

def Atoms.at(+ls: List<&2, Ps.Lv>, as: List<&2, Cd.Atom>) -> List<&2, Fl.Atom>:
  match as:
    case Nil{}:
      as
    case Con{a, rest}:
      Con{Atom.at(ls, a), Atoms.at(ls, rest)}

def Held.atoms.con(a: Fl.Atom, as: List<&2, Fl.Atom>) -> List<&2, Fl.Atom>:
  match a:
    case Fl.Atom.imm{_}:
      as
    case Fl.Atom.loc{_}:
      Con{a, as}

# the values that a site with the levels ls captures: those that are no constants
def Held.atoms(ls: List<&2, Ps.Lv>) -> List<&2, Fl.Atom>:
  match ls:
    case Nil{}:
      ls
    case Con{l, rest}:
      Held.atoms.con(Ps.Lv.at(l), Held.atoms(rest))

def atoms.lvs(ls: List<&2, Ps.Lv>, as: List<&2, Cd.Atom>) -> List<&2, Fl.Atom>:
  Held.atoms(Ps.Atoms.lvs(ls, as))


# Instructions
# ------------

# go on with the head and the tail of the list l, after n values
def Open.code(l: Ps.Lv, +n: Nat, body: List<&2, Ps.Lv> -> Nat -> Fl.Code) -> Fl.Code:
  match l:
    case Ps.Lv.con{_, a, b}:
      body([a, b], n)
    case Ps.Lv.list{+a, m}:
      Fa.Code.with(body([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, K1.pred(m)}], 2n+n), d => Fl.Code.open{a, d})
    case Ps.Lv.term{+a}:
      Fa.Code.with(body([Ps.Lv.term{Fl.Atom.loc{n}}, Ps.Lv.list{Fl.Atom.loc{1n+n}, 0n}], 2n+n), d => Fl.Code.open{a, d})

def Code.if(ok: Bool, h: Unit -> Fl.Code, m: Unit -> Fl.Code) -> Fl.Code:
  match ok:
    case True{}:
      h(Unit{})
    case False{}:
      m(Unit{})

def Apart.code(a: Fl.Atom, c: Unit -> Fl.Code) -> Fl.Code:
  match a:
    case Fl.Atom.loc{_}:
      c(Unit{})
    case Fl.Atom.imm{_}:
      Fl.Code.stuck{}

def Test.code(a: Fl.Atom, ok: Fl.Val -> Bool, c: Unit -> Fl.Code, f: Fl.Code -> Fl.Code) -> Fl.Code:
  match a:
    case Fl.Atom.loc{_}:
      Fa.Code.with(c(Unit{}), f)
    case Fl.Atom.imm{v}:
      Code.if(ok(v), c, z => Fl.Code.stuck{})

def Mat.code(a: Fl.Atom, +k: List<&2, Word(8n)>, h: Unit -> Fl.Code, m: Unit -> Fl.Code) -> Fl.Code:
  match a:
    case Fl.Atom.loc{+i}:
      Fa.Code.or(h(Unit{}), m(Unit{}), ch => cm => Fl.Code.mat{a, k, ch, cm})
    case Fl.Atom.imm{Fl.Val.lab{j}}:
      Code.if(Sd.Name.is_eq(j, k), h, m)
    case Fl.Atom.imm{_}:
      Fl.Code.stuck{}

def More.code(l: Ps.Lv, h: Unit -> Fl.Code, m: Unit -> Fl.Code) -> Fl.Code:
  match l:
    case Ps.Lv.con{_, _, _}:
      h(Unit{})
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      m(Unit{})
    case Ps.Lv.list{Fl.Atom.loc{+i}, _}:
      Fa.Code.or(h(Unit{}), m(Unit{}), ch => cm => Fl.Code.more{Fl.Atom.loc{i}, ch, cm})
    case Ps.Lv.term{+a}:
      Fa.Code.or(h(Unit{}), m(Unit{}), ch => cm => Fl.Code.more{a, ch, cm})

# the number after the k sites of the first way, when the code has both ways

def More.next(l: Ps.Lv, k: Nat, u: Nat) -> Nat:
  match l:
    case Ps.Lv.con{_, _, _}:
      u
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      u
    case _:
      Nat.add(k, u)

def Mat.next(a: Fl.Atom, k: Nat, u: Nat) -> Nat:
  match a:
    case Fl.Atom.loc{_}:
      Nat.add(k, u)
    case Fl.Atom.imm{_}:
      u

# the code ends with the value of a function or a thunk: the constant w when it captures
# nothing, else what o makes
def Hold.code(as: List<&2, Fl.Atom>, w: Fl.Val, o: Fl.Op, n: Nat) -> Fl.Code:
  match as:
    case Nil{}:
      Fl.Code.ret{Fl.Atom.imm{w}}
    case Con{_, _}:
      Fl.Code.op{o, Fl.Code.ret{Fl.Atom.loc{n}}}

# Codes
# -----

# how many sites the code c has
def Sites.count(c: Cd.Code, +ls: List<&2, Ps.Lv>, +n: Nat) -> Nat:
  List.length(&2, Ps.Site, Ps.Code.sites(c, ls, n))

def add.terms(h1: Cd.Code, ls: List<&2, Ps.Lv>, +r0: Nat, +n: Nat, u: Nat) -> Nat:
  Nat.add(Sites.count(h1, Ps.append.terms(ls, r0, n), Nat.add(r0, 1n+n)), u)


# the plain code of c. o: the home of the block, and what is known of the defs; ls: what the
# levels of K's environment are; n: how many values the block has; u: the number of its
# first site
def Code.plain(c: Cd.Code, +o: Fa.Place, +ls: List<&2, Ps.Lv>, +n: Nat, +u: Nat) -> Fl.Code:
  match c:
    case Cd.Code.ret{a}:
      Fl.Code.ret{Atom.at(ls, a)}
    case Cd.Code.lit{v}:
      Fa.Lit.code(v, n, a => m => Fl.Code.ret{a})
    case Cd.Code.eval{a}:
      Fl.Code.eval{Atom.at(ls, a)}
    case Cd.Code.app{d, f, x}:
      Fl.Code.app{d, Atom.at(ls, f), Atom.at(ls, x)}
    case Cd.Code.apply{t, f, p}:
      Fl.Code.apply{t, Atom.at(ls, f), Atom.at(ls, p)}
    case Cd.Code.call{+k, as}:
      +xs = Atoms.at(ls, as)
      Fa.Call.code(Fa.Atoms.fit(Fa.Place.args(o, k), xs), k, xs, n)
    case Cd.Code.jump{k}:
      Fl.Code.jump{Nt.Fn.call(k), Nil{}}
    case Cd.Code.push{+f, +as, +c2}:
      +xs = Ps.levels.lvs(ls, as)
      +v = Nat.add(Sites.count(f, Ps.Lvs.append(xs, [Ps.Lv.first(Ps.Code.gives(c2))]), 1n+Ps.Held.count(xs)), u)
      Fa.Code.with(Code.plain(c2, o, ls, n, 1n+v), d => Fl.Code.push{Fa.Place.fn(o, v), atoms.lvs(ls, as), d})
    case Cd.Code.clo{_, +f, +as, _}:
      +xs = Ps.levels.lvs(ls, as)
      +g = Fa.Place.fn(o, Nat.add(Sites.count(f, Ps.append.first(xs), 1n+Ps.Held.count(xs)), u))
      +cs = atoms.lvs(ls, as)
      Hold.code(cs, Fl.Val.fun{g, Fl.Val.nil{}}, Fl.Op.fun{g, cs}, n)
    case Cd.Code.exp{+f, +as, _}:
      +xs = Ps.levels.lvs2(ls, as)
      +g = Fa.Place.fn(o, Nat.add(Sites.count(f, xs, Ps.Held.count(xs)), u))
      +cs = atoms.lvs(ls, as)
      Hold.code(cs, Fl.Val.exp{g, Fl.Val.nil{}}, Fl.Op.exp{g, cs}, n)
    case Cd.Code.tup{+q, +a, +b, d}:
      Fa.Code.with(Code.plain(d, o, Ps.append.terms2(ls, n), 1n+n, u), e => Fl.Code.op{Fl.Op.tup{q, Atom.at(ls, a), Atom.at(ls, b)}, e})
    case Cd.Code.con{+a, +b, d}:
      Fa.Code.with(Code.plain(d, o, Ps.append.con(ls, n, a, b), 1n+n, u), e => Fl.Code.op{Fl.Op.con{Atom.at(ls, a), Atom.at(ls, b)}, e})
    case Cd.Code.pap{+k, +q, +a, d}:
      Fa.Code.with(Code.plain(d, o, Ps.append.terms2(ls, n), 1n+n, u), e => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q), [Atom.at(ls, a)]}, e})
    case Cd.Code.more{+a, +h, m}:
      +hs = Ps.Atom.fill(ls, a)
      More.code(Ps.Atom.lv(ls, a), z => Code.plain(h, o, hs, n, u), z => Code.plain(m, o, ls, n, More.next(Ps.Atom.lv(ls, a), Sites.count(h, hs, n), u)))
    case Cd.Code.open{a, d}:
      Open.code(Ps.Atom.lv(ls, a), n, es => m => Code.plain(d, o, Ps.Lvs.append(ls, es), m, u))
    case Cd.Code.split{+q, +a, d}:
      +x = Atom.at(ls, a)
      Apart.code(x, z => Fa.Code.with(Code.plain(d, o, Ps.append.terms3(ls, n), 2n+n, u), e => Fa.Split.code(q, x, n, e)))
    case Cd.Code.unpair{+a, d}:
      +x = Atom.at(ls, a)
      Apart.code(x, z => Fa.Code.with(Code.plain(d, o, Ps.append.terms4(ls, n), 3n+n, u), e => Fl.Code.unpair{x, e}))
    case Cd.Code.data{+a, d}:
      +x = Atom.at(ls, a)
      Test.code(x, v => Fl.Val.is_data(v), z => Code.plain(d, o, ls, n, u), e => Fl.Code.data{x, e})
    case Cd.Code.mat{+a, +k, +h, m}:
      Mat.code(Atom.at(ls, a), k, z => Code.plain(h, o, ls, n, u), z => Code.plain(m, o, ls, n, Mat.next(Atom.at(ls, a), Sites.count(h, ls, n), u)))
    case Cd.Code.case{+a, +k, +r, +h, m}:
      +x = Atom.at(ls, a)
      +hs = Ps.append.terms(ls, r, n)
      Apart.code(x, z => Fa.Code.or(Code.plain(h, o, hs, Nat.add(r, 1n+n), u), Code.plain(m, o, ls, 1n+n, Nat.add(Sites.count(h, hs, Nat.add(r, 1n+n)), u)),
        ch => cm => Fl.Code.norm{x, Te2.arm.loc(n, k, r, ch, cm)}))
    case Cd.Code.rfl{+a, d}:
      +x = Atom.at(ls, a)
      Test.code(x, v => Fa.Val.is_rfl(v), z => Code.plain(d, o, ls, n, u), e => Fl.Code.rfl{x, e})
    case Cd.Code.min{a, b}:
      Fl.Code.min{Atom.at(ls, a), Atom.at(ls, b)}
    case Cd.Code.cut{+as, d}:
      Code.plain(d, o, Ps.Atoms.lvs(ls, as), n, u)
    case Cd.Code.stuck{}:
      Fl.Code.stuck{}

def plain.terms(h1: Cd.Code, h: Nt.Home, ns: Nm.Trie<Fc.Info>, ls: List<&2, Ps.Lv>, +r0: Nat, +n: Nat, u: Nat) -> Fl.Code:
  Code.plain(h1, Fa.Place{h, ns}, Ps.append.terms(ls, r0, n), Nat.add(r0, 1n+n), u)


def plain.Place(c: Cd.Code, h: Nt.Home, ns: Nm.Trie<Fc.Info>, ls: List<&2, Ps.Lv>, n: Nat, u: Nat) -> Fl.Code:
  Code.plain(c, Fa.Place{h, ns}, ls, n, u)


# The code of a block does what K does
# ------------------------------------

# after m steps, K is at the code c, and the values env of the block are the environment that
# ls say; the frames fs take what c ends with, a list (g) or a term. The block started when K
# was after n0 steps
def Here(-c: Cd.Code, +ls: List<&2, Ps.Lv>, -n: Nat, -g: Bool, -x: R.Cx, -n0: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.Val, xs => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
    R.P5(K1.Yes(Nat.is_le(n0, m)), {R.Cx.at(x, m) == Te.next.State(c, xs, kf) : Cd.Step}, Re.Lvs.are(ls, R.Cx.env(x), env, xs), {Fl.Val.length(env) == n : Nat}, N.Below(R.Cx.env(x), g, fs, kf))>>>

# LAW: from there, the plain code of c comes to an end that is right
law code.right:
  for +c: Cd.Code
  for +p: Fs.Prog
  for +x: R.Cx
  for +real: N.Real(x)
  for +h: Nt.Home
  for +ns: Nm.Trie<Fc.Info>
  for infos: Pr.Infos.are_true(ns, R.Cx.env(x))
  for calls: S.Entries(R.Cx.env(x))
  for trees: Pr.Trees(p, R.Cx.env(x))
  for +ls: List<&2, Ps.Lv>
  for +n: Nat
  for +u: Nat
  for +g: Bool
  for kd: K.Kd(c, R.Cx.defs(x), Re.Lvs.shs(ls), g)
  for own: Pr.Has(Ps.Sites.specs(Ps.Code.sites(c, ls, n), h, u), R.Cx.env(x))
  for within: K1.Yes(H.Code.in(Code.plain(c, Fa.Place{h, ns}, ls, n, u), S.Env.names(R.Cx.env(x)), S.Prog.parts(p)))
  for +n0: Nat
  for +q: Nat
  for +env: Fl.Val
  for +fs: List<&2, Fl.Frame>
  for here: Here(c, ls, n, g, x, n0, env, fs)
  N.Runs(p, x, n0, q, Fl.State{Code.plain(c, Fa.Place{h, ns}, ls, n, u), env, fs})
