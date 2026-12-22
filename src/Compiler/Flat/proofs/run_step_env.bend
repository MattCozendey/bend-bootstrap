# flat: the atoms of K in a plain block
# =====================================
#
# The block knows what each atom of K is (specs.bend: Atom.lv), and has its value: as one of
# its own values, or as a constant.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/code_kit.bend as Ki
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/val_spec.bend as V
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as E

# Environments
# ------------

# an environment for some levels has a value for the first one, and some for the others
def con.use(xs: Cd.Val, -l: Ps.Lv, -rest: List<&2, Ps.Lv>, -E: D.Env, -env: Fl.Val, -G: Cd.Val -> Type, h: E.Lvs.are(Con{l, rest}, E, env, xs),
  f: @+x: Cd.Val -> @+ys: Cd.Val -> @+a: E.Lv.is(l, E, env, x) -> @+b: E.Lvs.are(rest, E, env, ys) -> G(Cd.Val.con{x, ys})) -> G(xs):
  match xs h:
    case Cd.Val.con{+x, +ys} Tuple{a, b}:
      f(x)(ys)(a)(b)
    case Cd.Val.lab{+k} +h0:
      Empty.absurd(G(Cd.Val.lab{k}), h0)
    case Cd.Val.rfl{} +h0:
      Empty.absurd(G(Cd.Val.rfl{}), h0)
    case Cd.Val.opq{} +h0:
      Empty.absurd(G(Cd.Val.opq{}), h0)
    case Cd.Val.tup{+q, +a, +b} +h0:
      Empty.absurd(G(Cd.Val.tup{q, a, b}), h0)
    case Cd.Val.fun{+d, +f, +vs} +h0:
      Empty.absurd(G(Cd.Val.fun{d, f, vs}), h0)
    case Cd.Val.exp{+f, +vs} +h0:
      Empty.absurd(G(Cd.Val.exp{f, vs}), h0)
    case Cd.Val.pap{+k, +d, +vs} +h0:
      Empty.absurd(G(Cd.Val.pap{k, d, vs}), h0)
    case Cd.Val.nil{} +h0:
      Empty.absurd(G(Cd.Val.nil{}), h0)

def nil.use(xs: Cd.Val, -E: D.Env, -env: Fl.Val, -G: Cd.Val -> Type, h: E.Lvs.are(Nil{}, E, env, xs), f: G(Cd.Val.nil{})) -> G(xs):
  match xs:
    case Cd.Val.nil{}:
      f
    case Cd.Val.lab{+k}:
      Empty.absurd(G(Cd.Val.lab{k}), h)
    case Cd.Val.rfl{}:
      Empty.absurd(G(Cd.Val.rfl{}), h)
    case Cd.Val.opq{}:
      Empty.absurd(G(Cd.Val.opq{}), h)
    case Cd.Val.tup{+q, +a, +b}:
      Empty.absurd(G(Cd.Val.tup{q, a, b}), h)
    case Cd.Val.fun{+d, +f, +vs}:
      Empty.absurd(G(Cd.Val.fun{d, f, vs}), h)
    case Cd.Val.exp{+f, +vs}:
      Empty.absurd(G(Cd.Val.exp{f, vs}), h)
    case Cd.Val.pap{+k, +d, +vs}:
      Empty.absurd(G(Cd.Val.pap{k, d, vs}), h)
    case Cd.Val.con{+x, +ys}:
      Empty.absurd(G(Cd.Val.con{x, ys}), h)

# Atoms
# -----

# the level l of the block has the shape s, and stands for the value v of K
def Known(-l: Ps.Lv, -s: K.Sh, -v: Maybe<&2, Cd.Val>, -E: D.Env, -env: Fl.Val) -> Data:
  Sigma<&2, &2, Cd.Val, x => R.P3({v == Some{x} : Maybe<&2, Cd.Val>}, {E.Lv.sh(l) == s : K.Sh}, E.Lv.is(l, E, env, x))>

def none.sh(-G: Type, -s: K.Sh, h: {None{} == Some{s} : Maybe<&2, K.Sh>}) -> G:
  Ki.none.some(K.Sh, G, s, h)

def level.known(ls: List<&2, Ps.Lv>, i: Nat, +xs: Cd.Val, -E: D.Env, -env: Fl.Val, +s: K.Sh, h: E.Lvs.are(ls, E, env, xs), +e: {K.Shs.at(E.Lvs.shs(ls), i) == Some{s} : Maybe<&2, K.Sh>}) -> Known(Ps.Lvs.at(ls, i), s, Cd.Val.at(xs, i), E, env):
  match ls i:
    case Nil{} +i0:
      none.sh(Known(Ps.Lvs.at(Nil{}, i0), s, Cd.Val.at(xs, i0), E, env), s, e)
    case Con{+l, +rest} 0n:
      con.use(xs, l, rest, E, env, z => Known(l, s, Cd.Val.at(z, 0n), E, env), h, x => ys => a => b => (x, ({==}, (Ki.some.inj(K.Sh, E.Lv.sh(l), s, e), a))))
    case Con{+l, +rest} 1n+(+p):
      con.use(xs, l, rest, E, env, z => Known(Ps.Lvs.at(rest, p), s, Cd.Val.at(z, 1n+p), E, env), h, x => ys => a => b => level.known(rest, p, ys, E, env, s, b, e))

# a function that the book has
def glo.known(d: Maybe<&2, Cd.Def>, -k: List<&2, Word(8n)>, -s: K.Sh, -E: D.Env, -env: Fl.Val, q: {Cd.Def.find(D.Env.defs(E), k) == d : Maybe<&2, Cd.Def>}, e: {K.Sh.when(K.Def.is_fun(d)) == Some{s} : Maybe<&2, K.Sh>}) ->
  Known(Ps.Lv.term{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}, s, Cd.Val.glo(d), E, env):
  match d:
    case Some{Cd.Def.fun{+j, +dead, +c}}:
      (Cd.Val.pap{j, dead, Cd.Val.nil{}}, ({==}, (Ki.some.inj(K.Sh, K.Sh.term{}, s, e), ((%Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(D.Env.defs(E), k), Some{Cd.Def.fun{j, dead, c}}, q) : R.Is(Cd.Val.glo(_), Cd.Val.pap{j, dead, Cd.Val.nil{}}); {==}), {==}))))
    case Some{Cd.Def.run{+j, +c}}:
      none.sh(Known(Ps.Lv.term{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}, s, Cd.Val.glo(Some{Cd.Def.run{j, c}}), E, env), s, e)
    case None{}:
      none.sh(Known(Ps.Lv.term{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}, s, Cd.Val.glo(None{}), E, env), s, e)

# what K has for the atom a, the block has too
def atom.known(a: Cd.Atom, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, -env: Fl.Val, +s: K.Sh, h: E.Lvs.are(ls, E, env, xs), +e: {K.Atom.sh(a, D.Env.defs(E), E.Lvs.shs(ls)) == Some{s} : Maybe<&2, K.Sh>}) ->
  Known(Ps.Atom.lv(ls, a), s, Cd.Atom.val(D.Env.defs(E), xs, a), E, env):
  match a:
    case Cd.Atom.loc{+i}:
      level.known(ls, i, xs, E, env, s, h, e)
    case Cd.Atom.lab{+k}:
      (Cd.Val.lab{k}, ({==}, (Ki.some.inj(K.Sh, K.Sh.lab{k}, s, e), ({==}, {==}))))
    case Cd.Atom.rfl{}:
      (Cd.Val.rfl{}, ({==}, (Ki.some.inj(K.Sh, K.Sh.term{}, s, e), ({==}, {==}))))
    case Cd.Atom.opq{}:
      (Cd.Val.opq{}, ({==}, (Ki.some.inj(K.Sh, K.Sh.term{}, s, e), ({==}, {==}))))
    case Cd.Atom.nil{}:
      (Cd.Val.nil{}, ({==}, (Ki.some.inj(K.Sh, K.Sh.nil{}, s, e), ({==}, {==}))))
    case Cd.Atom.glo{+k}:
      glo.known(Cd.Def.find(D.Env.defs(E), k), k, s, E, env, {==}, e)
    case Cd.Atom.bad{}:
      (Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, ({==}, (Ki.some.inj(K.Sh, K.Sh.bad{}, s, e), ({==}, {==}))))
