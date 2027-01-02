# flat: what the values of a plain block stand for
# ================================================
#
# A block has each level of K's environment somewhere (specs.bend: Lv): as one of its
# values, as a constant, or as a list that it made itself.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ./specs.bend as Ps
import ./run_kind.bend as K
import ../../../Shared/proofs/kit.bend as K1

# Shapes
# ------

# what the block knows of a constant, the value of a term
def Imm.sh(v: Fl.Val) -> K.Sh:
  match v:
    case Fl.Val.lab{k}:
      K.Sh.lab{k}
    case Fl.Val.exp{_, _}:
      K.Sh.bad{}
    case _:
      K.Sh.term{}

def Term.sh(a: Fl.Atom) -> K.Sh:
  match a:
    case Fl.Atom.imm{v}:
      Imm.sh(v)
    case Fl.Atom.loc{_}:
      K.Sh.term{}

# what the block knows of the level l, for the kinds of run_kind.bend
def Lv.sh(l: Ps.Lv) -> K.Sh:
  match l:
    case Ps.Lv.term{a}:
      Term.sh(a)
    case Ps.Lv.list{a, n}:
      match a:
        case Fl.Atom.imm{_}:
          K.Sh.nil{}
        case Fl.Atom.loc{_}:
          K.Sh.list{n}
    case Ps.Lv.con{_, a, b}:
      K.Sh.con{Lv.sh(a), Lv.sh(b)}

def Lvs.shs(ls: List<&2, Ps.Lv>) -> List<&2, K.Sh>:
  match ls:
    case Nil{}:
      ls
    case Con{l, rest}:
      Con{Lv.sh(l), Lvs.shs(rest)}

def sh.defs(a1: Cd.Atom, x: R.Cx, ls: List<&2, Ps.Lv>) -> Maybe<&2, K.Sh>:
  K.Atom.sh(a1, R.Cx.defs(x), Lvs.shs(ls))


# Values
# ------

# the constants of the plain code. None of them is a pair (specs.bend: Atom.lv)
def Imm.is_plain(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.lab{_}:
      True{}
    case Fl.Val.rfl{}:
      True{}
    case Fl.Val.opq{}:
      True{}
    case Fl.Val.nil{}:
      True{}
    case Fl.Val.fun{_, _}:
      True{}
    case Fl.Val.exp{_, _}:
      True{}
    case _:
      False{}

# the atom a stands for the value x of K, in a block with the values env. A constant is one
# that a template can name
def At.is(a: Fl.Atom, -E: D.Env, -env: Fl.Val, -x: Cd.Val) -> Data:
  match a:
    case Fl.Atom.loc{i}:
      R.Is(D.Vals.den(Fl.Val.at(env, i), E), x)
    case Fl.Atom.imm{v}:
      K1.P2(R.Is(D.Imm.den(D.Env.defs(E), v), x), K1.Yes(Imm.is_plain(v)))

# so does the level l, and x is what l says of it
def Lv.is(l: Ps.Lv, -E: D.Env, -env: Fl.Val, -x: Cd.Val) -> Data:
  match l:
    case Ps.Lv.term{a}:
      K1.P2(At.is(a, E, env, x), K1.Yes(Ks.Val.is_term(x)))
    case Ps.Lv.list{a, n}:
      K1.P2(At.is(a, E, env, x), K1.Yes(D.Val.is_long(n, x)))
    # all its values are those of terms, and there are as many as b says
    case Ps.Lv.con{i, a, +b}:
      K1.P3(At.is(Fl.Atom.loc{i}, E, env, x), K1.Yes(D.Val.is_long(1n+Ps.Lv.size(b), x)), Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, ys =>
        K1.P3({x == Cd.Val.con{y, ys} : Cd.Val}, Lv.is(a, E, env, y), Lv.is(b, E, env, ys))>>)

# the levels ls stand for the environment xs of K
def Lvs.are(ls: List<&2, Ps.Lv>, -E: D.Env, -env: Fl.Val, xs: Cd.Val) -> Data:
  match ls xs:
    case Nil{} Cd.Val.nil{}:
      Unit
    case Con{l, rest} Cd.Val.con{x, ys}:
      K1.P2(Lv.is(l, E, env, x), Lvs.are(rest, E, env, ys))
    case _ _:
      Empty
