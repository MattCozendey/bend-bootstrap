# flat: no function and no thunk of the plain code ends with a list
# =================================================================

import Base
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run_lists.bend as Li
import ./specs.bend as Ps

def site.flag(s: Ps.Site, +g: Nt.Fn, -rest: List<&2, D.Spec>, h: Li.Flags(rest)) -> Li.Flags(Con{Ps.Site.spec(s, g), rest}):
  match s:
    case Ps.Site{Fl.Way.fun{_}, _, _, _, _}:
      ({==}, h)
    case Ps.Site{Fl.Way.exp{}, _, _, _, _}:
      ({==}, h)
    case Ps.Site{Fl.Way.frame{}, _, _, _, _}:
      (Unit{}, h)
    case Ps.Site{Fl.Way.run{}, _, _, _, _}:
      (Unit{}, h)

def sites.flags(ss: List<&2, Ps.Site>, +h: Nt.Home, +u: Nat) -> Li.Flags(Ps.Sites.specs(ss, h, u)):
  match ss:
    case Nil{}:
      Unit{}
    case Con{s, rest}:
      site.flag(s, Nt.Home.fn(h, u), Ps.Sites.specs(rest, h, 1n+u), sites.flags(rest, h, 1n+u))

# LEMMA: a function or a thunk of the plain code gives a term
def side.flags(s: Nt.Side, -ns: Nm.Trie<Fc.Info>, -as: List<&2, Bool>, d: Cd.Def) -> Li.Flags(Ps.Side.specs(s, ns, as, d)):
  match s d:
    case Nt.Side.call{} Cd.Def.run{+k, +c}:
      sites.flags(Ps.Code.sites(c, [Ps.Lv.list{Fl.Atom.imm{Fl.Val.nil{}}, 0n}], 0n), Nt.Home.def{Nt.Side.call{}, k}, 1n)
    case Nt.Side.call{} Cd.Def.fun{_, _, _}:
      Unit{}
    case Nt.Side.value{} Cd.Def.run{_, _}:
      Unit{}
    case Nt.Side.value{} Cd.Def.fun{_, _, _}:
      Unit{}
    case Nt.Side.tree{} Cd.Def.run{_, _}:
      Unit{}
    case Nt.Side.tree{} Cd.Def.fun{+k, _, +c}:
      (Unit{}, ({==}, ({==}, (Unit{}, sites.flags(Ps.Code.sites(c, [Ps.Lv.args()], 1n), Nt.Home.def{Nt.Side.tree{}, k}, 4n)))))

def start.flags(+u: Nat, -ns: Nm.Trie<Fc.Info>, +c: Cd.Code) -> Li.Flags(Ps.Start.specs(u, ns, c)):
  (Unit{}, sites.flags(Ps.Code.sites(c, Ps.Lvs.terms(1n, 0n), 1n), Nt.Home.rt{}, 1n+u))
