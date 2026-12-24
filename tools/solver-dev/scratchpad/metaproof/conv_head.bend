import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th
import ./par.bend as P
import ./pars.bend as Ps
import ./meta_par.bend as MP

# Conversion
# ==========
#
# bend/bend2/bendtt.lean, S2: conv_sub, and conversion under each term form. The defs of the
# term forms are made by a script from a table of the forms.

# two terms that convert have substitutions that convert (Lean: conv_sub)
def conv_subst(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c: Th.Conv<ds, a, b>, +e: List<&2, Bk.Term>, +d: Nat) -> Th.Conv<ds, Ev.Term.subst(a, e, d), Ev.Term.subst(b, e, d)>:
  match c:
    case Th.Conv{+m, pa, pb}:
      Th.Conv{Ev.Term.subst(m, e, d), MP.pars_subst(ds, a, m, pa, e, d), MP.pars_subst(ds, b, m, pb, e, d)}

# two terms that convert have shifts that convert
def conv_shift(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c: Th.Conv<ds, a, b>, +d: Nat, +k: Nat) -> Th.Conv<ds, Ev.Term.shift(a, d, k), Ev.Term.shift(b, d, k)>:
  match c:
    case Th.Conv{+m, pa, pb}:
      Th.Conv{Ev.Term.shift(m, d, k), MP.pars_shift(ds, a, m, pa, d, k), MP.pars_shift(ds, b, m, pb, d, k)}

# Term forms
# ----------
#
# The parts of a form convert: the forms convert.

