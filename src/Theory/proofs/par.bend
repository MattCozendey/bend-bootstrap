import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th

# Reduction: its first facts
# ==========================

# a quantity is itself
def lams_as_refl(q: Bk.Quan) -> {Th.Quan.lams_as(q, q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# a term reduces to itself in one parallel step
def refl(-ds: List<&2, Bk.Def>, t: Bk.Term) -> Th.Par<ds, t, t>:
  match t:
    case Bk.Term.Var{i}:
      Th.Par.var{i, {==}, {==}}
    case Bk.Term.Ref{k}:
      Th.Par.ref{k, {==}, {==}}
    case Bk.Term.Ann{+x, +T}:
      Th.Par.ann{x, x, T, T, refl(ds, x), refl(ds, T), {==}, {==}}
    case Bk.Term.Let{q, +v, +f}:
      Th.Par.lett{q, v, v, f, f, refl(ds, v), refl(ds, f), {==}, {==}}
    case Bk.Term.Typ{+q}:
      Th.Par.typ{q, q, refl(ds, q), {==}, {==}}
    case Bk.Term.Min{+a, +b}:
      Th.Par.min{a, a, b, b, refl(ds, a), refl(ds, b), {==}, {==}}
    case Bk.Term.All{q, +A, +B}:
      Th.Par.all{q, A, A, B, B, refl(ds, A), refl(ds, B), {==}, {==}}
    case Bk.Term.Lam{+q, +f}:
      Th.Par.lam{q, q, f, f, refl(ds, f), lams_as_refl(q), {==}, {==}}
    case Bk.Term.App{q, +f, +x}:
      Th.Par.app{q, f, f, x, x, refl(ds, f), refl(ds, x), {==}, {==}}
    case Bk.Term.Sig{q, +A, +B}:
      Th.Par.sig{q, A, A, B, B, refl(ds, A), refl(ds, B), {==}, {==}}
    case Bk.Term.Tup{q, +a, +b}:
      Th.Par.tup{q, a, a, b, b, refl(ds, a), refl(ds, b), {==}, {==}}
    case Bk.Term.Prj{+h}:
      Th.Par.prj{h, h, refl(ds, h), {==}, {==}}
    case Bk.Term.Enu{ks}:
      Th.Par.enu{ks, {==}, {==}}
    case Bk.Term.Lab{k}:
      Th.Par.lab{k, {==}, {==}}
    case Bk.Term.Mat{k, +h, +m}:
      Th.Par.mat{k, h, h, m, m, refl(ds, h), refl(ds, m), {==}, {==}}
    case Bk.Term.Efq{}:
      Th.Par.efq{{==}, {==}}
    case Bk.Term.Eql{+a, +b, +T}:
      Th.Par.eql{a, a, b, b, T, T, refl(ds, a), refl(ds, b), refl(ds, T), {==}, {==}}
    case Bk.Term.Rfl{}:
      Th.Par.rfl{{==}, {==}}
    case Bk.Term.Rwt{+e, +P, +f}:
      Th.Par.rwt{e, e, P, P, f, f, refl(ds, e), refl(ds, P), refl(ds, f), {==}, {==}}

# one step is a run of steps
def one(-ds: List<&2, Bk.Def>, -t: Bk.Term, u: Bk.Term, p: Th.Par<ds, t, u>) -> Th.Pars<ds, t, u>:
  Th.Pars.step{u, p, Th.Pars.refl{{==}}}

# a run of steps, and then another one
def trans(
  -ds: List<&2, Bk.Def>,
  -a: Bk.Term,
  -b: Bk.Term,
  -c: Bk.Term,
  p: Th.Pars<ds, a, b>,
  q: Th.Pars<ds, b, c>
) -> Th.Pars<ds, a, c>:
  match p:
    case Th.Pars.refl{e}:
      %Equal.sym(Bk.Term, a, b, e) : Th.Pars<ds, _, c>
      q
    case Th.Pars.step{m, s, rest}:
      Th.Pars.step{m, s, trans(ds, m, b, c, rest, q)}

# a term converts to itself
def conv_refl(-ds: List<&2, Bk.Def>, t: Bk.Term) -> Th.Conv<ds, t, t>:
  Th.Conv{t, Th.Pars.refl{{==}}, Th.Pars.refl{{==}}}

# conversion goes both ways
def conv_sym(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, c: Th.Conv<ds, a, b>) -> Th.Conv<ds, b, a>:
  match c:
    case Th.Conv{m, pa, pb}:
      Th.Conv{m, pb, pa}

# two terms that reduce to one term convert
def conv_of(
  -ds: List<&2, Bk.Def>,
  -a: Bk.Term,
  -b: Bk.Term,
  c: Bk.Term,
  pa: Th.Pars<ds, a, c>,
  pb: Th.Pars<ds, b, c>
) -> Th.Conv<ds, a, b>:
  Th.Conv{c, pa, pb}
