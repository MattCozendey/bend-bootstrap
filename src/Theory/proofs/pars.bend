import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th
import ./par.bend as P

# Reduction under each term form
# ==============================
#
# A run of steps of one part of a term is a run of steps of the term. One def for each part
# of each term form: its name is the form, then the part. The run comes before the part that
# it is of, so that a call on the rest of the run descends: the run is of from, and the part
# is a term that is the same as from.

def ann_x(
  -ds: List<&2, Bk.Def>,
  +T: Bk.Term,
  -from: Bk.Term,
  -x2: Bk.Term,
  run: Th.Pars<ds, from, x2>,
  +x: Bk.Term,
  same: {x == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Ann{x, T}, Bk.Term.Ann{x2, T}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Ann{x, T}, Bk.Term.Ann{_, T}>
      %same : Th.Pars<ds, Bk.Term.Ann{x, T}, Bk.Term.Ann{_, T}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Ann{mid, T},
        Th.Par.ann{x, mid, T, T, (%Equal.sym(Bk.Term, x, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, x, mid>), P.refl(ds, T), {==}, {==}},
        ann_x(ds, T, mid, x2, rest, mid, {==})
      }

def ann_T(
  -ds: List<&2, Bk.Def>,
  +x: Bk.Term,
  -from: Bk.Term,
  -T2: Bk.Term,
  run: Th.Pars<ds, from, T2>,
  +T: Bk.Term,
  same: {T == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Ann{x, T}, Bk.Term.Ann{x, T2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Ann{x, T}, Bk.Term.Ann{x, _}>
      %same : Th.Pars<ds, Bk.Term.Ann{x, T}, Bk.Term.Ann{x, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Ann{x, mid},
        Th.Par.ann{x, x, T, mid, P.refl(ds, x), (%Equal.sym(Bk.Term, T, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, T, mid>), {==}, {==}},
        ann_T(ds, x, mid, T2, rest, mid, {==})
      }

def let_v(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +f: Bk.Term,
  -from: Bk.Term,
  -v2: Bk.Term,
  run: Th.Pars<ds, from, v2>,
  +v: Bk.Term,
  same: {v == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Let{q, v, f}, Bk.Term.Let{q, v2, f}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Let{q, v, f}, Bk.Term.Let{q, _, f}>
      %same : Th.Pars<ds, Bk.Term.Let{q, v, f}, Bk.Term.Let{q, _, f}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Let{q, mid, f},
        Th.Par.lett{q, v, mid, f, f, (%Equal.sym(Bk.Term, v, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, v, mid>), P.refl(ds, f), {==}, {==}},
        let_v(ds, q, f, mid, v2, rest, mid, {==})
      }

def let_f(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +v: Bk.Term,
  -from: Bk.Term,
  -f2: Bk.Term,
  run: Th.Pars<ds, from, f2>,
  +f: Bk.Term,
  same: {f == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Let{q, v, f}, Bk.Term.Let{q, v, f2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Let{q, v, f}, Bk.Term.Let{q, v, _}>
      %same : Th.Pars<ds, Bk.Term.Let{q, v, f}, Bk.Term.Let{q, v, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Let{q, v, mid},
        Th.Par.lett{q, v, v, f, mid, P.refl(ds, v), (%Equal.sym(Bk.Term, f, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, f, mid>), {==}, {==}},
        let_f(ds, q, v, mid, f2, rest, mid, {==})
      }

def typ_q(
  -ds: List<&2, Bk.Def>,
  -from: Bk.Term,
  -q2: Bk.Term,
  run: Th.Pars<ds, from, q2>,
  +q: Bk.Term,
  same: {q == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Typ{q}, Bk.Term.Typ{q2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Typ{q}, Bk.Term.Typ{_}>
      %same : Th.Pars<ds, Bk.Term.Typ{q}, Bk.Term.Typ{_}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Typ{mid},
        Th.Par.typ{q, mid, (%Equal.sym(Bk.Term, q, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, q, mid>), {==}, {==}},
        typ_q(ds, mid, q2, rest, mid, {==})
      }

def min_a(
  -ds: List<&2, Bk.Def>,
  +b: Bk.Term,
  -from: Bk.Term,
  -a2: Bk.Term,
  run: Th.Pars<ds, from, a2>,
  +a: Bk.Term,
  same: {a == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Min{a, b}, Bk.Term.Min{a2, b}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Min{a, b}, Bk.Term.Min{_, b}>
      %same : Th.Pars<ds, Bk.Term.Min{a, b}, Bk.Term.Min{_, b}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Min{mid, b},
        Th.Par.min{a, mid, b, b, (%Equal.sym(Bk.Term, a, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, a, mid>), P.refl(ds, b), {==}, {==}},
        min_a(ds, b, mid, a2, rest, mid, {==})
      }

def min_b(
  -ds: List<&2, Bk.Def>,
  +a: Bk.Term,
  -from: Bk.Term,
  -b2: Bk.Term,
  run: Th.Pars<ds, from, b2>,
  +b: Bk.Term,
  same: {b == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Min{a, b}, Bk.Term.Min{a, b2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Min{a, b}, Bk.Term.Min{a, _}>
      %same : Th.Pars<ds, Bk.Term.Min{a, b}, Bk.Term.Min{a, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Min{a, mid},
        Th.Par.min{a, a, b, mid, P.refl(ds, a), (%Equal.sym(Bk.Term, b, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, b, mid>), {==}, {==}},
        min_b(ds, a, mid, b2, rest, mid, {==})
      }

def all_A(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +B: Bk.Term,
  -from: Bk.Term,
  -A2: Bk.Term,
  run: Th.Pars<ds, from, A2>,
  +A: Bk.Term,
  same: {A == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.All{q, A, B}, Bk.Term.All{q, A2, B}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.All{q, A, B}, Bk.Term.All{q, _, B}>
      %same : Th.Pars<ds, Bk.Term.All{q, A, B}, Bk.Term.All{q, _, B}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.All{q, mid, B},
        Th.Par.all{q, A, mid, B, B, (%Equal.sym(Bk.Term, A, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, A, mid>), P.refl(ds, B), {==}, {==}},
        all_A(ds, q, B, mid, A2, rest, mid, {==})
      }

def all_B(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +A: Bk.Term,
  -from: Bk.Term,
  -B2: Bk.Term,
  run: Th.Pars<ds, from, B2>,
  +B: Bk.Term,
  same: {B == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.All{q, A, B}, Bk.Term.All{q, A, B2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.All{q, A, B}, Bk.Term.All{q, A, _}>
      %same : Th.Pars<ds, Bk.Term.All{q, A, B}, Bk.Term.All{q, A, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.All{q, A, mid},
        Th.Par.all{q, A, A, B, mid, P.refl(ds, A), (%Equal.sym(Bk.Term, B, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, B, mid>), {==}, {==}},
        all_B(ds, q, A, mid, B2, rest, mid, {==})
      }

def lam_f(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  -from: Bk.Term,
  -f2: Bk.Term,
  run: Th.Pars<ds, from, f2>,
  +f: Bk.Term,
  same: {f == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{q, f2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{q, _}>
      %same : Th.Pars<ds, Bk.Term.Lam{q, f}, Bk.Term.Lam{q, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Lam{q, mid},
        Th.Par.lam{q, q, f, mid, (%Equal.sym(Bk.Term, f, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, f, mid>), P.lams_as_refl(q), {==}, {==}},
        lam_f(ds, q, mid, f2, rest, mid, {==})
      }

def app_f(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +x: Bk.Term,
  -from: Bk.Term,
  -f2: Bk.Term,
  run: Th.Pars<ds, from, f2>,
  +f: Bk.Term,
  same: {f == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, _, x}>
      %same : Th.Pars<ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, _, x}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.App{q, mid, x},
        Th.Par.app{q, f, mid, x, x, (%Equal.sym(Bk.Term, f, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, f, mid>), P.refl(ds, x), {==}, {==}},
        app_f(ds, q, x, mid, f2, rest, mid, {==})
      }

def app_x(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +f: Bk.Term,
  -from: Bk.Term,
  -x2: Bk.Term,
  run: Th.Pars<ds, from, x2>,
  +x: Bk.Term,
  same: {x == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, x2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, _}>
      %same : Th.Pars<ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.App{q, f, mid},
        Th.Par.app{q, f, f, x, mid, P.refl(ds, f), (%Equal.sym(Bk.Term, x, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, x, mid>), {==}, {==}},
        app_x(ds, q, f, mid, x2, rest, mid, {==})
      }

def sig_A(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +B: Bk.Term,
  -from: Bk.Term,
  -A2: Bk.Term,
  run: Th.Pars<ds, from, A2>,
  +A: Bk.Term,
  same: {A == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Sig{q, A, B}, Bk.Term.Sig{q, A2, B}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Sig{q, A, B}, Bk.Term.Sig{q, _, B}>
      %same : Th.Pars<ds, Bk.Term.Sig{q, A, B}, Bk.Term.Sig{q, _, B}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Sig{q, mid, B},
        Th.Par.sig{q, A, mid, B, B, (%Equal.sym(Bk.Term, A, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, A, mid>), P.refl(ds, B), {==}, {==}},
        sig_A(ds, q, B, mid, A2, rest, mid, {==})
      }

def sig_B(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +A: Bk.Term,
  -from: Bk.Term,
  -B2: Bk.Term,
  run: Th.Pars<ds, from, B2>,
  +B: Bk.Term,
  same: {B == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Sig{q, A, B}, Bk.Term.Sig{q, A, B2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Sig{q, A, B}, Bk.Term.Sig{q, A, _}>
      %same : Th.Pars<ds, Bk.Term.Sig{q, A, B}, Bk.Term.Sig{q, A, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Sig{q, A, mid},
        Th.Par.sig{q, A, A, B, mid, P.refl(ds, A), (%Equal.sym(Bk.Term, B, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, B, mid>), {==}, {==}},
        sig_B(ds, q, A, mid, B2, rest, mid, {==})
      }

def tup_a(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +b: Bk.Term,
  -from: Bk.Term,
  -a2: Bk.Term,
  run: Th.Pars<ds, from, a2>,
  +a: Bk.Term,
  same: {a == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, _, b}>
      %same : Th.Pars<ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, _, b}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Tup{q, mid, b},
        Th.Par.tup{q, a, mid, b, b, (%Equal.sym(Bk.Term, a, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, a, mid>), P.refl(ds, b), {==}, {==}},
        tup_a(ds, q, b, mid, a2, rest, mid, {==})
      }

def tup_b(
  -ds: List<&2, Bk.Def>,
  +q: Bk.Quan,
  +a: Bk.Term,
  -from: Bk.Term,
  -b2: Bk.Term,
  run: Th.Pars<ds, from, b2>,
  +b: Bk.Term,
  same: {b == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a, b2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a, _}>
      %same : Th.Pars<ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Tup{q, a, mid},
        Th.Par.tup{q, a, a, b, mid, P.refl(ds, a), (%Equal.sym(Bk.Term, b, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, b, mid>), {==}, {==}},
        tup_b(ds, q, a, mid, b2, rest, mid, {==})
      }

def prj_h(
  -ds: List<&2, Bk.Def>,
  -from: Bk.Term,
  -h2: Bk.Term,
  run: Th.Pars<ds, from, h2>,
  +h: Bk.Term,
  same: {h == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Prj{h}, Bk.Term.Prj{h2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Prj{h}, Bk.Term.Prj{_}>
      %same : Th.Pars<ds, Bk.Term.Prj{h}, Bk.Term.Prj{_}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Prj{mid},
        Th.Par.prj{h, mid, (%Equal.sym(Bk.Term, h, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, h, mid>), {==}, {==}},
        prj_h(ds, mid, h2, rest, mid, {==})
      }

def mat_h(
  -ds: List<&2, Bk.Def>,
  +k: List<&2, Word(8n)>,
  +m: Bk.Term,
  -from: Bk.Term,
  -h2: Bk.Term,
  run: Th.Pars<ds, from, h2>,
  +h: Bk.Term,
  same: {h == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, h2, m}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, _, m}>
      %same : Th.Pars<ds, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, _, m}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Mat{k, mid, m},
        Th.Par.mat{k, h, mid, m, m, (%Equal.sym(Bk.Term, h, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, h, mid>), P.refl(ds, m), {==}, {==}},
        mat_h(ds, k, m, mid, h2, rest, mid, {==})
      }

def mat_m(
  -ds: List<&2, Bk.Def>,
  +k: List<&2, Word(8n)>,
  +h: Bk.Term,
  -from: Bk.Term,
  -m2: Bk.Term,
  run: Th.Pars<ds, from, m2>,
  +m: Bk.Term,
  same: {m == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, h, m2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, h, _}>
      %same : Th.Pars<ds, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k, h, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Mat{k, h, mid},
        Th.Par.mat{k, h, h, m, mid, P.refl(ds, h), (%Equal.sym(Bk.Term, m, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, m, mid>), {==}, {==}},
        mat_m(ds, k, h, mid, m2, rest, mid, {==})
      }

def eql_a(
  -ds: List<&2, Bk.Def>,
  +b: Bk.Term,
  +T: Bk.Term,
  -from: Bk.Term,
  -a2: Bk.Term,
  run: Th.Pars<ds, from, a2>,
  +a: Bk.Term,
  same: {a == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a2, b, T}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{_, b, T}>
      %same : Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{_, b, T}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Eql{mid, b, T},
        Th.Par.eql{a, mid, b, b, T, T, (%Equal.sym(Bk.Term, a, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, a, mid>), P.refl(ds, b), P.refl(ds, T), {==}, {==}},
        eql_a(ds, b, T, mid, a2, rest, mid, {==})
      }

def eql_b(
  -ds: List<&2, Bk.Def>,
  +a: Bk.Term,
  +T: Bk.Term,
  -from: Bk.Term,
  -b2: Bk.Term,
  run: Th.Pars<ds, from, b2>,
  +b: Bk.Term,
  same: {b == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a, b2, T}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a, _, T}>
      %same : Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a, _, T}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Eql{a, mid, T},
        Th.Par.eql{a, a, b, mid, T, T, P.refl(ds, a), (%Equal.sym(Bk.Term, b, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, b, mid>), P.refl(ds, T), {==}, {==}},
        eql_b(ds, a, T, mid, b2, rest, mid, {==})
      }

def eql_T(
  -ds: List<&2, Bk.Def>,
  +a: Bk.Term,
  +b: Bk.Term,
  -from: Bk.Term,
  -T2: Bk.Term,
  run: Th.Pars<ds, from, T2>,
  +T: Bk.Term,
  same: {T == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a, b, T2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a, b, _}>
      %same : Th.Pars<ds, Bk.Term.Eql{a, b, T}, Bk.Term.Eql{a, b, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Eql{a, b, mid},
        Th.Par.eql{a, a, b, b, T, mid, P.refl(ds, a), P.refl(ds, b), (%Equal.sym(Bk.Term, T, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, T, mid>), {==}, {==}},
        eql_T(ds, a, b, mid, T2, rest, mid, {==})
      }

def rwt_e(
  -ds: List<&2, Bk.Def>,
  +P: Bk.Term,
  +f: Bk.Term,
  -from: Bk.Term,
  -e2: Bk.Term,
  run: Th.Pars<ds, from, e2>,
  +e: Bk.Term,
  same: {e == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{e2, P, f}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{_, P, f}>
      %same : Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{_, P, f}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Rwt{mid, P, f},
        Th.Par.rwt{e, mid, P, P, f, f, (%Equal.sym(Bk.Term, e, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, e, mid>), P.refl(ds, P), P.refl(ds, f), {==}, {==}},
        rwt_e(ds, P, f, mid, e2, rest, mid, {==})
      }

def rwt_P(
  -ds: List<&2, Bk.Def>,
  +e: Bk.Term,
  +f: Bk.Term,
  -from: Bk.Term,
  -P2: Bk.Term,
  run: Th.Pars<ds, from, P2>,
  +P: Bk.Term,
  same: {P == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{e, P2, f}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{e, _, f}>
      %same : Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{e, _, f}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Rwt{e, mid, f},
        Th.Par.rwt{e, e, P, mid, f, f, P.refl(ds, e), (%Equal.sym(Bk.Term, P, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, P, mid>), P.refl(ds, f), {==}, {==}},
        rwt_P(ds, e, f, mid, P2, rest, mid, {==})
      }

def rwt_f(
  -ds: List<&2, Bk.Def>,
  +e: Bk.Term,
  +P: Bk.Term,
  -from: Bk.Term,
  -f2: Bk.Term,
  run: Th.Pars<ds, from, f2>,
  +f: Bk.Term,
  same: {f == from : Bk.Term}
) -> Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{e, P, f2}>:
  match run:
    case Th.Pars.refl{eq}:
      %eq : Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{e, P, _}>
      %same : Th.Pars<ds, Bk.Term.Rwt{e, P, f}, Bk.Term.Rwt{e, P, _}>
      Th.Pars.refl{{==}}
    case Th.Pars.step{+mid, s, rest}:
      Th.Pars.step{
        Bk.Term.Rwt{e, P, mid},
        Th.Par.rwt{e, e, P, P, f, mid, P.refl(ds, e), P.refl(ds, P), (%Equal.sym(Bk.Term, f, from, same) : Th.Par<ds, _, mid>; s : Th.Par<ds, f, mid>), {==}, {==}},
        rwt_f(ds, e, P, mid, f2, rest, mid, {==})
      }
