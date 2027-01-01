import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/free.bend as Fr
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/par.bend as P
import ../../../Theory/proofs/pars.bend as Ps
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ./meaning.bend as Mg
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx

# Runs of steps
# =============
#
# The rules of the kernel as runs of one step (MF.Run), and runs of a part of a term. Closed terms.

def Ds() -> Data:
  Ctx.Defs()

def Name() -> Data:
  Ctx.Name()

def Run(-ds: Ds, -t: Bk.Term, -u: Bk.Term) -> Data:
  MF.Run<ds, t, u>

# Runs
# ----

def same(-ds: Ds, -t: Bk.Term) -> Run(ds, t, t):
  MF.Run.refl{{==}}

def trans(-ds: Ds, -a: Bk.Term, -b: Bk.Term, -c: Bk.Term, p: Run(ds, a, b), q: Run(ds, b, c)) -> Run(ds, a, c):
  match p:
    case MF.Run.refl{e}:
      %Equal.sym(Bk.Term, a, b, e) : Run(ds, _, c)
      q
    case MF.Run.step{m, s, rest}:
      MF.Run.step{m, s, trans(ds, m, b, c, rest, q)}

def one(-ds: Ds, -t: Bk.Term, u: Bk.Term, p: Th.Par<ds, t, u>) -> Run(ds, t, u):
  MF.Run.step{u, MP.Step.of(ds, t, u, p), MF.Run.refl{{==}}}

# Parts
# -----

def app_f(-ds: Ds, +q: Bk.Quan, +f: Bk.Term, -f2: Bk.Term, +x: Bk.Term, r: Run(ds, f, f2)) -> Run(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x}):
  MF.Run.of(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x}, Ps.app_f(ds, q, x, f, f2, MF.Run.pars(ds, f, f2, r), f, {==}))

def app_x(-ds: Ds, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, -x2: Bk.Term, r: Run(ds, x, x2)) -> Run(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, x2}):
  MF.Run.of(ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f, x2}, Ps.app_x(ds, q, f, x, x2, MF.Run.pars(ds, x, x2, r), x, {==}))

def tup_a(-ds: Ds, +q: Bk.Quan, +a: Bk.Term, -a2: Bk.Term, +b: Bk.Term, r: Run(ds, a, a2)) -> Run(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b}):
  MF.Run.of(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a2, b}, Ps.tup_a(ds, q, b, a, a2, MF.Run.pars(ds, a, a2, r), a, {==}))

def tup_b(-ds: Ds, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, -b2: Bk.Term, r: Run(ds, b, b2)) -> Run(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a, b2}):
  MF.Run.of(ds, Bk.Term.Tup{q, a, b}, Bk.Term.Tup{q, a, b2}, Ps.tup_b(ds, q, a, b, b2, MF.Run.pars(ds, b, b2, r), b, {==}))

def min_a(-ds: Ds, +a: Bk.Term, -a2: Bk.Term, +b: Bk.Term, r: Run(ds, a, a2)) -> Run(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a2, b}):
  MF.Run.of(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a2, b}, Ps.min_a(ds, b, a, a2, MF.Run.pars(ds, a, a2, r), a, {==}))

def min_b(-ds: Ds, +a: Bk.Term, +b: Bk.Term, -b2: Bk.Term, r: Run(ds, b, b2)) -> Run(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a, b2}):
  MF.Run.of(ds, Bk.Term.Min{a, b}, Bk.Term.Min{a, b2}, Ps.min_b(ds, a, b, b2, MF.Run.pars(ds, b, b2, r), b, {==}))

def rwt_e(-ds: Ds, +e: Bk.Term, -e2: Bk.Term, +p: Bk.Term, +f: Bk.Term, r: Run(ds, e, e2)) -> Run(ds, Bk.Term.Rwt{e, p, f}, Bk.Term.Rwt{e2, p, f}):
  MF.Run.of(ds, Bk.Term.Rwt{e, p, f}, Bk.Term.Rwt{e2, p, f}, Ps.rwt_e(ds, p, f, e, e2, MF.Run.pars(ds, e, e2, r), e, {==}))

# Rules
# -----

def delta(-ds: Ds, +k: Name, +n: Name, +T: Bk.Term, +v: Bk.Term, +o: Bool, g: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}, h: Bo.True(Th.Term.is_closed(v, 0n))) -> Run(ds, Bk.Term.Ref{k}, v):
  one(ds, Bk.Term.Ref{k}, v, Th.Par.delta{k, n, T, o, g, h, {==}})

def unann(-ds: Ds, +x: Bk.Term, +T: Bk.Term) -> Run(ds, Bk.Term.Ann{x, T}, x):
  one(ds, Bk.Term.Ann{x, T}, x, Th.Par.unann{x, T, P.refl(ds, x), {==}})

def unlet(-ds: Ds, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term) -> Run(ds, Bk.Term.Let{q, v, f}, Ev.Term.inst(f, v)):
  one(ds, Bk.Term.Let{q, v, f}, Ev.Term.inst(f, v), Th.Par.unlet{q, v, v, f, f, P.refl(ds, v), P.refl(ds, f), {==}, {==}})

def beta(-ds: Ds, +q: Bk.Quan, +p: Bk.Quan, +f: Bk.Term, +x: Bk.Term) -> Run(ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, Ev.Term.inst(f, x)):
  one(ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, Ev.Term.inst(f, x), Th.Par.beta{q, p, f, f, x, x, P.refl(ds, f), P.refl(ds, x), {==}, {==}})

def split(-ds: Ds, +q: Bk.Quan, +r: Bk.Quan, +h: Bk.Term, +a: Bk.Term, +b: Bk.Term) -> Run(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}):
  one(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, a}, b}, Th.Par.split{q, r, h, h, a, a, b, b, P.refl(ds, h), P.refl(ds, a), P.refl(ds, b), {==}, {==}})

def hit(-ds: Ds, +q: Bk.Quan, +k: Name, +h: Bk.Term, +m: Bk.Term) -> Run(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, h):
  one(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, h, Th.Par.hit{q, k, h, m, P.refl(ds, h), {==}})

def miss(-ds: Ds, +q: Bk.Quan, +j: Name, +k: Name, +h: Bk.Term, +m: Bk.Term, ne: Bo.False(Sd.Name.is_eq(j, k))) -> Run(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, Bk.Term.App{q, m, Bk.Term.Lab{j}}):
  one(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, Bk.Term.App{q, m, Bk.Term.Lab{j}}, Th.Par.miss{q, j, k, h, m, m, P.refl(ds, m), ne, {==}, {==}})

def cast(-ds: Ds, +p: Bk.Term, +f: Bk.Term) -> Run(ds, Bk.Term.Rwt{Bk.Term.Rfl{}, p, f}, f):
  one(ds, Bk.Term.Rwt{Bk.Term.Rfl{}, p, f}, f, Th.Par.cast{p, f, P.refl(ds, f), {==}})

def meet(-ds: Ds, +a: Bk.Term, +b: Bk.Term) -> Run(ds, Bk.Term.Min{a, b}, Th.Term.qmin(a, b)):
  one(ds, Bk.Term.Min{a, b}, Th.Term.qmin(a, b), Th.Par.meet{a, a, b, b, P.refl(ds, a), P.refl(ds, b), {==}, {==}})

# Terms that need no index
# ------------------------

def tight_closed(+T: Bk.Term, h: {Mg.Term.loose(T) == 0n : Nat}) -> Bo.True(Th.Term.is_closed(T, 0n)):
  Fr.loose_closed(T, 0n, (%Equal.sym(Nat, Mg.Term.loose(T), 0n, h) : Bo.True(Nat.is_le(_, 0n)); {==}))

# values in place of indexes that a term has not
def tight_subst(+T: Bk.Term, +e: Ctx.Terms(), h: {Mg.Term.loose(T) == 0n : Nat}) -> {Ev.Term.subst(T, e, 0n) == T : Bk.Term}:
  Equal.sym(Bk.Term, T, Ev.Term.subst(T, e, 0n), MS.closed_any(T, e, 0n, tight_closed(T, h)))

# the variable under one more binder, and back
def back(+x: Bk.Term, +y: Bk.Term) -> {Ev.Term.subst(Ev.Term.shift(x, 1n, 0n), Con{y, Nil{}}, 0n) == x : Bk.Term}:
  Equal.trans(Bk.Term, Ev.Term.subst(Ev.Term.shift(x, 1n, 0n), Con{y, Nil{}}, 0n), Ev.Term.shift(x, 0n, 0n), x,
    Equal.sym(Bk.Term, Ev.Term.shift(x, 0n, 0n), Ev.Term.subst(Ev.Term.shift(x, 1n, 0n), Con{y, Nil{}}, 0n), Sb.unshift(x, y, 0n, 0n)),
    Equal.sym(Bk.Term, x, Ev.Term.shift(x, 0n, 0n), Sb.shift_zero(x, 0n)))
