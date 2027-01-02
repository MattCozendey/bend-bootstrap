import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th
import ../claims.bend as Cl
import ./typed_data.bend as TD
import ./meta_fits.bend as MF
import ./run_live_steps.bend as LS
import ./run_live.bend as RL
import ./run_type_conv.bend as RC
import ./run_type_fits.bend as RF
import ./run_type_gen.bend as RG
import ./run_type.bend as RT
import ./run_reduces.bend as RR

# A proven equation gives one result
# ==================================
#
# Claim.one_result. The proof of the equation, at closed arguments, runs to a value, which is
# {==}; so the sides convert (Claim.equation). A side that ends does so at a value, and a value
# that converts with a plain one of its type is that one.

# Labels and pairs that convert
# -----------------------------

def Tup.q(t: Bk.Term) -> Bk.Quan:
  match t:
    case Bk.Term.Tup{q, _, _}:
      q
    case _:
      Bk.Quan.Q0{}

def Tup.a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}:
      a
    case _:
      Bk.Term.Rfl{}

def Tup.b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}:
      b
    case _:
      Bk.Term.Rfl{}

# A value that converts with plain data
# -------------------------------------

def at_conv(-ds: List<&2, Bk.Def>, -t: Bk.Term, +T: Bk.Term, -U: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>, c: TD.ConvD<ds, T, U>) -> TD.TypedD<ds, Nil{}, t, U>:
  TD.TypedD.conv{T, p, TD.FitsD.conv{c}}

def eq_conv(-ds: List<&2, Bk.Def>, -U: Bk.Term, +X: Bk.Term, e: {U == X : Bk.Term}) -> TD.ConvD<ds, U, X>:
  %Equal.sym(Bk.Term, U, X, e) : TD.ConvD<ds, _, X>
  TD.ConvD.refl(ds, X)

type TupAt<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -T: Bk.Term> is Data:
  TupAt{A: Bk.Term, B: Bk.Term, pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, c: TD.ConvD<ds, T, Bk.Term.Sig{q, A, B}>}

def tup_at(+ds: List<&2, Bk.Def>, -T: Bk.Term, +q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, x: RG.Typed<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>) -> TupAt<ds, q, a, b, T>:
  match x:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenTup{+A, +B, pa, pb, eU}:
          TupAt{A, B, pa, pb, RF.fits_same(ds, U, T, fit, U, {==}, Bk.Term.Sig{q, A, B}, 2n, eq_conv(ds, U, Bk.Term.Sig{q, A, B}, eU), {==}, {==})}

# A term that is closed under n binders once v is put in is closed under one more
# --------------------------------------------------------------------------------

# A typed term is closed under its context
# ----------------------------------------

# The sides of an equation
# ------------------------

# Runs
# ----

def Got(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{t}:
      t
    case None{}:
      d

def run_none(n: Nat, +ds: List<&2, Bk.Def>, -u: Bk.Term, -G: Type, h: {Ev.Eval.run(n, ds, None{}) == Some{u} : Maybe<Bk.Term>}) -> G:
  match n:
    case 0n:
      LS.no_step(G, u, h)
    case 1n+m:
      LS.no_step(G, u, h)

def run_typed(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>) -> TD.TypedD<ds, Nil{}, u, T>:
  match r:
    case MF.Run.refl{e}:
      %e : TD.TypedD<ds, Nil{}, _, T>
      p
    case MF.Run.step{+m, s, +rest}:
      run_typed(ds, book, m, u, rest, T, RT.keep(ds, book, Nil{}, t, T, p, T, {==}, m, s))

def eq_right(-ds: List<&2, Bk.Def>, +t: Bk.Term, -u: Bk.Term, e: {t == u : Bk.Term}) -> TD.ConvD<ds, t, u>:
  %e : TD.ConvD<ds, t, _>
  TD.ConvD.refl(ds, t)

# what a run of Eval from t to u keeps
type Ran<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, -T: Bk.Term> is Data:
  Ran{c: TD.ConvD<ds, t, u>, p: TD.TypedD<ds, Nil{}, u, T>}

def ran.next(+ds: List<&2, Bk.Def>, -t: Bk.Term, +v: Bk.Term, -u: Bk.Term, -T: Bk.Term, +r: MF.Run<ds, t, v>, x: Ran<ds, v, u, T>) -> Ran<ds, t, u, T>:
  match x:
    case Ran{c, p}:
      Ran{RC.conv(ds, t, v, u, TD.ConvD{v, r, MF.Run.refl{{==}}}, c), p}

def ran.at(m: Maybe<Bk.Term>, -t: Bk.Term, -u: Bk.Term, +n: Nat, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, t, T>, red: @+v: Bk.Term -> {m == Some{v} : Maybe<Bk.Term>} -> Th.Pars<ds, t, v>, kl: @+v: Bk.Term -> {m == Some{v} : Maybe<Bk.Term>} -> {Cl.Term.is_live(ds, v) == True{} : Bool}, h: {Ev.Eval.run(n, ds, m) == Some{u} : Maybe<Bk.Term>}, rec: @+v: Bk.Term -> @p: TD.TypedD<ds, Nil{}, v, T> -> @l: {Cl.Term.is_live(ds, v) == True{} : Bool} -> @h: {Ev.Eval.run(n, ds, Some{v}) == Some{u} : Maybe<Bk.Term>} -> Ran<ds, v, u, T>) -> Ran<ds, t, u, T>:
  match m:
    case None{}:
      run_none(n, ds, u, Ran<ds, t, u, T>, h)
    case Some{+v}:
      +r = {MF.Run.of(ds, t, v, red(v, {==})) : MF.Run<ds, t, v>}
      ran.next(ds, t, v, u, T, r, rec(v, run_typed(ds, book, t, v, r, T, p), kl(v, {==}), h))

def ran(n: Nat, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, -u: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, t, T>, +l: {Cl.Term.is_live(ds, t) == True{} : Bool}, h: {Ev.Eval.run(n, ds, Some{t}) == Some{u} : Maybe<Bk.Term>}) -> Ran<ds, t, u, T>:
  match n:
    case 0n:
      +e = {Equal.cong(Maybe<Bk.Term>, Bk.Term, m => Got(m, t), Some{t}, Some{u}, h) : {t == u : Bk.Term}}
      Ran{eq_right(ds, t, u, e), (%e : TD.TypedD<ds, Nil{}, _, T>; p)}
    case 1n++m:
      ran.at(Ev.Eval.step(ds, t), t, u, m, ds, book, live, T, p, v => e => RR.reduces()(ds, live, t, v, e), v => e => RL.keeps_live()(ds, live, t, v, l, e), h, v => p1 => l1 => h1 => ran(m, ds, book, live, v, u, T, p1, l1, h1))

# The law
# -------
