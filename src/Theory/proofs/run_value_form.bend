import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ../claims.bend as Cl
import ./par.bend as P
import ./subst.bend as SU
import ./meta_par.bend as MP
import ./typed_data.bend as TD
import ./run_type_conv.bend as RC
import ./run_type_fits.bend as RF
import ./run_type_gen.bend as RG
import ./run_type.bend as RT
import ./run_reduces.bend as RR

# The form of a value
# ===================
#
# A closed typed value has the form that its type says (Lean: value_fits, value_form): a label at
# a type of labels, {==} at an equation, a pair at a pair type, a function at a function type. The
# cases of the term forms are made by a script from a table of the forms.

# Numbers and walks apart
# -----------------------

def apart(-G: Type, +a: Nat, -b: Nat, r: {Nat.is_eq(a, a) == True{} : Bool}, e: {a == b : Nat}, h: {Nat.is_eq(a, b) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(a, b), False{}, (%e : {True{} == Nat.is_eq(a, _) : Bool}; Equal.sym(Bool, Nat.is_eq(a, a), True{}, r)), h))

# how a walk ends: 0, with no walk; 1, with a wait for more arguments; 2, at a leaf
def Walk.end(m: Maybe<Maybe<Bk.Term>>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{None{}}:
      1n
    case Some{Some{_}}:
      2n

def none_waits(-G: Type, h: {None{} == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> G:
  apart(G, 0n, 1n, {==}, Equal.cong(Maybe<Maybe<Bk.Term>>, Nat, Walk.end, None{}, Some{None{}}, h), {==})

def leaf_waits(-G: Type, -u: Bk.Term, h: {Some{Some{u}} == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> G:
  apart(G, 2n, 1n, {==}, Equal.cong(Maybe<Maybe<Bk.Term>>, Nat, Walk.end, Some{Some{u}}, Some{None{}}, h), {==})

def waits_if(b: Bool, -r: Maybe<Maybe<Bk.Term>>, h: {Ev.Eval.walk.if(b, r) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> {r == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match b:
    case True{}:
      h
    case False{}:
      none_waits({r == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)

# Typed steps of a spine
# ----------------------

def up(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +xs: List<&2, Ev.Arg>, +f: Bk.Term, +g: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, f), T>, s: Th.Par<ds, f, g>) -> TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, g), T>:
  RT.keep(ds, book, Nil{}, Ev.Term.spine(xs, f), T, p, T, {==}, Ev.Term.spine(xs, g), MP.Step.of(ds, Ev.Term.spine(xs, f), Ev.Term.spine(xs, g), RR.par_spine(ds, xs, f, g, s)))

def up_lam(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +p: Bk.Quan, +f: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +T: Bk.Term, t: TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, x}, xs}, Ev.Term.subst(Bk.Term.Lam{p, f}, e, 0n)), T>) -> TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Ev.Term.subst(f, Con{x, e}, 0n)), T>:
  +f1 = Ev.Term.subst(f, e, 1n)
  up(ds, book, xs, Bk.Term.App{q, Bk.Term.Lam{p, f1}, x}, Ev.Term.subst(f, Con{x, e}, 0n), T, t, Th.Par.beta{q, p, f1, f1, x, x, P.refl(ds, f1), P.refl(ds, x), {==}, Equal.sym(Bk.Term, Ev.Term.inst(f1, x), Ev.Term.subst(f, Con{x, e}, 0n), SU.subst_inst(f, e, x))})

def up_prj(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +T: Bk.Term, t: TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, Bk.Term.Tup{r, a, b}}, xs}, Ev.Term.subst(Bk.Term.Prj{h}, e, 0n)), T>) -> TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, xs}}, Ev.Term.subst(h, e, 0n)), T>:
  +h1 = Ev.Term.subst(h, e, 0n)
  up(ds, book, xs, Bk.Term.App{q, Bk.Term.Prj{h1}, Bk.Term.Tup{r, a, b}}, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h1, a}, b}, T, t, Th.Par.split{q, r, h1, h1, a, a, b, b, P.refl(ds, h1), P.refl(ds, a), P.refl(ds, b), {==}, {==}})

def up_hit(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, ej: {Sd.Name.is_eq(j, k) == True{} : Bool}, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +T: Bk.Term, t: TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs}, Ev.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), T>) -> TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Ev.Term.subst(h, e, 0n)), T>:
  +h1 = Ev.Term.subst(h, e, 0n)
  +m1 = Ev.Term.subst(m, e, 0n)
  up(ds, book, xs, Bk.Term.App{q, Bk.Term.Mat{k, h1, m1}, Bk.Term.Lab{j}}, h1, T, t, Th.Par.hit{q, k, h1, m1, P.refl(ds, h1), (%Pk.name.eq(j, k, ej) : {Bk.Term.App{q, Bk.Term.Mat{k, h1, m1}, Bk.Term.Lab{j}} == Bk.Term.App{q, Bk.Term.Mat{k, h1, m1}, Bk.Term.Lab{_}} : Bk.Term}; {==})})

def up_miss(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, ej: {Sd.Name.is_eq(j, k) == False{} : Bool}, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +T: Bk.Term, t: TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs}, Ev.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), T>) -> TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs}, Ev.Term.subst(m, e, 0n)), T>:
  +h1 = Ev.Term.subst(h, e, 0n)
  +m1 = Ev.Term.subst(m, e, 0n)
  up(ds, book, xs, Bk.Term.App{q, Bk.Term.Mat{k, h1, m1}, Bk.Term.Lab{j}}, Bk.Term.App{q, m1, Bk.Term.Lab{j}}, T, t, Th.Par.miss{q, j, k, h1, m1, m1, P.refl(ds, m1), ej, {==}, {==}})

# Calls that wait
# ---------------

# a λ or a λ-match of the type T
type Taker<-ds: List<&2, Bk.Def>, -T: Bk.Term> is Data:
  Taker{u: Bk.Term, tk: {Ev.Term.takes(u) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, u, T>}

def waits.pick(b: Bool, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, eb: {Sd.Name.is_eq(j, k) == b : Bool}, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +T: Bk.Term, t: TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs}, Ev.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), T>, w: {Ev.Eval.walk.pick(b, Ev.Eval.walk(h, e, xs), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs})) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, rh: @p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Ev.Term.subst(h, e, 0n)), T> -> @v: {Ev.Eval.walk(h, e, xs) == Some{None{}} : Maybe<Maybe<Bk.Term>>} -> Taker<ds, T>, rm: @p: TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs}, Ev.Term.subst(m, e, 0n)), T> -> @v: {Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs}) == Some{None{}} : Maybe<Maybe<Bk.Term>>} -> Taker<ds, T>) -> Taker<ds, T>:
  match b:
    case True{}:
      rh(up_hit(ds, book, k, h, m, q, j, eb, e, xs, T, t), w)
    case False{}:
      rm(up_miss(ds, book, k, h, m, q, j, eb, e, xs, T, t), w)

def waits.app(b: Bool, -ds: List<&2, Bk.Def>, -u: Bk.Term, -r: Maybe<Maybe<Bk.Term>>, +T: Bk.Term, w: {Ev.Eval.walk.app(b, r, u) == Some{None{}} : Maybe<Maybe<Bk.Term>>}, rec: @v: {r == Some{None{}} : Maybe<Maybe<Bk.Term>>} -> Taker<ds, T>) -> Taker<ds, T>:
  match b:
    case True{}:
      rec(w)
    case False{}:
      leaf_waits(Taker<ds, T>, u, w)

# a case tree that waits for more arguments is, by reduction, a λ or a λ-match
def waits(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Ev.Term.subst(t, e, 0n)), T>, w: {Ev.Eval.walk(t, e, xs) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> Taker<ds, T>:
  match t xs:
    case Bk.Term.Lam{+l, +f} Con{Ev.Arg{+q, +x}, +rest}:
      waits(ds, book, f, Con{x, e}, rest, T, up_lam(ds, book, l, f, q, x, e, rest, T, p), waits_if(Ev.Quan.binds(l, q, x), Ev.Eval.walk(f, Con{x, e}, rest), w))
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Var{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Ref{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Ann{_, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Let{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Typ{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Min{_, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.All{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Lam{_, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.App{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Sig{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Tup{+r, +a, +b}}, +rest}:
      waits(ds, book, h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, T, up_prj(ds, book, h, q, r, a, b, e, rest, T, p), waits_if(Ev.Quan.live(q), Ev.Eval.walk(h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}), w))
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Prj{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Enu{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Lab{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Mat{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Efq{}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Eql{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Rfl{}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_} Con{Ev.Arg{_, Bk.Term.Rwt{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Var{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Ref{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Ann{_, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Let{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Typ{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Min{_, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.All{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Lam{_, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.App{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Sig{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Tup{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Prj{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Enu{_}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Lab{+j}}, +rest}:
      waits.pick(Sd.Name.is_eq(j, k), ds, book, k, h, m, q, j, {==}, e, rest, T, p, waits_if(Ev.Quan.live(q), Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, xs)), w), y => z => waits(ds, book, h, e, rest, T, y, z), y => z => waits(ds, book, m, e, xs, T, y, z))
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Mat{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Efq{}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Eql{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Rfl{}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _} Con{Ev.Arg{_, Bk.Term.Rwt{_, _, _}}, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Efq{} Con{_, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Lam{+z0, +z1} Nil{}:
      Taker{Ev.Term.subst(t, e, 0n), {==}, p}
    case Bk.Term.Prj{+z0} Nil{}:
      Taker{Ev.Term.subst(t, e, 0n), {==}, p}
    case Bk.Term.Mat{+z0, +z1, +z2} Nil{}:
      Taker{Ev.Term.subst(t, e, 0n), {==}, p}
    case Bk.Term.Efq{} Nil{}:
      Taker{Ev.Term.subst(t, e, 0n), {==}, p}
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}} +ys:
      waits.app(Ev.Term.takes(Ev.Term.head(f)), ds, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, ys}), T, w, z => waits(ds, book, f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, ys}, T, p, z))
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+z0}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+z0, +z1}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Let{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+z0}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Min{+z0, +z1}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.All{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+z0, +z1}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.App{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+z0}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+z0}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+z0}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Var{+z0} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Ref{+z0} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Ann{+z0, +z1} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Let{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Typ{+z0} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Min{+z0, +z1} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.All{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Sig{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Tup{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Enu{+z0} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Lab{+z0} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Eql{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Rfl{} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)
    case Bk.Term.Rwt{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(t, e, 0n)), w)

# a call with the body of its def in place of its name
def body(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +D: Bk.Term, +v: Bk.Term, +o: Bool, +eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, +xs: List<&2, Ev.Arg>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Bk.Term.Ref{k}), T>) -> TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Ev.Term.subst(v, Nil{}, 0n)), T>:
  %SU.subst_nil(v, 0n) : TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, _), T>
  up(ds, book, xs, Bk.Term.Ref{k}, v, T, p, Th.Par.delta{k, n, D, o, eg, (%eg : RR.Get.Closed(_); RR.get_closed(ds, 0n, ds, k, live)), {==}})

def call_waits.def(m: Maybe<Bk.Def>, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +k: List<&2, Word(8n)>, em: {Ev.Book.get(ds, k) == m : Maybe<Bk.Def>}, +xs: List<&2, Ev.Arg>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Bk.Term.Ref{k}), T>, w: {Ev.Eval.callWalk.def(m, xs) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> Taker<ds, T>:
  match m:
    case None{}:
      none_waits(Taker<ds, T>, w)
    case Some{Bk.Def{+n, +D, +v, +o}}:
      waits(ds, book, v, Nil{}, xs, T, body(ds, book, live, k, n, D, v, o, em, xs, T, p), w)

def call_waits.head(+hd: Bk.Term, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +xs: List<&2, Ev.Arg>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, hd), T>, w: {Ev.Eval.callWalk.head(ds, hd, xs) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> Taker<ds, T>:
  match hd:
    case Bk.Term.Ref{+k}:
      call_waits.def(Ev.Book.get(ds, k), ds, book, live, k, {==}, xs, T, p, w)
    case Bk.Term.Var{_}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Ann{_, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Let{_, _, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Typ{_}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Min{_, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.All{_, _, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Lam{_, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.App{_, _, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Sig{_, _, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Tup{_, _, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{_}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Enu{_}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Lab{_}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{_, _, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Efq{}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Eql{_, _, _}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Rfl{}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Rwt{_, _, _}:
      none_waits(Taker<ds, T>, w)

# a typed term is its head on its arguments
def unspine(-ds: List<&2, Bk.Def>, +t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>) -> TD.TypedD<ds, Nil{}, Ev.Term.spine(Ev.Term.args(t, Nil{}), Ev.Term.head(t)), T>:
  %Equal.sym(Bk.Term, Ev.Term.spine(Ev.Term.args(t, Nil{}), Ev.Term.head(t)), t, RR.spine_args(t, Nil{})) : TD.TypedD<ds, Nil{}, _, T>
  p

def call_waits(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>, w: {Ev.Eval.callWalk(ds, t) == Some{None{}} : Maybe<Maybe<Bk.Term>>}) -> Taker<ds, T>:
  call_waits.head(Ev.Term.head(t), ds, book, live, Ev.Term.args(t, Nil{}), T, unspine(ds, t, T, p), w)

# Forms
# -----

# the kind of the types of the values of this form (RC.kind), or 0
def Term.form(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Var{_}:
      0n
    case Bk.Term.Ref{_}:
      2n
    case Bk.Term.Ann{_, _}:
      0n
    case Bk.Term.Let{_, _, _}:
      0n
    case Bk.Term.Typ{_}:
      1n
    case Bk.Term.Min{_, _}:
      0n
    case Bk.Term.All{_, _, _}:
      1n
    case Bk.Term.Lam{_, _}:
      2n
    case Bk.Term.App{_, _, _}:
      2n
    case Bk.Term.Sig{_, _, _}:
      1n
    case Bk.Term.Tup{_, _, _}:
      3n
    case Bk.Term.Prj{_}:
      2n
    case Bk.Term.Enu{_}:
      1n
    case Bk.Term.Lab{_}:
      4n
    case Bk.Term.Mat{_, _, _}:
      2n
    case Bk.Term.Efq{}:
      2n
    case Bk.Term.Eql{_, _, _}:
      1n
    case Bk.Term.Rfl{}:
      5n
    case Bk.Term.Rwt{_, _, _}:
      0n

# a type of the kind 1n+k that fits T, where the form is of the kind n
type Form<-ds: List<&2, Bk.Def>, -T: Bk.Term, -n: Nat> is Data:
  Form{U: Bk.Term, k: Nat, fit: TD.FitsD<ds, U, T>, e: {RC.kind(U) == 1n+k : Nat}, n: {n == 1n+k : Nat}}

def form_of(-ds: List<&2, Bk.Def>, -T: Bk.Term, -n: Nat, +U: Bk.Term, +F: Bk.Term, +k: Nat, eU: {U == F : Bk.Term}, e: {RC.kind(F) == 1n+k : Nat}, en: {n == 1n+k : Nat}, fit: TD.FitsD<ds, U, T>) -> Form<ds, T, n>:
  Form{U, k, fit, (%Equal.sym(Bk.Term, U, F, eU) : {RC.kind(_) == 1n+k : Nat}; e), en}

# the form of a term that is a λ, a λ-match or a former
def form_gen(+t: Bk.Term, -ds: List<&2, Bk.Def>, -T: Bk.Term, f: {Ev.Term.is_former(t) == True{} : Bool}, g: RG.Typed<ds, Nil{}, t, T>) -> Form<ds, T, Term.form(t)>:
  match t:
    case Bk.Term.Var{+z0}:
      K.ff(Form<ds, T, Term.form(t)>, f)
    case Bk.Term.Ref{+z0}:
      K.ff(Form<ds, T, Term.form(t)>, f)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Form<ds, T, Term.form(t)>, f)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Form<ds, T, Term.form(t)>, f)
    case Bk.Term.Typ{_}:
      match g:
        case RG.Typed{+U, h, fit}:
          form_of(ds, T, 1n, U, Th.Term.T1(), 0n, h, {==}, {==}, fit)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Form<ds, T, Term.form(t)>, f)
    case Bk.Term.All{_, _, _}:
      match g:
        case RG.Typed{+U, h, fit}:
          form_of(ds, T, 1n, U, Th.Term.T1(), 0n, h, {==}, {==}, fit)
    case Bk.Term.Lam{_, _}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenLam{+p, +A, +B, _, _, _, eU}:
              form_of(ds, T, 2n, U, Bk.Term.All{p, A, B}, 1n, eU, {==}, {==}, fit)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Form<ds, T, Term.form(t)>, f)
    case Bk.Term.Sig{_, _, _}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenSig{+g, _, _, eU}:
              form_of(ds, T, 1n, U, Bk.Term.Typ{g}, 0n, eU, {==}, {==}, fit)
    case Bk.Term.Tup{+z0, _, _}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenTup{+A, +B, _, _, eU}:
              form_of(ds, T, 3n, U, Bk.Term.Sig{z0, A, B}, 2n, eU, {==}, {==}, fit)
    case Bk.Term.Prj{_}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenPrj{+p, +r, +A, +B, +P0, _, _, eU}:
              form_of(ds, T, 2n, U, Bk.Term.All{p, Bk.Term.Sig{r, A, B}, P0}, 1n, eU, {==}, {==}, fit)
    case Bk.Term.Enu{_}:
      match g:
        case RG.Typed{+U, h, fit}:
          form_of(ds, T, 1n, U, Th.Term.T2(), 0n, h, {==}, {==}, fit)
    case Bk.Term.Lab{_}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenLab{+ks, _, eU}:
              form_of(ds, T, 4n, U, Bk.Term.Enu{ks}, 3n, eU, {==}, {==}, fit)
    case Bk.Term.Mat{_, _, _}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenMat{+p, +ks, +P0, _, _, _, _, eU}:
              form_of(ds, T, 2n, U, Bk.Term.All{p, Bk.Term.Enu{ks}, P0}, 1n, eU, {==}, {==}, fit)
    case Bk.Term.Efq{}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenEfq{+p, +P0, _, eU}:
              form_of(ds, T, 2n, U, Bk.Term.All{p, Bk.Term.Enu{Nil{}}, P0}, 1n, eU, {==}, {==}, fit)
    case Bk.Term.Eql{_, _, _}:
      match g:
        case RG.Typed{+U, h, fit}:
          form_of(ds, T, 1n, U, Th.Term.T2(), 0n, h, {==}, {==}, fit)
    case Bk.Term.Rfl{}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenRfl{+a, +b, +A, _, eU}:
              form_of(ds, T, 5n, U, Bk.Term.Eql{a, b, A}, 4n, eU, {==}, {==}, fit)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Form<ds, T, Term.form(t)>, f)

def form_taker.at(+u: Bk.Term, -ds: List<&2, Bk.Def>, +T: Bk.Term, tk: {Ev.Term.takes(u) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, u, T>) -> Form<ds, T, 2n>:
  match u:
    case Bk.Term.Var{_}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Ref{_}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Ann{_, _}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Let{_, _, _}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Typ{_}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Min{_, _}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.All{_, _, _}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Lam{+z0, +z1}:
      form_gen(u, ds, T, {==}, RG.gen(ds, Nil{}, u, T, p, T, {==}))
    case Bk.Term.App{_, _, _}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Sig{_, _, _}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Tup{_, _, _}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Prj{+z0}:
      form_gen(u, ds, T, {==}, RG.gen(ds, Nil{}, u, T, p, T, {==}))
    case Bk.Term.Enu{_}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Lab{_}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      form_gen(u, ds, T, {==}, RG.gen(ds, Nil{}, u, T, p, T, {==}))
    case Bk.Term.Efq{}:
      form_gen(u, ds, T, {==}, RG.gen(ds, Nil{}, u, T, p, T, {==}))
    case Bk.Term.Eql{_, _, _}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Rfl{}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Rwt{_, _, _}:
      K.ff(Form<ds, T, 2n>, tk)

def form_taker(-ds: List<&2, Bk.Def>, +T: Bk.Term, x: Taker<ds, T>) -> Form<ds, T, 2n>:
  match x:
    case Taker{+u, tk, p}:
      form_taker.at(u, ds, T, tk, p)

def waits_true(m: Maybe<Maybe<Bk.Term>>, h: {Ev.Eval.waits(m) == True{} : Bool}) -> {m == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      K.ff({m == Some{m} : Maybe<Maybe<Bk.Term>>}, h)
    case Some{None{}}:
      {==}
    case Some{Some{_}}:
      K.ff({m == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)

# (Lean: value_fits)
def form(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>, v: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}) -> Form<ds, T, Term.form(t)>:
  match t:
    case Bk.Term.Var{+z0}:
      K.ff(Form<ds, T, Term.form(t)>, v)
    case Bk.Term.Ref{+z0}:
      form_taker(ds, T, call_waits(ds, book, live, t, T, p, waits_true(Ev.Eval.callWalk(ds, t), v)))
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Form<ds, T, Term.form(t)>, v)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Form<ds, T, Term.form(t)>, v)
    case Bk.Term.Typ{+z0}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Form<ds, T, Term.form(t)>, v)
    case Bk.Term.All{+z0, +z1, +z2}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Lam{+z0, +z1}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.App{+z0, +z1, +z2}:
      form_taker(ds, T, call_waits(ds, book, live, t, T, p, waits_true(Ev.Eval.callWalk(ds, t), K.and.r(Ev.Eval.vals(ds, t, True{}), Ev.Eval.waits(Ev.Eval.callWalk(ds, t)), v))))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Prj{+z0}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Enu{+z0}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Lab{+z0}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Mat{+z0, +z1, +z2}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Efq{}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Rfl{}:
      form_gen(t, ds, T, {==}, RG.gen(ds, Nil{}, t, T, p, T, {==}))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Form<ds, T, Term.form(t)>, v)

def form_kind.at(+ds: List<&2, Bk.Def>, +T: Bk.Term, -n: Nat, +j: Nat, +k: Nat, eT: {RC.kind(T) == 1n+j : Nat}, en: {n == 1n+k : Nat}, x: RF.Kinded<ds, T, k>) -> {n == 1n+j : Nat}:
  match x:
    case RF.Kinded{+Y, c, e}:
      %Equal.sym(Nat, j, k, RC.conv_kind(ds, T, Y, j, k, c, eT, e)) : {n == 1n+_ : Nat}
      en

# a value at a type of a known kind has the form of that kind (Lean: value_form)
def form_kind(+ds: List<&2, Bk.Def>, +T: Bk.Term, -n: Nat, +j: Nat, eT: {RC.kind(T) == 1n+j : Nat}, x: Form<ds, T, n>) -> {n == 1n+j : Nat}:
  match x:
    case Form{+U, +k, fit, +e, en}:
      form_kind.at(ds, T, n, j, k, eT, en, RF.fits_kind(ds, U, T, fit, U, {==}, U, k, TD.ConvD.refl(ds, U), e))

# Values at types of labels, equations and pairs
# ----------------------------------------------

type IsLab<-t: Bk.Term, -ks: List<&2, List<&2, Word(8n)>>> is Data:
  IsLab{k: List<&2, Word(8n)>, h: {Th.Names.has(ks, k) == True{} : Bool}, e: {t == Bk.Term.Lab{k} : Bk.Term}}

type IsTup<-t: Bk.Term> is Data:
  IsTup{r: Bk.Quan, a: Bk.Term, b: Bk.Term, e: {t == Bk.Term.Tup{r, a, b} : Bk.Term}}

def is_lab.at(+t: Bk.Term, +ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, p: TD.TypedD<ds, Nil{}, t, Bk.Term.Enu{ks}>, e: {Term.form(t) == 4n : Nat}) -> IsLab<t, ks>:
  match t:
    case Bk.Term.Var{+z0}:
      apart(IsLab<t, ks>, 0n, 4n, {==}, e, {==})
    case Bk.Term.Ref{+z0}:
      apart(IsLab<t, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.Ann{+z0, +z1}:
      apart(IsLab<t, ks>, 0n, 4n, {==}, e, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      apart(IsLab<t, ks>, 0n, 4n, {==}, e, {==})
    case Bk.Term.Typ{+z0}:
      apart(IsLab<t, ks>, 1n, 4n, {==}, e, {==})
    case Bk.Term.Min{+z0, +z1}:
      apart(IsLab<t, ks>, 0n, 4n, {==}, e, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      apart(IsLab<t, ks>, 1n, 4n, {==}, e, {==})
    case Bk.Term.Lam{+z0, +z1}:
      apart(IsLab<t, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      apart(IsLab<t, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      apart(IsLab<t, ks>, 1n, 4n, {==}, e, {==})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      apart(IsLab<t, ks>, 3n, 4n, {==}, e, {==})
    case Bk.Term.Prj{+z0}:
      apart(IsLab<t, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.Enu{+z0}:
      apart(IsLab<t, ks>, 1n, 4n, {==}, e, {==})
    case Bk.Term.Lab{+z0}:
      IsLab{z0, RT.lab_in(ds, Nil{}, z0, ks, p), {==}}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      apart(IsLab<t, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.Efq{}:
      apart(IsLab<t, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      apart(IsLab<t, ks>, 1n, 4n, {==}, e, {==})
    case Bk.Term.Rfl{}:
      apart(IsLab<t, ks>, 5n, 4n, {==}, e, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      apart(IsLab<t, ks>, 0n, 4n, {==}, e, {==})

def is_rfl.at(+t: Bk.Term, e: {Term.form(t) == 5n : Nat}) -> {t == Bk.Term.Rfl{} : Bk.Term}:
  match t:
    case Bk.Term.Var{+z0}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 0n, 5n, {==}, e, {==})
    case Bk.Term.Ref{+z0}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.Ann{+z0, +z1}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 0n, 5n, {==}, e, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 0n, 5n, {==}, e, {==})
    case Bk.Term.Typ{+z0}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 1n, 5n, {==}, e, {==})
    case Bk.Term.Min{+z0, +z1}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 0n, 5n, {==}, e, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 1n, 5n, {==}, e, {==})
    case Bk.Term.Lam{+z0, +z1}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 1n, 5n, {==}, e, {==})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 3n, 5n, {==}, e, {==})
    case Bk.Term.Prj{+z0}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.Enu{+z0}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 1n, 5n, {==}, e, {==})
    case Bk.Term.Lab{+z0}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 4n, 5n, {==}, e, {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.Efq{}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 1n, 5n, {==}, e, {==})
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      apart({t == Bk.Term.Rfl{} : Bk.Term}, 0n, 5n, {==}, e, {==})

def is_tup.at(+t: Bk.Term, e: {Term.form(t) == 3n : Nat}) -> IsTup<t>:
  match t:
    case Bk.Term.Var{+z0}:
      apart(IsTup<t>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Ref{+z0}:
      apart(IsTup<t>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Ann{+z0, +z1}:
      apart(IsTup<t>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      apart(IsTup<t>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Typ{+z0}:
      apart(IsTup<t>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Min{+z0, +z1}:
      apart(IsTup<t>, 0n, 3n, {==}, e, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      apart(IsTup<t>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Lam{+z0, +z1}:
      apart(IsTup<t>, 2n, 3n, {==}, e, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      apart(IsTup<t>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      apart(IsTup<t>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      IsTup{z0, z1, z2, {==}}
    case Bk.Term.Prj{+z0}:
      apart(IsTup<t>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Enu{+z0}:
      apart(IsTup<t>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Lab{+z0}:
      apart(IsTup<t>, 4n, 3n, {==}, e, {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      apart(IsTup<t>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Efq{}:
      apart(IsTup<t>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      apart(IsTup<t>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Rfl{}:
      apart(IsTup<t>, 5n, 3n, {==}, e, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      apart(IsTup<t>, 0n, 3n, {==}, e, {==})

# (Lean: canon_enu)
def is_lab(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, +p: TD.TypedD<ds, Nil{}, t, Bk.Term.Enu{ks}>, v: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}) -> IsLab<t, ks>:
  is_lab.at(t, ds, ks, p, form_kind(ds, Bk.Term.Enu{ks}, Term.form(t), 3n, {==}, form(ds, book, live, t, Bk.Term.Enu{ks}, p, v)))

def is_rfl(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +a: Bk.Term, +b: Bk.Term, +A: Bk.Term, p: TD.TypedD<ds, Nil{}, t, Bk.Term.Eql{a, b, A}>, v: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}) -> {t == Bk.Term.Rfl{} : Bk.Term}:
  is_rfl.at(t, form_kind(ds, Bk.Term.Eql{a, b, A}, Term.form(t), 4n, {==}, form(ds, book, live, t, Bk.Term.Eql{a, b, A}, p, v)))

def is_tup(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +r: Bk.Quan, +A: Bk.Term, +B: Bk.Term, p: TD.TypedD<ds, Nil{}, t, Bk.Term.Sig{r, A, B}>, v: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}) -> IsTup<t>:
  is_tup.at(t, form_kind(ds, Bk.Term.Sig{r, A, B}, Term.form(t), 2n, {==}, form(ds, book, live, t, Bk.Term.Sig{r, A, B}, p, v)))

def is_fun(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, p: TD.TypedD<ds, Nil{}, t, Bk.Term.All{q, A, B}>, v: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}) -> {Term.form(t) == 2n : Nat}:
  form_kind(ds, Bk.Term.All{q, A, B}, Term.form(t), 1n, {==}, form(ds, book, live, t, Bk.Term.All{q, A, B}, p, v))

# (Lean: canon_eql)
def equation() -> Cl.Claim.equation():
  ds => book => live => t => a => b => A => typed => value => (+p = typed; +e = is_rfl(ds, book, live, t, a, b, A, p, value); (e, TD.ConvD.th(ds, a, b, RT.rfl_sides(ds, Nil{}, a, b, A, (%e : TD.TypedD<ds, Nil{}, _, Bk.Term.Eql{a, b, A}>; p)))))
