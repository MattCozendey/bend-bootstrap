import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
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
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Var{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Ref{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Ann{+z0, +z1}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Let{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Typ{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Min{+z0, +z1}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.All{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Lam{+z0, +z1}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.App{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Sig{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Tup{+r, +a, +b}}, +rest}:
      waits(ds, book, h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}, T, up_prj(ds, book, h, q, r, a, b, e, rest, T, p), waits_if(Ev.Quan.live(q), Ev.Eval.walk(h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, rest}}), w))
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Prj{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Enu{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Lab{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Mat{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Efq{}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Eql{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Rfl{}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, Bk.Term.Rwt{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Var{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Ref{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Ann{+z0, +z1}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Let{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Typ{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Min{+z0, +z1}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.All{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Lam{+z0, +z1}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.App{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Sig{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Tup{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Prj{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Enu{+z0}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Lab{+j}}, +rest}:
      waits.pick(Sd.Name.is_eq(j, k), ds, book, k, h, m, q, j, {==}, e, rest, T, p, waits_if(Ev.Quan.live(q), Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(h, e, rest), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest})), w), y => z => waits(ds, book, h, e, rest, T, y, z), y => z => waits(ds, book, m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, T, y, z))
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Mat{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Efq{}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Eql{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Rfl{}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, Bk.Term.Rwt{+z0, +z1, +z2}}, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Efq{} Con{+y, +rest}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Lam{+z0, +z1} Nil{}:
      Taker{Ev.Term.subst(Bk.Term.Lam{z0, z1}, e, 0n), {==}, p}
    case Bk.Term.Prj{+z0} Nil{}:
      Taker{Ev.Term.subst(Bk.Term.Prj{z0}, e, 0n), {==}, p}
    case Bk.Term.Mat{+z0, +z1, +z2} Nil{}:
      Taker{Ev.Term.subst(Bk.Term.Mat{z0, z1, z2}, e, 0n), {==}, p}
    case Bk.Term.Efq{} Nil{}:
      Taker{Ev.Term.subst(Bk.Term.Efq{}, e, 0n), {==}, p}
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}} +ys:
      waits.app(Ev.Term.takes(Ev.Term.head(f)), ds, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)), Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, ys}), T, w, z => waits(ds, book, f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, ys}, T, p, z))
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+z0}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Ref{z0}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+z0, +z1}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Ann{z0, z1}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Let{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Let{z0, z1, z2}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+z0}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Typ{z0}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Min{+z0, +z1}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Min{z0, z1}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.All{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.All{z0, z1, z2}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+z0, +z1}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Lam{z0, z1}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.App{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.App{z0, z1, z2}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Sig{z0, z1, z2}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Tup{z0, z1, z2}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+z0}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Prj{z0}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+z0}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Enu{z0}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+z0}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Lab{z0}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Mat{z0, z1, z2}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Efq{}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Eql{z0, z1, z2}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Rfl{}}, e, 0n)), w)
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+z0, +z1, +z2}} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Rwt{z0, z1, z2}}, e, 0n)), w)
    case Bk.Term.Var{+z0} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Var{z0}, e, 0n)), w)
    case Bk.Term.Ref{+z0} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Ref{z0}, e, 0n)), w)
    case Bk.Term.Ann{+z0, +z1} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Ann{z0, z1}, e, 0n)), w)
    case Bk.Term.Let{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Let{z0, z1, z2}, e, 0n)), w)
    case Bk.Term.Typ{+z0} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Typ{z0}, e, 0n)), w)
    case Bk.Term.Min{+z0, +z1} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Min{z0, z1}, e, 0n)), w)
    case Bk.Term.All{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.All{z0, z1, z2}, e, 0n)), w)
    case Bk.Term.Sig{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Sig{z0, z1, z2}, e, 0n)), w)
    case Bk.Term.Tup{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Tup{z0, z1, z2}, e, 0n)), w)
    case Bk.Term.Enu{+z0} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Enu{z0}, e, 0n)), w)
    case Bk.Term.Lab{+z0} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Lab{z0}, e, 0n)), w)
    case Bk.Term.Eql{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Eql{z0, z1, z2}, e, 0n)), w)
    case Bk.Term.Rfl{} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Rfl{}, e, 0n)), w)
    case Bk.Term.Rwt{+z0, +z1, +z2} +ys:
      leaf_waits(Taker<ds, T>, Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.Rwt{z0, z1, z2}, e, 0n)), w)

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
    case Bk.Term.Var{+z0}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Ann{+z0, +z1}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Let{+z0, +z1, +z2}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Typ{+z0}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Min{+z0, +z1}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.All{+z0, +z1, +z2}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Lam{+z0, +z1}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.App{+z0, +z1, +z2}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Prj{+z0}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Enu{+z0}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Lab{+z0}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Efq{}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Rfl{}:
      none_waits(Taker<ds, T>, w)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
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
      K.ff(Form<ds, T, Term.form(Bk.Term.Var{z0})>, f)
    case Bk.Term.Ref{+z0}:
      K.ff(Form<ds, T, Term.form(Bk.Term.Ref{z0})>, f)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Form<ds, T, Term.form(Bk.Term.Ann{z0, z1})>, f)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Form<ds, T, Term.form(Bk.Term.Let{z0, z1, z2})>, f)
    case Bk.Term.Typ{+z0}:
      match g:
        case RG.Typed{+U, h, fit}:
          form_of(ds, T, 1n, U, Th.Term.T1(), 0n, h, {==}, {==}, fit)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Form<ds, T, Term.form(Bk.Term.Min{z0, z1})>, f)
    case Bk.Term.All{+z0, +z1, +z2}:
      match g:
        case RG.Typed{+U, h, fit}:
          form_of(ds, T, 1n, U, Th.Term.T1(), 0n, h, {==}, {==}, fit)
    case Bk.Term.Lam{+z0, +z1}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenLam{+p, +A, +B, el, pd, pf, eU}:
              form_of(ds, T, 2n, U, Bk.Term.All{p, A, B}, 1n, eU, {==}, {==}, fit)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Form<ds, T, Term.form(Bk.Term.App{z0, z1, z2})>, f)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenSig{+g, pA, pB, eU}:
              form_of(ds, T, 1n, U, Bk.Term.Typ{g}, 0n, eU, {==}, {==}, fit)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenTup{+A, +B, pa, pb, eU}:
              form_of(ds, T, 3n, U, Bk.Term.Sig{z0, A, B}, 2n, eU, {==}, {==}, fit)
    case Bk.Term.Prj{+z0}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenPrj{+p, +r, +A, +B, +P0, el, ph, eU}:
              form_of(ds, T, 2n, U, Bk.Term.All{p, Bk.Term.Sig{r, A, B}, P0}, 1n, eU, {==}, {==}, fit)
    case Bk.Term.Enu{+z0}:
      match g:
        case RG.Typed{+U, h, fit}:
          form_of(ds, T, 1n, U, Th.Term.T2(), 0n, h, {==}, {==}, fit)
    case Bk.Term.Lab{+z0}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenLab{+ks, ek, eU}:
              form_of(ds, T, 4n, U, Bk.Term.Enu{ks}, 3n, eU, {==}, {==}, fit)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenMat{+p, +ks, +P0, el, ek, ph, pm, eU}:
              form_of(ds, T, 2n, U, Bk.Term.All{p, Bk.Term.Enu{ks}, P0}, 1n, eU, {==}, {==}, fit)
    case Bk.Term.Efq{}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenEfq{+p, +P0, el, eU}:
              form_of(ds, T, 2n, U, Bk.Term.All{p, Bk.Term.Enu{Nil{}}, P0}, 1n, eU, {==}, {==}, fit)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      match g:
        case RG.Typed{+U, h, fit}:
          form_of(ds, T, 1n, U, Th.Term.T2(), 0n, h, {==}, {==}, fit)
    case Bk.Term.Rfl{}:
      match g:
        case RG.Typed{+U, h, fit}:
          match h:
            case RG.GenRfl{+a, +b, +A, c, eU}:
              form_of(ds, T, 5n, U, Bk.Term.Eql{a, b, A}, 4n, eU, {==}, {==}, fit)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Form<ds, T, Term.form(Bk.Term.Rwt{z0, z1, z2})>, f)

def form_taker.at(+u: Bk.Term, -ds: List<&2, Bk.Def>, +T: Bk.Term, tk: {Ev.Term.takes(u) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, u, T>) -> Form<ds, T, 2n>:
  match u:
    case Bk.Term.Var{+z0}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Ref{+z0}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Typ{+z0}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Lam{+z0, +z1}:
      form_gen(Bk.Term.Lam{z0, z1}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Lam{z0, z1}, T, p, T, {==}))
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Prj{+z0}:
      form_gen(Bk.Term.Prj{z0}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Prj{z0}, T, p, T, {==}))
    case Bk.Term.Enu{+z0}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Lab{+z0}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      form_gen(Bk.Term.Mat{z0, z1, z2}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Mat{z0, z1, z2}, T, p, T, {==}))
    case Bk.Term.Efq{}:
      form_gen(Bk.Term.Efq{}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Efq{}, T, p, T, {==}))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Rfl{}:
      K.ff(Form<ds, T, 2n>, tk)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Form<ds, T, 2n>, tk)

def form_taker(-ds: List<&2, Bk.Def>, +T: Bk.Term, x: Taker<ds, T>) -> Form<ds, T, 2n>:
  match x:
    case Taker{+u, tk, p}:
      form_taker.at(u, ds, T, tk, p)

def waits_true(m: Maybe<Maybe<Bk.Term>>, h: {Ev.Eval.waits(m) == True{} : Bool}) -> {m == Some{None{}} : Maybe<Maybe<Bk.Term>>}:
  match m:
    case None{}:
      K.ff({None{} == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)
    case Some{None{}}:
      {==}
    case Some{Some{+u}}:
      K.ff({Some{Some{u}} == Some{None{}} : Maybe<Maybe<Bk.Term>>}, h)

# (Lean: value_fits)
def form(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>, v: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}) -> Form<ds, T, Term.form(t)>:
  match t:
    case Bk.Term.Var{+z0}:
      K.ff(Form<ds, T, Term.form(Bk.Term.Var{z0})>, v)
    case Bk.Term.Ref{+z0}:
      form_taker(ds, T, call_waits(ds, book, live, Bk.Term.Ref{z0}, T, p, waits_true(Ev.Eval.callWalk(ds, Bk.Term.Ref{z0}), v)))
    case Bk.Term.Ann{+z0, +z1}:
      K.ff(Form<ds, T, Term.form(Bk.Term.Ann{z0, z1})>, v)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff(Form<ds, T, Term.form(Bk.Term.Let{z0, z1, z2})>, v)
    case Bk.Term.Typ{+z0}:
      form_gen(Bk.Term.Typ{z0}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Typ{z0}, T, p, T, {==}))
    case Bk.Term.Min{+z0, +z1}:
      K.ff(Form<ds, T, Term.form(Bk.Term.Min{z0, z1})>, v)
    case Bk.Term.All{+z0, +z1, +z2}:
      form_gen(Bk.Term.All{z0, z1, z2}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.All{z0, z1, z2}, T, p, T, {==}))
    case Bk.Term.Lam{+z0, +z1}:
      form_gen(Bk.Term.Lam{z0, z1}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Lam{z0, z1}, T, p, T, {==}))
    case Bk.Term.App{+z0, +z1, +z2}:
      form_taker(ds, T, call_waits(ds, book, live, Bk.Term.App{z0, z1, z2}, T, p, waits_true(Ev.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2}), K.and.r(Ev.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, True{}), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})), v))))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      form_gen(Bk.Term.Sig{z0, z1, z2}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Sig{z0, z1, z2}, T, p, T, {==}))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      form_gen(Bk.Term.Tup{z0, z1, z2}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Tup{z0, z1, z2}, T, p, T, {==}))
    case Bk.Term.Prj{+z0}:
      form_gen(Bk.Term.Prj{z0}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Prj{z0}, T, p, T, {==}))
    case Bk.Term.Enu{+z0}:
      form_gen(Bk.Term.Enu{z0}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Enu{z0}, T, p, T, {==}))
    case Bk.Term.Lab{+z0}:
      form_gen(Bk.Term.Lab{z0}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Lab{z0}, T, p, T, {==}))
    case Bk.Term.Mat{+z0, +z1, +z2}:
      form_gen(Bk.Term.Mat{z0, z1, z2}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Mat{z0, z1, z2}, T, p, T, {==}))
    case Bk.Term.Efq{}:
      form_gen(Bk.Term.Efq{}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Efq{}, T, p, T, {==}))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      form_gen(Bk.Term.Eql{z0, z1, z2}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Eql{z0, z1, z2}, T, p, T, {==}))
    case Bk.Term.Rfl{}:
      form_gen(Bk.Term.Rfl{}, ds, T, {==}, RG.gen(ds, Nil{}, Bk.Term.Rfl{}, T, p, T, {==}))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff(Form<ds, T, Term.form(Bk.Term.Rwt{z0, z1, z2})>, v)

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
      apart(IsLab<Bk.Term.Var{z0}, ks>, 0n, 4n, {==}, e, {==})
    case Bk.Term.Ref{+z0}:
      apart(IsLab<Bk.Term.Ref{z0}, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.Ann{+z0, +z1}:
      apart(IsLab<Bk.Term.Ann{z0, z1}, ks>, 0n, 4n, {==}, e, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      apart(IsLab<Bk.Term.Let{z0, z1, z2}, ks>, 0n, 4n, {==}, e, {==})
    case Bk.Term.Typ{+z0}:
      apart(IsLab<Bk.Term.Typ{z0}, ks>, 1n, 4n, {==}, e, {==})
    case Bk.Term.Min{+z0, +z1}:
      apart(IsLab<Bk.Term.Min{z0, z1}, ks>, 0n, 4n, {==}, e, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      apart(IsLab<Bk.Term.All{z0, z1, z2}, ks>, 1n, 4n, {==}, e, {==})
    case Bk.Term.Lam{+z0, +z1}:
      apart(IsLab<Bk.Term.Lam{z0, z1}, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      apart(IsLab<Bk.Term.App{z0, z1, z2}, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      apart(IsLab<Bk.Term.Sig{z0, z1, z2}, ks>, 1n, 4n, {==}, e, {==})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      apart(IsLab<Bk.Term.Tup{z0, z1, z2}, ks>, 3n, 4n, {==}, e, {==})
    case Bk.Term.Prj{+z0}:
      apart(IsLab<Bk.Term.Prj{z0}, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.Enu{+z0}:
      apart(IsLab<Bk.Term.Enu{z0}, ks>, 1n, 4n, {==}, e, {==})
    case Bk.Term.Lab{+z0}:
      IsLab{z0, RT.lab_in(ds, Nil{}, z0, ks, p), {==}}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      apart(IsLab<Bk.Term.Mat{z0, z1, z2}, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.Efq{}:
      apart(IsLab<Bk.Term.Efq{}, ks>, 2n, 4n, {==}, e, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      apart(IsLab<Bk.Term.Eql{z0, z1, z2}, ks>, 1n, 4n, {==}, e, {==})
    case Bk.Term.Rfl{}:
      apart(IsLab<Bk.Term.Rfl{}, ks>, 5n, 4n, {==}, e, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      apart(IsLab<Bk.Term.Rwt{z0, z1, z2}, ks>, 0n, 4n, {==}, e, {==})

def is_rfl.at(+t: Bk.Term, e: {Term.form(t) == 5n : Nat}) -> {t == Bk.Term.Rfl{} : Bk.Term}:
  match t:
    case Bk.Term.Var{+z0}:
      apart({Bk.Term.Var{z0} == Bk.Term.Rfl{} : Bk.Term}, 0n, 5n, {==}, e, {==})
    case Bk.Term.Ref{+z0}:
      apart({Bk.Term.Ref{z0} == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.Ann{+z0, +z1}:
      apart({Bk.Term.Ann{z0, z1} == Bk.Term.Rfl{} : Bk.Term}, 0n, 5n, {==}, e, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      apart({Bk.Term.Let{z0, z1, z2} == Bk.Term.Rfl{} : Bk.Term}, 0n, 5n, {==}, e, {==})
    case Bk.Term.Typ{+z0}:
      apart({Bk.Term.Typ{z0} == Bk.Term.Rfl{} : Bk.Term}, 1n, 5n, {==}, e, {==})
    case Bk.Term.Min{+z0, +z1}:
      apart({Bk.Term.Min{z0, z1} == Bk.Term.Rfl{} : Bk.Term}, 0n, 5n, {==}, e, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      apart({Bk.Term.All{z0, z1, z2} == Bk.Term.Rfl{} : Bk.Term}, 1n, 5n, {==}, e, {==})
    case Bk.Term.Lam{+z0, +z1}:
      apart({Bk.Term.Lam{z0, z1} == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      apart({Bk.Term.App{z0, z1, z2} == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      apart({Bk.Term.Sig{z0, z1, z2} == Bk.Term.Rfl{} : Bk.Term}, 1n, 5n, {==}, e, {==})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      apart({Bk.Term.Tup{z0, z1, z2} == Bk.Term.Rfl{} : Bk.Term}, 3n, 5n, {==}, e, {==})
    case Bk.Term.Prj{+z0}:
      apart({Bk.Term.Prj{z0} == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.Enu{+z0}:
      apart({Bk.Term.Enu{z0} == Bk.Term.Rfl{} : Bk.Term}, 1n, 5n, {==}, e, {==})
    case Bk.Term.Lab{+z0}:
      apart({Bk.Term.Lab{z0} == Bk.Term.Rfl{} : Bk.Term}, 4n, 5n, {==}, e, {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      apart({Bk.Term.Mat{z0, z1, z2} == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.Efq{}:
      apart({Bk.Term.Efq{} == Bk.Term.Rfl{} : Bk.Term}, 2n, 5n, {==}, e, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      apart({Bk.Term.Eql{z0, z1, z2} == Bk.Term.Rfl{} : Bk.Term}, 1n, 5n, {==}, e, {==})
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      apart({Bk.Term.Rwt{z0, z1, z2} == Bk.Term.Rfl{} : Bk.Term}, 0n, 5n, {==}, e, {==})

def is_tup.at(+t: Bk.Term, e: {Term.form(t) == 3n : Nat}) -> IsTup<t>:
  match t:
    case Bk.Term.Var{+z0}:
      apart(IsTup<Bk.Term.Var{z0}>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Ref{+z0}:
      apart(IsTup<Bk.Term.Ref{z0}>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Ann{+z0, +z1}:
      apart(IsTup<Bk.Term.Ann{z0, z1}>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      apart(IsTup<Bk.Term.Let{z0, z1, z2}>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Typ{+z0}:
      apart(IsTup<Bk.Term.Typ{z0}>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Min{+z0, +z1}:
      apart(IsTup<Bk.Term.Min{z0, z1}>, 0n, 3n, {==}, e, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      apart(IsTup<Bk.Term.All{z0, z1, z2}>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Lam{+z0, +z1}:
      apart(IsTup<Bk.Term.Lam{z0, z1}>, 2n, 3n, {==}, e, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      apart(IsTup<Bk.Term.App{z0, z1, z2}>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      apart(IsTup<Bk.Term.Sig{z0, z1, z2}>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      IsTup{z0, z1, z2, {==}}
    case Bk.Term.Prj{+z0}:
      apart(IsTup<Bk.Term.Prj{z0}>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Enu{+z0}:
      apart(IsTup<Bk.Term.Enu{z0}>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Lab{+z0}:
      apart(IsTup<Bk.Term.Lab{z0}>, 4n, 3n, {==}, e, {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      apart(IsTup<Bk.Term.Mat{z0, z1, z2}>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Efq{}:
      apart(IsTup<Bk.Term.Efq{}>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      apart(IsTup<Bk.Term.Eql{z0, z1, z2}>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Rfl{}:
      apart(IsTup<Bk.Term.Rfl{}>, 5n, 3n, {==}, e, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      apart(IsTup<Bk.Term.Rwt{z0, z1, z2}>, 0n, 3n, {==}, e, {==})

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
