import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ./typed_data.bend as TD
import ./run_live_alive.bend as Al
import ./run_live_steps.bend as LS
import ./run_live.bend as RL
import ./run_type_fits.bend as RF
import ./run_type_gen.bend as RG
import ./run_type.bend as RT
import ./run_reduces.bend as RR
import ./run_value_form.bend as VF
import ./run_value_data.bend as VD

# A typed term with no step is a value
# ====================================
#
# Claim.value (Lean: progress). A closed typed call has a walk (Lean: walk_go), since each λ and
# λ-match of the def takes its argument; so with no step the walk waits, and the call is a value.

# Variables
# ---------

def Term.is_var(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Var{_}:
      True{}
    case _:
      False{}

def not_var(-G: Type, -t: Bk.Term, -X: Bk.Term, -i: Nat, et: {t == X : Bk.Term}, e: {t == Bk.Term.Var{i} : Bk.Term}, h: {Term.is_var(X) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Term.is_var(X), False{}, (%et : {True{} == Term.is_var(_) : Bool}; %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, e) : {True{} == Term.is_var(_) : Bool}; {==}), h))

def nil_get(-G: Type, i: Nat, -A: Bk.Term, h: {Th.Ctx.get(Nil{}, i) == Some{A} : Maybe<Bk.Term>}) -> G:
  match i:
    case 0n:
      LS.no_step(G, A, h)
    case 1n+_:
      LS.no_step(G, A, h)

# a variable has no type with no context
def no_var(-ds: List<&2, Bk.Def>, -G: Type, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>, -i: Nat, ev: {t == Bk.Term.Var{i} : Bk.Term}) -> G:
  match p:
    case TD.TypedD.var{+j, +A, +eg, +et, +eT}:
      nil_get(G, j, A, eg)
    case TD.TypedD.conv{+U, +q, +c}:
      no_var(ds, G, t, U, q, i, ev)
    case TD.TypedD.ref{+k, +n, +D, +v, +o, +eg, +ec, +et, +eT}:
      not_var(G, t, Bk.Term.Ref{k}, i, et, ev, {==})
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      not_var(G, t, Bk.Term.Ann{x, T}, i, et, ev, {==})
    case TD.TypedD.lett{+q, +v, +V, +f, +pv, +pd, +pf, +et}:
      not_var(G, t, Bk.Term.Let{q, v, f}, i, et, ev, {==})
    case TD.TypedD.typ{+g, +pg, +et, +eT}:
      not_var(G, t, Bk.Term.Typ{g}, i, et, ev, {==})
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      not_var(G, t, Bk.Term.Min{a, b}, i, et, ev, {==})
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      not_var(G, t, Bk.Term.All{q, A, B}, i, et, ev, {==})
    case TD.TypedD.lam{+q, +r, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      not_var(G, t, Bk.Term.Lam{q, f}, i, et, ev, {==})
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      not_var(G, t, Bk.Term.App{q, f, x}, i, et, ev, {==})
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      not_var(G, t, Bk.Term.Sig{q, A, B}, i, et, ev, {==})
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      not_var(G, t, Bk.Term.Tup{q, a, b}, i, et, ev, {==})
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +Q, +el, +ph, +et, +eT}:
      not_var(G, t, Bk.Term.Prj{h}, i, et, ev, {==})
    case TD.TypedD.enu{+ks, +et, +eT}:
      not_var(G, t, Bk.Term.Enu{ks}, i, et, ev, {==})
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      not_var(G, t, Bk.Term.Lab{k}, i, et, ev, {==})
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +Q, +el, +ek, +ph, +pm, +et, +eT}:
      not_var(G, t, Bk.Term.Mat{k, h, m}, i, et, ev, {==})
    case TD.TypedD.efq{+q, +Q, +el, +et, +eT}:
      not_var(G, t, Bk.Term.Efq{}, i, et, ev, {==})
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      not_var(G, t, Bk.Term.Eql{a, b, A}, i, et, ev, {==})
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      not_var(G, t, Bk.Term.Rfl{}, i, et, ev, {==})
    case TD.TypedD.rwt{+e, +Q, +f, +a, +b, +A, +pe, +pQ, +pt, +pf, +et}:
      not_var(G, t, Bk.Term.Rwt{e, Q, f}, i, et, ev, {==})

# a def that the book has
type HasDef<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>> is Data:
  HasDef{n: List<&2, Word(8n)>, D: Bk.Term, v: Bk.Term, o: Bool, e: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}}

def Term.name(t: Bk.Term, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Ref{k}:
      k
    case _:
      d

def Term.is_ref(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Ref{_}:
      True{}
    case _:
      False{}

def not_ref(-G: Type, -t: Bk.Term, -X: Bk.Term, -k: List<&2, Word(8n)>, et: {t == X : Bk.Term}, e: {t == Bk.Term.Ref{k} : Bk.Term}, h: {Term.is_ref(X) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Term.is_ref(X), False{}, (%et : {True{} == Term.is_ref(_) : Bool}; %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, e) : {True{} == Term.is_ref(_) : Bool}; {==}), h))

def has_def(-ds: List<&2, Bk.Def>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>, -kk: List<&2, Word(8n)>, ev: {t == Bk.Term.Ref{kk} : Bk.Term}) -> HasDef<ds, kk>:
  match p:
    case TD.TypedD.var{+j, +A, +eg, +et, +eT}:
      nil_get(HasDef<ds, kk>, j, A, eg)
    case TD.TypedD.conv{+U, +q, +c}:
      has_def(ds, t, U, q, kk, ev)
    case TD.TypedD.ref{+j, +n, +D, +v, +o, +eg, +ec, +et, +eT}:
      %Equal.cong(Bk.Term, List<&2, Word(8n)>, z => Term.name(z, j), Bk.Term.Ref{j}, Bk.Term.Ref{kk}, Equal.trans(Bk.Term, Bk.Term.Ref{j}, t, Bk.Term.Ref{kk}, Equal.sym(Bk.Term, t, Bk.Term.Ref{j}, et), ev)) : HasDef<ds, _>
      HasDef{n, D, v, o, eg}
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Ann{x, T}, kk, et, ev, {==})
    case TD.TypedD.lett{+q, +v, +V, +f, +pv, +pd, +pf, +et}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Let{q, v, f}, kk, et, ev, {==})
    case TD.TypedD.typ{+g, +pg, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Typ{g}, kk, et, ev, {==})
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Min{a, b}, kk, et, ev, {==})
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.All{q, A, B}, kk, et, ev, {==})
    case TD.TypedD.lam{+q, +r, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Lam{q, f}, kk, et, ev, {==})
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.App{q, f, x}, kk, et, ev, {==})
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Sig{q, A, B}, kk, et, ev, {==})
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Tup{q, a, b}, kk, et, ev, {==})
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +Q, +el, +ph, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Prj{h}, kk, et, ev, {==})
    case TD.TypedD.enu{+ks, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Enu{ks}, kk, et, ev, {==})
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Lab{k}, kk, et, ev, {==})
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +Q, +el, +ek, +ph, +pm, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Mat{k, h, m}, kk, et, ev, {==})
    case TD.TypedD.efq{+q, +Q, +el, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Efq{}, kk, et, ev, {==})
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Eql{a, b, A}, kk, et, ev, {==})
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Rfl{}, kk, et, ev, {==})
    case TD.TypedD.rwt{+e, +Q, +f, +a, +b, +A, +pe, +pQ, +pt, +pf, +et}:
      not_ref(HasDef<ds, kk>, t, Bk.Term.Rwt{e, Q, f}, kk, et, ev, {==})

# Spines
# ------

# the types of the first call of a spine (Lean: spine_arg)
type Fires<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -f: Bk.Term, -x: Bk.Term> is Data:
  Fires{A: Bk.Term, B: Bk.Term, pf: TD.TypedD<ds, Nil{}, f, Bk.Term.All{q, A, B}>, px: TD.TypedD<ds, Nil{}, x, A>}

def fires.gen(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, -T: Bk.Term, y: RG.Typed<ds, Nil{}, Bk.Term.App{q, f, x}, T>) -> Fires<ds, q, f, x>:
  match y:
    case RG.Typed{U, h, fit}:
      match h:
        case RG.GenApp{+A, +B, pf, px, eU}:
          Fires{A, B, pf, px}

def fires.at(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, +r: Bk.Quan, -y: Bk.Term, z: Fires<ds, r, Bk.Term.App{q, f, x}, y>) -> Fires<ds, q, f, x>:
  match z:
    case Fires{+A, +B, pf, px}:
      fires.gen(ds, q, f, x, Bk.Term.All{r, A, B}, RG.gen(ds, Nil{}, Bk.Term.App{q, f, x}, Bk.Term.All{r, A, B}, pf, Bk.Term.All{r, A, B}, {==}))

def fires(-ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>, -q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Bk.Term.App{q, f, x}), T>) -> Fires<ds, q, f, x>:
  match xs:
    case Nil{}:
      fires.gen(ds, q, f, x, T, RG.gen(ds, Nil{}, Bk.Term.App{q, f, x}, T, p, T, {==}))
    case Con{Ev.Arg{+r, +y}, rest}:
      fires.at(ds, q, f, x, r, y, fires(ds, rest, r, Bk.Term.App{q, f, x}, y, T, p))

def Fires.head(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, k: List<&2, Word(8n)>, e: {f == Bk.Term.Ref{k} : Bk.Term}, z: Fires<ds, q, f, x>) -> HasDef<ds, k>:
  match z:
    case Fires{+A, +B, pf, px}:
      has_def(ds, f, Bk.Term.All{q, A, B}, pf, k, e)

def head_def(-ds: List<&2, Bk.Def>, xs: List<&2, Ev.Arg>, +k: List<&2, Word(8n)>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Bk.Term.Ref{k}), T>) -> HasDef<ds, k>:
  match xs:
    case Nil{}:
      has_def(ds, Bk.Term.Ref{k}, T, p, k, {==})
    case Con{Ev.Arg{+q, +x}, rest}:
      Fires.head(ds, q, Bk.Term.Ref{k}, x, k, {==}, fires(ds, rest, q, Bk.Term.Ref{k}, x, T, p))

# What a λ and a λ-match need
# ---------------------------

def live_same(p: Bk.Quan, q: Bk.Quan, e: {Ev.Quan.lives_as(q, p) == True{} : Bool}) -> {Ev.Quan.lives_as(p, q) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      e
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      e
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      e
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      e
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

# a live part has its value
def live_val(q: Bk.Quan, -v: Bool, l: {Ev.Quan.live(q) == True{} : Bool}, h: {Bool.or(Bool.not(Ev.Quan.live(q)), v) == True{} : Bool}) -> {v == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.ff({v == True{} : Bool}, l)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def two_live(p: Bk.Quan, q: Bk.Quan, e: {Ev.Quan.lives_as(p, q) == True{} : Bool}, l: {Ev.Quan.live(p) == True{} : Bool}) -> {Ev.Quan.live(q) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} _:
      K.ff({Ev.Quan.live(q) == True{} : Bool}, l)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      e
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      e
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

# a typed value fits its quantity
def fits(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, p: Bk.Quan, +x: Bk.Term, +A: Bk.Term, pd: TD.TypedD.data(ds, Nil{}, p, A), px: TD.TypedD<ds, Nil{}, x, A>, vx: {Bool.or(Bool.not(Ev.Quan.live(p)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}) -> {Ev.Quan.fits(p, x) == True{} : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      VD.data(ds, book, live, x, A, px, pd, vx)

def like(p: Bk.Quan, q: Bk.Quan, -v: Bool, e: {Ev.Quan.lives_as(p, q) == True{} : Bool}, h: {Bool.or(Bool.not(Ev.Quan.live(q)), v) == True{} : Bool}) -> {Bool.or(Bool.not(Ev.Quan.live(p)), v) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Bool.or(Bool.not(Ev.Quan.live(Bk.Quan.Q1{})), v) == True{} : Bool}, e)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      h
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Bool.or(Bool.not(Ev.Quan.live(Bk.Quan.Q2{})), v) == True{} : Bool}, e)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      h

def binds.fits(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +p: Bk.Quan, +q: Bk.Quan, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, +r: Bk.Quan, +A0: Bk.Term, -B0: Bk.Term, el: {Ev.Quan.lives_as(r, p) == True{} : Bool}, pd: TD.TypedD.data(ds, Nil{}, p, A0), px: TD.TypedD<ds, Nil{}, x, A>, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: RF.AllFits<ds, r, A0, B0, q, A, B>) -> {Ev.Quan.binds(p, q, x) == True{} : Bool}:
  match y:
    case RF.AllFits{e, pA, pB}:
      +l = live_same(p, q, (%e : {Ev.Quan.lives_as(_, p) == True{} : Bool}; el))
      K.and.i(Ev.Quan.lives_as(p, q), Ev.Quan.fits(p, x), l, fits(ds, book, live, p, x, A0, pd, TD.TypedD.conv{A, px, pA}, like(p, q, Ev.Eval.vals(ds, x, False{}), l, vx)))

def binds(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +p: Bk.Quan, -f: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, Nil{}, x, A>, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: RG.Typed<ds, Nil{}, Bk.Term.Lam{p, f}, Bk.Term.All{q, A, B}>) -> {Ev.Quan.binds(p, q, x) == True{} : Bool}:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenLam{+r, +A0, +B0, el, pd, pf, eU}:
          binds.fits(ds, book, live, p, q, x, A, B, r, A0, B0, el, pd, px, vx, RF.fits_all(ds, r, A0, B0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit)))

# the argument of a λ-match: live, and a value of the type C
type LiveArg<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -x: Bk.Term, -C: Bk.Term> is Data:
  LiveArg{l: {Ev.Quan.live(q) == True{} : Bool}, px: TD.TypedD<ds, Nil{}, x, C>}

def live_at(-ds: List<&2, Bk.Def>, -q: Bk.Quan, -x: Bk.Term, +A: Bk.Term, -B: Bk.Term, -r: Bk.Quan, -C: Bk.Term, -D: Bk.Term, el: {Ev.Quan.live(r) == True{} : Bool}, px: TD.TypedD<ds, Nil{}, x, A>, y: RF.AllFits<ds, r, C, D, q, A, B>) -> LiveArg<ds, q, x, C>:
  match y:
    case RF.AllFits{e, pA, pB}:
      LiveArg{(%e : {Ev.Quan.live(_) == True{} : Bool}; el), TD.TypedD.conv{A, px, pA}}

type PairArg<-q: Bk.Quan, -x: Bk.Term> is Data:
  PairArg{l: {Ev.Quan.live(q) == True{} : Bool}, x: VF.IsTup<x>}

type LabelArg<-q: Bk.Quan, -x: Bk.Term> is Data:
  LabelArg{l: {Ev.Quan.live(q) == True{} : Bool}, k: List<&2, Word(8n)>, e: {x == Bk.Term.Lab{k} : Bk.Term}}

def pair.of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +q: Bk.Quan, +x: Bk.Term, +r: Bk.Quan, +A: Bk.Term, +B: Bk.Term, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: LiveArg<ds, q, x, Bk.Term.Sig{r, A, B}>) -> PairArg<q, x>:
  match y:
    case LiveArg{+l, px}:
      PairArg{l, VF.is_tup(ds, book, live, x, r, A, B, px, live_val(q, Ev.Eval.vals(ds, x, False{}), l, vx))}

def pair(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -h: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, Nil{}, x, A>, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: RG.Typed<ds, Nil{}, Bk.Term.Prj{h}, Bk.Term.All{q, A, B}>) -> PairArg<q, x>:
  match y:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenPrj{+p, +r, +A0, +B0, +Q0, el, ph, eU}:
          pair.of(ds, book, live, q, x, r, A0, B0, vx, live_at(ds, q, x, A, B, p, Bk.Term.Sig{r, A0, B0}, Q0, el, px, RF.fits_all(ds, p, Bk.Term.Sig{r, A0, B0}, Q0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit))))

def label.at(-q: Bk.Quan, -x: Bk.Term, -ks: List<&2, List<&2, Word(8n)>>, l: {Ev.Quan.live(q) == True{} : Bool}, y: VF.IsLab<x, ks>) -> LabelArg<q, x>:
  match y:
    case VF.IsLab{k, h, e}:
      LabelArg{l, k, e}

def label.of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +q: Bk.Quan, +x: Bk.Term, +ks: List<&2, List<&2, Word(8n)>>, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: LiveArg<ds, q, x, Bk.Term.Enu{ks}>) -> LabelArg<q, x>:
  match y:
    case LiveArg{+l, px}:
      label.at(q, x, ks, l, VF.is_lab(ds, book, live, x, ks, px, live_val(q, Ev.Eval.vals(ds, x, False{}), l, vx)))

def label(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, Nil{}, x, A>, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: RG.Typed<ds, Nil{}, Bk.Term.Mat{k, h, m}, Bk.Term.All{q, A, B}>) -> LabelArg<q, x>:
  match y:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenMat{+p, +ks, +Q0, el, ek, ph, pm, eU}:
          label.of(ds, book, live, q, x, ks, vx, live_at(ds, q, x, A, B, p, Bk.Term.Enu{ks}, Q0, el, px, RF.fits_all(ds, p, Bk.Term.Enu{ks}, Q0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit))))

def no_label.at(-G: Type, -x: Bk.Term, y: VF.IsLab<x, Nil{}>) -> G:
  match y:
    case VF.IsLab{k, h, e}:
      K.ff(G, h)

def no_label.of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -G: Type, +q: Bk.Quan, +x: Bk.Term, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: LiveArg<ds, q, x, Bk.Term.Enu{Nil{}}>) -> G:
  match y:
    case LiveArg{l, px}:
      no_label.at(G, x, VF.is_lab(ds, book, live, x, Nil{}, px, live_val(q, Ev.Eval.vals(ds, x, False{}), l, vx)))

# λ{} has no argument
def no_label(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -G: Type, +q: Bk.Quan, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, px: TD.TypedD<ds, Nil{}, x, A>, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: RG.Typed<ds, Nil{}, Bk.Term.Efq{}, Bk.Term.All{q, A, B}>) -> G:
  match y:
    case RG.Typed{+U, g, fit}:
      match g:
        case RG.GenEfq{+p, +Q0, el, eU}:
          no_label.of(ds, book, live, G, q, x, vx, live_at(ds, q, x, A, B, p, Bk.Term.Enu{Nil{}}, Q0, el, px, RF.fits_all(ds, p, Bk.Term.Enu{Nil{}}, Q0, q, A, B, (%eU : TD.FitsD<ds, _, Bk.Term.All{q, A, B}>; fit))))

# Walks
# -----

# there is a walk
def Walk.is(m: Maybe<Maybe<Bk.Term>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

# each term of e whose flag is on is a value
def Env.vals(e: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, G: List<&2, Bool>) -> Bool:
  match e G:
    case Nil{} _:
      True{}
    case Con{_, _} Nil{}:
      False{}
    case Con{x, rest} Con{b, more}:
      Bool.and(Bool.or(Bool.not(b), Ev.Eval.vals(ds, x, False{})), Env.vals(rest, ds, more))

# each live argument is a value
def Args.vals(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Ev.Arg{q, x}, rest}:
      Bool.and(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})), Args.vals(rest, ds))

def flag_on(b: Bool, -v: Bool, f: {b == True{} : Bool}, h: {Bool.or(Bool.not(b), v) == True{} : Bool}) -> {v == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.ff({v == True{} : Bool}, f)

def env_at(e: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, G: List<&2, Bool>, i: Nat, -A: Bk.Term, he: {Env.vals(e, ds, G) == True{} : Bool}, hf: {Al.Flags.at(G, i) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, Ev.Env.sub(e, i), A>) -> {Ev.Eval.vals(ds, Ev.Env.sub(e, i), False{}) == True{} : Bool}:
  match e G i:
    case Nil{} _ j:
      no_var(ds, {Ev.Eval.vals(ds, Ev.Env.sub(Nil{}, j), False{}) == True{} : Bool}, Bk.Term.Var{j}, A, p, j, {==})
    case Con{+x, +rest} Nil{} j:
      K.ff({Ev.Eval.vals(ds, Ev.Env.sub(Con{x, rest}, j), False{}) == True{} : Bool}, he)
    case Con{+x, +rest} Con{+b, +more} 0n:
      +v = Ev.Eval.vals(ds, x, False{})
      flag_on(b, v, hf, K.and.l(Bool.or(Bool.not(b), v), Env.vals(rest, ds, more), he))
    case Con{+x, +rest} Con{+b, +more} 1n+j:
      env_at(rest, ds, more, j, A, K.and.r(Bool.or(Bool.not(b), Ev.Eval.vals(ds, x, False{})), Env.vals(rest, ds, more), he), hf, p)

# the arguments of a spine of a def are values
def args_vals(t: Bk.Term, +ds: List<&2, Bk.Def>, +xs: List<&2, Ev.Arg>, h: {Ev.Eval.vals(ds, t, True{}) == True{} : Bool}, hx: {Args.vals(xs, ds) == True{} : Bool}) -> {Args.vals(Ev.Term.args(t, xs), ds) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      +a = Ev.Eval.vals(ds, f, True{})
      +b = Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{}))
      +h1 = h
      args_vals(f, ds, Con{Ev.Arg{q, x}, xs}, K.and.l(a, b, h1), K.and.i(b, Args.vals(xs, ds), K.and.r(a, b, h1), hx))
    case Bk.Term.Var{_}:
      hx
    case Bk.Term.Ref{_}:
      hx
    case Bk.Term.Ann{_, _}:
      hx
    case Bk.Term.Let{_, _, _}:
      hx
    case Bk.Term.Typ{_}:
      hx
    case Bk.Term.Min{_, _}:
      hx
    case Bk.Term.All{_, _, _}:
      hx
    case Bk.Term.Lam{_, _}:
      hx
    case Bk.Term.Sig{_, _, _}:
      hx
    case Bk.Term.Tup{_, _, _}:
      hx
    case Bk.Term.Prj{_}:
      hx
    case Bk.Term.Enu{_}:
      hx
    case Bk.Term.Lab{_}:
      hx
    case Bk.Term.Mat{_, _, _}:
      hx
    case Bk.Term.Efq{}:
      hx
    case Bk.Term.Eql{_, _, _}:
      hx
    case Bk.Term.Rfl{}:
      hx
    case Bk.Term.Rwt{_, _, _}:
      hx

def walk_if(b: Bool, -r: Maybe<Maybe<Bk.Term>>, hb: {b == True{} : Bool}, h: {Walk.is(r) == True{} : Bool}) -> {Walk.is(Ev.Eval.walk.if(b, r)) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      K.ff({False{} == True{} : Bool}, hb)

def part_val(r: Bk.Quan, +q: Bk.Quan, -v: Bool, h: {Bool.or(Bool.not(Ev.Quan.live(r)), v) == True{} : Bool}) -> {Bool.or(Bool.not(Ev.Quan.live(Ev.Quan.fld(r, q))), v) == True{} : Bool}:
  match r:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      %Equal.sym(Bool, v, True{}, h) : {Bool.or(Bool.not(Ev.Quan.live(q)), _) == True{} : Bool}
      K.or.t(Bool.not(Ev.Quan.live(q)))
    case Bk.Quan.Q2{}:
      h

# the flag of a λ's variable, when it binds an argument
def flag_val(p: Bk.Quan, q: Bk.Quan, -v: Bool, -d: Bool, h: {Bool.and(Ev.Quan.lives_as(p, q), d) == True{} : Bool}, hv: {Bool.or(Bool.not(Ev.Quan.live(q)), v) == True{} : Bool}) -> {Bool.or(Bool.not(Ev.Quan.live(p)), v) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Bool.or(Bool.not(Ev.Quan.live(Bk.Quan.Q1{})), v) == True{} : Bool}, h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      hv
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      hv
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Bool.or(Bool.not(Ev.Quan.live(Bk.Quan.Q2{})), v) == True{} : Bool}, h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      hv
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      hv

def eq_zero(n: Nat, h: {Nat.is_eq(n, 0n) == True{} : Bool}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.ff({1n+p == 0n : Nat}, h)

# the body of a λ, with its variable's flag on only when it is live
def lam_alive(p: Bk.Quan, +f: Bk.Term, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, hu: {Lv.Quan.allows(p, Lv.Term.uses(f, 0n)) == True{} : Bool}, h: {Al.Term.alive(f, ds, Con{True{}, G}) == True{} : Bool}) -> {Al.Term.alive(f, ds, Con{Ev.Quan.live(p), G}) == True{} : Bool}:
  match p:
    case Bk.Quan.Q0{}:
      Al.alive_off(f, ds, Con{True{}, G}, 0n, eq_zero(Lv.Term.uses(f, 0n), hu), h)
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

# a variable's term, as an argument
def var_val(q: Bk.Quan, +e: List<&2, Bk.Term>, +ds: List<&2, Bk.Def>, +G: List<&2, Bool>, +v: Nat, -A: Bk.Term, he: {Env.vals(e, ds, G) == True{} : Bool}, hf: {Al.Quan.when(q, Al.Flags.at(G, v)) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, Ev.Env.sub(e, v), A>) -> {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, Ev.Env.sub(e, v), False{})) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      env_at(e, ds, G, v, A, he, hf, p)
    case Bk.Quan.Q2{}:
      env_at(e, ds, G, v, A, he, hf, p)

def Pre(ds: List<&2, Bk.Def>, t: Bk.Term, e: List<&2, Bk.Term>, xs: List<&2, Ev.Arg>, T: Bk.Term) -> Type:
  @p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Ev.Term.subst(t, e, 0n)), T> -> @hv: {Args.vals(xs, ds) == True{} : Bool} -> {Walk.is(Ev.Eval.walk(t, e, xs)) == True{} : Bool}

def go_prj(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +h: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, x}, xs}, Ev.Term.subst(Bk.Term.Prj{h}, e, 0n)), T>, +vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, hv: {Args.vals(xs, ds) == True{} : Bool}, y: PairArg<q, x>, rec: @r: Bk.Quan -> @a: Bk.Term -> @b: Bk.Term -> Pre(ds, h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, xs}}, T)) -> {Walk.is(Ev.Eval.walk(Bk.Term.Prj{h}, e, Con{Ev.Arg{q, x}, xs})) == True{} : Bool}:
  match y:
    case PairArg{+l, z}:
      match z:
        case VF.IsTup{+r, +a, +b, +ex}:
          +va = Bool.or(Bool.not(Ev.Quan.live(r)), Ev.Eval.vals(ds, a, False{}))
          +vb = Ev.Eval.vals(ds, b, False{})
          +vt = {live_val(q, Ev.Eval.vals(ds, Bk.Term.Tup{r, a, b}, False{}), l, (%ex : {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, _, False{})) == True{} : Bool}; vx)) : {Bool.and(va, vb) == True{} : Bool}}
          %Equal.sym(Bk.Term, x, Bk.Term.Tup{r, a, b}, ex) : {Walk.is(Ev.Eval.walk(Bk.Term.Prj{h}, e, Con{Ev.Arg{q, _}, xs})) == True{} : Bool}
          walk_if(Ev.Quan.live(q), Ev.Eval.walk(h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), a}, Con{Ev.Arg{q, b}, xs}}), l, rec(r, a, b, VF.up_prj(ds, book, h, q, r, a, b, e, xs, T, (%ex : TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, _}, xs}, Ev.Term.subst(Bk.Term.Prj{h}, e, 0n)), T>; p)), K.and.i(Bool.or(Bool.not(Ev.Quan.live(Ev.Quan.fld(r, q))), Ev.Eval.vals(ds, a, False{})), Args.vals(Con{Ev.Arg{q, b}, xs}, ds), part_val(r, q, Ev.Eval.vals(ds, a, False{}), K.and.l(va, vb, vt)), K.and.i(Bool.or(Bool.not(Ev.Quan.live(q)), vb), Args.vals(xs, ds), (%Equal.sym(Bool, vb, True{}, K.and.r(va, vb, vt)) : {Bool.or(Bool.not(Ev.Quan.live(q)), _) == True{} : Bool}; K.or.t(Bool.not(Ev.Quan.live(q)))), hv))))

def go_pick(b: Bool, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +j: List<&2, Word(8n)>, eb: {Sd.Name.is_eq(j, k) == b : Bool}, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs}, Ev.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), T>, hv: {Args.vals(xs, ds) == True{} : Bool}, rh: Pre(ds, h, e, xs, T), rm: Pre(ds, m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs}, T)) -> {Walk.is(Ev.Eval.walk.pick(b, Ev.Eval.walk(h, e, xs), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs}))) == True{} : Bool}:
  match b:
    case True{}:
      rh(VF.up_hit(ds, book, k, h, m, q, j, eb, e, xs, T, p), hv)
    case False{}:
      rm(VF.up_miss(ds, book, k, h, m, q, j, eb, e, xs, T, p), K.and.i(Bool.or(Bool.not(Ev.Quan.live(q)), True{}), Args.vals(xs, ds), K.or.t(Bool.not(Ev.Quan.live(q))), hv))

def go_mat(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, x}, xs}, Ev.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), T>, hv: {Args.vals(xs, ds) == True{} : Bool}, y: LabelArg<q, x>, rh: Pre(ds, h, e, xs, T), rm: @j: List<&2, Word(8n)> -> Pre(ds, m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs}, T)) -> {Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, h, m}, e, Con{Ev.Arg{q, x}, xs})) == True{} : Bool}:
  match y:
    case LabelArg{l, +j, +ex}:
      %Equal.sym(Bk.Term, x, Bk.Term.Lab{j}, ex) : {Walk.is(Ev.Eval.walk(Bk.Term.Mat{k, h, m}, e, Con{Ev.Arg{q, _}, xs})) == True{} : Bool}
      walk_if(Ev.Quan.live(q), Ev.Eval.walk.pick(Sd.Name.is_eq(j, k), Ev.Eval.walk(h, e, xs), Ev.Eval.walk(m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, xs})), l, go_pick(Sd.Name.is_eq(j, k), ds, book, k, h, m, q, j, {==}, e, xs, T, (%ex : TD.TypedD<ds, Nil{}, Ev.Term.spine(Con{Ev.Arg{q, _}, xs}, Ev.Term.subst(Bk.Term.Mat{k, h, m}, e, 0n)), T>; p), hv, rh, rm(j)))

def go_app(b: Bool, -r: Maybe<Maybe<Bk.Term>>, -u: Bk.Term, h: {Walk.is(r) == True{} : Bool}) -> {Walk.is(Ev.Eval.walk.app(b, r, u)) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def go_var(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +q: Bk.Quan, -f: Bk.Term, +e: List<&2, Bk.Term>, +v: Nat, +G: List<&2, Bool>, he: {Env.vals(e, ds, G) == True{} : Bool}, hf: {Al.Quan.when(q, Al.Flags.at(G, v)) == True{} : Bool}, y: Fires<ds, q, f, Ev.Env.sub(e, v)>) -> {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, Ev.Env.sub(e, v), False{})) == True{} : Bool}:
  match y:
    case Fires{+A, +B, pf, px}:
      var_val(q, e, ds, G, v, A, he, hf, px)

def go_binds(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +p: Bk.Quan, -f: Bk.Term, +q: Bk.Quan, +x: Bk.Term, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: Fires<ds, q, Bk.Term.Lam{p, f}, x>) -> {Ev.Quan.binds(p, q, x) == True{} : Bool}:
  match y:
    case Fires{+A, +B, pf, px}:
      binds(ds, book, live, p, f, q, x, A, B, px, vx, RG.gen(ds, Nil{}, Bk.Term.Lam{p, f}, Bk.Term.All{q, A, B}, pf, Bk.Term.All{q, A, B}, {==}))

def go_pair(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -h: Bk.Term, +q: Bk.Quan, +x: Bk.Term, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: Fires<ds, q, Bk.Term.Prj{h}, x>) -> PairArg<q, x>:
  match y:
    case Fires{+A, +B, pf, px}:
      pair(ds, book, live, h, q, x, A, B, px, vx, RG.gen(ds, Nil{}, Bk.Term.Prj{h}, Bk.Term.All{q, A, B}, pf, Bk.Term.All{q, A, B}, {==}))

def go_label(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, +q: Bk.Quan, +x: Bk.Term, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: Fires<ds, q, Bk.Term.Mat{k, h, m}, x>) -> LabelArg<q, x>:
  match y:
    case Fires{+A, +B, pf, px}:
      label(ds, book, live, k, h, m, q, x, A, B, px, vx, RG.gen(ds, Nil{}, Bk.Term.Mat{k, h, m}, Bk.Term.All{q, A, B}, pf, Bk.Term.All{q, A, B}, {==}))

def go_none(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -G: Type, +q: Bk.Quan, +x: Bk.Term, vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, y: Fires<ds, q, Bk.Term.Efq{}, x>) -> G:
  match y:
    case Fires{+A, +B, pf, px}:
      no_label(ds, book, live, G, q, x, A, B, px, vx, RG.gen(ds, Nil{}, Bk.Term.Efq{}, Bk.Term.All{q, A, B}, pf, Bk.Term.All{q, A, B}, {==}))

# a typed spine of a live case tree on values has a walk (Lean: walk_go)
def walk_go(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +e: List<&2, Bk.Term>, +xs: List<&2, Ev.Arg>, +G: List<&2, Bool>, +T: Bk.Term, +ha: {Al.Term.alive(t, ds, G) == True{} : Bool}, +he: {Env.vals(e, ds, G) == True{} : Bool}, +p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Ev.Term.subst(t, e, 0n)), T>, +hv: {Args.vals(xs, ds) == True{} : Bool}) -> {Walk.is(Ev.Eval.walk(t, e, xs)) == True{} : Bool}:
  match t xs:
    case Bk.Term.Lam{+l, +f} Con{Ev.Arg{+q, +x}, +rest}:
      +a = Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{}))
      +vx = {K.and.l(a, Args.vals(rest, ds), hv) : {a == True{} : Bool}}
      +hb = go_binds(ds, book, live, l, Ev.Term.subst(f, e, 1n), q, x, vx, fires(ds, rest, q, Bk.Term.Lam{l, Ev.Term.subst(f, e, 1n)}, x, T, p))
      +u = Lv.Quan.allows(l, Lv.Term.uses(f, 0n))
      +w = Al.Term.alive(f, ds, Con{True{}, G})
      walk_if(Ev.Quan.binds(l, q, x), Ev.Eval.walk(f, Con{x, e}, rest), hb, walk_go(ds, book, live, f, Con{x, e}, rest, Con{Ev.Quan.live(l), G}, T, lam_alive(l, f, ds, G, K.and.l(u, w, ha), K.and.r(u, w, ha)), K.and.i(Bool.or(Bool.not(Ev.Quan.live(l)), Ev.Eval.vals(ds, x, False{})), Env.vals(e, ds, G), flag_val(l, q, Ev.Eval.vals(ds, x, False{}), Ev.Quan.fits(l, x), hb, vx), he), VF.up_lam(ds, book, l, f, q, x, e, rest, T, p), K.and.r(a, Args.vals(rest, ds), hv)))
    case Bk.Term.Prj{+h} Con{Ev.Arg{+q, +x}, +rest}:
      +a = Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{}))
      +vx = {K.and.l(a, Args.vals(rest, ds), hv) : {a == True{} : Bool}}
      go_prj(ds, book, live, h, q, x, e, rest, T, p, vx, K.and.r(a, Args.vals(rest, ds), hv), go_pair(ds, book, live, Ev.Term.subst(h, e, 0n), q, x, vx, fires(ds, rest, q, Bk.Term.Prj{Ev.Term.subst(h, e, 0n)}, x, T, p)), r => c => d => p2 => v2 => walk_go(ds, book, live, h, e, Con{Ev.Arg{Ev.Quan.fld(r, q), c}, Con{Ev.Arg{q, d}, rest}}, G, T, ha, he, p2, v2))
    case Bk.Term.Mat{+k, +h, +m} Con{Ev.Arg{+q, +x}, +rest}:
      +a = Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{}))
      +vx = {K.and.l(a, Args.vals(rest, ds), hv) : {a == True{} : Bool}}
      +a1 = Al.Term.alive(h, ds, G)
      +a2 = Al.Term.alive(m, ds, G)
      go_mat(ds, book, k, h, m, q, x, e, rest, T, p, K.and.r(a, Args.vals(rest, ds), hv), go_label(ds, book, live, k, Ev.Term.subst(h, e, 0n), Ev.Term.subst(m, e, 0n), q, x, vx, fires(ds, rest, q, Bk.Term.Mat{k, Ev.Term.subst(h, e, 0n), Ev.Term.subst(m, e, 0n)}, x, T, p)), p2 => v2 => walk_go(ds, book, live, h, e, rest, G, T, K.and.l(a1, a2, ha), he, p2, v2), j => p2 => v2 => walk_go(ds, book, live, m, e, Con{Ev.Arg{q, Bk.Term.Lab{j}}, rest}, G, T, K.and.r(a1, a2, ha), he, p2, v2))
    case Bk.Term.Efq{} Con{Ev.Arg{+q, +x}, +rest}:
      go_none(ds, book, live, {Walk.is(Ev.Eval.walk(Bk.Term.Efq{}, e, Con{Ev.Arg{q, x}, rest})) == True{} : Bool}, q, x, K.and.l(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})), Args.vals(rest, ds), hv), fires(ds, rest, q, Bk.Term.Efq{}, x, T, p))
    case Bk.Term.App{+q, +f, Bk.Term.Var{+v}} +ys:
      +a1 = Al.Term.alive(f, ds, G)
      +a2 = Al.Quan.when(q, Al.Flags.at(G, v))
      go_app(Ev.Term.takes(Ev.Term.head(f)), Ev.Eval.walk(f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, ys}), Ev.Term.spine(ys, Ev.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{v}}, e, 0n)), walk_go(ds, book, live, f, e, Con{Ev.Arg{q, Ev.Env.sub(e, v)}, ys}, G, T, K.and.l(a1, a2, ha), he, p, K.and.i(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, Ev.Env.sub(e, v), False{})), Args.vals(ys, ds), go_var(ds, book, live, q, Ev.Term.subst(f, e, 0n), e, v, G, he, K.and.r(a1, a2, ha), fires(ds, ys, q, Ev.Term.subst(f, e, 0n), Ev.Env.sub(e, v), T, p)), hv)))
    case Bk.Term.Lam{+z0, +z1} Nil{}:
      {==}
    case Bk.Term.Prj{+z0} Nil{}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2} Nil{}:
      {==}
    case Bk.Term.Efq{} Nil{}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+z0}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+z0, +z1}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Let{+z0, +z1, +z2}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+z0}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Min{+z0, +z1}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.All{+z0, +z1, +z2}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+z0, +z1}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.App{+z0, +z1, +z2}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+z0, +z1, +z2}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+z0, +z1, +z2}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+z0}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+z0}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+z0}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+z0, +z1, +z2}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+z0, +z1, +z2}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}} +ys:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+z0, +z1, +z2}} +ys:
      {==}
    case Bk.Term.Var{+z0} +ys:
      {==}
    case Bk.Term.Ref{+z0} +ys:
      {==}
    case Bk.Term.Ann{+z0, +z1} +ys:
      {==}
    case Bk.Term.Let{+z0, +z1, +z2} +ys:
      {==}
    case Bk.Term.Typ{+z0} +ys:
      {==}
    case Bk.Term.Min{+z0, +z1} +ys:
      {==}
    case Bk.Term.All{+z0, +z1, +z2} +ys:
      {==}
    case Bk.Term.Sig{+z0, +z1, +z2} +ys:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2} +ys:
      {==}
    case Bk.Term.Enu{+z0} +ys:
      {==}
    case Bk.Term.Lab{+z0} +ys:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2} +ys:
      {==}
    case Bk.Term.Rfl{} +ys:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2} +ys:
      {==}

# Calls
# -----

def Get.Alive(ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>) -> Type:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      {Al.Term.alive(v, ds, Nil{}) == True{} : Bool}
    case None{}:
      Unit

def get_alive.at(b: Bool, -ds: List<&2, Bk.Def>, +d: Bk.Def, m: Maybe<Bk.Def>, h: Get.Alive(ds, Some{d}), r: Get.Alive(ds, m)) -> Get.Alive(ds, Ev.Book.get.if(b, d, m)):
  match b:
    case True{}:
      h
    case False{}:
      r

# the body of each def of a live book is alive
def get_alive(rest: List<&2, Bk.Def>, +i: Nat, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: {Cl.Defs.are_live(rest, i, ds) == True{} : Bool}) -> Get.Alive(ds, Ev.Book.get(rest, k)):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +tail}:
      +a = Th.Term.is_closed(v, 0n)
      +b = Lv.Def.is_live(ds, i, v)
      +c = Cl.Defs.are_live(tail, 1n+i, ds)
      get_alive.at(Sd.Name.is_eq(n, k), ds, Bk.Def{n, T, v, o}, Ev.Book.get(tail, k), RL.tree.alive(v, Lv.Guard{ds, i, Nil{}, Nil{}, Nil{}}, Nil{}, ds, Nil{}, {==}, {==}, K.and.r(a, b, K.and.l(a && b, c, h))), get_alive(tail, 1n+i, ds, k, K.and.r(a && b, c, h)))

def call_runs.def(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +k: List<&2, Word(8n)>, +xs: List<&2, Ev.Arg>, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, Bk.Term.Ref{k}), T>, hv: {Args.vals(xs, ds) == True{} : Bool}, y: HasDef<ds, k>) -> {Walk.is(Ev.Eval.callWalk.def(Ev.Book.get(ds, k), xs)) == True{} : Bool}:
  match y:
    case HasDef{+n, +D, +v, +o, +e}:
      %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Some{Bk.Def{n, D, v, o}}, e) : {Walk.is(Ev.Eval.callWalk.def(_, xs)) == True{} : Bool}
      walk_go(ds, book, live, v, Nil{}, xs, Nil{}, T, (%e : Get.Alive(ds, _); get_alive(ds, 0n, ds, k, live)), {==}, VF.body(ds, book, live, k, n, D, v, o, e, xs, T, p), hv)

def call_runs.head(+hd: Bk.Term, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +xs: List<&2, Ev.Arg>, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, Ev.Term.spine(xs, hd), T>, hv: {Args.vals(xs, ds) == True{} : Bool}, hr: {Term.is_ref(hd) == True{} : Bool}) -> {Walk.is(Ev.Eval.callWalk.head(ds, hd, xs)) == True{} : Bool}:
  match hd:
    case Bk.Term.Ref{+k}:
      call_runs.def(ds, book, live, k, xs, T, p, hv, head_def(ds, xs, k, T, p))
    case Bk.Term.Var{+z0}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Typ{+z0}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Prj{+z0}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Enu{+z0}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Lab{+z0}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Efq{}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Rfl{}:
      K.ff({False{} == True{} : Bool}, hr)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({False{} == True{} : Bool}, hr)

# a spine whose arguments are values is on a def
def head_ref(t: Bk.Term, +ds: List<&2, Bk.Def>, h: {Ev.Eval.vals(ds, t, True{}) == True{} : Bool}) -> {Term.is_ref(Ev.Term.head(t)) == True{} : Bool}:
  match t:
    case Bk.Term.App{+q, +f, +x}:
      head_ref(f, ds, K.and.l(Ev.Eval.vals(ds, f, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})), h))
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ann{_, _}:
      h
    case Bk.Term.Let{_, _, _}:
      h
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Min{_, _}:
      h
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Lam{_, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Tup{_, _, _}:
      h
    case Bk.Term.Prj{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Lab{_}:
      h
    case Bk.Term.Mat{_, _, _}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Rfl{}:
      h
    case Bk.Term.Rwt{_, _, _}:
      h

def some_none(-G: Type, -u: Bk.Term, h: {Some{u} == None{} : Maybe<Bk.Term>}) -> G:
  LS.no_step(G, u, Equal.sym(Maybe<Bk.Term>, Some{u}, None{}, h))

def call_waits.at(b: Bool, r: Maybe<Maybe<Bk.Term>>, hb: {b == True{} : Bool}, hr: {Walk.is(r) == True{} : Bool}, ends: {Ev.Eval.call.if(b, r) == None{} : Maybe<Bk.Term>}) -> {Ev.Eval.waits(r) == True{} : Bool}:
  match b r:
    case False{} _:
      K.ff({Ev.Eval.waits(r) == True{} : Bool}, hb)
    case True{} None{}:
      hr
    case True{} Some{None{}}:
      {==}
    case True{} Some{Some{+u}}:
      some_none({False{} == True{} : Bool}, u, ends)

# a typed call on values with no step waits for more arguments (Lean: call_ok)
def call_waits(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +T: Bk.Term, +p: TD.TypedD<ds, Nil{}, t, T>, +va: {Ev.Eval.vals(ds, t, True{}) == True{} : Bool}, ends: {Ev.Eval.call(ds, t) == None{} : Maybe<Bk.Term>}) -> {Ev.Eval.waits(Ev.Eval.callWalk(ds, t)) == True{} : Bool}:
  call_waits.at(Ev.Eval.vals(ds, t, True{}), Ev.Eval.callWalk(ds, t), va, call_runs.head(Ev.Term.head(t), ds, book, live, Ev.Term.args(t, Nil{}), T, VF.unspine(ds, t, T, p), args_vals(t, ds, Nil{}, va, {==}), head_ref(t, ds, va)), ends)

# Steps that do not exist
# -----------------------

type AppEnds<-vf: Bool, -q: Bk.Quan, -vx: Bool, -r: Maybe<Bk.Term>> is Data:
  AppEnds{f: {vf == True{} : Bool}, x: {Bool.or(Bool.not(Ev.Quan.live(q)), vx) == True{} : Bool}, r: {r == None{} : Maybe<Bk.Term>}}

def app_ends.x(lv: Bool, sx: Maybe<Bk.Term>, vx: Bool, +q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, -r: Maybe<Bk.Term>, el: {Ev.Quan.live(q) == lv : Bool}, ends: {Ev.Eval.step.app(q, f, x, None{}, True{}, lv, sx, vx, r) == None{} : Maybe<Bk.Term>}, ih: @e: {sx == None{} : Maybe<Bk.Term>} -> {vx == True{} : Bool}) -> AppEnds<True{}, q, vx, r>:
  match lv sx vx:
    case False{} _ _:
      AppEnds{{==}, (%Equal.sym(Bool, Ev.Quan.live(q), False{}, el) : {Bool.or(Bool.not(_), vx) == True{} : Bool}; {==}), ends}
    case True{} Some{+u} _:
      some_none(AppEnds<True{}, q, vx, r>, Bk.Term.App{q, f, u}, ends)
    case True{} None{} True{}:
      AppEnds{{==}, K.or.t(Bool.not(Ev.Quan.live(q))), ends}
    case True{} None{} False{}:
      K.ff(AppEnds<True{}, q, False{}, r>, ih({==}))

def app_ends(sf: Maybe<Bk.Term>, vf: Bool, +lv: Bool, sx: Maybe<Bk.Term>, +vx: Bool, +q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, -r: Maybe<Bk.Term>, el: {Ev.Quan.live(q) == lv : Bool}, ends: {Ev.Eval.step.app(q, f, x, sf, vf, lv, sx, vx, r) == None{} : Maybe<Bk.Term>}, ihf: @e: {sf == None{} : Maybe<Bk.Term>} -> {vf == True{} : Bool}, ih: @e: {sx == None{} : Maybe<Bk.Term>} -> {vx == True{} : Bool}) -> AppEnds<vf, q, vx, r>:
  match sf vf:
    case Some{+u} _:
      some_none(AppEnds<vf, q, vx, r>, Bk.Term.App{q, u, x}, ends)
    case None{} False{}:
      K.ff(AppEnds<False{}, q, vx, r>, ihf({==}))
    case None{} True{}:
      app_ends.x(lv, sx, vx, q, f, x, r, el, ends, ih)

def redex_if(-G: Type, b: Bool, -u: Bk.Term, hb: {b == True{} : Bool}, h: {Ev.Eval.redex.if(b, u) == None{} : Maybe<Bk.Term>}) -> G:
  match b:
    case True{}:
      some_none(G, u, h)
    case False{}:
      K.ff(G, hb)

def redex_prj(-G: Type, -ds: List<&2, Bk.Def>, -h: Bk.Term, +q: Bk.Quan, -x: Bk.Term, r: {Ev.Eval.redex(ds, q, Bk.Term.Prj{h}, x) == None{} : Maybe<Bk.Term>}, y: PairArg<q, x>) -> G:
  match y:
    case PairArg{l, z}:
      match z:
        case VF.IsTup{+p, +a, +b, ex}:
          redex_if(G, Ev.Quan.live(q), Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(p, q), h, a}, b}, l, (%ex : {Ev.Eval.redex(ds, q, Bk.Term.Prj{h}, _) == None{} : Maybe<Bk.Term>}; r))

def redex_mat(-G: Type, -ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, +q: Bk.Quan, -x: Bk.Term, r: {Ev.Eval.redex(ds, q, Bk.Term.Mat{k, h, m}, x) == None{} : Maybe<Bk.Term>}, y: LabelArg<q, x>) -> G:
  match y:
    case LabelArg{l, +j, ex}:
      redex_if(G, Ev.Quan.live(q), Ev.Eval.redex.pick(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}}), l, (%ex : {Ev.Eval.redex(ds, q, Bk.Term.Mat{k, h, m}, _) == None{} : Maybe<Bk.Term>}; r))

def val_app.at(+f: Bk.Term, +ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +q: Bk.Quan, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, +pf: TD.TypedD<ds, Nil{}, f, Bk.Term.All{q, A, B}>, +px: TD.TypedD<ds, Nil{}, x, A>, +vf: {Ev.Eval.vals(ds, f, False{}) == True{} : Bool}, +vx: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})) == True{} : Bool}, r: {Ev.Eval.redex(ds, q, f, x) == None{} : Maybe<Bk.Term>}, e: {VF.Term.form(f) == 2n : Nat}) -> {Ev.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}:
  match f:
    case Bk.Term.Var{+z0}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Var{z0}, x}, False{}) == True{} : Bool}, 0n, 2n, {==}, e, {==})
    case Bk.Term.Ref{+z0}:
      +va = {K.and.i(Ev.Eval.vals(ds, Bk.Term.Ref{z0}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})), {==}, vx) : {Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Ref{z0}, x}, True{}) == True{} : Bool}}
      K.and.i(Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Ref{z0}, x}, True{}), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{z0}, x})), va, call_waits(ds, book, live, Bk.Term.App{q, Bk.Term.Ref{z0}, x}, Ev.Term.inst(B, x), TD.TypedD.app{q, Bk.Term.Ref{z0}, x, A, B, pf, px, {==}, {==}}, va, r))
    case Bk.Term.Ann{+z0, +z1}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Ann{z0, z1}, x}, False{}) == True{} : Bool}, 0n, 2n, {==}, e, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Let{z0, z1, z2}, x}, False{}) == True{} : Bool}, 0n, 2n, {==}, e, {==})
    case Bk.Term.Typ{+z0}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Typ{z0}, x}, False{}) == True{} : Bool}, 1n, 2n, {==}, e, {==})
    case Bk.Term.Min{+z0, +z1}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Min{z0, z1}, x}, False{}) == True{} : Bool}, 0n, 2n, {==}, e, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.All{z0, z1, z2}, x}, False{}) == True{} : Bool}, 1n, 2n, {==}, e, {==})
    case Bk.Term.Lam{+z0, +z1}:
      redex_if({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Lam{z0, z1}, x}, False{}) == True{} : Bool}, Ev.Quan.binds(z0, q, x), Ev.Term.inst(z1, x), binds(ds, book, live, z0, z1, q, x, A, B, px, vx, RG.gen(ds, Nil{}, Bk.Term.Lam{z0, z1}, Bk.Term.All{q, A, B}, pf, Bk.Term.All{q, A, B}, {==})), r)
    case Bk.Term.App{+z0, +z1, +z2}:
      +va = {K.and.i(Ev.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, True{}), Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, x, False{})), K.and.l(Ev.Eval.vals(ds, Bk.Term.App{z0, z1, z2}, True{}), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{z0, z1, z2})), vf), vx) : {Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x}, True{}) == True{} : Bool}}
      K.and.i(Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x}, True{}), Ev.Eval.waits(Ev.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x})), va, call_waits(ds, book, live, Bk.Term.App{q, Bk.Term.App{z0, z1, z2}, x}, Ev.Term.inst(B, x), TD.TypedD.app{q, Bk.Term.App{z0, z1, z2}, x, A, B, pf, px, {==}, {==}}, va, r))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Sig{z0, z1, z2}, x}, False{}) == True{} : Bool}, 1n, 2n, {==}, e, {==})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Tup{z0, z1, z2}, x}, False{}) == True{} : Bool}, 3n, 2n, {==}, e, {==})
    case Bk.Term.Prj{+z0}:
      redex_prj({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Prj{z0}, x}, False{}) == True{} : Bool}, ds, z0, q, x, r, pair(ds, book, live, z0, q, x, A, B, px, vx, RG.gen(ds, Nil{}, Bk.Term.Prj{z0}, Bk.Term.All{q, A, B}, pf, Bk.Term.All{q, A, B}, {==})))
    case Bk.Term.Enu{+z0}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Enu{z0}, x}, False{}) == True{} : Bool}, 1n, 2n, {==}, e, {==})
    case Bk.Term.Lab{+z0}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Lab{z0}, x}, False{}) == True{} : Bool}, 4n, 2n, {==}, e, {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      redex_mat({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Mat{z0, z1, z2}, x}, False{}) == True{} : Bool}, ds, z0, z1, z2, q, x, r, label(ds, book, live, z0, z1, z2, q, x, A, B, px, vx, RG.gen(ds, Nil{}, Bk.Term.Mat{z0, z1, z2}, Bk.Term.All{q, A, B}, pf, Bk.Term.All{q, A, B}, {==})))
    case Bk.Term.Efq{}:
      no_label(ds, book, live, {Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Efq{}, x}, False{}) == True{} : Bool}, q, x, A, B, px, vx, RG.gen(ds, Nil{}, Bk.Term.Efq{}, Bk.Term.All{q, A, B}, pf, Bk.Term.All{q, A, B}, {==}))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Eql{z0, z1, z2}, x}, False{}) == True{} : Bool}, 1n, 2n, {==}, e, {==})
    case Bk.Term.Rfl{}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Rfl{}, x}, False{}) == True{} : Bool}, 5n, 2n, {==}, e, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      VF.apart({Ev.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Rwt{z0, z1, z2}, x}, False{}) == True{} : Bool}, 0n, 2n, {==}, e, {==})

def val_app.of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, +pf: TD.TypedD<ds, Nil{}, f, Bk.Term.All{q, A, B}>, +px: TD.TypedD<ds, Nil{}, x, A>, y: AppEnds<Ev.Eval.vals(ds, f, False{}), q, Ev.Eval.vals(ds, x, False{}), Ev.Eval.redex(ds, q, f, x)>) -> {Ev.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}:
  match y:
    case AppEnds{+vf, +vx, r}:
      val_app.at(f, ds, book, live, q, x, A, B, pf, px, vf, vx, r, VF.is_fun(ds, book, live, f, q, A, B, pf, vf))

# a term that ends is a value
def Vals(-ds: List<&2, Bk.Def>, -t: Bk.Term) -> Type:
  {Ev.Eval.step(ds, t) == None{} : Maybe<Bk.Term>} -> {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}

def val_app(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +A: Bk.Term, +B: Bk.Term, +pf: TD.TypedD<ds, Nil{}, f, Bk.Term.All{q, A, B}>, +px: TD.TypedD<ds, Nil{}, x, A>, ihf: Vals(ds, f), ihx: Vals(ds, x), ends: {Ev.Eval.step(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>}) -> {Ev.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}) == True{} : Bool}:
  val_app.of(ds, book, live, q, f, x, A, B, pf, px, app_ends(Ev.Eval.step(ds, f), Ev.Eval.vals(ds, f, False{}), Ev.Quan.live(q), Ev.Eval.step(ds, x), Ev.Eval.vals(ds, x, False{}), q, f, x, Ev.Eval.redex(ds, q, f, x), {==}, ends, ihf, ihx))

def unlet_ends(-G: Type, b: Bool, -f: Bk.Term, -v: Bk.Term, hb: {b == True{} : Bool}, h: {Ev.Eval.step.unlet(b, f, v) == None{} : Maybe<Bk.Term>}) -> G:
  match b:
    case True{}:
      some_none(G, Ev.Term.inst(f, v), h)
    case False{}:
      K.ff(G, hb)

# a let has a step
def let_ends(-G: Type, lv: Bool, sv: Maybe<Bk.Term>, vv: Bool, +fv: Bool, +q: Bk.Quan, -v: Bk.Term, -f: Bk.Term, el: {Ev.Quan.live(q) == lv : Bool}, ends: {Ev.Eval.step.let(q, v, f, lv, sv, vv, fv) == None{} : Maybe<Bk.Term>}, ih: @e: {sv == None{} : Maybe<Bk.Term>} -> {vv == True{} : Bool}, hf: @x: {Bool.or(Bool.not(Ev.Quan.live(q)), vv) == True{} : Bool} -> {fv == True{} : Bool}) -> G:
  match lv sv vv:
    case False{} _ _:
      unlet_ends(G, fv, f, v, hf((%Equal.sym(Bool, Ev.Quan.live(q), False{}, el) : {Bool.or(Bool.not(_), vv) == True{} : Bool}; {==})), ends)
    case True{} Some{+u} _:
      some_none(G, Bk.Term.Let{q, u, f}, ends)
    case True{} None{} True{}:
      unlet_ends(G, fv, f, v, hf(K.or.t(Bool.not(Ev.Quan.live(q)))), ends)
    case True{} None{} False{}:
      K.ff(G, ih({==}))

def cast_ends(-G: Type, se: Maybe<Bk.Term>, ve: Bool, -e: Bk.Term, -Q: Bk.Term, -f: Bk.Term, ends: {Ev.Eval.step.rwt(e, Q, f, se, ve) == None{} : Maybe<Bk.Term>}, ih: @x: {se == None{} : Maybe<Bk.Term>} -> {ve == True{} : Bool}, hr: @x: {ve == True{} : Bool} -> {e == Bk.Term.Rfl{} : Bk.Term}) -> G:
  match se ve:
    case Some{+u} _:
      some_none(G, Bk.Term.Rwt{u, Q, f}, ends)
    case None{} False{}:
      K.ff(G, ih({==}))
    case None{} True{}:
      some_none(G, f, (%hr({==}) : {Ev.Eval.step.cast(_, f) == None{} : Maybe<Bk.Term>}; ends))

# the tuple's parts are values
def tup_b_ends(sb: Maybe<Bk.Term>, -vb: Bool, -q: Bk.Quan, -a: Bk.Term, h: {Ev.Eval.step.tup_b(q, a, sb) == None{} : Maybe<Bk.Term>}, ih: @x: {sb == None{} : Maybe<Bk.Term>} -> {vb == True{} : Bool}) -> {vb == True{} : Bool}:
  match sb:
    case Some{+u}:
      some_none({vb == True{} : Bool}, Bk.Term.Tup{q, a, u}, h)
    case None{}:
      ih({==})

def tup_ends(lv: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, -vb: Bool, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, ends: {Ev.Eval.step.tup(q, a, b, lv, sa, va, sb) == None{} : Maybe<Bk.Term>}, iha: @x: {sa == None{} : Maybe<Bk.Term>} -> {va == True{} : Bool}, ihb: @x: {sb == None{} : Maybe<Bk.Term>} -> {vb == True{} : Bool}) -> {Bool.and(Bool.or(Bool.not(lv), va), vb) == True{} : Bool}:
  match lv sa va:
    case False{} _ _:
      tup_b_ends(sb, vb, q, a, ends, ihb)
    case True{} Some{+u} _:
      some_none({Bool.and(Bool.or(False{}, va), vb) == True{} : Bool}, Bk.Term.Tup{q, u, b}, ends)
    case True{} None{} True{}:
      tup_b_ends(sb, vb, q, a, ends, ihb)
    case True{} None{} False{}:
      K.ff({False{} == True{} : Bool}, iha({==}))

# a label of a quantity
type Quan<-a: Bk.Term> is Data:
  Quan{q: Bk.Quan, e: {a == Th.Term.quan(q) : Bk.Term}}

def quan_at(b0: Bool, b1: Bool, b2: Bool, +k: List<&2, Word(8n)>, e0: {Sd.Name.is_eq(Ev.Quan.name(Bk.Quan.Q0{}), k) == b0 : Bool}, e1: {Sd.Name.is_eq(Ev.Quan.name(Bk.Quan.Q1{}), k) == b1 : Bool}, e2: {Sd.Name.is_eq(Ev.Quan.name(Bk.Quan.Q2{}), k) == b2 : Bool}, h: {Bool.or(b0, Bool.or(b1, Bool.or(b2, False{}))) == True{} : Bool}) -> Quan<Bk.Term.Lab{k}>:
  match b0 b1 b2:
    case True{} _ _:
      %Pk.name.eq(Ev.Quan.name(Bk.Quan.Q0{}), k, e0) : Quan<Bk.Term.Lab{_}>
      Quan{Bk.Quan.Q0{}, {==}}
    case False{} True{} _:
      %Pk.name.eq(Ev.Quan.name(Bk.Quan.Q1{}), k, e1) : Quan<Bk.Term.Lab{_}>
      Quan{Bk.Quan.Q1{}, {==}}
    case False{} False{} True{}:
      %Pk.name.eq(Ev.Quan.name(Bk.Quan.Q2{}), k, e2) : Quan<Bk.Term.Lab{_}>
      Quan{Bk.Quan.Q2{}, {==}}
    case False{} False{} False{}:
      K.ff(Quan<Bk.Term.Lab{k}>, h)

def quan_of(-a: Bk.Term, y: VF.IsLab<a, Th.Names.quans()>) -> Quan<a>:
  match y:
    case VF.IsLab{+k, h, e}:
      %Equal.sym(Bk.Term, a, Bk.Term.Lab{k}, e) : Quan<_>
      quan_at(Sd.Name.is_eq(Ev.Quan.name(Bk.Quan.Q0{}), k), Sd.Name.is_eq(Ev.Quan.name(Bk.Quan.Q1{}), k), Sd.Name.is_eq(Ev.Quan.name(Bk.Quan.Q2{}), k), k, {==}, {==}, {==}, h)

def meet_some(-G: Type, p: Bk.Quan, q: Bk.Quan, h: {Ev.Eval.meet(Th.Term.quan(p), Th.Term.quan(q)) == None{} : Maybe<Bk.Term>}) -> G:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      some_none(G, Th.Term.quan(Ev.Quan.min(Bk.Quan.Q0{}, Bk.Quan.Q0{})), h)
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      some_none(G, Th.Term.quan(Ev.Quan.min(Bk.Quan.Q0{}, Bk.Quan.Q1{})), h)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      some_none(G, Th.Term.quan(Ev.Quan.min(Bk.Quan.Q0{}, Bk.Quan.Q2{})), h)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      some_none(G, Th.Term.quan(Ev.Quan.min(Bk.Quan.Q1{}, Bk.Quan.Q0{})), h)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      some_none(G, Th.Term.quan(Ev.Quan.min(Bk.Quan.Q1{}, Bk.Quan.Q1{})), h)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      some_none(G, Th.Term.quan(Ev.Quan.min(Bk.Quan.Q1{}, Bk.Quan.Q2{})), h)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      some_none(G, Th.Term.quan(Ev.Quan.min(Bk.Quan.Q2{}, Bk.Quan.Q0{})), h)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      some_none(G, Th.Term.quan(Ev.Quan.min(Bk.Quan.Q2{}, Bk.Quan.Q1{})), h)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      some_none(G, Th.Term.quan(Ev.Quan.min(Bk.Quan.Q2{}, Bk.Quan.Q2{})), h)

def meet_ends(-G: Type, -a: Bk.Term, -b: Bk.Term, h: {Ev.Eval.meet(a, b) == None{} : Maybe<Bk.Term>}, x: Quan<a>, y: Quan<b>) -> G:
  match x y:
    case Quan{+p, ea} Quan{+q, eb}:
      meet_some(G, p, q, (%ea : {Ev.Eval.meet(_, Th.Term.quan(q)) == None{} : Maybe<Bk.Term>}; %eb : {Ev.Eval.meet(a, _) == None{} : Maybe<Bk.Term>}; h))

def min_ends(-G: Type, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool, -a: Bk.Term, -b: Bk.Term, ends: {Ev.Eval.step.min(a, b, sa, va, sb, vb, Ev.Eval.meet(a, b)) == None{} : Maybe<Bk.Term>}, iha: @x: {sa == None{} : Maybe<Bk.Term>} -> {va == True{} : Bool}, ihb: @x: {sb == None{} : Maybe<Bk.Term>} -> {vb == True{} : Bool}, qa: @x: {va == True{} : Bool} -> Quan<a>, qb: @x: {vb == True{} : Bool} -> Quan<b>) -> G:
  match sa va sb vb:
    case Some{+u} _ _ _:
      some_none(G, Bk.Term.Min{u, b}, ends)
    case None{} False{} _ _:
      K.ff(G, iha({==}))
    case None{} True{} Some{+u} _:
      some_none(G, Bk.Term.Min{a, u}, ends)
    case None{} True{} None{} False{}:
      K.ff(G, ihb({==}))
    case None{} True{} None{} True{}:
      meet_ends(G, a, b, ends, qa({==}), qb({==}))

# The induction
# -------------

def val(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>, +t1: Bk.Term, +e1: {t == t1 : Bk.Term}, ends: {Ev.Eval.step(ds, t1) == None{} : Maybe<Bk.Term>}) -> {Ev.Eval.vals(ds, t1, False{}) == True{} : Bool}:
  match p:
    case TD.TypedD.var{+j, +A, +eg, +et, +eT}:
      nil_get({Ev.Eval.vals(ds, t1, False{}) == True{} : Bool}, j, A, eg)
    case TD.TypedD.conv{+U, +q, +c}:
      val(ds, book, live, t, U, q, t1, e1, ends)
    case TD.TypedD.ref{+k, +n, +D, +v, +o, +eg, +ec, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Ref{k}, Equal.trans(Bk.Term, t1, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      call_waits(ds, book, live, Bk.Term.Ref{k}, D, TD.TypedD.ref{k, n, D, v, o, eg, ec, {==}, {==}}, {==}, (%Equal.trans(Bk.Term, t1, t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, t, t1, e1), et) : {Ev.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}; ends))
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Ann{x, T}, Equal.trans(Bk.Term, t1, t, Bk.Term.Ann{x, T}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      some_none({Ev.Eval.vals(ds, Bk.Term.Ann{x, T}, False{}) == True{} : Bool}, x, (%Equal.trans(Bk.Term, t1, t, Bk.Term.Ann{x, T}, Equal.sym(Bk.Term, t, t1, e1), et) : {Ev.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}; ends))
    case TD.TypedD.lett{+q, +v, +V, +f, +pv, +pd, +pf, +et}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Let{q, v, f}, Equal.trans(Bk.Term, t1, t, Bk.Term.Let{q, v, f}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      let_ends({Ev.Eval.vals(ds, Bk.Term.Let{q, v, f}, False{}) == True{} : Bool}, Ev.Quan.live(q), Ev.Eval.step(ds, v), Ev.Eval.vals(ds, v, False{}), Ev.Quan.fits(q, v), q, v, f, {==}, (%Equal.trans(Bk.Term, t1, t, Bk.Term.Let{q, v, f}, Equal.sym(Bk.Term, t, t1, e1), et) : {Ev.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}; ends), (z => val(ds, book, live, v, V, pv, v, {==}, z)), z => fits(ds, book, live, q, v, V, pd, pv, z))
    case TD.TypedD.typ{+g, +pg, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Typ{g}, Equal.trans(Bk.Term, t1, t, Bk.Term.Typ{g}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Min{a, b}, Equal.trans(Bk.Term, t1, t, Bk.Term.Min{a, b}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      min_ends({Ev.Eval.vals(ds, Bk.Term.Min{a, b}, False{}) == True{} : Bool}, Ev.Eval.step(ds, a), Ev.Eval.vals(ds, a, False{}), Ev.Eval.step(ds, b), Ev.Eval.vals(ds, b, False{}), a, b, (%Equal.trans(Bk.Term, t1, t, Bk.Term.Min{a, b}, Equal.sym(Bk.Term, t, t1, e1), et) : {Ev.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}; ends), (z => val(ds, book, live, a, Bk.Term.Enu{Th.Names.quans()}, pa, a, {==}, z)), (z => val(ds, book, live, b, Bk.Term.Enu{Th.Names.quans()}, pb, b, {==}, z)), z => quan_of(a, VF.is_lab(ds, book, live, a, Th.Names.quans(), pa, z)), z => quan_of(b, VF.is_lab(ds, book, live, b, Th.Names.quans(), pb, z)))
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.All{q, A, B}, Equal.trans(Bk.Term, t1, t, Bk.Term.All{q, A, B}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.lam{+q, +r, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Lam{q, f}, Equal.trans(Bk.Term, t1, t, Bk.Term.Lam{q, f}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.App{q, f, x}, Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, f, x}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      val_app(ds, book, live, q, f, x, A, B, pf, px, (z => val(ds, book, live, f, Bk.Term.All{q, A, B}, pf, f, {==}, z)), (z => val(ds, book, live, x, A, px, x, {==}, z)), (%Equal.trans(Bk.Term, t1, t, Bk.Term.App{q, f, x}, Equal.sym(Bk.Term, t, t1, e1), et) : {Ev.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}; ends))
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Sig{q, A, B}, Equal.trans(Bk.Term, t1, t, Bk.Term.Sig{q, A, B}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Tup{q, a, b}, Equal.trans(Bk.Term, t1, t, Bk.Term.Tup{q, a, b}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      tup_ends(Ev.Quan.live(q), Ev.Eval.step(ds, a), Ev.Eval.vals(ds, a, False{}), Ev.Eval.step(ds, b), Ev.Eval.vals(ds, b, False{}), q, a, b, (%Equal.trans(Bk.Term, t1, t, Bk.Term.Tup{q, a, b}, Equal.sym(Bk.Term, t, t1, e1), et) : {Ev.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}; ends), (z => val(ds, book, live, a, A, pa, a, {==}, z)), (z => val(ds, book, live, b, Ev.Term.inst(B, a), pb, b, {==}, z)))
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +Q, +el, +ph, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Prj{h}, Equal.trans(Bk.Term, t1, t, Bk.Term.Prj{h}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.enu{+ks, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Enu{ks}, Equal.trans(Bk.Term, t1, t, Bk.Term.Enu{ks}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Lab{k}, Equal.trans(Bk.Term, t1, t, Bk.Term.Lab{k}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +Q, +el, +ek, +ph, +pm, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Mat{k, h, m}, Equal.trans(Bk.Term, t1, t, Bk.Term.Mat{k, h, m}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.efq{+q, +Q, +el, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Efq{}, Equal.trans(Bk.Term, t1, t, Bk.Term.Efq{}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Eql{a, b, A}, Equal.trans(Bk.Term, t1, t, Bk.Term.Eql{a, b, A}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Rfl{}, Equal.trans(Bk.Term, t1, t, Bk.Term.Rfl{}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      {==}
    case TD.TypedD.rwt{+e, +Q, +f, +a, +b, +A, +pe, +pQ, +pt, +pf, +et}:
      %Equal.sym(Bk.Term, t1, Bk.Term.Rwt{e, Q, f}, Equal.trans(Bk.Term, t1, t, Bk.Term.Rwt{e, Q, f}, Equal.sym(Bk.Term, t, t1, e1), et)) : {Ev.Eval.vals(ds, _, False{}) == True{} : Bool}
      cast_ends({Ev.Eval.vals(ds, Bk.Term.Rwt{e, Q, f}, False{}) == True{} : Bool}, Ev.Eval.step(ds, e), Ev.Eval.vals(ds, e, False{}), e, Q, f, (%Equal.trans(Bk.Term, t1, t, Bk.Term.Rwt{e, Q, f}, Equal.sym(Bk.Term, t, t1, e1), et) : {Ev.Eval.step(ds, _) == None{} : Maybe<Bk.Term>}; ends), (z => val(ds, book, live, e, Bk.Term.Eql{a, b, A}, pe, e, {==}, z)), z => VF.is_rfl(ds, book, live, e, a, b, A, pe, z))

# (Lean: progress)
def value() -> Cl.Claim.value():
  ds => book => live => t => T0 => typed => ends => val(ds, book, live, t, T0, typed, t, {==}, ends)
