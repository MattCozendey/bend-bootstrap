import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ../live.bend as Lv
import ../claims.bend as Cl
import ./par.bend as P
import ./meta_par.bend as MP
import ./meta_fits.bend as MF
import ./typed_data.bend as TD
import ./typed_open.bend as TO
import ./free_typed.bend as FT
import ./run_type_conv.bend as RC
import ./run_type_fits.bend as RF
import ./run_type_gen.bend as RG
import ./run_type.bend as RT
import ./run_reduces.bend as RR
import ./run_value_form.bend as VF

# Data values, and what a function needs of its argument
# ======================================================
#
# A closed value at a type of the kind Type 2 is Data (Lean: canon_data), so a λ and a λ-match
# take each typed argument (Lean: fire_ok).

# Types of the kind of Data
# -------------------------

def keep_run(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -t: Bk.Term, -u: Bk.Term, r: MF.Run<ds, t, u>, +t1: Bk.Term, +et: {t == t1 : Bk.Term}, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, t1, T>) -> TD.TypedD<ds, Nil{}, u, T>:
  match r:
    case MF.Run.refl{e}:
      %e : TD.TypedD<ds, Nil{}, _, T>
      %Equal.sym(Bk.Term, t, t1, et) : TD.TypedD<ds, Nil{}, _, T>
      p
    case MF.Run.step{+m, s, rest}:
      keep_run(ds, book, m, u, rest, m, {==}, T, RT.keep(ds, book, Nil{}, t1, T, p, T, {==}, m, (%et : MP.Step<ds, _, m>; s)))

# T converts to a typed type of the kind 1n+k
type OfKind<-ds: List<&2, Bk.Def>, -T: Bk.Term, -K: Bk.Term, -k: Nat> is Data:
  OfKind{Y: Bk.Term, c: TD.ConvD<ds, T, Y>, p: TD.TypedD<ds, Nil{}, Y, K>, e: {RC.kind(Y) == 1n+k : Nat}}

# (Lean: conv_typed)
def kind_of(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +T: Bk.Term, +K: Bk.Term, -k: Nat, p: TD.TypedD<ds, Nil{}, T, K>, +X: Bk.Term, eX: {RC.kind(X) == 1n+k : Nat}, c: TD.ConvD<ds, T, X>) -> OfKind<ds, T, K, k>:
  match c:
    case TD.ConvD{+m, +pa, +pb}:
      OfKind{m, TD.ConvD{m, pa, MF.Run.refl{{==}}}, keep_run(ds, book, T, m, pa, T, {==}, K, p), RC.run_kind(ds, X, m, k, pb, X, {==}, eX)}

# Type does not convert to the kind of Data
def one_two(+ds: List<&2, Bk.Def>, -G: Type, s: RC.SameTyp<ds, Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q2{})>) -> G:
  match s:
    case RC.SameTyp{cg}:
      Empty.absurd(G, MF.low_absurd(ds, Bk.Quan.Q1{}, {==}, TD.ConvD.th(ds, Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q2{}), cg)))

def one_two.gen(+ds: List<&2, Bk.Def>, -G: Type, -U: Bk.Term, e: {U == Th.Term.T1() : Bk.Term}, fit: TD.FitsD<ds, U, Th.Term.T2()>) -> G:
  one_two(ds, G, RC.same_typ(ds, Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q2{}), RF.fits_two(ds, Th.Term.T1(), Th.Term.T2(), (%e : TD.FitsD<ds, _, Th.Term.T2()>; fit), Th.Term.T2(), {==}, TD.ConvD.refl(ds, Th.Term.T2()))))

def no_low.typ(+ds: List<&2, Bk.Def>, -G: Type, -g: Bk.Term, y: RG.Typed<ds, Nil{}, Bk.Term.Typ{g}, Th.Term.T2()>) -> G:
  match y:
    case RG.Typed{+U, h, fit}:
      one_two.gen(ds, G, U, h, fit)

def no_low.all(+ds: List<&2, Bk.Def>, -G: Type, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, y: RG.Typed<ds, Nil{}, Bk.Term.All{q, A, B}, Th.Term.T2()>) -> G:
  match y:
    case RG.Typed{+U, h, fit}:
      one_two.gen(ds, G, U, h, fit)

# a type of the kind of Data is no kind and no function type
def no_low(+Y: Bk.Term, +ds: List<&2, Bk.Def>, -G: Type, +k: Nat, e: {RC.kind(Y) == 1n+k : Nat}, lo: {Nat.is_le(k, 1n) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, Y, Th.Term.T2()>) -> G:
  match Y:
    case Bk.Term.Var{+z0}:
      RC.no_succ(G, k, e)
    case Bk.Term.Ref{+z0}:
      RC.no_succ(G, k, e)
    case Bk.Term.Ann{+z0, +z1}:
      RC.no_succ(G, k, e)
    case Bk.Term.Let{+z0, +z1, +z2}:
      RC.no_succ(G, k, e)
    case Bk.Term.Typ{+z0}:
      no_low.typ(ds, G, z0, RG.gen(ds, Nil{}, Bk.Term.Typ{z0}, Th.Term.T2(), p, Th.Term.T2(), {==}))
    case Bk.Term.Min{+z0, +z1}:
      RC.no_succ(G, k, e)
    case Bk.Term.All{+z0, +z1, +z2}:
      no_low.all(ds, G, z0, z1, z2, RG.gen(ds, Nil{}, Bk.Term.All{z0, z1, z2}, Th.Term.T2(), p, Th.Term.T2(), {==}))
    case Bk.Term.Lam{+z0, +z1}:
      RC.no_succ(G, k, e)
    case Bk.Term.App{+z0, +z1, +z2}:
      RC.no_succ(G, k, e)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ft(G, Equal.trans(Bool, True{}, Nat.is_le(k, 1n), False{}, Equal.sym(Bool, Nat.is_le(k, 1n), True{}, lo), (%RC.succ_inj(2n, k, e) : {Nat.is_le(_, 1n) == False{} : Bool}; {==})))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      RC.no_succ(G, k, e)
    case Bk.Term.Prj{+z0}:
      RC.no_succ(G, k, e)
    case Bk.Term.Enu{+z0}:
      K.ft(G, Equal.trans(Bool, True{}, Nat.is_le(k, 1n), False{}, Equal.sym(Bool, Nat.is_le(k, 1n), True{}, lo), (%RC.succ_inj(3n, k, e) : {Nat.is_le(_, 1n) == False{} : Bool}; {==})))
    case Bk.Term.Lab{+z0}:
      RC.no_succ(G, k, e)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      RC.no_succ(G, k, e)
    case Bk.Term.Efq{}:
      RC.no_succ(G, k, e)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ft(G, Equal.trans(Bool, True{}, Nat.is_le(k, 1n), False{}, Equal.sym(Bool, Nat.is_le(k, 1n), True{}, lo), (%RC.succ_inj(4n, k, e) : {Nat.is_le(_, 1n) == False{} : Bool}; {==})))
    case Bk.Term.Rfl{}:
      RC.no_succ(G, k, e)
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      RC.no_succ(G, k, e)

def low_form.kind(+ds: List<&2, Bk.Def>, -G: Type, -T: Bk.Term, +k: Nat, lo: {Nat.is_le(k, 1n) == True{} : Bool}, x: OfKind<ds, T, Th.Term.T2(), k>) -> G:
  match x:
    case OfKind{+Y, c, p, e}:
      no_low(Y, ds, G, k, e, lo, p)

def low_form.at(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -G: Type, +T: Bk.Term, +k: Nat, lo: {Nat.is_le(k, 1n) == True{} : Bool}, pT: TD.TypedD<ds, Nil{}, T, Th.Term.T2()>, x: RF.Kinded<ds, T, k>) -> G:
  match x:
    case RF.Kinded{+Y, c, e}:
      low_form.kind(ds, G, T, k, lo, kind_of(ds, book, T, Th.Term.T2(), k, pT, Y, e, c))

# no kind, no type and no function has a type of the kind of Data
def low_form(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), -G: Type, +T: Bk.Term, +n: Nat, lo: {Nat.is_le(n, 1n) == True{} : Bool}, pT: TD.TypedD<ds, Nil{}, T, Th.Term.T2()>, x: VF.Form<ds, T, 1n+n>) -> G:
  match x:
    case VF.Form{+U, +k, fit, +e, en}:
      low_form.at(ds, book, G, T, k, (%RC.succ_inj(n, k, en) : {Nat.is_le(_, 1n) == True{} : Bool}; lo), pT, RF.fits_kind(ds, U, T, fit, U, {==}, U, k, TD.ConvD.refl(ds, U), e))

# Pairs
# -----

# the types of the parts of a pair at a type of the kind of Data
type Two<-ds: List<&2, Bk.Def>, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term> is Data:
  Two{A: Bk.Term, B: Bk.Term, pA: TD.TypedD<ds, Nil{}, A, Th.Term.kindof(q, Th.Term.T2())>, pB: TD.TypedD<ds, Nil{}, B, Th.Term.T2()>, pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, B>}

def kindof_two(-ds: List<&2, Bk.Def>, q: Bk.Quan, -A: Bk.Term, +g: Bk.Term, c: TD.ConvD<ds, Bk.Term.Typ{g}, Th.Term.T2()>, p: TD.TypedD<ds, Nil{}, A, Th.Term.kindof(q, Bk.Term.Typ{g})>) -> TD.TypedD<ds, Nil{}, A, Th.Term.kindof(q, Th.Term.T2())>:
  match q:
    case Bk.Quan.Q0{}:
      p
    case Bk.Quan.Q1{}:
      TD.TypedD.conv{Bk.Term.Typ{g}, p, TD.FitsD.conv{c}}
    case Bk.Quan.Q2{}:
      p

def two.sig(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +A: Bk.Term, +B: Bk.Term, +pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, -q1: Bk.Quan, +A1: Bk.Term, +B1: Bk.Term, s: RC.SameSig<ds, q, A, B, q1, A1, B1>, +g: Bk.Term, pA: TD.TypedD<ds, Nil{}, A1, Th.Term.kindof(q1, Bk.Term.Typ{g})>, pB: TD.TypedD<ds, Con{A1, Nil{}}, B1, Bk.Term.Typ{Th.Term.up(g)}>, +c: TD.ConvD<ds, Bk.Term.Typ{g}, Th.Term.T2()>) -> Two<ds, q, a, b>:
  match s:
    case RC.SameSig{e, +cA, cB}:
      Two{A1, Ev.Term.inst(B1, a), kindof_two(ds, q, A1, g, c, (%Equal.sym(Bk.Quan, q, q1, e) : TD.TypedD<ds, Nil{}, A1, Th.Term.kindof(_, Bk.Term.Typ{g})>; pA)), TD.TypedD.conv{Bk.Term.Typ{g}, (%FT.unup(g, a) : TD.TypedD<ds, Nil{}, Ev.Term.inst(B1, a), Bk.Term.Typ{_}>; TO.typed_inst(ds, Nil{}, A1, a, B1, Bk.Term.Typ{Th.Term.up(g)}, pB, TD.TypedD.conv{A, pa, TD.FitsD.conv{cA}})), TD.FitsD.conv{c}}, TD.TypedD.conv{A, pa, TD.FitsD.conv{cA}}, TD.TypedD.conv{Ev.Term.inst(B, a), pb, TD.FitsD.conv{TD.ConvD.subst(ds, B, B1, cB, Con{a, Nil{}}, 0n)}}}

def two.gen(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +A: Bk.Term, +B: Bk.Term, pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, +q1: Bk.Quan, +A1: Bk.Term, +B1: Bk.Term, c: TD.ConvD<ds, Bk.Term.Sig{q, A, B}, Bk.Term.Sig{q1, A1, B1}>, y: RG.Typed<ds, Nil{}, Bk.Term.Sig{q1, A1, B1}, Th.Term.T2()>) -> Two<ds, q, a, b>:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenSig{+g, pA, pB, eU}:
          two.sig(ds, q, a, b, A, B, pa, pb, q1, A1, B1, RC.same_sig(ds, q, A, B, q1, A1, B1, c), g, pA, pB, RF.fits_two(ds, Bk.Term.Typ{g}, Th.Term.T2(), (%eU : TD.FitsD<ds, _, Th.Term.T2()>; fit), Th.Term.T2(), {==}, TD.ConvD.refl(ds, Th.Term.T2())))

def two.kind(+Y: Bk.Term, +ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +A: Bk.Term, +B: Bk.Term, pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, e: {RC.kind(Y) == 3n : Nat}, c: TD.ConvD<ds, Bk.Term.Sig{q, A, B}, Y>, p: TD.TypedD<ds, Nil{}, Y, Th.Term.T2()>) -> Two<ds, q, a, b>:
  match Y:
    case Bk.Term.Var{+z0}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Ref{+z0}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Ann{+z0, +z1}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Let{+z0, +z1, +z2}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Typ{+z0}:
      VF.apart(Two<ds, q, a, b>, 1n, 3n, {==}, e, {==})
    case Bk.Term.Min{+z0, +z1}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.All{+z0, +z1, +z2}:
      VF.apart(Two<ds, q, a, b>, 2n, 3n, {==}, e, {==})
    case Bk.Term.Lam{+z0, +z1}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.App{+z0, +z1, +z2}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Sig{+z0, +z1, +z2}:
      two.gen(ds, q, a, b, A, B, pa, pb, z0, z1, z2, c, RG.gen(ds, Nil{}, Bk.Term.Sig{z0, z1, z2}, Th.Term.T2(), p, Th.Term.T2(), {==}))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Prj{+z0}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Enu{+z0}:
      VF.apart(Two<ds, q, a, b>, 4n, 3n, {==}, e, {==})
    case Bk.Term.Lab{+z0}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Efq{}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      VF.apart(Two<ds, q, a, b>, 5n, 3n, {==}, e, {==})
    case Bk.Term.Rfl{}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      VF.apart(Two<ds, q, a, b>, 0n, 3n, {==}, e, {==})

def two.of(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, -b: Bk.Term, +A: Bk.Term, +B: Bk.Term, pa: TD.TypedD<ds, Nil{}, a, A>, pb: TD.TypedD<ds, Nil{}, b, Ev.Term.inst(B, a)>, +T: Bk.Term, c: TD.ConvD<ds, T, Bk.Term.Sig{q, A, B}>, x: OfKind<ds, T, Th.Term.T2(), 2n>) -> Two<ds, q, a, b>:
  match x:
    case OfKind{+Y, +c2, p, e}:
      two.kind(Y, ds, q, a, b, A, B, pa, pb, e, RC.conv(ds, Bk.Term.Sig{q, A, B}, T, Y, TD.ConvD.sym(ds, T, Bk.Term.Sig{q, A, B}, c), c2), p)

def two(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +T: Bk.Term, pT: TD.TypedD<ds, Nil{}, T, Th.Term.T2()>, y: RG.Typed<ds, Nil{}, Bk.Term.Tup{q, a, b}, T>) -> Two<ds, q, a, b>:
  match y:
    case RG.Typed{+U, h, fit}:
      match h:
        case RG.GenTup{+A, +B, pa, pb, +eU}:
          +c = RF.fits_same(ds, U, T, fit, Bk.Term.Sig{q, A, B}, eU, Bk.Term.Sig{q, A, B}, 2n, TD.ConvD.refl(ds, Bk.Term.Sig{q, A, B}), {==}, {==})
          two.of(ds, q, a, b, A, B, pa, pb, T, c, kind_of(ds, book, T, Th.Term.T2(), 2n, pT, Bk.Term.Sig{q, A, B}, {==}, c))

# Data values
# -----------

# a part of the quantity q that is not dead
def live_part(q: Bk.Quan, -v: Bool, -d: Bool, h: {Bool.or(Bool.not(Ev.Quan.live(q)), v) == True{} : Bool}, f: @l: {Ev.Quan.live(q) == True{} : Bool} -> @x: {v == True{} : Bool} -> {d == True{} : Bool}) -> {Bool.or(Bool.not(Ev.Quan.live(q)), d) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      f({==}, h)
    case Bk.Quan.Q2{}:
      f({==}, h)

def kindof_live(q: Bk.Quan, -ds: List<&2, Bk.Def>, -A: Bk.Term, l: {Ev.Quan.live(q) == True{} : Bool}, p: TD.TypedD<ds, Nil{}, A, Th.Term.kindof(q, Th.Term.T2())>) -> TD.TypedD<ds, Nil{}, A, Th.Term.T2()>:
  match q:
    case Bk.Quan.Q0{}:
      K.ff(TD.TypedD<ds, Nil{}, A, Th.Term.T2()>, l)
    case Bk.Quan.Q1{}:
      p
    case Bk.Quan.Q2{}:
      p

def data_tup(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, va: {Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Eval.vals(ds, a, False{})) == True{} : Bool}, y: Two<ds, q, a, b>, ra: @+A: Bk.Term -> @p: TD.TypedD<ds, Nil{}, a, A> -> @pA: TD.TypedD<ds, Nil{}, A, Th.Term.T2()> -> @v: {Ev.Eval.vals(ds, a, False{}) == True{} : Bool} -> {Ev.Term.is_data(a) == True{} : Bool}, rb: @+B: Bk.Term -> @p: TD.TypedD<ds, Nil{}, b, B> -> @pB: TD.TypedD<ds, Nil{}, B, Th.Term.T2()> -> {Ev.Term.is_data(b) == True{} : Bool}) -> {Ev.Term.is_data(Bk.Term.Tup{q, a, b}) == True{} : Bool}:
  match y:
    case Two{+A, +B, pA, pB, pa, pb}:
      K.and.i(Bool.or(Bool.not(Ev.Quan.live(q)), Ev.Term.is_data(a)), Ev.Term.is_data(b), live_part(q, Ev.Eval.vals(ds, a, False{}), Ev.Term.is_data(a), va, l => x => ra(A, pa, kindof_live(q, ds, A, l, pA), x)), rb(B, pb, pB))

# (Lean: canon_data)
def data(+ds: List<&2, Bk.Def>, +book: Cl.Defs.Typed(ds, ds), +live: {Cl.Book.is_live(ds) == True{} : Bool}, +t: Bk.Term, +T: Bk.Term, p: TD.TypedD<ds, Nil{}, t, T>, pT: TD.TypedD<ds, Nil{}, T, Th.Term.T2()>, +v: {Ev.Eval.vals(ds, t, False{}) == True{} : Bool}) -> {Ev.Term.is_data(t) == True{} : Bool}:
  match t:
    case Bk.Term.Var{+z0}:
      v
    case Bk.Term.Ref{+z0}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 1n, {==}, pT, VF.form(ds, book, live, Bk.Term.Ref{z0}, T, p, v))
    case Bk.Term.Ann{+z0, +z1}:
      v
    case Bk.Term.Let{+z0, +z1, +z2}:
      v
    case Bk.Term.Typ{+z0}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 0n, {==}, pT, VF.form(ds, book, live, Bk.Term.Typ{z0}, T, p, v))
    case Bk.Term.Min{+z0, +z1}:
      v
    case Bk.Term.All{+z0, +z1, +z2}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 0n, {==}, pT, VF.form(ds, book, live, Bk.Term.All{z0, z1, z2}, T, p, v))
    case Bk.Term.Lam{+z0, +z1}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 1n, {==}, pT, VF.form(ds, book, live, Bk.Term.Lam{z0, z1}, T, p, v))
    case Bk.Term.App{+z0, +z1, +z2}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 1n, {==}, pT, VF.form(ds, book, live, Bk.Term.App{z0, z1, z2}, T, p, v))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 0n, {==}, pT, VF.form(ds, book, live, Bk.Term.Sig{z0, z1, z2}, T, p, v))
    case Bk.Term.Tup{+z0, +z1, +z2}:
      data_tup(ds, z0, z1, z2, K.and.l(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z1, False{})), Ev.Eval.vals(ds, z2, False{}), v), two(ds, book, z0, z1, z2, T, pT, RG.gen(ds, Nil{}, Bk.Term.Tup{z0, z1, z2}, T, p, T, {==})), A => pa => pA => va => data(ds, book, live, z1, A, pa, pA, va), A2 => pb => pB => data(ds, book, live, z2, A2, pb, pB, K.and.r(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Eval.vals(ds, z1, False{})), Ev.Eval.vals(ds, z2, False{}), v)))
    case Bk.Term.Prj{+z0}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 1n, {==}, pT, VF.form(ds, book, live, Bk.Term.Prj{z0}, T, p, v))
    case Bk.Term.Enu{+z0}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 0n, {==}, pT, VF.form(ds, book, live, Bk.Term.Enu{z0}, T, p, v))
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 1n, {==}, pT, VF.form(ds, book, live, Bk.Term.Mat{z0, z1, z2}, T, p, v))
    case Bk.Term.Efq{}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 1n, {==}, pT, VF.form(ds, book, live, Bk.Term.Efq{}, T, p, v))
    case Bk.Term.Eql{+z0, +z1, +z2}:
      low_form(ds, book, {False{} == True{} : Bool}, T, 0n, {==}, pT, VF.form(ds, book, live, Bk.Term.Eql{z0, z1, z2}, T, p, v))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      v
