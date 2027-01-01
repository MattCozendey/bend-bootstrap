import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval_store.bend as Es
import ./eval_run.bend as Ru
import ../../../Shared/proofs/bools.bend as Bo

# The laws of the evaluator
# =========================

# Weak heads
# ----------

def weak(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), ba: Sl.Base<c>, +t: U32, +T: Bk.Term, pt: St.Is(c, w, t, T), tt: Sl.Tight(T)
) -> St.Ran<c, w, m, E.Weak.of(St.st(m), t), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), T, R>>:
  Ru.weak(c, w, m, ok, hc, ba, t, T, pt, tt)

# Defs
# ----

# x is 0, or the type of the def k
type TypeOf<-c: St.Ctx, -w: Mg.Rows, -k: Mg.Name, -x: U32> is Data:
  TypeOf.none{e: {x == 0 : U32}}
  TypeOf.some{
    T: Bk.Term, v: Bk.Term, o: Bool, g: {Ev.Book.get(St.Ctx.ds(c), k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>},
    p: St.Is(c, w, x, T), h: Bo.True(St.Closed(T))}

type Typing<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: Mg.Name, -r: E.Got> is Data:
  Typing{m2: St.M, x: U32, f: U32, e: {r == E.Got{St.st(m2), x, f} : E.Got}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, p: TypeOf<c, w, k, x>}

def type_of(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: U32, -r: E.Got, cu: Bo.False(Mg.Names.cut(St.Ctx.N(c), k)), v: Es.Viewed<c, w, m, k, False{}, r>) -> Typing<c, w, m, Mg.Names.get(St.Ctx.N(c), k), r>:
  match v:
    case Es.Viewed{x, d, m2, o, e, so, ok, la}:
      match d:
        case St.DefOk.none{ex}:
          Typing{m2, 0, Es.Rule(x), (%Equal.cong(S.Def, U32, y => Es.Part(False{}, o, y), x, S.Def{0, 0, 0, 0}, ex) : {r == E.Got{St.st(m2), _, Es.Rule(x)} : E.Got}; e), ok, la, TypeOf.none{{==}}}
        case St.DefOk.out{kc, _, _}:
          St.cut_open(Typing<c, w, m, Mg.Names.get(St.Ctx.N(c), k), r>, Mg.Names.cut(St.Ctx.N(c), k), kc, cu)
        case St.DefOk.shut{sh, i, t, b, f, ex, j, T, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
          Typing{m2, t, Es.Rule(x), (%Equal.cong(S.Def, U32, y => Es.Part(False{}, o, y), x, S.Def{i, t, b, f}, ex) : {r == E.Got{St.st(m2), _, Es.Rule(x)} : E.Got}; e), ok, la, TypeOf.some{T, v, True{}, gb, pt, ct}}
        case St.DefOk.some{i, t, b, f, ex, j, T, v, o2, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
          Typing{m2, t, Es.Rule(x), (%Equal.cong(S.Def, U32, y => Es.Part(False{}, o, y), x, S.Def{i, t, b, f}, ex) : {r == E.Got{St.st(m2), _, Es.Rule(x)} : E.Got}; e), ok, la, TypeOf.some{T, v, o2, gb, pt, ct}}

def def_type(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: U32, hk: Bo.True(Mg.Names.has(St.Ctx.N(c), k)), cu: Bo.False(Mg.Names.cut(St.Ctx.N(c), k))
) -> Typing<c, w, m, Mg.Names.get(St.Ctx.N(c), k), E.Def.type(St.st(m), k)>:
  %Es.ask_type(St.st(m), k) : Typing<c, w, m, Mg.Names.get(St.Ctx.N(c), k), _>
  type_of(c, w, m, k, Es.Def.ask(St.st(m), k, 0, False{}), cu, Es.viewed(c, w, m, ok, k, 0, False{}, hk))
