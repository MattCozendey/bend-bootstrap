import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ../check.bend as Ch
import ../live.bend as L
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./array.bend as Ar
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./spine.bend as Sp
import ./eval_runs.bend as R
import ./eval_num.bend as Nu
import ./eval_store.bend as Es
import ./eval_run.bend as Ru
import ./eval_at.bend as Eva

# The laws of the evaluator
# =========================

# Weak heads
# ----------

def weak(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), ba: Sl.Base<c>, +t: U32, +T: Bk.Term, pt: St.Is(c, w, t, T), tt: Sl.Tight(T)
) -> St.Ran<c, w, m, E.Weak.of(St.st(m), t), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), T, R>>:
  Ru.run(S.Steps.of(t), c, w, m, hc, ba, T, E.Want.of(St.st(m), t), Eva.want(c, w, m, ok, t, T, pt, tt))

# Defs
# ----

# x is 0, or the type of the def k
type TypeOf<-c: St.Ctx, -w: Mg.Rows, -k: Mg.Name, -x: U32> is Data:
  TypeOf.none{e: {x == 0 : U32}}
  TypeOf.some{
    T: Bk.Term, v: Bk.Term, o: Bool, g: {Ev.Book.get(St.Ctx.ds(c), k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>},
    p: St.Is(c, w, x, T), h: Kt.Yes(St.Closed(T))}

type Typing<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: Mg.Name, -r: E.Got> is Data:
  Typing{m2: St.M, x: U32, f: U32, e: {r == E.Got{St.st(m2), x, f} : E.Got}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, p: TypeOf<c, w, k, x>}

def type_of(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: U32, -r: E.Got, cu: Kt.No(Mg.Names.cut(St.Ctx.N(c), k)), v: Es.Viewed<c, w, m, k, False{}, r>) -> Typing<c, w, m, Mg.Names.get(St.Ctx.N(c), k), r>:
  match v:
    case Es.Viewed{x, d, m2, o, e, _, ok, la}:
      match d:
        case St.DefOk.none{ex}:
          Typing{m2, 0, Es.Rule(x), (%ex : {r == E.Got{St.st(m2), Es.Part(False{}, o, _), Es.Rule(x)} : E.Got}; e), ok, la, TypeOf.none{{==}}}
        case St.DefOk.out{kc, _, _}:
          St.cut_open(Typing<c, w, m, Mg.Names.get(St.Ctx.N(c), k), r>, Mg.Names.cut(St.Ctx.N(c), k), kc, cu)
        case St.DefOk.shut{_, i, t, b, f, ex, _, T, v, _, _, _, _, gb, _, pt, ct, _, _}:
          Typing{m2, t, Es.Rule(x), (%ex : {r == E.Got{St.st(m2), Es.Part(False{}, o, _), Es.Rule(x)} : E.Got}; e), ok, la, TypeOf.some{T, v, True{}, gb, pt, ct}}
        case St.DefOk.some{i, t, b, f, ex, _, T, v, o2, _, _, _, _, gb, _, pt, _, ct, _, _, _, _, _}:
          Typing{m2, t, Es.Rule(x), (%ex : {r == E.Got{St.st(m2), Es.Part(False{}, o, _), Es.Rule(x)} : E.Got}; e), ok, la, TypeOf.some{T, v, o2, gb, pt, ct}}
