import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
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

# The laws of the evaluator
# =========================

# Weak heads
# ----------

def weak(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Su.Checks(c), ba: Sl.Base<c>, +t: U32, +T: Bk.Term, pt: St.Is(c, w, t, T), tt: Sl.Tight(T)
) -> St.Ran<c, w, m, E.Weak.of(St.st(m), t), R => Sl.Tight(R), R => MF.Run<St.Ctx.ds(c), T, R>>:
  {==}

# Defs
# ----

# x is 0, or the type of the def k
type TypeOf<-c: St.Ctx, -w: Mg.Rows, -k: Mg.Name, -x: U32> is Data:
  TypeOf.none{e: {x == 0 : U32}}
  TypeOf.some{
    T: Bk.Term, v: Bk.Term, o: Bool, g: {Ev.Book.get(St.Ctx.ds(c), k) == Some{Bk.Def{k, T, v, o}} : Maybe<Bk.Def>},
    p: St.Is(c, w, x, T), h: {St.Closed(T) == True{} : Bool}}

type Typing<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: Mg.Name, -r: E.Got> is Data:
  Typing{m2: St.M, x: U32, f: U32, e: {r == E.Got{St.st(m2), x, f} : E.Got}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, p: TypeOf<c, w, k, x>}

def def_type(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: U32, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}
) -> Typing<c, w, m, Mg.Names.get(St.Ctx.N(c), k), E.Def.type(St.st(m), k)>:
  {==}

# Calls
# -----

# the numbers xs stand for the arguments ys
type Args.Is<-c: St.Ctx, -w: Mg.Rows, -xs: E.Args, -ys: List<&2, Call>> is Data:
  Args.Is.nil{e: {xs == E.Args.nil{} : E.Args}, h: {ys == Nil{} : List<&2, Call>}}
  Args.Is.arg{
    q: U32, x: U32, rest: E.Args, X: Bk.Term, more: List<&2, Call>, e: {xs == E.Args.arg{q, x, rest} : E.Args},
    px: St.Is(c, w, x, X), tx: Sl.Tight(X), hq: {S.Mask.keep(q) == q : U32}, p: Args.Is<c, w, rest, more>, h: {ys == Con{Call{Mg.Quan.of(q), X}, more} : List<&2, Call>}}

type Call is Data:
  Call{q: Bk.Quan, x: Bk.Term}

# the calls of T on ys, the first one inside
def Calls(ys: List<&2, Call>, T: Bk.Term) -> Bk.Term:
  match ys:
    case Nil{}:
      T
    case Con{Call{q, x}, rest}:
      Calls(rest, Bk.Term.App{q, T, x})
