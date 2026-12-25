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

# Values in terms
# ===============
#
# A term that is evaluated needs no index (Sl.Tight): its variables are free ones.

type Both<-A: Data, -B: Data> is Data:
  Both{l: A, r: B}

# a def is checked, not read
def Checks(-c: St.Ctx) -> Data:
  {St.Ctx.checks(c) == True{} : Bool}

# Values in place of indexes
# --------------------------

# the numbers e stand for the terms es, none of which needs an index
def Env(-c: St.Ctx, -w: Mg.Rows, e: List<&2, U32>, es: List<&2, Bk.Term>) -> Data:
  match e es:
    case Nil{} Nil{}:
      Unit
    case Con{t, rest} Con{+T, more}:
      Both<Both<St.Is(c, w, t, T), Sl.Tight(T)>, Env(c, w, rest, more)>
    case _ _:
      Empty

def env_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, e: List<&2, U32>, es: List<&2, Bk.Term>, p: Env(c, w, e, es)) -> Env(c, w2, e, es):
  {==}

# t has no index that e has not
def Covers(-T: Bk.Term, -es: List<&2, Bk.Term>) -> Data:
  {Nat.is_le(Mg.Term.loose(T), List.length(&2, Bk.Term, es)) == True{} : Bool}

def inst(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Checks(c), +t: U32, +e: List<&2, U32>, +T: Bk.Term, +es: List<&2, Bk.Term>,
  pt: St.Is(c, w, t, T), pe: Env(c, w, e, es), cv: Covers(T, es)
) -> St.Ran<c, w, m, E.Inst.of(St.st(m), t, e), R => Sl.Tight(R), R => {R == Ev.Term.subst(T, es, 0n) : Bk.Term}>:
  {==}

# the level top is out of R, when T has none above it and v is its variable
type Out<-v: U32, -top: U32, -T: Bk.Term, -R: Bk.Term> is Data:
  Out.other{e: {U32.is_eq(v, S.Ref.free(top)) == False{} : Bool}}
  Out.more{e: {Mg.Term.below(T, 1n+U32.to_nat(top)) == False{} : Bool}}
  Out.yes{e: {Mg.Term.below(R, U32.to_nat(top)) == True{} : Bool}}

type Picked<-T: Bk.Term, -v: U32, -V: Bk.Term, -top: U32, -R: Bk.Term> is Data:
  Picked{
    e: {Ev.Term.inst(R, V) == T : Bk.Term},
    b: Out<v, top, T, R>}

# the index 0 in place of the variable v, which stands for V. When v is the free variable of the level top, that
# variable is no longer there
def pick(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Checks(c), +t: U32, +v: U32, +top: U32, +T: Bk.Term, +V: Bk.Term,
  pt: St.Is(c, w, t, T), tt: Sl.Tight(T), pv: St.Is(c, w, v, V), tv: Sl.Tight(V)
) -> St.Ran<c, w, m, E.Pick.of(St.st(m), t, v, top), R => {Nat.is_le(Mg.Term.loose(R), 1n) == True{} : Bool}, R => Picked<T, v, V, top, R>>:
  {==}
