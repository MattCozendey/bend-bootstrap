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
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Theory/proofs/subst.bend as TS
import ./subst_terms.bend as Tm
import ./subst_parts.bend as Pa
import ./subst_peek.bend as Pe
import ./subst_join.bend as Jo
import ./subst_map.bend as Mp
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo

# Values in terms
# ===============
#
# A term that is evaluated needs no index (Sl.Tight): its variables are free ones.

type Both<-A: Data, -B: Data> is Data:
  Both{l: A, r: B}

# a def is checked, not read
def Checks(-c: St.Ctx) -> Data:
  Kt.Yes(St.Ctx.checks(c))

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
  match e es:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{T, _}:
      Empty.absurd(Env(c, w2, e, es), p)
    case Con{_, _} Nil{}:
      Empty.absurd(Env(c, w2, e, es), p)
    case Con{t, rest} Con{+T, more}:
      Both{Both{i, h}, r} = p
      Both{Both{Sl.is_later(c, w, m, w2, m2, a, t, T, i), h}, env_later(c, w, m, w2, m2, a, rest, more, r)}

# t has no index that e has not
def Covers(-T: Bk.Term, -es: List<&2, Bk.Term>) -> Data:
  Kt.Yes(Nat.is_le(Mg.Term.loose(T), List.length(&2, Bk.Term, es)))

def env_pairs(-c: St.Ctx, -w: Mg.Rows, e: List<&2, U32>, es: List<&2, Bk.Term>, p: Env(c, w, e, es)) -> Pe.Env(c, w, e, es):
  match e es:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{T, _}:
      Empty.absurd(Pe.Env(c, w, e, es), p)
    case Con{_, _} Nil{}:
      Empty.absurd(Pe.Env(c, w, e, es), p)
    case Con{_, rest} Con{T, more}:
      Both{Both{i, h}, r} = p
      ((i, h), env_pairs(c, w, rest, more, r))

def inst(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Checks(c), +t: U32, +e: List<&2, U32>, +T: Bk.Term, +es: List<&2, Bk.Term>,
  +pt: St.Is(c, w, t, T), pe: Env(c, w, e, es), cv: Covers(T, es)
) -> St.Ran<c, w, m, E.Inst.of(St.st(m), t, e), R => Sl.Tight(R), R => {R == Ev.Term.subst(T, es, 0n) : Bk.Term}>:
  -t1 = Ev.Term.subst(T, es, 0n)
  By.bool.of(S.Ref.is_closed(t), b => St.Ran<c, w, m, E.Inst.if(b, St.st(m), t, e), R2 => Sl.Tight(R2), R2 => {R2 == t1 : Bk.Term}>, +eb => (+tT = Sl.is_tight(c, w, t, T, pt, eb); St.Ran{w, m, t, T, {==}, ok, Sl.later_refl(w, m), pt, Jo.old(c, hc, t), tT, St.May.yes{Tm.subst_low(T, es, 0n, (%Equal.sym(Nat, Mg.Term.loose(T), 0n, tT) : Kt.Yes(Nat.is_le(_, 0n)); {==}))}}), eb => Mp.map_of(c, hc, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, t, T, pt, Pe.Subs.env{e, es, {==}, {==}, env_pairs(c, w, e, es, pe)}, cv, R2 => Sl.Tight(R2), R2 => {R2 == t1 : Bk.Term}, R2 => s => Kt.le.zero(Mg.Term.loose(R2), Pa.lo_of(Pa.Sb.env{es}, 0n, T, R2, s)), R2 => g => (%Equal.sym(Bk.Term, t1, Ev.Term.subst(R2, Nil{}, 0n), Pa.eq_of(Pa.Sb.env{es}, 0n, T, R2, g)) : {R2 == _ : Bk.Term}; TS.subst_nil(R2, 0n))))

# the level top is out of R, when T has none above it and v is its variable
type Out<-v: U32, -top: U32, -T: Bk.Term, -R: Bk.Term> is Data:
  Out.other{e: Kt.No(U32.is_eq(v, S.Ref.free(top)))}
  Out.more{e: Kt.No(Mg.Term.below(T, 1n+U32.to_nat(top)))}
  Out.yes{e: Kt.Yes(Mg.Term.below(R, U32.to_nat(top)))}

type Picked<-T: Bk.Term, -v: U32, -V: Bk.Term, -top: U32, -R: Bk.Term> is Data:
  Picked{
    e: {Ev.Term.inst(R, V) == T : Bk.Term},
    b: Out<v, top, T, R>}

# the index 0 in place of the variable v, which stands for V. When v is the free variable of the level top, that
# variable is no longer there
def pick(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Checks(c), +t: U32, +v: U32, +top: U32, +T: Bk.Term, +V: Bk.Term,
  pt: St.Is(c, w, t, T), tt: Sl.Tight(T), pv: St.Is(c, w, v, V), tv: Sl.Tight(V)
) -> St.Ran<c, w, m, E.Pick.of(St.st(m), t, v, top), R => Kt.Yes(Nat.is_le(Mg.Term.loose(R), 1n)), R => Picked<T, v, V, top, R>>:
  +t1: Pa.Sb = Pa.Sb.pick{v, top, V}
  Mp.map_of(c, hc, w, m, ok, E.Sub.pick{v, top}, t1, t, T, pt, Pe.Subs.pick{v, top, V, {==}, {==}, pv, tv},
    (%Equal.sym(Nat, Mg.Term.loose(T), 0n, tt) : Kt.Yes(Nat.is_le(_, 0n)); {==}),
    R => Kt.Yes(Nat.is_le(Mg.Term.loose(R), 1n)), R => Picked<T, v, V, top, R>,
    R => s => Pa.lo_of(t1, 0n, T, R, s),
    R => +g => Picked{ Equal.sym(Bk.Term, T, Ev.Term.inst(R, V), (%Pa.eq_of(t1, 0n, T, R, g) : {T == _ : Bk.Term}; TS.subst_nil(T, 0n))), {\{False: _ => ea2 => eb2 => h2 => Out.other{ea2}; \{True: \{False: ea2 => eb2 => h2 => Out.more{eb2}; \{True: ea2 => eb2 => h2 => Out.yes{Bo.or.unless(Mg.Term.below(R, U32.to_nat(top)), True{}, h2, {==})}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @ea2: {U32.is_eq(v, S.Ref.free(top)) == a2 : Bool} -> @eb2: {Mg.Term.below(T, 1n+U32.to_nat(top)) == b2 : Bool} -> @h2: Kt.Yes(Bool.or(Bool.not(a2), Pa.Imp(b2, Mg.Term.below(R, U32.to_nat(top))))) -> Out<v, top, T, R>}(U32.is_eq(v, S.Ref.free(top)), Mg.Term.below(T, 1n+U32.to_nat(top)), {==}, {==}, Pa.be_of(t1, 0n, T, R, g))})
