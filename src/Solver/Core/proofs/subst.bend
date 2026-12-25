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
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Theory/proofs/subst.bend as TS
import ./subst_terms.bend as Tm
import ./subst_parts.bend as Pa
import ./subst_peek.bend as Pe
import ./subst_join.bend as Jo
import ./subst_map.bend as Mp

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
  match e es:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{T, more}:
      Empty.absurd(Env(c, w2, Nil{}, Con{T, more}), p)
    case Con{t, rest} Nil{}:
      Empty.absurd(Env(c, w2, Con{t, rest}, Nil{}), p)
    case Con{t, rest} Con{+T, more}:
      Both{Both{i, h}, r} = p
      Both{Both{Sl.is_later(c, w, m, w2, m2, a, t, T, i), h}, env_later(c, w, m, w2, m2, a, rest, more, r)}

# t has no index that e has not
def Covers(-T: Bk.Term, -es: List<&2, Bk.Term>) -> Data:
  {Nat.is_le(Mg.Term.loose(T), List.length(&2, Bk.Term, es)) == True{} : Bool}

def env_pairs(-c: St.Ctx, -w: Mg.Rows, e: List<&2, U32>, es: List<&2, Bk.Term>, p: Env(c, w, e, es)) -> Pe.Env(c, w, e, es):
  match e es:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{T, more}:
      Empty.absurd(Pe.Env(c, w, Nil{}, Con{T, more}), p)
    case Con{t, rest} Nil{}:
      Empty.absurd(Pe.Env(c, w, Con{t, rest}, Nil{}), p)
    case Con{t, rest} Con{T, more}:
      Both{Both{i, h}, r} = p
      ((i, h), env_pairs(c, w, rest, more, r))

def inst_eq(-T: Bk.Term, -es: List<&2, Bk.Term>, +R: Bk.Term, e: {Ev.Term.subst(T, es, 0n) == Ev.Term.subst(R, Nil{}, 0n) : Bk.Term}) -> {R == Ev.Term.subst(T, es, 0n) : Bk.Term}:
  Equal.trans(Bk.Term, R, Ev.Term.subst(R, Nil{}, 0n), Ev.Term.subst(T, es, 0n), TS.subst_nil(R, 0n), Equal.sym(Bk.Term, Ev.Term.subst(T, es, 0n), Ev.Term.subst(R, Nil{}, 0n), e))

def inst_if(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Checks(c), +t: U32, +e: List<&2, U32>, +T: Bk.Term, +es: List<&2, Bk.Term>,
  +pt: St.Is(c, w, t, T), pe: Env(c, w, e, es), +cv: Covers(T, es), b: Bool, +eb: {S.Ref.is_closed(t) == b : Bool}
) -> St.Ran<c, w, m, E.Inst.if(b, St.st(m), t, e), R => Sl.Tight(R), R => {R == Ev.Term.subst(T, es, 0n) : Bk.Term}>:
  match b:
    case True{}:
      +tT = Sl.is_tight(c, w, t, T, pt, eb)
      St.Ran{w, m, t, T, {==}, ok, Sl.later_refl(w, m), pt, Jo.old(c, hc, t), tT,
        St.May.yes{Tm.subst_low(T, es, 0n, (%Equal.sym(Nat, Mg.Term.loose(T), 0n, tT) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}))}}
    case False{}:
      Mp.map_of(c, hc, w, m, ok, E.Sub.env{e}, Pa.Sb.env{es}, t, T, pt, Pe.Subs.env{e, es, {==}, {==}, env_pairs(c, w, e, es, pe)}, cv,
        R => Sl.Tight(R), R => {R == Ev.Term.subst(T, es, 0n) : Bk.Term},
        R => s => Kt.le.zero(Mg.Term.loose(R), Pa.lo_of(Pa.Sb.env{es}, 0n, T, R, s)),
        R => g => inst_eq(T, es, R, Pa.eq_of(Pa.Sb.env{es}, 0n, T, R, g)))

def inst(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Checks(c), +t: U32, +e: List<&2, U32>, +T: Bk.Term, +es: List<&2, Bk.Term>,
  pt: St.Is(c, w, t, T), pe: Env(c, w, e, es), cv: Covers(T, es)
) -> St.Ran<c, w, m, E.Inst.of(St.st(m), t, e), R => Sl.Tight(R), R => {R == Ev.Term.subst(T, es, 0n) : Bk.Term}>:
  inst_if(c, w, m, ok, hc, t, e, T, es, pt, pe, cv, S.Ref.is_closed(t), {==})

# the level top is out of R, when T has none above it and v is its variable
type Out<-v: U32, -top: U32, -T: Bk.Term, -R: Bk.Term> is Data:
  Out.other{e: {U32.is_eq(v, S.Ref.free(top)) == False{} : Bool}}
  Out.more{e: {Mg.Term.below(T, 1n+U32.to_nat(top)) == False{} : Bool}}
  Out.yes{e: {Mg.Term.below(R, U32.to_nat(top)) == True{} : Bool}}

type Picked<-T: Bk.Term, -v: U32, -V: Bk.Term, -top: U32, -R: Bk.Term> is Data:
  Picked{
    e: {Ev.Term.inst(R, V) == T : Bk.Term},
    b: Out<v, top, T, R>}

# below: whether T has no free variable above top, below2: whether R has none of the level top
def picked_out(-v: U32, +top: U32, -T: Bk.Term, +R: Bk.Term, a: Bool, b: Bool, ea: {U32.is_eq(v, S.Ref.free(top)) == a : Bool}, eb: {Mg.Term.below(T, 1n+U32.to_nat(top)) == b : Bool},
  h: {Bool.or(Bool.not(a), Pa.Imp(b, Mg.Term.below(R, U32.to_nat(top)))) == True{} : Bool}
) -> Out<v, top, T, R>:
  match a b:
    case False{} _:
      Out.other{ea}
    case True{} False{}:
      Out.more{eb}
    case True{} True{}:
      Out.yes{Pa.imp_get(True{}, Mg.Term.below(R, U32.to_nat(top)), h, {==})}

def picked(+v: U32, +top: U32, +T: Bk.Term, -V: Bk.Term, +R: Bk.Term, +g: Pa.Good<Pa.Sb.pick{v, top, V}, 0n, T, R>) -> Picked<T, v, V, top, R>:
  Picked{
    Equal.sym(Bk.Term, T, Ev.Term.inst(R, V), Equal.trans(Bk.Term, T, Ev.Term.subst(T, Nil{}, 0n), Ev.Term.subst(R, Con{V, Nil{}}, 0n), TS.subst_nil(T, 0n), Pa.eq_of(Pa.Sb.pick{v, top, V}, 0n, T, R, g))),
    picked_out(v, top, T, R, U32.is_eq(v, S.Ref.free(top)), Mg.Term.below(T, 1n+U32.to_nat(top)), {==}, {==}, Pa.be_of(Pa.Sb.pick{v, top, V}, 0n, T, R, g))}

# the index 0 in place of the variable v, which stands for V. When v is the free variable of the level top, that
# variable is no longer there
def pick(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, hc: Checks(c), +t: U32, +v: U32, +top: U32, +T: Bk.Term, +V: Bk.Term,
  pt: St.Is(c, w, t, T), tt: Sl.Tight(T), pv: St.Is(c, w, v, V), tv: Sl.Tight(V)
) -> St.Ran<c, w, m, E.Pick.of(St.st(m), t, v, top), R => {Nat.is_le(Mg.Term.loose(R), 1n) == True{} : Bool}, R => Picked<T, v, V, top, R>>:
  Mp.map_of(c, hc, w, m, ok, E.Sub.pick{v, top}, Pa.Sb.pick{v, top, V}, t, T, pt, Pe.Subs.pick{v, top, V, {==}, {==}, pv, tv},
    (%Equal.sym(Nat, Mg.Term.loose(T), 0n, tt) : {Nat.is_le(_, 0n) == True{} : Bool}; {==}),
    R => {Nat.is_le(Mg.Term.loose(R), 1n) == True{} : Bool}, R => Picked<T, v, V, top, R>,
    R => s => Pa.lo_of(Pa.Sb.pick{v, top, V}, 0n, T, R, s),
    R => g => picked(v, top, T, V, R, g))
