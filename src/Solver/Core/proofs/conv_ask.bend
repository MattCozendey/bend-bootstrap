import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/meta_diamond.bend as MD
import ../../../Theory/proofs/meta_conv.bend as MC
import ../../../Theory/proofs/free.bend as Fr
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Nq
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval.bend as El
import ./conv_table.bend as Ct

# The questions of a comparison
# =============================
#
# A question is Ask.Of a claim Q: when what it asks converts, Q holds. Each step gives a question of the same
# claim. The levels of the free variables, and that the claim follows, hold while there are steps left.

# While there are steps
# ---------------------

# St.May of a type that is used once
type Mays<-m: St.M, -P: Type> is Type:
  Mays.dead{e: {U32.is_zero(St.M.left(m)) == True{} : Bool}}
  Mays.yes{p: P}

def mays_dead(-m: St.M, -P: Type, q: St.May<m, Empty>) -> Mays<m, P>:
  match q:
    case St.May.dead{e}:
      Mays.dead{e}
    case St.May.yes{x}:
      Empty.absurd(Mays<m, P>, x)

def mays_later(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -P: Type, la: St.Later<w, m, w2, m2>, p: Mays<m, P>) -> Mays<m2, P>:
  match p:
    case Mays.dead{e}:
      mays_dead(m2, P, Sl.may_later(w, m, w2, m2, Empty, la, St.May.dead{e}))
    case Mays.yes{q}:
      Mays.yes{q}

def mays_use(-m: St.M, -A: Data, -B: Data, i: Mays<m, A -> B>, q: St.May<m, A>) -> St.May<m, B>:
  match i q:
    case Mays.dead{e} _:
      St.May.dead{e}
    case Mays.yes{f} St.May.dead{e}:
      St.May.dead{e}
    case Mays.yes{f} St.May.yes{x}:
      St.May.yes{f(x)}

def mays_app(-m: St.M, -A: Data, -B: Type, i: Mays<m, A -> B>, q: St.May<m, A>) -> Mays<m, B>:
  match i q:
    case Mays.dead{e} _:
      Mays.dead{e}
    case Mays.yes{f} St.May.dead{e}:
      Mays.dead{e}
    case Mays.yes{f} St.May.yes{x}:
      Mays.yes{f(x)}

def mays_out(-m: St.M, -B: Data, i: Mays<m, B>) -> St.May<m, B>:
  match i:
    case Mays.dead{e}:
      St.May.dead{e}
    case Mays.yes{x}:
      St.May.yes{x}

# j and then i
def mays_then(-m: St.M, -A: Data, -B: Data, -D: Data, i: Mays<m, B -> D>, j: Mays<m, A -> B>) -> Mays<m, A -> D>:
  match i j:
    case Mays.dead{e} _:
      Mays.dead{e}
    case Mays.yes{f} Mays.dead{e}:
      Mays.dead{e}
    case Mays.yes{f} Mays.yes{g}:
      Mays.yes{x => f(g(x))}

# j says how, from what is known while there are steps
def mays_by(-m: St.M, -A: Data, -B: Type, q: St.May<m, A>, j: A -> B) -> Mays<m, B>:
  match q:
    case St.May.dead{e}:
      Mays.dead{e}
    case St.May.yes{x}:
      Mays.yes{j(x)}

def may_map(-m: St.M, -A: Data, -B: Data, q: St.May<m, A>, j: A -> B) -> St.May<m, B>:
  match q:
    case St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{x}:
      St.May.yes{j(x)}

def may_two(-m: St.M, -A: Data, -B: Data, p: St.May<m, A>, q: St.May<m, B>) -> St.May<m, Ar.Both<A, B>>:
  match p q:
    case St.May.dead{e} _:
      St.May.dead{e}
    case St.May.yes{x} St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{x} St.May.yes{y}:
      St.May.yes{Ar.Both{x, y}}

def may_zip(-m: St.M, -A: Data, -B: Data, -D: Data, p: St.May<m, A>, q: St.May<m, B>, f: A -> B -> D) -> St.May<m, D>:
  match p q:
    case St.May.dead{e} _:
      St.May.dead{e}
    case St.May.yes{x} St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{x} St.May.yes{y}:
      St.May.yes{f(x, y)}

# Conversion as Data
# ------------------

def cv_trans(+ds: List<&2, Bk.Def>, -a: Bk.Term, +b: Bk.Term, -d: Bk.Term, x: TD.ConvD<ds, a, b>, y: TD.ConvD<ds, b, d>) -> TD.ConvD<ds, a, d>:
  TD.ConvD.of(ds, a, d, MD.conv_trans(ds, a, b, d, TD.ConvD.th(ds, a, b, x), TD.ConvD.th(ds, b, d, y)))

def cv_run(-ds: List<&2, Bk.Def>, -a: Bk.Term, +b: Bk.Term, r: MF.Run<ds, a, b>) -> TD.ConvD<ds, a, b>:
  TD.ConvD{b, r, MF.Run.refl{{==}}}

# A and B convert when their weak heads do
def cv_heads(+ds: List<&2, Bk.Def>, -A: Bk.Term, -B: Bk.Term, +X: Bk.Term, +Y: Bk.Term, ra: MF.Run<ds, A, X>, rb: MF.Run<ds, B, Y>, x: TD.ConvD<ds, X, Y>) -> TD.ConvD<ds, A, B>:
  cv_trans(ds, A, X, B, cv_run(ds, A, X, ra), cv_trans(ds, X, Y, B, x, TD.ConvD.sym(ds, B, Y, cv_run(ds, B, Y, rb))))

# What a question asks
# --------------------

# a stands for A, which needs no index and has no free variable of the level l
type One<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -l: U32, -a: U32, -A: Bk.Term> is Data:
  One{p: St.Is(c, w, a, A), t: Sl.Tight(A), b: St.May<m, {Mg.Term.below(A, U32.to_nat(l)) == True{} : Bool}>}

def one_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, -l: U32, -a: U32, -A: Bk.Term, o: One<c, w, m, l, a, A>) -> One<c, w2, m2, l, a, A>:
  match o:
    case One{p, t, b}:
      One{Sl.is_later(c, w, m, w2, m2, la, a, A, p), t, Sl.may_later(w, m, w2, m2, {Mg.Term.below(A, U32.to_nat(l)) == True{} : Bool}, la, b)}

def one_p(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -l: U32, -a: U32, -A: Bk.Term, o: One<c, w, m, l, a, A>) -> St.Is(c, w, a, A):
  match o:
    case One{p, t, b}:
      p

def one_t(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -l: U32, -a: U32, -A: Bk.Term, o: One<c, w, m, l, a, A>) -> Sl.Tight(A):
  match o:
    case One{p, t, b}:
      t

def one_b(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -l: U32, -a: U32, -A: Bk.Term, o: One<c, w, m, l, a, A>) -> St.May<m, {Mg.Term.below(A, U32.to_nat(l)) == True{} : Bool}>:
  match o:
    case One{p, t, b}:
      b

# two terms that must convert
type Eq is Data:
  Eq{a: Bk.Term, b: Bk.Term}

type Goals.Of<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -l: U32, -gs: Cv.Goals, -es: List<&2, Eq>> is Data:
  Goals.Of.nil{e: {gs == Cv.Goals.nil{} : Cv.Goals}, h: {es == Nil{} : List<&2, Eq>}}
  # a number and itself
  Goals.Of.skip{a: U32, rest: Cv.Goals, e: {gs == Cv.Goals.eq{a, a, rest} : Cv.Goals}, r: Goals.Of<c, w, m, l, rest, es>}
  Goals.Of.eq{
    a: U32, b: U32, rest: Cv.Goals, A: Bk.Term, B: Bk.Term, more: List<&2, Eq>, e: {gs == Cv.Goals.eq{a, b, rest} : Cv.Goals},
    oa: One<c, w, m, l, a, A>, ob: One<c, w, m, l, b, B>, r: Goals.Of<c, w, m, l, rest, more>, h: {es == Con{Eq{A, B}, more} : List<&2, Eq>}}

def goals_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, -l: U32, -gs: Cv.Goals, -es: List<&2, Eq>, o: Goals.Of<c, w, m, l, gs, es>) -> Goals.Of<c, w2, m2, l, gs, es>:
  match o:
    case Goals.Of.nil{e, h}:
      Goals.Of.nil{e, h}
    case Goals.Of.skip{+a, +rest, e, r}:
      Goals.Of.skip{a, rest, e, goals_later(c, w, m, w2, m2, la, l, rest, es, r)}
    case Goals.Of.eq{+a, +b, +rest, +A, +B, +more, e, oa, ob, r, h}:
      Goals.Of.eq{a, b, rest, A, B, more, e, one_later(c, w, m, w2, m2, la, l, a, A, oa), one_later(c, w, m, w2, m2, la, l, b, B, ob), goals_later(c, w, m, w2, m2, la, l, rest, more, r), h}

# Q follows when they all convert
def Imp(+ds: List<&2, Bk.Def>, es: List<&2, Eq>, Q: Data) -> Type:
  match es:
    case Nil{}:
      Q
    case Con{Eq{a, b}, rest}:
      TD.ConvD<ds, a, b> -> Imp(ds, rest, Q)

type Ask.Of<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: Cv.Ask, -Q: Data> is Type:
  Ask.Of.done{y: Bool, e: {k == Cv.Ask.done{St.st(m), y} : Cv.Ask}, q: St.If<y, St.May<m, Q>>}
  Ask.Of.pair{
    l: U32, a: U32, b: U32, A: Bk.Term, B: Bk.Term, e: {k == Cv.Ask.pair{St.st(m), l, a, b} : Cv.Ask},
    oa: One<c, w, m, l, a, A>, ob: One<c, w, m, l, b, B>, i: Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>}
  Ask.Of.all{
    l: U32, gs: Cv.Goals, es: List<&2, Eq>, e: {k == Cv.Ask.all{St.st(m), l, gs} : Cv.Ask}, g: Goals.Of<c, w, m, l, gs, es>, i: Mays<m, Imp(St.Ctx.ds(c), es, Q)>}
  Ask.Of.calls{
    l: U32, f: U32, x: U32, g: U32, y: U32, a: U32, b: U32, F: Bk.Term, X: Bk.Term, G: Bk.Term, Y: Bk.Term, A: Bk.Term, B: Bk.Term,
    e: {k == Cv.Ask.calls{St.st(m), l, f, x, g, y, a, b} : Cv.Ask},
    of: One<c, w, m, l, f, F>, ox: One<c, w, m, l, x, X>, og: One<c, w, m, l, g, G>, oy: One<c, w, m, l, y, Y>, oa: One<c, w, m, l, a, A>, ob: One<c, w, m, l, b, B>,
    j: Mays<m, TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), A, B>>, i: Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>}

# a step gives a question of Q in a later state
type Asked<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Cv.Ask, -Q: Data> is Type:
  Asked{-w2: Mg.Rows, m2: St.M, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, o: Ask.Of<c, w2, m2, r, Q>}

# a step from a later state
def asked_from(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, -r: Cv.Ask, -Q: Data, a: Asked<c, w2, m2, r, Q>) -> Asked<c, w, m, r, Q>:
  match a:
    case Asked{w3, m3, ok, lb, o}:
      Asked{w3, m3, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, lb), o}

def ask_yes(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Data, q: St.May<m, Q>) -> Asked<c, w, m, Cv.Ask.done{St.st(m), True{}}, Q>:
  Asked{w, m, ok, Sl.later_refl(w, m), Ask.Of.done{True{}, {==}, St.If.yes{q}}}

def ask_no(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -Q: Data) -> Asked<c, w, m, Cv.Ask.done{St.st(m), False{}}, Q>:
  Asked{w, m, ok, Sl.later_refl(w, m), Ask.Of.done{False{}, {==}, St.If.no{{==}}}}

# Results that are known
# ----------------------

def got_is(m: St.M, +a: U32, +b: U32) -> {Cv.Same.get(St.st(m), a, b) == Cv.Known{St.st(m), Cv.Same.hit(P.At(S.Same, St.World.same(St.M.w(m)), Cv.Same.slot(a, b)), St.M.g(m), a, b)} : Cv.Known}:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, St.World{+book, +bm, +defs, +same, +seen, +log, +logged, +turn, +mark, +open}}:
      %Equal.sym(Array<S.Same> & S.Same, Array.get(S.Same, Ar.arr(S.Same, same), Cv.Same.slot(a, b)), (Ar.arr(S.Same, same), P.At(S.Same, same, Cv.Same.slot(a, b))), P.get_is(S.Same, same, Cv.Same.slot(a, b))) : {
        Cv.Same.got(_, a, b, Ar.arr(S.Head, book), bm, Ar.arr(S.Def, defs), Ar.arr(U32, seen), Ar.arr(U32, log), logged, turn, mark, open, Ar.arr(S.Row, rows), Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, left)
        == Cv.Known{St.st(St.M{rows, heads, mask, weak, n, g, new, left, St.World{book, bm, defs, same, seen, log, logged, turn, mark, open}}), Cv.Same.hit(P.At(S.Same, same, Cv.Same.slot(a, b)), g, a, b)} : Cv.Known}
      {==}

# one number stands for one term
def one_conv(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, -a: U32, -b: U32, +A: Bk.Term, -B: Bk.Term, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B), +e: {a == b : U32}) -> TD.ConvD<St.Ctx.ds(c), A, B>:
  %Sl.is_one(c, w, m, ok, a, A, B, pa, (%Equal.sym(U32, a, b, e) : St.Is(c, w, _, B); pb)) : TD.ConvD<St.Ctx.ds(c), A, _>
  TD.ConvD.refl(St.Ctx.ds(c), A)

# what the table has on the numbers of A and B
def kept(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: One<c, w, m, l, a, A>, +ob: One<c, w, m, l, b, B>, +a2: U32, +b2: U32, +A2: Bk.Term, +B2: Bk.Term, pa: St.Is(c, w, a2, A2), pb: St.Is(c, w, b2, B2), q: St.May<m, TD.ConvD<St.Ctx.ds(c), A2, B2>>,
  +h: {U32.is_zero(U32.or(U32.xor(a, a2), U32.xor(b, b2))) == True{} : Bool}
) -> St.May<m, TD.ConvD<St.Ctx.ds(c), A, B>>:
  %Sl.is_one(c, w, m, ok, a, A2, A, (%Equal.sym(U32, a, a2, Ct.u_xor(a, a2, Ct.u_or_l(U32.xor(a, a2), U32.xor(b, b2), h))) : St.Is(c, w, _, A2); pa), one_p(c, w, m, l, a, A, oa)) : St.May<m, TD.ConvD<St.Ctx.ds(c), _, B>>
  %Sl.is_one(c, w, m, ok, b, B2, B, (%Equal.sym(U32, b, b2, Ct.u_xor(b, b2, Ct.u_or_r(U32.xor(a, a2), U32.xor(b, b2), h))) : St.Is(c, w, _, B2); pb), one_p(c, w, m, l, b, B, ob)) : St.May<m, TD.ConvD<St.Ctx.ds(c), A2, _>>
  q

# an entry of another stamp says nothing
def old_no(+m: St.M, +g2: U32, +x: U32, -P: Data, lt: {St.Lt(g2, St.M.g(m)) == True{} : Bool}, h: {U32.is_zero(U32.or(U32.xor(St.M.g(m), g2), x)) == True{} : Bool}) -> St.May<m, P>:
  Ct.lt_no(g2, St.M.g(m), St.May<m, P>, lt, Ct.u_xor(St.M.g(m), g2, Ct.u_or_l(U32.xor(St.M.g(m), g2), x, h)))

# h: the entry is of this question. z: it says no
def known_pick(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: One<c, w, m, l, a, A>, +ob: One<c, w, m, l, b, B>, -Q: Data, i: Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, h: Bool, z: Bool,
  y: {h == True{} : Bool} -> {z == False{} : Bool} -> St.May<m, TD.ConvD<St.Ctx.ds(c), A, B>>
) -> Asked<c, w, m, Cv.Ask.known(Cv.Known{St.st(m), Bool.pick(Nat, h, Bool.pick(Nat, z, 1n, 2n), 0n)}, l, a, b), Q>:
  match h z:
    case False{} _:
      Asked{w, m, ok, Sl.later_refl(w, m), Ask.Of.pair{l, a, b, A, B, {==}, oa, ob, i}}
    case True{} True{}:
      ask_no(c, w, m, ok, Q)
    case True{} False{}:
      ask_yes(c, w, m, ok, Q, mays_use(m, TD.ConvD<St.Ctx.ds(c), A, B>, Q, i, y({==}, {==})))

def known_at(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: One<c, w, m, l, a, A>, +ob: One<c, w, m, l, b, B>, -Q: Data, i: Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, +x: S.Same, px: St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m), m, x>
) -> Asked<c, w, m, Cv.Ask.known(Cv.Known{St.st(m), Cv.Same.hit(x, St.M.g(m), a, b)}, l, a, b), Q>:
  match px:
    case St.SameOk.old{+g2, +a2, +b2, +r, e, lt}:
      %Equal.sym(S.Same, x, S.Same{g2, a2, b2, r}, e) : Asked<c, w, m, Cv.Ask.known(Cv.Known{St.st(m), Cv.Same.hit(_, St.M.g(m), a, b)}, l, a, b), Q>
      known_pick(c, w, m, ok, l, a, b, A, B, oa, ob, Q, i, U32.is_zero(U32.or(U32.xor(St.M.g(m), g2), U32.or(U32.xor(a, a2), U32.xor(b, b2)))), U32.is_zero(r),
        h => _ => old_no(m, g2, U32.or(U32.xor(a, a2), U32.xor(b, b2)), TD.ConvD<St.Ctx.ds(c), A, B>, lt, h))
    case St.SameOk.no{+g2, +a2, +b2, e}:
      %Equal.sym(S.Same, x, S.Same{g2, a2, b2, 0}, e) : Asked<c, w, m, Cv.Ask.known(Cv.Known{St.st(m), Cv.Same.hit(_, St.M.g(m), a, b)}, l, a, b), Q>
      known_pick(c, w, m, ok, l, a, b, A, B, oa, ob, Q, i, U32.is_zero(U32.or(U32.xor(St.M.g(m), g2), U32.or(U32.xor(a, a2), U32.xor(b, b2)))), True{},
        _ => z => Ar.no(St.May<m, TD.ConvD<St.Ctx.ds(c), A, B>>, Equal.sym(Bool, True{}, False{}, z)))
    case St.SameOk.now{+a2, +b2, +r, e, +A2, +B2, pa, pb, q}:
      %Equal.sym(S.Same, x, S.Same{St.M.g(m), a2, b2, r}, e) : Asked<c, w, m, Cv.Ask.known(Cv.Known{St.st(m), Cv.Same.hit(_, St.M.g(m), a, b)}, l, a, b), Q>
      known_pick(c, w, m, ok, l, a, b, A, B, oa, ob, Q, i, U32.is_zero(U32.or(U32.xor(St.M.g(m), St.M.g(m)), U32.or(U32.xor(a, a2), U32.xor(b, b2)))), U32.is_zero(r),
        h => _ => kept(c, w, m, ok, l, a, b, A, B, oa, ob, a2, b2, A2, B2, pa, pb, q,
          Ct.u_or_r(U32.xor(St.M.g(m), St.M.g(m)), U32.or(U32.xor(a, a2), U32.xor(b, b2)), h)))

def known(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: One<c, w, m, l, a, A>, +ob: One<c, w, m, l, b, B>, -Q: Data, i: Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>
) -> Asked<c, w, m, Cv.Ask.known(Cv.Same.get(St.st(m), a, b), l, a, b), Q>:
  +j = Cv.Same.slot(a, b)
  +t = St.World.same(St.M.w(m))
  %Equal.sym(Cv.Known, Cv.Same.get(St.st(m), a, b), Cv.Known{St.st(m), Cv.Same.hit(P.At(S.Same, t, j), St.M.g(m), a, b)}, got_is(m, a, b)) : Asked<c, w, m, Cv.Ask.known(_, l, a, b), Q>
  known_at(c, w, m, ok, l, a, b, A, B, oa, ob, Q, i, P.At(S.Same, t, j), P.at_all(S.Same, h => St.SameOk<St.Ctx.N(c), St.Ctx.ds(c), w, St.M.g(m), m, h>, t, j, Ct.ok_same(c, w, m, ok)))

# A question of two numbers
# -------------------------

def min_is(a: U32, b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      {==}

def max_is(a: U32, b: U32) -> {U32.max(a, b) == Bool.pick(U32, U32.is_lt(a, b), b, a) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      {==}

def known_sort(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: One<c, w, m, l, a, A>, +ob: One<c, w, m, l, b, B>, -Q: Data, i: Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, t: Bool
) -> Asked<c, w, m, Cv.Ask.known(Cv.Same.get(St.st(m), Bool.pick(U32, t, a, b), Bool.pick(U32, t, b, a)), l, Bool.pick(U32, t, a, b), Bool.pick(U32, t, b, a)), Q>:
  match t:
    case True{}:
      known(c, w, m, ok, l, a, b, A, B, oa, ob, Q, i)
    case False{}:
      known(c, w, m, ok, l, b, a, B, A, ob, oa, Q, mays_then(m, TD.ConvD<St.Ctx.ds(c), B, A>, TD.ConvD<St.Ctx.ds(c), A, B>, Q, i, Mays.yes{x => TD.ConvD.sym(St.Ctx.ds(c), B, A, x)}))

def ask_if(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: One<c, w, m, l, a, A>, +ob: One<c, w, m, l, b, B>, -Q: Data, i: Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, y: Bool, e: {U32.is_eq(a, b) == y : Bool}
) -> Asked<c, w, m, Cv.Ask.if(y, St.st(m), l, U32.min(a, b), U32.max(a, b)), Q>:
  match y:
    case True{}:
      ask_yes(c, w, m, ok, Q, mays_use(m, TD.ConvD<St.Ctx.ds(c), A, B>, Q, i, St.May.yes{one_conv(c, w, m, ok, a, b, A, B, one_p(c, w, m, l, a, A, oa), one_p(c, w, m, l, b, B, ob), Nq.eq.of(a, b, e))}))
    case False{}:
      %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), min_is(a, b)) : Asked<c, w, m, Cv.Ask.known(Cv.Same.get(St.st(m), _, U32.max(a, b)), l, _, U32.max(a, b)), Q>
      %Equal.sym(U32, U32.max(a, b), Bool.pick(U32, U32.is_lt(a, b), b, a), max_is(a, b)) : Asked<c, w, m, Cv.Ask.known(Cv.Same.get(St.st(m), Bool.pick(U32, U32.is_lt(a, b), a, b), _), l, Bool.pick(U32, U32.is_lt(a, b), a, b), _), Q>
      known_sort(c, w, m, ok, l, a, b, A, B, oa, ob, Q, i, U32.is_lt(a, b))

# whether a and b convert
def ask_of(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: One<c, w, m, l, a, A>, +ob: One<c, w, m, l, b, B>, -Q: Data, i: Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>
) -> Asked<c, w, m, Cv.Ask.of(St.st(m), l, a, b), Q>:
  ask_if(c, w, m, ok, l, a, b, A, B, oa, ob, Q, i, U32.is_eq(a, b), {==})
