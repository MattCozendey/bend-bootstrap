import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/par.bend as Pr
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/meta_conv.bend as MC
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Nq
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as Us
import ../../../Shared/proofs/nat.bend as Nn
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ./conv_parts.bend as Cp
import ./conv_kinds.bend as Ck
import ./conv_sucs.bend as Cs
import ./eval.bend as El
import ./conv_heads.bend as Ch
import ./conv_start.bend as Cg
import ./conv_run.bend as Cr
import ./conv_table.bend as Ct
import ../../../Shared/proofs/split.bend as By

# The labels of two enums
# =======================
#
# ks has the labels that are left. js: those that they must be among. W: whether all labels of the first enum are.

def Left(-m: St.M, -W: Bool, -ks: List<&2, Mg.Name>, -js: List<&2, Mg.Name>) -> Data:
  St.May<m, {W == Th.Names.within(ks, js) : Bool}>

# the look at the labels that are left
type Look<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -x: Cv.Sub, -W: Bool, -js: List<&2, Mg.Name>> is Data:
  Look.at{k: U32, rest: U32, ks: List<&2, Mg.Name>, e: {x == Cv.Sub{0n, St.st(m), k, rest} : Cv.Sub}, p: Mg.Labs<St.Ctx.N(c), w, Mg.Idx(rest), ks>, h: Left(m, W, Con{Mg.Names.get(St.Ctx.N(c), k), ks}, js)}
  Look.no{e: {x == Cv.Sub{1n, St.st(m), 0, 0} : Cv.Sub}}
  Look.all{e: {x == Cv.Sub{2n, St.st(m), 0, 0} : Cv.Sub}, h: St.May<m, {W == True{} : Bool}>}

def left_as(-m: St.M, -W: Bool, -ks: List<&2, Mg.Name>, -ls: List<&2, Mg.Name>, -js: List<&2, Mg.Name>, e: {ks == ls : List<&2, Mg.Name>}, h: Left(m, W, ks, js)) -> Left(m, W, ls, js):
  %e : Left(m, W, _, js)
  h

def look(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -ks: List<&2, Mg.Name>, p: Mg.Labs<St.Ctx.N(c), w, Mg.Idx(t), ks>, -W: Bool, -js: List<&2, Mg.Name>, h: Left(m, W, ks, js)) -> Look<c, w, m, Cv.Sub.if(Bool.pick(Nat, U32.is_zero(S.Ref.at(t)), 2n, 0n), St.st(m), t), W, js>:
  match p:
    case Mg.Labs.none{ex, eq}:
      %Equal.sym(U32, S.Ref.at(t), 0, (%Mg.at_idx(t) : {_ == 0 : U32}; ex)) : Look<c, w, m, Cv.Sub.if(Bool.pick(Nat, U32.is_zero(_), 2n, 0n), St.st(m), t), W, js>
      Look.all{{==}, left_as(m, W, ks, Nil{}, js, eq, h)}
    case Mg.Labs.more{+mm, +a, +b, +d, +ls, in, _, _, ne, p2, eq}:
      %Equal.sym(Bool, U32.is_zero(S.Ref.at(t)), False{}, (%Mg.at_idx(t) : {U32.is_zero(_) == False{} : Bool}; ne)) : Look<c, w, m, Cv.Sub.if(Bool.pick(Nat, _, 2n, 0n), St.st(m), t), W, js>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, d}, St.row_view(m, t, mm, a, b, d, (%Mg.at_idx(t) : St.Held<St.M.rows(m), _, mm, a, b, d>; St.row_held(St.Ctx.checks(c), St.Mark(m), w, w, St.M.rows(m), Mg.Idx(t), mm, a, b, d, in, St.ok_rows(c, w, m, ok))))) : Look<c, w, m, Cv.Sub.view(_), W, js>
      Look.at{a, b, ls, {==}, p2, left_as(m, W, ks, Con{Mg.Names.get(St.Ctx.N(c), a), ls}, js, eq, h)}

# after the search for the label k
type Looked<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -x: Cv.Sub, -W: Bool, -js: List<&2, Mg.Name>> is Data:
  Looked{-w2: Mg.Rows, m2: St.M, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, o: Look<c, w2, m2, x, W, js>}

def enu_of(T: Bk.Term) -> List<&2, Mg.Name>:
  match T:
    case Bk.Term.Enu{ks}:
      ks
    case _:
      Nil{}

def go(
  n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +j: U32, +hx: {S.Ref.is(j, S.K.ENU()) == True{} : Bool}, +js: List<&2, Mg.Name>, +pj: St.Is(c, w, j, Bk.Term.Enu{js}), -x: Cv.Sub, -W: Bool, o: Look<c, w, m, x, W, js>
) -> St.Said<c, w, m, Cv.Sub.go(n, x, j), {W == True{} : Bool}>:
  match n o:
    case 0n Look.at{+k, +rest, _, +e, _, _}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{0n, St.st(m), k, rest}, e) : St.Said<c, w, m, Cv.Sub.go(0n, _, j), {W == True{} : Bool}>
      Cr.halted(c, w, m, {W == True{} : Bool}, Sl.halt(c, w, m, ok))
    case 0n Look.no{+e}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{1n, St.st(m), 0, 0}, e) : St.Said<c, w, m, Cv.Sub.go(0n, _, j), {W == True{} : Bool}>
      Cr.halted(c, w, m, {W == True{} : Bool}, Sl.halt(c, w, m, ok))
    case 0n Look.all{+e, _}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{2n, St.st(m), 0, 0}, e) : St.Said<c, w, m, Cv.Sub.go(0n, _, j), {W == True{} : Bool}>
      Cr.halted(c, w, m, {W == True{} : Bool}, Sl.halt(c, w, m, ok))
    case 1n++p Look.at{+k, +rest, +ks, +e, +q, +h}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{0n, St.st(m), k, rest}, e) : St.Said<c, w, m, Cv.Sub.go(1n+p, _, j), {W == True{} : Bool}>
      {\{Looked: w23 => +m23 => +ok4 => +la3 => o3 => Cr.said_from(c, w, m, w23, m23, la3, Cv.Sub.go(p, Cv.Sub.next(S.Labels.has(St.st(m), j, k), rest), j), {W == True{} : Bool}, go(p, c, w23, m23, ok4, j, hx, js, Sl.is_later(c, w, m, w23, m23, la3, j, Bk.Term.Enu{js}, pj), Cv.Sub.next(S.Labels.has(St.st(m), j, k), rest), W, o3)); \{}} : @a2: Looked<c, w, m, Cv.Sub.next(S.Labels.has(St.st(m), j, k), rest), W, js> -> St.Said<c, w, m, Cv.Sub.go(p, Cv.Sub.next(S.Labels.has(St.st(m), j, k), rest), j), {W == True{} : Bool}>}({\{St.Said: +w22 => +m22 => +y => +e2 => +ok3 => +la => +q3 => (%Equal.sym(S.St & Bool, S.Labels.has(St.st(m), j, k), (St.st(m22), y), e2) : Looked<c, w, m, Cv.Sub.next(_, rest), W, js>; Looked{w22, m22, ok3, la, By.bool(y, y2 => @q2: St.If<y2, St.May<m22, {Th.Names.has(js, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>> -> Look<c, w22, m22, Cv.Sub.if(Bool.pick(Nat, y2, Bool.pick(Nat, U32.is_zero(S.Ref.at(rest)), 2n, 0n), 1n), St.st(m22), rest), W, js>, q2 => look(c, w22, m22, ok3, rest, ks, {\{St.Later: x2 => _ => _ => _ => _ => Mg.Labs.up(St.Ctx.N(c), w, w22, x2, Mg.Idx(rest), ks, q); \{}} : @la22: St.Later<w, m, w22, m22> -> Mg.Labs<St.Ctx.N(c), w22, Mg.Idx(rest), ks>}(la), W, js, Ca.may_zip(m22, {W == Bool.and(Th.Names.has(js, Mg.Names.get(St.Ctx.N(c), k)), Th.Names.within(ks, js)) : Bool}, {Th.Names.has(js, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}, {W == Th.Names.within(ks, js) : Bool}, Sl.may_later(w, m, w22, m22, {W == Th.Names.within(Con{Mg.Names.get(St.Ctx.N(c), k), ks}, js) : Bool}, la, h), Cr.if_true(St.May<m22, {Th.Names.has(js, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>, q2), a => b => (%b : {W == Bool.and(_, Th.Names.within(ks, js)) : Bool}; a))), q2 => Look.no{{==}})(q3)}); \{}} : @x3: St.Said<c, w, m, S.Labels.has(St.st(m), j, k), {Th.Names.has(js, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}> -> Looked<c, w, m, Cv.Sub.next(S.Labels.has(St.st(m), j, k), rest), W, js>}(Sl.labels_has(c, w, m, ok, j, k, js, pj, hx)))
    case 1n+p Look.no{+e}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{1n, St.st(m), 0, 0}, e) : St.Said<c, w, m, Cv.Sub.go(1n+p, _, j), {W == True{} : Bool}>
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case 1n+p Look.all{+e, +h}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{2n, St.st(m), 0, 0}, e) : St.Said<c, w, m, Cv.Sub.go(1n+p, _, j), {W == True{} : Bool}>
      St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{h}}

# whether each label of ks is one of js
def enum_fits(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +j: U32, +hx: {S.Ref.is(j, S.K.ENU()) == True{} : Bool}, +ks: List<&2, Mg.Name>, +js: List<&2, Mg.Name>, pt: Mg.ViewL<St.Ctx.N(c), w, t, Bk.Term.Enu{ks}>, +pj: St.Is(c, w, j, Bk.Term.Enu{js})) -> St.Said<c, w, m, Cv.Enum.fits(St.st(m), t, j), {Th.Names.within(ks, js) == True{} : Bool}>:
  match pt:
    case Mg.ViewL{+ls, _, +p, +eq}:
      go(S.Steps.of(t), c, w, m, ok, j, hx, js, pj, Cv.Sub.if(Bool.pick(Nat, U32.is_zero(S.Ref.at(t)), 2n, 0n), St.st(m), t), Th.Names.within(ks, js),
        look(c, w, m, ok, t, ks, (%Equal.cong(Bk.Term, List<&2, Mg.Name>, enu_of, Bk.Term.Enu{ls}, Bk.Term.Enu{ks}, Equal.sym(Bk.Term, Bk.Term.Enu{ks}, Bk.Term.Enu{ls}, eq)) : Mg.Labs<St.Ctx.N(c), w, Mg.Idx(t), _>; p), Th.Names.within(ks, js), js, St.May.yes{{==}}))
