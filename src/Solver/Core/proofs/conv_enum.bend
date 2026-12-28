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
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Nq
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/sums.bend as Us
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ../../../Compiler/Link/proofs/num_long.bend as Nl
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
    case Mg.Labs.more{+mm, +a, +b, +d, +ls, in, km, na, ne, p2, eq}:
      %Equal.sym(Bool, U32.is_zero(S.Ref.at(t)), False{}, (%Mg.at_idx(t) : {U32.is_zero(_) == False{} : Bool}; ne)) : Look<c, w, m, Cv.Sub.if(Bool.pick(Nat, _, 2n, 0n), St.st(m), t), W, js>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, d}, St.row_view(m, t, mm, a, b, d, (%Mg.at_idx(t) : St.Held<St.M.rows(m), _, mm, a, b, d>; St.row_held(St.Ctx.checks(c), St.Mark(m), w, w, St.M.rows(m), Mg.Idx(t), mm, a, b, d, in, St.ok_rows(c, w, m, ok))))) : Look<c, w, m, Cv.Sub.view(_), W, js>
      Look.at{a, b, ls, {==}, p2, left_as(m, W, ks, Con{Mg.Names.get(St.Ctx.N(c), a), ls}, js, eq, h)}

def left_next(-W: Bool, -y: Bool, -z: Bool, h: {W == Bool.and(y, z) : Bool}, e: {y == True{} : Bool}) -> {W == z : Bool}:
  %e : {W == Bool.and(_, z) : Bool}
  h

def labs_later(-N: Mg.Names, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, -x: U32, -ks: List<&2, Mg.Name>, p: Mg.Labs<N, w, x, ks>) -> Mg.Labs<N, w2, x, ks>:
  match la:
    case St.Later{x2, dd, em, eo, ed}:
      Mg.Labs.up(N, w, w2, x2, x, ks, p)

# after the search for the label k
type Looked<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -x: Cv.Sub, -W: Bool, -js: List<&2, Mg.Name>> is Data:
  Looked{-w2: Mg.Rows, m2: St.M, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, o: Look<c, w2, m2, x, W, js>}

def look_if(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, -k: Mg.Name, -ks: List<&2, Mg.Name>, p: Mg.Labs<St.Ctx.N(c), w, Mg.Idx(t), ks>, -W: Bool, +js: List<&2, Mg.Name>, h: Left(m, W, Con{k, ks}, js),
  y: Bool, q: St.If<y, St.May<m, {Th.Names.has(js, k) == True{} : Bool}>>
) -> Look<c, w, m, Cv.Sub.if(Bool.pick(Nat, y, Bool.pick(Nat, U32.is_zero(S.Ref.at(t)), 2n, 0n), 1n), St.st(m), t), W, js>:
  match y:
    case True{}:
      look(c, w, m, ok, t, ks, p, W, js, Ca.may_zip(m, {W == Bool.and(Th.Names.has(js, k), Th.Names.within(ks, js)) : Bool}, {Th.Names.has(js, k) == True{} : Bool}, {W == Th.Names.within(ks, js) : Bool}, h, Cr.if_true(St.May<m, {Th.Names.has(js, k) == True{} : Bool}>, q),
        a => b => left_next(W, Th.Names.has(js, k), Th.Names.within(ks, js), a, b)))
    case False{}:
      Look.no{{==}}

def look_next(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +t: U32, -k: Mg.Name, -ks: List<&2, Mg.Name>, p: Mg.Labs<St.Ctx.N(c), w, Mg.Idx(t), ks>, -W: Bool, +js: List<&2, Mg.Name>, h: Left(m, W, Con{k, ks}, js),
  -r: S.St & Bool, x: St.Said<c, w, m, r, {Th.Names.has(js, k) == True{} : Bool}>
) -> Looked<c, w, m, Cv.Sub.next(r, t), W, js>:
  match x:
    case St.Said{w2, +m2, +y, +e, +ok, +la, +q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), y), e) : Looked<c, w, m, Cv.Sub.next(_, t), W, js>
      Looked{w2, m2, ok, la, look_if(c, w2, m2, ok, t, k, ks, labs_later(St.Ctx.N(c), w, m, w2, m2, la, Mg.Idx(t), ks, p), W, js, Sl.may_later(w, m, w2, m2, {W == Th.Names.within(Con{k, ks}, js) : Bool}, la, h), y, q)}

def go_at(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -x: Cv.Sub, -W: Bool, -js: List<&2, Mg.Name>, -Q: Data, -f: Cv.Sub -> S.St & Bool, a: Looked<c, w, m, x, W, js>,
  k: @-w2: Mg.Rows -> @+m2: St.M -> @+ok: St.Ok<c, w2, m2> -> @+la: St.Later<w, m, w2, m2> -> Look<c, w2, m2, x, W, js> -> St.Said<c, w2, m2, f(x), Q>
) -> St.Said<c, w, m, f(x), Q>:
  match a:
    case Looked{w2, +m2, +ok, +la, o}:
      Cr.said_from(c, w, m, w2, m2, la, f(x), Q, k(w2, m2, ok, la, o))

def enu_of(T: Bk.Term) -> List<&2, Mg.Name>:
  match T:
    case Bk.Term.Enu{ks}:
      ks
    case _:
      Nil{}

def enu_eq(-ks: List<&2, Mg.Name>, -js: List<&2, Mg.Name>, e: {Bk.Term.Enu{ks} == Bk.Term.Enu{js} : Bk.Term}) -> {ks == js : List<&2, Mg.Name>}:
  Equal.cong(Bk.Term, List<&2, Mg.Name>, enu_of, Bk.Term.Enu{ks}, Bk.Term.Enu{js}, e)

def go(
  n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +j: U32, +hx: {S.Ref.is(j, S.K.ENU()) == True{} : Bool}, +js: List<&2, Mg.Name>, +pj: St.Is(c, w, j, Bk.Term.Enu{js}), -x: Cv.Sub, -W: Bool, o: Look<c, w, m, x, W, js>
) -> St.Said<c, w, m, Cv.Sub.go(n, x, j), {W == True{} : Bool}>:
  match n o:
    case 0n Look.at{+k, +rest, +ks, +e, +p, +h}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{0n, St.st(m), k, rest}, e) : St.Said<c, w, m, Cv.Sub.go(0n, _, j), {W == True{} : Bool}>
      Cr.halted(c, w, m, {W == True{} : Bool}, Sl.halt(c, w, m, ok))
    case 0n Look.no{+e}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{1n, St.st(m), 0, 0}, e) : St.Said<c, w, m, Cv.Sub.go(0n, _, j), {W == True{} : Bool}>
      Cr.halted(c, w, m, {W == True{} : Bool}, Sl.halt(c, w, m, ok))
    case 0n Look.all{+e, +h}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{2n, St.st(m), 0, 0}, e) : St.Said<c, w, m, Cv.Sub.go(0n, _, j), {W == True{} : Bool}>
      Cr.halted(c, w, m, {W == True{} : Bool}, Sl.halt(c, w, m, ok))
    case 1n++p Look.at{+k, +rest, +ks, +e, +q, +h}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{0n, St.st(m), k, rest}, e) : St.Said<c, w, m, Cv.Sub.go(1n+p, _, j), {W == True{} : Bool}>
      go_at(c, w, m, Cv.Sub.next(S.Labels.has(St.st(m), j, k), rest), W, js, {W == True{} : Bool}, z => Cv.Sub.go(p, z, j),
        look_next(c, w, m, rest, Mg.Names.get(St.Ctx.N(c), k), ks, q, W, js, h, S.Labels.has(St.st(m), j, k), Sl.labels_has(c, w, m, ok, j, k, js, pj, hx)),
        w2 => m2 => ok2 => la2 => o2 => go(p, c, w2, m2, ok2, j, hx, js, Sl.is_later(c, w, m, w2, m2, la2, j, Bk.Term.Enu{js}, pj), Cv.Sub.next(S.Labels.has(St.st(m), j, k), rest), W, o2))
    case 1n+p Look.no{+e}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{1n, St.st(m), 0, 0}, e) : St.Said<c, w, m, Cv.Sub.go(1n+p, _, j), {W == True{} : Bool}>
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case 1n+p Look.all{+e, +h}:
      %Equal.sym(Cv.Sub, x, Cv.Sub{2n, St.st(m), 0, 0}, e) : St.Said<c, w, m, Cv.Sub.go(1n+p, _, j), {W == True{} : Bool}>
      St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{h}}

# whether each label of ks is one of js
def enum_fits(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +j: U32, +hx: {S.Ref.is(j, S.K.ENU()) == True{} : Bool}, +ks: List<&2, Mg.Name>, +js: List<&2, Mg.Name>, pt: Mg.ViewL<St.Ctx.N(c), w, t, Bk.Term.Enu{ks}>, +pj: St.Is(c, w, j, Bk.Term.Enu{js})) -> St.Said<c, w, m, Cv.Enum.fits(St.st(m), t, j), {Th.Names.within(ks, js) == True{} : Bool}>:
  match pt:
    case Mg.ViewL{+ls, +cl, +p, +eq}:
      go(S.Steps.of(t), c, w, m, ok, j, hx, js, pj, Cv.Sub.if(Bool.pick(Nat, U32.is_zero(S.Ref.at(t)), 2n, 0n), St.st(m), t), Th.Names.within(ks, js),
        look(c, w, m, ok, t, ks, (%enu_eq(ls, ks, Equal.sym(Bk.Term, Bk.Term.Enu{ks}, Bk.Term.Enu{ls}, eq)) : Mg.Labs<St.Ctx.N(c), w, Mg.Idx(t), _>; p), Th.Names.within(ks, js), js, St.May.yes{{==}}))
