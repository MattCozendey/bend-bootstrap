import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../impl.bend as Th
import ./typed_data.bend as TD
import ./run_type_conv.bend as RC

# A type, read from the term it is of
# ===================================
#
# Gen(ds, G, t, U) says what the rule of t's former says of the type U. A typed term has such a U,
# that fits its type (Lean: Gen, gen). The cases are made by a script from the rules of ../impl.bend.

type GenSig<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term, -U: Bk.Term> is Data:
  GenSig{g: Bk.Term, pA: TD.TypedD<ds, G, A, Th.Term.kindof(q, Bk.Term.Typ{g})>, pB: TD.TypedD<ds, Con{A, G}, B, Bk.Term.Typ{Th.Term.up(g)}>, eU: {U == Bk.Term.Typ{g} : Bk.Term}}

type GenLam<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -f: Bk.Term, -U: Bk.Term> is Data:
  GenLam{p: Bk.Quan, A: Bk.Term, B: Bk.Term, el: {Ev.Quan.lives_as(p, q) == True{} : Bool}, pd: TD.TypedD.data(ds, G, q, A), pf: TD.TypedD<ds, Con{A, G}, f, B>, eU: {U == Bk.Term.All{p, A, B} : Bk.Term}}

type GenApp<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, -U: Bk.Term> is Data:
  GenApp{A: Bk.Term, B: Bk.Term, pf: TD.TypedD<ds, G, f, Bk.Term.All{q, A, B}>, px: TD.TypedD<ds, G, x, A>, eU: {U == Ev.Term.inst(B, x) : Bk.Term}}

type GenTup<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -U: Bk.Term> is Data:
  GenTup{A: Bk.Term, B: Bk.Term, pa: TD.TypedD<ds, G, a, A>, pb: TD.TypedD<ds, G, b, Ev.Term.inst(B, a)>, eU: {U == Bk.Term.Sig{q, A, B} : Bk.Term}}

type GenPrj<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -h: Bk.Term, -U: Bk.Term> is Data:
  GenPrj{p: Bk.Quan, r: Bk.Quan, A: Bk.Term, B: Bk.Term, P: Bk.Term, el: {Ev.Quan.live(p) == True{} : Bool}, ph: TD.TypedD<ds, G, h, Bk.Term.All{Ev.Quan.fld(r, p), A, Bk.Term.All{p, B, Th.Term.at_pair(r, P)}}>, eU: {U == Bk.Term.All{p, Bk.Term.Sig{r, A, B}, P} : Bk.Term}}

type GenLab<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -k: List<&2, Word(8n)>, -U: Bk.Term> is Data:
  GenLab{ks: List<&2, List<&2, Word(8n)>>, ek: {Th.Names.has(ks, k) == True{} : Bool}, eU: {U == Bk.Term.Enu{ks} : Bk.Term}}

type GenMat<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, -U: Bk.Term> is Data:
  GenMat{p: Bk.Quan, ks: List<&2, List<&2, Word(8n)>>, P: Bk.Term, el: {Ev.Quan.live(p) == True{} : Bool}, ek: {Th.Names.has(ks, k) == True{} : Bool}, ph: TD.TypedD<ds, G, h, Ev.Term.inst(P, Bk.Term.Lab{k})>, pm: TD.TypedD<ds, G, m, Bk.Term.All{p, Bk.Term.Enu{Th.Names.erase(ks, k)}, P}>, eU: {U == Bk.Term.All{p, Bk.Term.Enu{ks}, P} : Bk.Term}}

type GenEfq<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -U: Bk.Term> is Data:
  GenEfq{p: Bk.Quan, P: Bk.Term, el: {Ev.Quan.live(p) == True{} : Bool}, eU: {U == Bk.Term.All{p, Bk.Term.Enu{Nil{}}, P} : Bk.Term}}

type GenRfl<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -U: Bk.Term> is Data:
  GenRfl{a: Bk.Term, b: Bk.Term, A: Bk.Term, c: TD.ConvD<ds, a, b>, eU: {U == Bk.Term.Eql{a, b, A} : Bk.Term}}

def Gen(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, t: Bk.Term, -U: Bk.Term) -> Data:
  match t:
    case Bk.Term.Var{_}:
      Unit
    case Bk.Term.Ref{_}:
      Unit
    case Bk.Term.Ann{_, _}:
      Unit
    case Bk.Term.Let{_, _, _}:
      Unit
    case Bk.Term.Typ{_}:
      {U == Th.Term.T1() : Bk.Term}
    case Bk.Term.Min{_, _}:
      Unit
    case Bk.Term.All{_, _, _}:
      {U == Th.Term.T1() : Bk.Term}
    case Bk.Term.Lam{q, f}:
      GenLam<ds, G, q, f, U>
    case Bk.Term.App{q, f, x}:
      GenApp<ds, G, q, f, x, U>
    case Bk.Term.Sig{q, A, B}:
      GenSig<ds, G, q, A, B, U>
    case Bk.Term.Tup{q, a, b}:
      GenTup<ds, G, q, a, b, U>
    case Bk.Term.Prj{h}:
      GenPrj<ds, G, h, U>
    case Bk.Term.Enu{_}:
      {U == Th.Term.T2() : Bk.Term}
    case Bk.Term.Lab{k}:
      GenLab<ds, G, k, U>
    case Bk.Term.Mat{k, h, m}:
      GenMat<ds, G, k, h, m, U>
    case Bk.Term.Efq{}:
      GenEfq<ds, G, U>
    case Bk.Term.Eql{_, _, _}:
      {U == Th.Term.T2() : Bk.Term}
    case Bk.Term.Rfl{}:
      GenRfl<ds, G, U>
    case Bk.Term.Rwt{_, _, _}:
      Unit

type Typed<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term> is Data:
  Typed{U: Bk.Term, g: Gen(ds, G, t, U), fit: TD.FitsD<ds, U, T>}

def typed(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -s: Bk.Term, -T: Bk.Term, +U: Bk.Term, et: {t == s : Bk.Term}, eT: {T == U : Bk.Term}, g: Gen(ds, G, s, U)) -> Typed<ds, G, t, T>:
  %Equal.sym(Bk.Term, t, s, et) : Typed<ds, G, _, T>
  %Equal.sym(Bk.Term, T, U, eT) : Typed<ds, G, s, _>
  Typed{U, g, RC.fits_refl(ds, U)}

def Typed.fits(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, +M: Bk.Term, -T: Bk.Term, x: Typed<ds, G, t, M>, f: TD.FitsD<ds, M, T>) -> Typed<ds, G, t, T>:
  match x:
    case Typed{U, g, h}:
      Typed{U, g, TD.FitsD.trans{M, h, f}}

def gen(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, +T1: Bk.Term, +t1: {T == T1 : Bk.Term}) -> Typed<ds, G, t, T1>:
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, +eT}:
      typed(ds, G, t, Bk.Term.Var{i}, T1, Ev.Term.shift(A, 1n+i, 0n), et, Equal.trans(Bk.Term, T1, T, Ev.Term.shift(A, 1n+i, 0n), Equal.sym(Bk.Term, T, T1, t1), eT), Unit{})
    case TD.TypedD.ref{+k, +n, +D, +v, +o, +eg, +ec, +et, +eT}:
      typed(ds, G, t, Bk.Term.Ref{k}, T1, D, et, Equal.trans(Bk.Term, T1, T, D, Equal.sym(Bk.Term, T, T1, t1), eT), Unit{})
    case TD.TypedD.typ{+q, +pq, +et, +eT}:
      typed(ds, G, t, Bk.Term.Typ{q}, T1, Th.Term.T1(), et, Equal.trans(Bk.Term, T1, T, Th.Term.T1(), Equal.sym(Bk.Term, T, T1, t1), eT), {==})
    case TD.TypedD.min{+a, +b, +pa, +pb, +et, +eT}:
      typed(ds, G, t, Bk.Term.Min{a, b}, T1, Bk.Term.Enu{Th.Names.quans()}, et, Equal.trans(Bk.Term, T1, T, Bk.Term.Enu{Th.Names.quans()}, Equal.sym(Bk.Term, T, T1, t1), eT), Unit{})
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, +eT}:
      typed(ds, G, t, Bk.Term.All{q, A, B}, T1, Th.Term.T1(), et, Equal.trans(Bk.Term, T1, T, Th.Term.T1(), Equal.sym(Bk.Term, T, T1, t1), eT), {==})
    case TD.TypedD.lam{+q, +p, +A, +B, +f, +el, +pd, +pf, +et, +eT}:
      typed(ds, G, t, Bk.Term.Lam{q, f}, T1, Bk.Term.All{p, A, B}, et, Equal.trans(Bk.Term, T1, T, Bk.Term.All{p, A, B}, Equal.sym(Bk.Term, T, T1, t1), eT), GenLam{p, A, B, el, pd, pf, {==}})
    case TD.TypedD.app{+q, +f, +x, +A, +B, +pf, +px, +et, +eT}:
      typed(ds, G, t, Bk.Term.App{q, f, x}, T1, Ev.Term.inst(B, x), et, Equal.trans(Bk.Term, T1, T, Ev.Term.inst(B, x), Equal.sym(Bk.Term, T, T1, t1), eT), GenApp{A, B, pf, px, {==}})
    case TD.TypedD.sig{+q, +A, +B, +g, +pA, +pB, +et, +eT}:
      typed(ds, G, t, Bk.Term.Sig{q, A, B}, T1, Bk.Term.Typ{g}, et, Equal.trans(Bk.Term, T1, T, Bk.Term.Typ{g}, Equal.sym(Bk.Term, T, T1, t1), eT), GenSig{g, pA, pB, {==}})
    case TD.TypedD.tup{+q, +a, +b, +A, +B, +pa, +pb, +et, +eT}:
      typed(ds, G, t, Bk.Term.Tup{q, a, b}, T1, Bk.Term.Sig{q, A, B}, et, Equal.trans(Bk.Term, T1, T, Bk.Term.Sig{q, A, B}, Equal.sym(Bk.Term, T, T1, t1), eT), GenTup{A, B, pa, pb, {==}})
    case TD.TypedD.prj{+q, +r, +h, +A, +B, +P, +el, +ph, +et, +eT}:
      typed(ds, G, t, Bk.Term.Prj{h}, T1, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, P}, et, Equal.trans(Bk.Term, T1, T, Bk.Term.All{q, Bk.Term.Sig{r, A, B}, P}, Equal.sym(Bk.Term, T, T1, t1), eT), GenPrj{q, r, A, B, P, el, ph, {==}})
    case TD.TypedD.enu{+ks, +et, +eT}:
      typed(ds, G, t, Bk.Term.Enu{ks}, T1, Th.Term.T2(), et, Equal.trans(Bk.Term, T1, T, Th.Term.T2(), Equal.sym(Bk.Term, T, T1, t1), eT), {==})
    case TD.TypedD.lab{+k, +ks, +ek, +et, +eT}:
      typed(ds, G, t, Bk.Term.Lab{k}, T1, Bk.Term.Enu{ks}, et, Equal.trans(Bk.Term, T1, T, Bk.Term.Enu{ks}, Equal.sym(Bk.Term, T, T1, t1), eT), GenLab{ks, ek, {==}})
    case TD.TypedD.mat{+q, +k, +ks, +h, +m, +P, +el, +ek, +ph, +pm, +et, +eT}:
      typed(ds, G, t, Bk.Term.Mat{k, h, m}, T1, Bk.Term.All{q, Bk.Term.Enu{ks}, P}, et, Equal.trans(Bk.Term, T1, T, Bk.Term.All{q, Bk.Term.Enu{ks}, P}, Equal.sym(Bk.Term, T, T1, t1), eT), GenMat{q, ks, P, el, ek, ph, pm, {==}})
    case TD.TypedD.efq{+q, +P, +el, +et, +eT}:
      typed(ds, G, t, Bk.Term.Efq{}, T1, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, P}, et, Equal.trans(Bk.Term, T1, T, Bk.Term.All{q, Bk.Term.Enu{Nil{}}, P}, Equal.sym(Bk.Term, T, T1, t1), eT), GenEfq{q, P, el, {==}})
    case TD.TypedD.eql{+a, +b, +A, +pA, +pa, +pb, +et, +eT}:
      typed(ds, G, t, Bk.Term.Eql{a, b, A}, T1, Th.Term.T2(), et, Equal.trans(Bk.Term, T1, T, Th.Term.T2(), Equal.sym(Bk.Term, T, T1, t1), eT), {==})
    case TD.TypedD.rfl{+a, +b, +A, +c, +et, +eT}:
      typed(ds, G, t, Bk.Term.Rfl{}, T1, Bk.Term.Eql{a, b, A}, et, Equal.trans(Bk.Term, T1, T, Bk.Term.Eql{a, b, A}, Equal.sym(Bk.Term, T, T1, t1), eT), GenRfl{a, b, A, c, {==}})
    case TD.TypedD.ann{+x, +pT, +px, +et}:
      typed(ds, G, t, Bk.Term.Ann{x, T}, T1, T1, et, {==}, Unit{})
    case TD.TypedD.lett{+q, +v, +V, +f, +pv, +pd, +pf, +et}:
      typed(ds, G, t, Bk.Term.Let{q, v, f}, T1, T1, et, {==}, Unit{})
    case TD.TypedD.rwt{+e, +P, +f, +a, +b, +A, +pe, +pP, +pt, +pf, +et}:
      typed(ds, G, t, Bk.Term.Rwt{e, P, f}, T1, T1, et, {==}, Unit{})
    case TD.TypedD.conv{+U, +q, +c}:
      Typed.fits(ds, G, t, U, T1, gen(ds, G, t, U, q, U, {==}), (%t1 : TD.FitsD<ds, U, _>; c))

type GenVar<-G: List<&2, Bk.Term>, -i: Nat> is Data:
  GenVar{i0: Nat, A: Bk.Term, ei: {i == i0 : Nat}, eg: {Th.Ctx.get(G, i0) == Some{A} : Maybe<Bk.Term>}}

type GenRef<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -T: Bk.Term> is Data:
  GenRef{n: List<&2, Word(8n)>, D: Bk.Term, v: Bk.Term, o: Bool, eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>}, fit: TD.FitsD<ds, D, T>}

type GenAll<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -q: Bk.Quan, -A: Bk.Term, -B: Bk.Term> is Data:
  GenAll{pA: TD.TypedD<ds, G, A, Th.Term.kindof(q, Th.Term.T1())>, pB: TD.TypedD<ds, Con{A, G}, B, Th.Term.T1()>}

type GenEql<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -a: Bk.Term, -b: Bk.Term, -A: Bk.Term> is Data:
  GenEql{pa: TD.TypedD<ds, G, a, A>, pb: TD.TypedD<ds, G, b, A>}

def Head(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, t: Bk.Term, -T: Bk.Term) -> Data:
  match t:
    case Bk.Term.Var{i}: GenVar<G, i>
    case Bk.Term.Ref{k}: GenRef<ds, k, T>
    case Bk.Term.All{q, A, B}: GenAll<ds, G, q, A, B>
    case Bk.Term.Eql{a, b, A}: GenEql<ds, G, a, b, A>
    case _: Unit

def head_mk(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -s: Bk.Term, -T: Bk.Term, et: {t == s : Bk.Term}, h: Head(ds, G, s, T)) -> Head(ds, G, t, T):
  %Equal.sym(Bk.Term, t, s, et) : Head(ds, G, _, T)
  h

def head(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term, p: TD.TypedD<ds, G, t, T>, -T1: Bk.Term, f: @-X: Bk.Term -> TD.FitsD<ds, X, T> -> TD.FitsD<ds, X, T1>) -> Head(ds, G, t, T1):
  match p:
    case TD.TypedD.var{+i, +A, +eg, +et, _}: head_mk(ds, G, t, Bk.Term.Var{i}, T1, et, GenVar{i, A, {==}, eg})
    case TD.TypedD.ref{+k, +n, +D, +v, +o, +eg, _, +et, +eT}: head_mk(ds, G, t, Bk.Term.Ref{k}, T1, et, GenRef{n, D, v, o, eg, f(D, (%Equal.sym(Bk.Term, T, D, eT) : TD.FitsD<ds, D, _>; RC.fits_refl(ds, D)))})
    case TD.TypedD.all{+q, +A, +B, +pA, +pB, +et, _}: head_mk(ds, G, t, Bk.Term.All{q, A, B}, T1, et, GenAll{pA, pB})
    case TD.TypedD.eql{+a, +b, +A, _, +pa, +pb, +et, _}: head_mk(ds, G, t, Bk.Term.Eql{a, b, A}, T1, et, GenEql{pa, pb})
    case TD.TypedD.typ{+q, _, +et, _}: head_mk(ds, G, t, Bk.Term.Typ{q}, T1, et, Unit{})
    case TD.TypedD.min{+a, +b, _, _, +et, _}: head_mk(ds, G, t, Bk.Term.Min{a, b}, T1, et, Unit{})
    case TD.TypedD.lam{+q, _, _, _, +f, _, _, _, +et, _}: head_mk(ds, G, t, Bk.Term.Lam{q, f}, T1, et, Unit{})
    case TD.TypedD.app{+q, +f, +x, _, _, _, _, +et, _}: head_mk(ds, G, t, Bk.Term.App{q, f, x}, T1, et, Unit{})
    case TD.TypedD.sig{+q, +A, +B, _, _, _, +et, _}: head_mk(ds, G, t, Bk.Term.Sig{q, A, B}, T1, et, Unit{})
    case TD.TypedD.tup{+q, +a, +b, _, _, _, _, +et, _}: head_mk(ds, G, t, Bk.Term.Tup{q, a, b}, T1, et, Unit{})
    case TD.TypedD.prj{_, _, +h, _, _, _, _, _, +et, _}: head_mk(ds, G, t, Bk.Term.Prj{h}, T1, et, Unit{})
    case TD.TypedD.enu{+ks, +et, _}: head_mk(ds, G, t, Bk.Term.Enu{ks}, T1, et, Unit{})
    case TD.TypedD.lab{+k, _, _, +et, _}: head_mk(ds, G, t, Bk.Term.Lab{k}, T1, et, Unit{})
    case TD.TypedD.mat{_, +k, _, +h, +m, _, _, _, _, _, +et, _}: head_mk(ds, G, t, Bk.Term.Mat{k, h, m}, T1, et, Unit{})
    case TD.TypedD.efq{_, _, _, +et, _}: head_mk(ds, G, t, Bk.Term.Efq{}, T1, et, Unit{})
    case TD.TypedD.rfl{_, _, _, _, +et, _}: head_mk(ds, G, t, Bk.Term.Rfl{}, T1, et, Unit{})
    case TD.TypedD.ann{+x, _, _, +et}: head_mk(ds, G, t, Bk.Term.Ann{x, T}, T1, et, Unit{})
    case TD.TypedD.lett{+q, +v, _, +f, _, _, _, +et}: head_mk(ds, G, t, Bk.Term.Let{q, v, f}, T1, et, Unit{})
    case TD.TypedD.rwt{+e, +P, +f, _, _, _, _, _, _, _, +et}: head_mk(ds, G, t, Bk.Term.Rwt{e, P, f}, T1, et, Unit{})
    case TD.TypedD.conv{+U, +q, +c}: head(ds, G, t, U, q, T1, X => g => f(X, TD.FitsD.trans{U, g, c}))
