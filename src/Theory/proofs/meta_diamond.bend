import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ./par.bend as P
import ./meta_par.bend as MP
import ../../Book/proofs/view_term.bend as Vt
import ../../Shared/proofs/nums.bend as Nu

# Confluence
# ==========
#
# bend/bend2/bendtt.lean, S2: Takahashi's complete development (dev, triangle), the strip
# lemma, the diamond property and confluence.

# The complete development
# ------------------------

def Dev.if(b: Bool, x: Bk.Term, y: Bk.Term) -> Bk.Term:
  match b:
    case True{}: x
    case False{}: y

def Dev.ref(m: Maybe<Bk.Def>, k: List<&2, Word(8n)>) -> Bk.Term:
  match m:
    case None{}: Bk.Term.Ref{k}
    case Some{Bk.Def{_, _, +v, _}}: Dev.if(Th.Term.is_closed(v, 0n), v, Bk.Term.Ref{k})

def Dev.beta(q: Bk.Quan, df: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match df:
    case Bk.Term.Lam{_, g}: Ev.Term.inst(g, dx)
    case o: Bk.Term.App{q, o, dx}

def Dev.split(+q: Bk.Quan, r: Bk.Quan, df: Bk.Term, da: Bk.Term, db: Bk.Term) -> Bk.Term:
  match df:
    case Bk.Term.Prj{h}: Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h, da}, db}
    case o: Bk.Term.App{q, o, Bk.Term.Tup{r, da, db}}

def Dev.prj(q: Bk.Quan, df: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match dx:
    case Bk.Term.Tup{r, a, b}: Dev.split(q, r, df, a, b)
    case o: Bk.Term.App{q, df, o}

def Dev.case(q: Bk.Quan, +j: List<&2, Word(8n)>, df: Bk.Term) -> Bk.Term:
  match df:
    case Bk.Term.Mat{k, h, m}: Dev.if(Sd.Name.is_eq(j, k), h, Bk.Term.App{q, m, Bk.Term.Lab{j}})
    case o: Bk.Term.App{q, o, Bk.Term.Lab{j}}

def Dev.prjx(q: Bk.Quan, df: Bk.Term, x: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match x:
    case Bk.Term.Tup{_, _, _}: Dev.prj(q, df, dx)
    case _: Bk.Term.App{q, df, dx}

def Dev.mat(q: Bk.Quan, df: Bk.Term, x: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match x:
    case Bk.Term.Lab{j}: Dev.case(q, j, df)
    case _: Bk.Term.App{q, df, dx}

# the development of an application, from the developments of its parts
def Dev.app(q: Bk.Quan, f: Bk.Term, x: Bk.Term, df: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match f:
    case Bk.Term.Lam{_, _}: Dev.beta(q, df, dx)
    case Bk.Term.Prj{_}: Dev.prjx(q, df, x, dx)
    case Bk.Term.Mat{_, _, _}: Dev.mat(q, df, x, dx)
    case _: Bk.Term.App{q, df, dx}

def Dev.rwt(e: Bk.Term, de: Bk.Term, dP: Bk.Term, df: Bk.Term) -> Bk.Term:
  match e:
    case Bk.Term.Rfl{}: df
    case _: Bk.Term.Rwt{de, dP, df}

# each redex of t, at once (Lean: Term.dev)
def dev(+ds: List<&2, Bk.Def>, t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Var{i}: Bk.Term.Var{i}
    case Bk.Term.Ref{+k}: Dev.ref(Ev.Book.get(ds, k), k)
    case Bk.Term.Ann{x, _}: dev(ds, x)
    case Bk.Term.Let{_, v, f}: Ev.Term.inst(dev(ds, f), dev(ds, v))
    case Bk.Term.Typ{q}: Bk.Term.Typ{dev(ds, q)}
    case Bk.Term.Min{a, b}: Th.Term.qmin(dev(ds, a), dev(ds, b))
    case Bk.Term.All{q, A, B}: Bk.Term.All{q, dev(ds, A), dev(ds, B)}
    case Bk.Term.Lam{q, f}: Bk.Term.Lam{Th.Quan.lin(q), dev(ds, f)}
    case Bk.Term.App{q, +f, +x}: Dev.app(q, f, x, dev(ds, f), dev(ds, x))
    case Bk.Term.Sig{q, A, B}: Bk.Term.Sig{q, dev(ds, A), dev(ds, B)}
    case Bk.Term.Tup{q, a, b}: Bk.Term.Tup{q, dev(ds, a), dev(ds, b)}
    case Bk.Term.Prj{h}: Bk.Term.Prj{dev(ds, h)}
    case Bk.Term.Enu{ks}: Bk.Term.Enu{ks}
    case Bk.Term.Lab{k}: Bk.Term.Lab{k}
    case Bk.Term.Mat{k, h, m}: Bk.Term.Mat{k, dev(ds, h), dev(ds, m)}
    case Bk.Term.Efq{}: Bk.Term.Efq{}
    case Bk.Term.Eql{a, b, A}: Bk.Term.Eql{dev(ds, a), dev(ds, b), dev(ds, A)}
    case Bk.Term.Rfl{}: Bk.Term.Rfl{}
    case Bk.Term.Rwt{+e, P, f}: Dev.rwt(e, dev(ds, e), dev(ds, P), dev(ds, f))

# A step from a known form
# ------------------------

def Un.lam(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Lam{_, f}: f
    case o: o

def Un.prj(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Prj{h}: h
    case o: o

def Un.tup.q(t: Bk.Term) -> Bk.Quan:
  match t:
    case Bk.Term.Tup{q, _, _}: q
    case o: Bk.Quan.Q0{}

def Un.tup.a(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, a, _}: a
    case o: o

def Un.tup.b(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Tup{_, _, b}: b
    case o: o

def Un.mat.k(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Mat{k, _, _}: k
    case o: Nil{}

def Un.mat.h(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Mat{_, h, _}: h
    case o: o

def Un.mat.m(t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Mat{_, _, m}: m
    case o: o

def Un.lab(t: Bk.Term) -> List<&2, Word(8n)>:
  match t:
    case Bk.Term.Lab{k}: k
    case o: Nil{}

def dev_tag(t: Bk.Term) -> Nat:
  match t:
    case Bk.Term.Lam{_, _}: 1n
    case Bk.Term.Prj{_}: 2n
    case Bk.Term.Tup{_, _, _}: 3n
    case Bk.Term.Mat{_, _, _}: 4n
    case Bk.Term.Lab{_}: 5n
    case Bk.Term.Rfl{}: 6n
    case _: 0n

def tag_bad(-G: Type, -t: Bk.Term, -s: Bk.Term, -n: Nat, e: {t == s : Bk.Term}, h: {Nat.is_eq(dev_tag(t), n) == False{} : Bool}, g: {dev_tag(s) == n : Nat}, r: {Nat.is_eq(n, n) == True{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_eq(dev_tag(s), n), True{}, (%e : {False{} == Nat.is_eq(dev_tag(_), n) : Bool}; Equal.sym(Bool, Nat.is_eq(dev_tag(t), n), False{}, h)), (%Equal.sym(Nat, dev_tag(s), n, g) : {Nat.is_eq(_, n) == True{} : Bool}; r)))

def zero_ne(-G: Type, -n: Nat, h: {n == 0n : Nat}, f: {Nat.is_eq(n, 0n) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Nat.is_eq(0n, 0n), True{}, (%h : {False{} == Nat.is_eq(_, 0n) : Bool}; Equal.sym(Bool, Nat.is_eq(n, 0n), False{}, f)), {==}))

type ParHead<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Type:
  ParHead.lam{q: Bk.Quan, p: Bk.Quan, f: Bk.Term, f2: Bk.Term, pf: Th.Par<ds, f, f2>, et: {t == Bk.Term.Lam{q, f} : Bk.Term}, eu: {u == Bk.Term.Lam{p, f2} : Bk.Term}}
  ParHead.prj{h: Bk.Term, h2: Bk.Term, ph: Th.Par<ds, h, h2>, et: {t == Bk.Term.Prj{h} : Bk.Term}, eu: {u == Bk.Term.Prj{h2} : Bk.Term}}
  ParHead.tup{q: Bk.Quan, a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, pa: Th.Par<ds, a, a2>, pb: Th.Par<ds, b, b2>, et: {t == Bk.Term.Tup{q, a, b} : Bk.Term}, eu: {u == Bk.Term.Tup{q, a2, b2} : Bk.Term}}
  ParHead.mat{k: List<&2, Word(8n)>, h: Bk.Term, h2: Bk.Term, m: Bk.Term, m2: Bk.Term, ph: Th.Par<ds, h, h2>, pm: Th.Par<ds, m, m2>, et: {t == Bk.Term.Mat{k, h, m} : Bk.Term}, eu: {u == Bk.Term.Mat{k, h2, m2} : Bk.Term}}
  ParHead.lab{k: List<&2, Word(8n)>, et: {t == Bk.Term.Lab{k} : Bk.Term}, eu: {u == Bk.Term.Lab{k} : Bk.Term}}
  ParHead.rfl{et: {t == Bk.Term.Rfl{} : Bk.Term}, eu: {u == Bk.Term.Rfl{} : Bk.Term}}
  ParHead.other{s: Bk.Term, et: {t == s : Bk.Term}, no: {dev_tag(s) == 0n : Nat}}

def Par.head(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, p: Th.Par<ds, t, u>) -> ParHead<ds, t, u>:
  match p:
    case Th.Par.lam{+q, +p0, +f, +f2, pf, _, +et, +eu}: ParHead.lam{q, p0, f, f2, pf, et, eu}
    case Th.Par.prj{+h, +h2, ph, +et, +eu}: ParHead.prj{h, h2, ph, et, eu}
    case Th.Par.tup{+q, +a, +a2, +b, +b2, pa, pb, +et, +eu}: ParHead.tup{q, a, a2, b, b2, pa, pb, et, eu}
    case Th.Par.mat{+k, +h, +h2, +m, +m2, ph, pm, +et, +eu}: ParHead.mat{k, h, h2, m, m2, ph, pm, et, eu}
    case Th.Par.lab{+k, +et, +eu}: ParHead.lab{k, et, eu}
    case Th.Par.rfl{+et, +eu}: ParHead.rfl{et, eu}
    case Th.Par.var{+i, +et, _}: ParHead.other{Bk.Term.Var{i}, et, {==}}
    case Th.Par.ref{+k, +et, _}: ParHead.other{Bk.Term.Ref{k}, et, {==}}
    case Th.Par.ann{+x, _, +T, _, _, _, +et, _}: ParHead.other{Bk.Term.Ann{x, T}, et, {==}}
    case Th.Par.lett{+q, +v, _, +f, _, _, _, +et, _}: ParHead.other{Bk.Term.Let{q, v, f}, et, {==}}
    case Th.Par.typ{+q, _, _, +et, _}: ParHead.other{Bk.Term.Typ{q}, et, {==}}
    case Th.Par.min{+a, _, +b, _, _, _, +et, _}: ParHead.other{Bk.Term.Min{a, b}, et, {==}}
    case Th.Par.all{+q, +A, _, +B, _, _, _, +et, _}: ParHead.other{Bk.Term.All{q, A, B}, et, {==}}
    case Th.Par.app{+q, +f, _, +x, _, _, _, +et, _}: ParHead.other{Bk.Term.App{q, f, x}, et, {==}}
    case Th.Par.sig{+q, +A, _, +B, _, _, _, +et, _}: ParHead.other{Bk.Term.Sig{q, A, B}, et, {==}}
    case Th.Par.enu{+ks, +et, _}: ParHead.other{Bk.Term.Enu{ks}, et, {==}}
    case Th.Par.efq{+et, _}: ParHead.other{Bk.Term.Efq{}, et, {==}}
    case Th.Par.eql{+a, _, +b, _, +T, _, _, _, _, +et, _}: ParHead.other{Bk.Term.Eql{a, b, T}, et, {==}}
    case Th.Par.rwt{+e, _, +P, _, +f, _, _, _, _, +et, _}: ParHead.other{Bk.Term.Rwt{e, P, f}, et, {==}}
    case Th.Par.delta{+k, _, _, _, _, _, +et}: ParHead.other{Bk.Term.Ref{k}, et, {==}}
    case Th.Par.unann{+x, +T, _, +et}: ParHead.other{Bk.Term.Ann{x, T}, et, {==}}
    case Th.Par.unlet{+q, +v, _, +f, _, _, _, +et, _}: ParHead.other{Bk.Term.Let{q, v, f}, et, {==}}
    case Th.Par.beta{+q, +p0, +f, _, +x, _, _, _, +et, _}: ParHead.other{Bk.Term.App{q, Bk.Term.Lam{p0, f}, x}, et, {==}}
    case Th.Par.split{+q, +r, +h, _, +a, _, +b, _, _, _, _, +et, _}: ParHead.other{Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et, {==}}
    case Th.Par.hit{+q, +k, +h, +m, _, +et}: ParHead.other{Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et, {==}}
    case Th.Par.miss{+q, +j, +k, +h, +m, _, _, _, +et, _}: ParHead.other{Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et, {==}}
    case Th.Par.cast{+P, +f, _, +et}: ParHead.other{Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, et, {==}}
    case Th.Par.meet{+a, _, +b, _, _, _, +et, _}: ParHead.other{Bk.Term.Min{a, b}, et, {==}}

type InvLam<-ds: List<&2, Bk.Def>, -g: Bk.Term, -u: Bk.Term> is Type:
  InvLam{p: Bk.Quan, G: Bk.Term, pg: Th.Par<ds, g, G>, e: {u == Bk.Term.Lam{p, G} : Bk.Term}}

type InvPrj<-ds: List<&2, Bk.Def>, -h: Bk.Term, -u: Bk.Term> is Type:
  InvPrj{H: Bk.Term, ph: Th.Par<ds, h, H>, e: {u == Bk.Term.Prj{H} : Bk.Term}}

type InvTup<-ds: List<&2, Bk.Def>, -r: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term> is Type:
  InvTup{A: Bk.Term, B: Bk.Term, pa: Th.Par<ds, a, A>, pb: Th.Par<ds, b, B>, e: {u == Bk.Term.Tup{r, A, B} : Bk.Term}}

type InvMat<-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, -u: Bk.Term> is Type:
  InvMat{H: Bk.Term, M: Bk.Term, ph: Th.Par<ds, h, H>, pm: Th.Par<ds, m, M>, e: {u == Bk.Term.Mat{k, H, M} : Bk.Term}}

def Inv.lam.go(-ds: List<&2, Bk.Def>, -q0: Bk.Quan, -g: Bk.Term, -u: Bk.Term, v: ParHead<ds, Bk.Term.Lam{q0, g}, u>) -> InvLam<ds, g, u>:
  match v:
    case ParHead.lam{+q, +p, +f, +f2, pf, +et, +eu}: InvLam{p, f2, (%Equal.cong(Bk.Term, Bk.Term, s => Un.lam(s), Bk.Term.Lam{q, f}, Bk.Term.Lam{q0, g}, Equal.sym(Bk.Term, Bk.Term.Lam{q0, g}, Bk.Term.Lam{q, f}, et)) : Th.Par<ds, _, f2>; pf), eu}
    case ParHead.prj{+h, _, _, et, _}: tag_bad(InvLam<ds, g, u>, Bk.Term.Lam{q0, g}, Bk.Term.Prj{h}, 2n, et, {==}, {==}, {==})
    case ParHead.tup{+q, +a, _, +b, _, _, _, et, _}: tag_bad(InvLam<ds, g, u>, Bk.Term.Lam{q0, g}, Bk.Term.Tup{q, a, b}, 3n, et, {==}, {==}, {==})
    case ParHead.mat{+k, +h, _, +m, _, _, _, et, _}: tag_bad(InvLam<ds, g, u>, Bk.Term.Lam{q0, g}, Bk.Term.Mat{k, h, m}, 4n, et, {==}, {==}, {==})
    case ParHead.lab{+k, et, _}: tag_bad(InvLam<ds, g, u>, Bk.Term.Lam{q0, g}, Bk.Term.Lab{k}, 5n, et, {==}, {==}, {==})
    case ParHead.rfl{et, _}: tag_bad(InvLam<ds, g, u>, Bk.Term.Lam{q0, g}, Bk.Term.Rfl{}, 6n, et, {==}, {==}, {==})
    case ParHead.other{s, et, no}: tag_bad(InvLam<ds, g, u>, Bk.Term.Lam{q0, g}, s, 0n, et, {==}, no, {==})

def Inv.lam(-ds: List<&2, Bk.Def>, -q0: Bk.Quan, -g: Bk.Term, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Lam{q0, g}, u>) -> InvLam<ds, g, u>:
  Inv.lam.go(ds, q0, g, u, Par.head(ds, Bk.Term.Lam{q0, g}, u, p))

def Inv.prj.go(-ds: List<&2, Bk.Def>, -h: Bk.Term, -u: Bk.Term, v: ParHead<ds, Bk.Term.Prj{h}, u>) -> InvPrj<ds, h, u>:
  match v:
    case ParHead.prj{+yh, +yh2, ph, +et, +eu}: InvPrj{yh2, (%Equal.cong(Bk.Term, Bk.Term, s => Un.prj(s), Bk.Term.Prj{yh}, Bk.Term.Prj{h}, Equal.sym(Bk.Term, Bk.Term.Prj{h}, Bk.Term.Prj{yh}, et)) : Th.Par<ds, _, yh2>; ph), eu}
    case ParHead.lam{+q, _, +f, _, _, et, _}: tag_bad(InvPrj<ds, h, u>, Bk.Term.Prj{h}, Bk.Term.Lam{q, f}, 1n, et, {==}, {==}, {==})
    case ParHead.tup{+q, +a, _, +b, _, _, _, et, _}: tag_bad(InvPrj<ds, h, u>, Bk.Term.Prj{h}, Bk.Term.Tup{q, a, b}, 3n, et, {==}, {==}, {==})
    case ParHead.mat{+k, +yh, _, +m, _, _, _, et, _}: tag_bad(InvPrj<ds, h, u>, Bk.Term.Prj{h}, Bk.Term.Mat{k, yh, m}, 4n, et, {==}, {==}, {==})
    case ParHead.lab{+k, et, _}: tag_bad(InvPrj<ds, h, u>, Bk.Term.Prj{h}, Bk.Term.Lab{k}, 5n, et, {==}, {==}, {==})
    case ParHead.rfl{et, _}: tag_bad(InvPrj<ds, h, u>, Bk.Term.Prj{h}, Bk.Term.Rfl{}, 6n, et, {==}, {==}, {==})
    case ParHead.other{s, et, no}: tag_bad(InvPrj<ds, h, u>, Bk.Term.Prj{h}, s, 0n, et, {==}, no, {==})

def Inv.prj(-ds: List<&2, Bk.Def>, -h: Bk.Term, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Prj{h}, u>) -> InvPrj<ds, h, u>:
  Inv.prj.go(ds, h, u, Par.head(ds, Bk.Term.Prj{h}, u, p))

def Inv.tup.go(-ds: List<&2, Bk.Def>, -r: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term, v: ParHead<ds, Bk.Term.Tup{r, a, b}, u>) -> InvTup<ds, r, a, b, u>:
  match v:
    case ParHead.tup{+yq, +ya, +ya2, +yb, +yb2, pa, pb, +et, +eu}: InvTup{ya2, yb2, (%Equal.cong(Bk.Term, Bk.Term, s => Un.tup.a(s), Bk.Term.Tup{yq, ya, yb}, Bk.Term.Tup{r, a, b}, Equal.sym(Bk.Term, Bk.Term.Tup{r, a, b}, Bk.Term.Tup{yq, ya, yb}, et)) : Th.Par<ds, _, ya2>; pa), (%Equal.cong(Bk.Term, Bk.Term, s => Un.tup.b(s), Bk.Term.Tup{yq, ya, yb}, Bk.Term.Tup{r, a, b}, Equal.sym(Bk.Term, Bk.Term.Tup{r, a, b}, Bk.Term.Tup{yq, ya, yb}, et)) : Th.Par<ds, _, yb2>; pb), (%Equal.cong(Bk.Term, Bk.Quan, s => Un.tup.q(s), Bk.Term.Tup{yq, ya, yb}, Bk.Term.Tup{r, a, b}, Equal.sym(Bk.Term, Bk.Term.Tup{r, a, b}, Bk.Term.Tup{yq, ya, yb}, et)) : {u == Bk.Term.Tup{_, ya2, yb2} : Bk.Term}; eu)}
    case ParHead.lam{+q, _, +f, _, _, et, _}: tag_bad(InvTup<ds, r, a, b, u>, Bk.Term.Tup{r, a, b}, Bk.Term.Lam{q, f}, 1n, et, {==}, {==}, {==})
    case ParHead.prj{+h, _, _, et, _}: tag_bad(InvTup<ds, r, a, b, u>, Bk.Term.Tup{r, a, b}, Bk.Term.Prj{h}, 2n, et, {==}, {==}, {==})
    case ParHead.mat{+k, +h, _, +m, _, _, _, et, _}: tag_bad(InvTup<ds, r, a, b, u>, Bk.Term.Tup{r, a, b}, Bk.Term.Mat{k, h, m}, 4n, et, {==}, {==}, {==})
    case ParHead.lab{+k, et, _}: tag_bad(InvTup<ds, r, a, b, u>, Bk.Term.Tup{r, a, b}, Bk.Term.Lab{k}, 5n, et, {==}, {==}, {==})
    case ParHead.rfl{et, _}: tag_bad(InvTup<ds, r, a, b, u>, Bk.Term.Tup{r, a, b}, Bk.Term.Rfl{}, 6n, et, {==}, {==}, {==})
    case ParHead.other{s, et, no}: tag_bad(InvTup<ds, r, a, b, u>, Bk.Term.Tup{r, a, b}, s, 0n, et, {==}, no, {==})

def Inv.tup(-ds: List<&2, Bk.Def>, -r: Bk.Quan, -a: Bk.Term, -b: Bk.Term, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Tup{r, a, b}, u>) -> InvTup<ds, r, a, b, u>:
  Inv.tup.go(ds, r, a, b, u, Par.head(ds, Bk.Term.Tup{r, a, b}, u, p))

def Inv.mat.go(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, -u: Bk.Term, v: ParHead<ds, Bk.Term.Mat{k, h, m}, u>) -> InvMat<ds, k, h, m, u>:
  match v:
    case ParHead.mat{+yk, +yh, +yh2, +ym, +ym2, ph, pm, +et, +eu}: InvMat{yh2, ym2, (%Equal.cong(Bk.Term, Bk.Term, s => Un.mat.h(s), Bk.Term.Mat{yk, yh, ym}, Bk.Term.Mat{k, h, m}, Equal.sym(Bk.Term, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{yk, yh, ym}, et)) : Th.Par<ds, _, yh2>; ph), (%Equal.cong(Bk.Term, Bk.Term, s => Un.mat.m(s), Bk.Term.Mat{yk, yh, ym}, Bk.Term.Mat{k, h, m}, Equal.sym(Bk.Term, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{yk, yh, ym}, et)) : Th.Par<ds, _, ym2>; pm), (%Equal.cong(Bk.Term, List<&2, Word(8n)>, s => Un.mat.k(s), Bk.Term.Mat{yk, yh, ym}, Bk.Term.Mat{k, h, m}, Equal.sym(Bk.Term, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{yk, yh, ym}, et)) : {u == Bk.Term.Mat{_, yh2, ym2} : Bk.Term}; eu)}
    case ParHead.lam{+q, _, +f, _, _, et, _}: tag_bad(InvMat<ds, k, h, m, u>, Bk.Term.Mat{k, h, m}, Bk.Term.Lam{q, f}, 1n, et, {==}, {==}, {==})
    case ParHead.prj{+yh, _, _, et, _}: tag_bad(InvMat<ds, k, h, m, u>, Bk.Term.Mat{k, h, m}, Bk.Term.Prj{yh}, 2n, et, {==}, {==}, {==})
    case ParHead.tup{+q, +a, _, +b, _, _, _, et, _}: tag_bad(InvMat<ds, k, h, m, u>, Bk.Term.Mat{k, h, m}, Bk.Term.Tup{q, a, b}, 3n, et, {==}, {==}, {==})
    case ParHead.lab{+yk, et, _}: tag_bad(InvMat<ds, k, h, m, u>, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{yk}, 5n, et, {==}, {==}, {==})
    case ParHead.rfl{et, _}: tag_bad(InvMat<ds, k, h, m, u>, Bk.Term.Mat{k, h, m}, Bk.Term.Rfl{}, 6n, et, {==}, {==}, {==})
    case ParHead.other{s, et, no}: tag_bad(InvMat<ds, k, h, m, u>, Bk.Term.Mat{k, h, m}, s, 0n, et, {==}, no, {==})

def Inv.mat(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -h: Bk.Term, -m: Bk.Term, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Mat{k, h, m}, u>) -> InvMat<ds, k, h, m, u>:
  Inv.mat.go(ds, k, h, m, u, Par.head(ds, Bk.Term.Mat{k, h, m}, u, p))

def Inv.lab.go(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -u: Bk.Term, v: ParHead<ds, Bk.Term.Lab{k}, u>) -> {u == Bk.Term.Lab{k} : Bk.Term}:
  match v:
    case ParHead.lab{+yk, +et, +eu}: (%Equal.cong(Bk.Term, List<&2, Word(8n)>, s => Un.lab(s), Bk.Term.Lab{yk}, Bk.Term.Lab{k}, Equal.sym(Bk.Term, Bk.Term.Lab{k}, Bk.Term.Lab{yk}, et)) : {u == Bk.Term.Lab{_} : Bk.Term}; eu)
    case ParHead.lam{+q, _, +f, _, _, et, _}: tag_bad({u == Bk.Term.Lab{k} : Bk.Term}, Bk.Term.Lab{k}, Bk.Term.Lam{q, f}, 1n, et, {==}, {==}, {==})
    case ParHead.prj{+h, _, _, et, _}: tag_bad({u == Bk.Term.Lab{k} : Bk.Term}, Bk.Term.Lab{k}, Bk.Term.Prj{h}, 2n, et, {==}, {==}, {==})
    case ParHead.tup{+q, +a, _, +b, _, _, _, et, _}: tag_bad({u == Bk.Term.Lab{k} : Bk.Term}, Bk.Term.Lab{k}, Bk.Term.Tup{q, a, b}, 3n, et, {==}, {==}, {==})
    case ParHead.mat{+yk, +h, _, +m, _, _, _, et, _}: tag_bad({u == Bk.Term.Lab{k} : Bk.Term}, Bk.Term.Lab{k}, Bk.Term.Mat{yk, h, m}, 4n, et, {==}, {==}, {==})
    case ParHead.rfl{et, _}: tag_bad({u == Bk.Term.Lab{k} : Bk.Term}, Bk.Term.Lab{k}, Bk.Term.Rfl{}, 6n, et, {==}, {==}, {==})
    case ParHead.other{s, et, no}: tag_bad({u == Bk.Term.Lab{k} : Bk.Term}, Bk.Term.Lab{k}, s, 0n, et, {==}, no, {==})

def Inv.lab(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -u: Bk.Term, p: Th.Par<ds, Bk.Term.Lab{k}, u>) -> {u == Bk.Term.Lab{k} : Bk.Term}:
  Inv.lab.go(ds, k, u, Par.head(ds, Bk.Term.Lab{k}, u, p))

# The triangle
# ------------

def Tri.beta(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +p: Bk.Quan, +g2: Bk.Term, +x2: Bk.Term, -DF: Bk.Term, +DX: Bk.Term, i: InvLam<ds, g2, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Lam{p, g2}, x2}, Dev.beta(q, DF, DX)>:
  match i:
    case InvLam{+p2, +G, pg, e}: %Equal.sym(Bk.Term, DF, Bk.Term.Lam{p2, G}, e) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Lam{p, g2}, x2}, Dev.beta(q, _, DX)>; Th.Par.beta{q, p, g2, G, x2, DX, pg, ihx, {==}, {==}}

def Tri.split(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +r: Bk.Quan, +h2: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, -DF: Bk.Term, -DX: Bk.Term, i1: InvPrj<ds, h2, DF>, i2: InvTup<ds, r, a2, b2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, Bk.Term.Tup{r, a2, b2}}, Dev.prj(q, DF, DX)>:
  match i1 i2:
    case InvPrj{+H, ph, e1} InvTup{+A, +B, pa, pb, e2}:
      %Equal.sym(Bk.Term, DF, Bk.Term.Prj{H}, e1) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, Bk.Term.Tup{r, a2, b2}}, Dev.prj(q, _, DX)>
      %Equal.sym(Bk.Term, DX, Bk.Term.Tup{r, A, B}, e2) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, Bk.Term.Tup{r, a2, b2}}, Dev.prj(q, Bk.Term.Prj{H}, _)>
      Th.Par.split{q, r, h2, H, a2, A, b2, B, ph, pa, pb, {==}, {==}}

def Tri.case.if(b: Bool, -ds: List<&2, Bk.Def>, +q: Bk.Quan, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, +H: Bk.Term, +M: Bk.Term, ph: Th.Par<ds, h2, H>, pm: Th.Par<ds, m2, M>, +hb: {b == Sd.Name.is_eq(j, k) : Bool}) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{j}}, Dev.if(b, H, Bk.Term.App{q, M, Bk.Term.Lab{j}})>:
  match b:
    case True{}: %Equal.sym(List<&2, Word(8n)>, j, k, Pk.name.eq(j, k, Equal.sym(Bool, True{}, Sd.Name.is_eq(j, k), hb))) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{_}}, H>; Th.Par.hit{q, k, h2, m2, ph, {==}}
    case False{}: Th.Par.miss{q, j, k, h2, m2, M, pm, Equal.sym(Bool, False{}, Sd.Name.is_eq(j, k), hb), {==}, {==}}

def Tri.case(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, -DF: Bk.Term, i: InvMat<ds, k, h2, m2, DF>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{j}}, Dev.case(q, j, DF)>:
  match i:
    case InvMat{+H, +M, ph, pm, e}: %Equal.sym(Bk.Term, DF, Bk.Term.Mat{k, H, M}, e) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{j}}, Dev.case(q, j, _)>; Tri.case.if(Sd.Name.is_eq(j, k), ds, q, j, k, h2, m2, H, M, ph, pm, {==})

def Tri.ref.if(b: Bool, -ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, e: {Some{Bk.Def{n, T, v, o}} == Ev.Book.get(ds, k) : Maybe<Bk.Def>}, hb: {b == Th.Term.is_closed(v, 0n) : Bool}) -> Th.Par<ds, Bk.Term.Ref{k}, Dev.if(b, v, Bk.Term.Ref{k})>:
  match b:
    case True{}: Th.Par.delta{k, n, T, o, Equal.sym(Maybe<Bk.Def>, Some{Bk.Def{n, T, v, o}}, Ev.Book.get(ds, k), e), Equal.sym(Bool, True{}, Th.Term.is_closed(v, 0n), hb), {==}}
    case False{}: Th.Par.ref{k, {==}, {==}}

def Tri.ref(-ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>, +k: List<&2, Word(8n)>, e: {m == Ev.Book.get(ds, k) : Maybe<Bk.Def>}) -> Th.Par<ds, Bk.Term.Ref{k}, Dev.ref(m, k)>:
  match m:
    case None{}: Th.Par.ref{k, {==}, {==}}
    case Some{Bk.Def{+n, +T, +v, +o}}: Tri.ref.if(Th.Term.is_closed(v, 0n), ds, k, n, T, v, o, e, {==})

def Tri.same(-ds: List<&2, Bk.Def>, -u: Bk.Term, g: MP.Got<u>) -> Th.Par<ds, u, u>:
  match g:
    case MP.Got{+v, e}: %e : Th.Par<ds, _, _>; P.refl(ds, v)

def Tri.lams(p: Bk.Quan, q: Bk.Quan, ep: {Th.Quan.lams_as(p, q) == True{} : Bool}) -> {Th.Quan.lams_as(Th.Quan.lin(q), p) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}: K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q1{}), Bk.Quan.Q0{}) == True{} : Bool}, ep)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}: K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q2{}), Bk.Quan.Q0{}) == True{} : Bool}, ep)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q0{}), Bk.Quan.Q1{}) == True{} : Bool}, ep)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}: K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q0{}), Bk.Quan.Q2{}) == True{} : Bool}, ep)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}: K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q1{}), Bk.Quan.Q2{}) == True{} : Bool}, ep)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: {==}

# the meets of two steps make a step (Lean: qmin_par)
def qmin_par(-ds: List<&2, Bk.Def>, +a: Bk.Term, +A: Bk.Term, +b: Bk.Term, +B: Bk.Term, pa: Th.Par<ds, a, A>, pb: Th.Par<ds, b, B>, v: MP.QV<a, b>) -> Th.Par<ds, Th.Term.qmin(a, b), Th.Term.qmin(A, B)>:
  match v:
    case MP.QV.l2{+ea}:
      %ea : Th.Par<ds, Th.Term.qmin(_, b), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, A, Th.Term.quan(Bk.Quan.Q2{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q2{}), A, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), a, ea) : Th.Par<ds, _, A>; pa))) : Th.Par<ds, b, Th.Term.qmin(_, B)>
      pb
    case MP.QV.r2{+eb}:
      %eb : Th.Par<ds, Th.Term.qmin(a, _), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, B, Th.Term.quan(Bk.Quan.Q2{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q2{}), B, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), b, eb) : Th.Par<ds, _, B>; pb))) : Th.Par<ds, Th.Term.qmin(a, Th.Term.quan(Bk.Quan.Q2{})), Th.Term.qmin(A, _)>
      %MP.qmin_r2(a) : Th.Par<ds, _, Th.Term.qmin(A, Th.Term.quan(Bk.Quan.Q2{}))>
      %MP.qmin_r2(A) : Th.Par<ds, a, _>
      pa
    case MP.QV.l0{+ea}:
      %ea : Th.Par<ds, Th.Term.qmin(_, b), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, A, Th.Term.quan(Bk.Quan.Q0{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q0{}), A, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q0{}), a, ea) : Th.Par<ds, _, A>; pa))) : Th.Par<ds, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), b), Th.Term.qmin(_, B)>
      %MP.qmin_l0(b) : Th.Par<ds, _, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), B)>
      %MP.qmin_l0(B) : Th.Par<ds, Th.Term.quan(Bk.Quan.Q0{}), _>
      Th.Par.lab{Ev.Quan.name(Bk.Quan.Q0{}), {==}, {==}}
    case MP.QV.r0{+eb}:
      %eb : Th.Par<ds, Th.Term.qmin(a, _), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, B, Th.Term.quan(Bk.Quan.Q0{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q0{}), B, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q0{}), b, eb) : Th.Par<ds, _, B>; pb))) : Th.Par<ds, Th.Term.qmin(a, Th.Term.quan(Bk.Quan.Q0{})), Th.Term.qmin(A, _)>
      %MP.qmin_r0(a) : Th.Par<ds, _, Th.Term.qmin(A, Th.Term.quan(Bk.Quan.Q0{}))>
      %MP.qmin_r0(A) : Th.Par<ds, Th.Term.quan(Bk.Quan.Q0{}), _>
      Th.Par.lab{Ev.Quan.name(Bk.Quan.Q0{}), {==}, {==}}
    case MP.QV.b1{+ea, +eb}:
      %ea : Th.Par<ds, Th.Term.qmin(_, b), Th.Term.qmin(A, B)>
      %eb : Th.Par<ds, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, A, Th.Term.quan(Bk.Quan.Q1{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q1{}), A, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q1{}), a, ea) : Th.Par<ds, _, A>; pa))) : Th.Par<ds, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{})), Th.Term.qmin(_, B)>
      %Equal.sym(Bk.Term, B, Th.Term.quan(Bk.Quan.Q1{}), Inv.lab(ds, Ev.Quan.name(Bk.Quan.Q1{}), B, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q1{}), b, eb) : Th.Par<ds, _, B>; pb))) : Th.Par<ds, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), Th.Term.quan(Bk.Quan.Q1{})), Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _)>
      Th.Par.lab{Ev.Quan.name(Bk.Quan.Q1{}), {==}, {==}}
    case MP.QV.min{e}: %e : Th.Par<ds, _, Th.Term.qmin(A, B)>; Th.Par.meet{a, A, b, B, pa, pb, {==}, {==}}

type StepHead<-t: Bk.Term, -u: Bk.Term> is Data:
  StepHead.lam{q: Bk.Quan, p: Bk.Quan, f: Bk.Term, f2: Bk.Term, et: {t == Bk.Term.Lam{q, f} : Bk.Term}, eu: {u == Bk.Term.Lam{p, f2} : Bk.Term}}
  StepHead.prj{h: Bk.Term, h2: Bk.Term, et: {t == Bk.Term.Prj{h} : Bk.Term}, eu: {u == Bk.Term.Prj{h2} : Bk.Term}}
  StepHead.tup{q: Bk.Quan, a: Bk.Term, a2: Bk.Term, b: Bk.Term, b2: Bk.Term, et: {t == Bk.Term.Tup{q, a, b} : Bk.Term}, eu: {u == Bk.Term.Tup{q, a2, b2} : Bk.Term}}
  StepHead.mat{k: List<&2, Word(8n)>, h: Bk.Term, h2: Bk.Term, m: Bk.Term, m2: Bk.Term, et: {t == Bk.Term.Mat{k, h, m} : Bk.Term}, eu: {u == Bk.Term.Mat{k, h2, m2} : Bk.Term}}
  StepHead.lab{k: List<&2, Word(8n)>, et: {t == Bk.Term.Lab{k} : Bk.Term}, eu: {u == Bk.Term.Lab{k} : Bk.Term}}
  StepHead.rfl{et: {t == Bk.Term.Rfl{} : Bk.Term}, eu: {u == Bk.Term.Rfl{} : Bk.Term}}
  StepHead.other{s: Bk.Term, et: {t == s : Bk.Term}, no: {dev_tag(s) == 0n : Nat}}

def Step.head(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: MP.Step<ds, t, u>) -> StepHead<t, u>:
  match s:
    case MP.Step.lam{+q, +p0, +f, +f2, _, _, +et, +eu}: StepHead.lam{q, p0, f, f2, et, eu}
    case MP.Step.prj{+h, +h2, _, +et, +eu}: StepHead.prj{h, h2, et, eu}
    case MP.Step.tup{+q, +a, +a2, +b, +b2, _, _, +et, +eu}: StepHead.tup{q, a, a2, b, b2, et, eu}
    case MP.Step.mat{+k, +h, +h2, +m, +m2, _, _, +et, +eu}: StepHead.mat{k, h, h2, m, m2, et, eu}
    case MP.Step.lab{+k, +et, +eu}: StepHead.lab{k, et, eu}
    case MP.Step.rfl{+et, +eu}: StepHead.rfl{et, eu}
    case MP.Step.var{+i, +et, _}: StepHead.other{Bk.Term.Var{i}, et, {==}}
    case MP.Step.ref{+k, +et, _}: StepHead.other{Bk.Term.Ref{k}, et, {==}}
    case MP.Step.ann{+x, _, +T, _, _, _, +et, _}: StepHead.other{Bk.Term.Ann{x, T}, et, {==}}
    case MP.Step.lett{+q, +v, _, +f, _, _, _, +et, _}: StepHead.other{Bk.Term.Let{q, v, f}, et, {==}}
    case MP.Step.typ{+q, _, _, +et, _}: StepHead.other{Bk.Term.Typ{q}, et, {==}}
    case MP.Step.min{+a, _, +b, _, _, _, +et, _}: StepHead.other{Bk.Term.Min{a, b}, et, {==}}
    case MP.Step.all{+q, +A, _, +B, _, _, _, +et, _}: StepHead.other{Bk.Term.All{q, A, B}, et, {==}}
    case MP.Step.app{+q, +f, _, +x, _, _, _, +et, _}: StepHead.other{Bk.Term.App{q, f, x}, et, {==}}
    case MP.Step.sig{+q, +A, _, +B, _, _, _, +et, _}: StepHead.other{Bk.Term.Sig{q, A, B}, et, {==}}
    case MP.Step.enu{+ks, +et, _}: StepHead.other{Bk.Term.Enu{ks}, et, {==}}
    case MP.Step.efq{+et, _}: StepHead.other{Bk.Term.Efq{}, et, {==}}
    case MP.Step.eql{+a, _, +b, _, +T, _, _, _, _, +et, _}: StepHead.other{Bk.Term.Eql{a, b, T}, et, {==}}
    case MP.Step.rwt{+e, _, +P, _, +f, _, _, _, _, +et, _}: StepHead.other{Bk.Term.Rwt{e, P, f}, et, {==}}
    case MP.Step.delta{+k, _, _, _, _, _, +et}: StepHead.other{Bk.Term.Ref{k}, et, {==}}
    case MP.Step.unann{+x, +T, _, +et}: StepHead.other{Bk.Term.Ann{x, T}, et, {==}}
    case MP.Step.unlet{+q, +v, _, +f, _, _, _, +et, _}: StepHead.other{Bk.Term.Let{q, v, f}, et, {==}}
    case MP.Step.beta{+q, +p0, +f, _, +x, _, _, _, +et, _}: StepHead.other{Bk.Term.App{q, Bk.Term.Lam{p0, f}, x}, et, {==}}
    case MP.Step.split{+q, +r, +h, _, +a, _, +b, _, _, _, _, +et, _}: StepHead.other{Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et, {==}}
    case MP.Step.hit{+q, +k, +h, +m, _, +et}: StepHead.other{Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et, {==}}
    case MP.Step.miss{+q, +j, +k, +h, +m, _, _, _, +et, _}: StepHead.other{Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et, {==}}
    case MP.Step.cast{+P, +f, _, +et}: StepHead.other{Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, et, {==}}
    case MP.Step.meet{+a, _, +b, _, _, _, +et, _}: StepHead.other{Bk.Term.Min{a, b}, et, {==}}

def other_prjx(s: Bk.Term, +q: Bk.Quan, +DF: Bk.Term, +DX: Bk.Term, no: {dev_tag(s) == 0n : Nat}) -> {Dev.prjx(q, DF, s, DX) == Bk.Term.App{q, DF, DX} : Bk.Term}:
  Vt.term.at.f(10n, Bk.Term, s, u => Dev.prjx(q, DF, u, DX), _ => Bk.Term.App{q, DF, DX}, u => r => @h: {dev_tag(u) == 0n : Nat} -> {r == Bk.Term.App{q, DF, DX} : Bk.Term}, _ => _ => {==}, {==}, _ => _ => _ => h => zero_ne({Dev.prj(q, DF, DX) == Bk.Term.App{q, DF, DX} : Bk.Term}, 3n, h, {==}))(no)

def other_mat(s: Bk.Term, +q: Bk.Quan, +DF: Bk.Term, +DX: Bk.Term, no: {dev_tag(s) == 0n : Nat}) -> {Dev.mat(q, DF, s, DX) == Bk.Term.App{q, DF, DX} : Bk.Term}:
  Vt.term.at.f(13n, Bk.Term, s, u => Dev.mat(q, DF, u, DX), _ => Bk.Term.App{q, DF, DX}, u => r => @h: {dev_tag(u) == 0n : Nat} -> {r == Bk.Term.App{q, DF, DX} : Bk.Term}, _ => _ => {==}, {==}, k => h => zero_ne({Dev.case(q, k, DF) == Bk.Term.App{q, DF, DX} : Bk.Term}, 5n, h, {==}))(no)

def other_app(s: Bk.Term, +q: Bk.Quan, +x: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, no: {dev_tag(s) == 0n : Nat}) -> {Dev.app(q, s, x, DF, DX) == Bk.Term.App{q, DF, DX} : Bk.Term}:
  Vt.term.at.redex(Bk.Term, s, u => Dev.app(q, u, x, DF, DX), _ => Bk.Term.App{q, DF, DX}, u => r => @h: {dev_tag(u) == 0n : Nat} -> {r == Bk.Term.App{q, DF, DX} : Bk.Term}, _ => _ => {==}, {==}, _ => _ => h => zero_ne({Dev.beta(q, DF, DX) == Bk.Term.App{q, DF, DX} : Bk.Term}, 1n, h, {==}), _ => h => zero_ne({Dev.prjx(q, DF, x, DX) == Bk.Term.App{q, DF, DX} : Bk.Term}, 2n, h, {==}), _ => _ => _ => h => zero_ne({Dev.mat(q, DF, x, DX) == Bk.Term.App{q, DF, DX} : Bk.Term}, 4n, h, {==}))(no)

def other_rwt(s: Bk.Term, +De: Bk.Term, +DP: Bk.Term, +Df: Bk.Term, no: {dev_tag(s) == 0n : Nat}) -> {Dev.rwt(s, De, DP, Df) == Bk.Term.Rwt{De, DP, Df} : Bk.Term}:
  Vt.term.at.f(Nu.n17(), Bk.Term, s, u => Dev.rwt(u, De, DP, Df), _ => Bk.Term.Rwt{De, DP, Df}, u => r => @h: {dev_tag(u) == 0n : Nat} -> {r == Bk.Term.Rwt{De, DP, Df} : Bk.Term}, _ => _ => {==}, {==}, h => zero_ne({Df == Bk.Term.Rwt{De, DP, Df} : Bk.Term}, 6n, h, {==}))(no)

def Tri.prj.go(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +h2: Bk.Term, -x: Bk.Term, +x2: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, v: StepHead<x, x2>, ihf: Th.Par<ds, Bk.Term.Prj{h2}, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, x, DX)>:
  match v:
    case StepHead.tup{+z_q, +z_a, +z_a2, +z_b, +z_b2, +z_et, +z_eu}: %Equal.sym(Bk.Term, x, Bk.Term.Tup{z_q, z_a, z_b}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>; %Equal.sym(Bk.Term, x2, Bk.Term.Tup{z_q, z_a2, z_b2}, z_eu) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, _}, Dev.prj(q, DF, DX)>; Tri.split(ds, q, z_q, h2, z_a2, z_b2, DF, DX, Inv.prj(ds, h2, DF, ihf), Inv.tup(ds, z_q, z_a2, z_b2, DX, (%z_eu : Th.Par<ds, _, DX>; ihx)))
    case StepHead.lam{+z_q, _, +z_f, _, +z_et, _}: %Equal.sym(Bk.Term, x, Bk.Term.Lam{z_q, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>; Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.prj{+z_h, _, +z_et, _}: %Equal.sym(Bk.Term, x, Bk.Term.Prj{z_h}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>; Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.mat{+z_k, +z_h, _, +z_m, _, +z_et, _}: %Equal.sym(Bk.Term, x, Bk.Term.Mat{z_k, z_h, z_m}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>; Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.lab{+z_k, +z_et, _}: %Equal.sym(Bk.Term, x, Bk.Term.Lab{z_k}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>; Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.rfl{+z_et, _}: %Equal.sym(Bk.Term, x, Bk.Term.Rfl{}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>; Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.other{+s, +z_et, no}: %Equal.sym(Bk.Term, x, s, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, _, DX)>; %Equal.sym(Bk.Term, Dev.prjx(q, DF, s, DX), Bk.Term.App{q, DF, DX}, other_prjx(s, q, DF, DX, no)) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, _>; Th.Par.app{q, Bk.Term.Prj{h2}, DF, x2, DX, ihf, ihx, {==}, {==}}

def Tri.prj(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +h2: Bk.Term, -x: Bk.Term, +x2: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, px: MP.Step<ds, x, x2>, ihf: Th.Par<ds, Bk.Term.Prj{h2}, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, x2}, Dev.prjx(q, DF, x, DX)>:
  Tri.prj.go(ds, q, h2, x, x2, DF, DX, Step.head(ds, x, x2, px), ihf, ihx)

def Tri.mat.go(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, -x: Bk.Term, +x2: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, v: StepHead<x, x2>, ihf: Th.Par<ds, Bk.Term.Mat{k, h2, m2}, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, x, DX)>:
  match v:
    case StepHead.lab{+z_k, +z_et, +z_eu}: %Equal.sym(Bk.Term, x, Bk.Term.Lab{z_k}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>; %Equal.sym(Bk.Term, x2, Bk.Term.Lab{z_k}, z_eu) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, _}, Dev.case(q, z_k, DF)>; Tri.case(ds, q, z_k, k, h2, m2, DF, Inv.mat(ds, k, h2, m2, DF, ihf))
    case StepHead.lam{+z_q, _, +z_f, _, +z_et, _}: %Equal.sym(Bk.Term, x, Bk.Term.Lam{z_q, z_f}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>; Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.prj{+z_h, _, +z_et, _}: %Equal.sym(Bk.Term, x, Bk.Term.Prj{z_h}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>; Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.tup{+z_q, +z_a, _, +z_b, _, +z_et, _}: %Equal.sym(Bk.Term, x, Bk.Term.Tup{z_q, z_a, z_b}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>; Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.mat{+z_k, +z_h, _, +z_m, _, +z_et, _}: %Equal.sym(Bk.Term, x, Bk.Term.Mat{z_k, z_h, z_m}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>; Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.rfl{+z_et, _}: %Equal.sym(Bk.Term, x, Bk.Term.Rfl{}, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>; Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.other{+s, +z_et, no}: %Equal.sym(Bk.Term, x, s, z_et) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, _, DX)>; %Equal.sym(Bk.Term, Dev.mat(q, DF, s, DX), Bk.Term.App{q, DF, DX}, other_mat(s, q, DF, DX, no)) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, _>; Th.Par.app{q, Bk.Term.Mat{k, h2, m2}, DF, x2, DX, ihf, ihx, {==}, {==}}

def Tri.mat(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, -x: Bk.Term, +x2: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, px: MP.Step<ds, x, x2>, ihf: Th.Par<ds, Bk.Term.Mat{k, h2, m2}, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, x2}, Dev.mat(q, DF, x, DX)>:
  Tri.mat.go(ds, q, k, h2, m2, x, x2, DF, DX, Step.head(ds, x, x2, px), ihf, ihx)

def Tri.app.go(+ds: List<&2, Bk.Def>, +q: Bk.Quan, -f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, v: StepHead<f, f2>, px: MP.Step<ds, x, x2>, ihf: Th.Par<ds, f2, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, f, x, DF, DX)>:
  match v:
    case StepHead.lam{+y_q, +y_p, +y_f, +y_f2, +y_et, +y_eu}: %Equal.sym(Bk.Term, f, Bk.Term.Lam{y_q, y_f}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>; %Equal.sym(Bk.Term, f2, Bk.Term.Lam{y_p, y_f2}, y_eu) : Th.Par<ds, Bk.Term.App{q, _, x2}, Dev.beta(q, DF, DX)>; Tri.beta(ds, q, y_p, y_f2, x2, DF, DX, Inv.lam(ds, y_p, y_f2, DF, (%y_eu : Th.Par<ds, _, DF>; ihf)), ihx)
    case StepHead.prj{+y_h, +y_h2, +y_et, +y_eu}: %Equal.sym(Bk.Term, f, Bk.Term.Prj{y_h}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>; %Equal.sym(Bk.Term, f2, Bk.Term.Prj{y_h2}, y_eu) : Th.Par<ds, Bk.Term.App{q, _, x2}, Dev.prjx(q, DF, x, DX)>; Tri.prj(ds, q, y_h2, x, x2, DF, DX, px, (%y_eu : Th.Par<ds, _, DF>; ihf), ihx)
    case StepHead.mat{+y_k, +y_h, +y_h2, +y_m, +y_m2, +y_et, +y_eu}: %Equal.sym(Bk.Term, f, Bk.Term.Mat{y_k, y_h, y_m}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>; %Equal.sym(Bk.Term, f2, Bk.Term.Mat{y_k, y_h2, y_m2}, y_eu) : Th.Par<ds, Bk.Term.App{q, _, x2}, Dev.mat(q, DF, x, DX)>; Tri.mat(ds, q, y_k, y_h2, y_m2, x, x2, DF, DX, px, (%y_eu : Th.Par<ds, _, DF>; ihf), ihx)
    case StepHead.tup{+y_q, +y_a, _, +y_b, _, +y_et, _}: %Equal.sym(Bk.Term, f, Bk.Term.Tup{y_q, y_a, y_b}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>; Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.lab{+y_k, +y_et, _}: %Equal.sym(Bk.Term, f, Bk.Term.Lab{y_k}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>; Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.rfl{+y_et, _}: %Equal.sym(Bk.Term, f, Bk.Term.Rfl{}, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>; Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case StepHead.other{+s, +y_et, no}: %Equal.sym(Bk.Term, f, s, y_et) : Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, _, x, DF, DX)>; %Equal.sym(Bk.Term, Dev.app(q, s, x, DF, DX), Bk.Term.App{q, DF, DX}, other_app(s, q, x, DF, DX, no)) : Th.Par<ds, Bk.Term.App{q, f2, x2}, _>; Th.Par.app{q, f2, DF, x2, DX, ihf, ihx, {==}, {==}}

def Tri.app(+ds: List<&2, Bk.Def>, +q: Bk.Quan, -f: Bk.Term, +f2: Bk.Term, +x: Bk.Term, +x2: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, pf: MP.Step<ds, f, f2>, px: MP.Step<ds, x, x2>, ihf: Th.Par<ds, f2, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, f, x, DF, DX)>:
  Tri.app.go(ds, q, f, f2, x, x2, DF, DX, Step.head(ds, f, f2, pf), px, ihf, ihx)

def Tri.rwt.go(+ds: List<&2, Bk.Def>, -e: Bk.Term, +e2: Bk.Term, +P2: Bk.Term, +f2: Bk.Term, +De: Bk.Term, +DP: Bk.Term, +Df: Bk.Term, v: StepHead<e, e2>, ihe: Th.Par<ds, e2, De>, ihP: Th.Par<ds, P2, DP>, ihf: Th.Par<ds, f2, Df>) -> Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(e, De, DP, Df)>:
  match v:
    case StepHead.rfl{+y_et, +y_eu}: %Equal.sym(Bk.Term, e, Bk.Term.Rfl{}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>; %Equal.sym(Bk.Term, e2, Bk.Term.Rfl{}, y_eu) : Th.Par<ds, Bk.Term.Rwt{_, P2, f2}, Df>; Th.Par.cast{P2, f2, ihf, {==}}
    case StepHead.lam{+y_q, _, +y_f, _, +y_et, _}: %Equal.sym(Bk.Term, e, Bk.Term.Lam{y_q, y_f}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>; Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case StepHead.prj{+y_h, _, +y_et, _}: %Equal.sym(Bk.Term, e, Bk.Term.Prj{y_h}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>; Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case StepHead.tup{+y_q, +y_a, _, +y_b, _, +y_et, _}: %Equal.sym(Bk.Term, e, Bk.Term.Tup{y_q, y_a, y_b}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>; Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case StepHead.mat{+y_k, +y_h, _, +y_m, _, +y_et, _}: %Equal.sym(Bk.Term, e, Bk.Term.Mat{y_k, y_h, y_m}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>; Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case StepHead.lab{+y_k, +y_et, _}: %Equal.sym(Bk.Term, e, Bk.Term.Lab{y_k}, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>; Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case StepHead.other{+s, +y_et, no}: %Equal.sym(Bk.Term, e, s, y_et) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(_, De, DP, Df)>; %Equal.sym(Bk.Term, Dev.rwt(s, De, DP, Df), Bk.Term.Rwt{De, DP, Df}, other_rwt(s, De, DP, Df, no)) : Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, _>; Th.Par.rwt{e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}

def Tri.rwt(+ds: List<&2, Bk.Def>, -e: Bk.Term, +e2: Bk.Term, +P2: Bk.Term, +f2: Bk.Term, +De: Bk.Term, +DP: Bk.Term, +Df: Bk.Term, pe: MP.Step<ds, e, e2>, ihe: Th.Par<ds, e2, De>, ihP: Th.Par<ds, P2, DP>, ihf: Th.Par<ds, f2, Df>) -> Th.Par<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(e, De, DP, Df)>:
  Tri.rwt.go(ds, e, e2, P2, f2, De, DP, Df, Step.head(ds, e, e2, pe), ihe, ihP, ihf)

# Takahashi: the development of t is a step from each term that t steps to (Lean: triangle)
def tri(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: MP.Step<ds, t, u>) -> Th.Par<ds, u, dev(ds, t)>:
  match s:
    case MP.Step.var{+i, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Var{i}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Var{i})>; Th.Par.var{i, {==}, {==}}
    case MP.Step.ref{+k, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Ref{k})>; Tri.ref(ds, Ev.Book.get(ds, k), k, {==})
    case MP.Step.ann{+x, +x2, +T, +T2, +px, +pT, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Ann{x2, T2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Ann{x, T})>; Th.Par.unann{x2, T2, tri(ds, x, x2, px), {==}}
    case MP.Step.lett{+q, +v, +v2, +f, +f2, +pv, +pf, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Let{q, v2, f2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Let{q, v, f})>; Th.Par.unlet{q, v2, dev(ds, v), f2, dev(ds, f), tri(ds, v, v2, pv), tri(ds, f, f2, pf), {==}, {==}}
    case MP.Step.typ{+q, +q2, +pq, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Typ{q}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Typ{q2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Typ{q})>; Th.Par.typ{q2, dev(ds, q), tri(ds, q, q2, pq), {==}, {==}}
    case MP.Step.min{+a, +a2, +b, +b2, +pa, +pb, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Min{a2, b2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Min{a, b})>; Th.Par.meet{a2, dev(ds, a), b2, dev(ds, b), tri(ds, a, a2, pa), tri(ds, b, b2, pb), {==}, {==}}
    case MP.Step.all{+q, +A, +A2, +B, +B2, +pA, +pB, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.All{q, A, B}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.All{q, A2, B2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.All{q, A, B})>; Th.Par.all{q, A2, dev(ds, A), B2, dev(ds, B), tri(ds, A, A2, pA), tri(ds, B, B2, pB), {==}, {==}}
    case MP.Step.lam{+q, +p, +f, +f2, +pf, +ep, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Lam{q, f}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Lam{p, f2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Lam{q, f})>; Th.Par.lam{p, Th.Quan.lin(q), f2, dev(ds, f), tri(ds, f, f2, pf), Tri.lams(p, q, ep), {==}, {==}}
    case MP.Step.app{+q, +f, +f2, +x, +x2, +pf, +px, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.App{q, f, x}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.App{q, f2, x2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.App{q, f, x})>; Tri.app(ds, q, f, f2, x, x2, dev(ds, f), dev(ds, x), pf, px, tri(ds, f, f2, pf), tri(ds, x, x2, px))
    case MP.Step.sig{+q, +A, +A2, +B, +B2, +pA, +pB, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Sig{q, A, B}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Sig{q, A2, B2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Sig{q, A, B})>; Th.Par.sig{q, A2, dev(ds, A), B2, dev(ds, B), tri(ds, A, A2, pA), tri(ds, B, B2, pB), {==}, {==}}
    case MP.Step.tup{+q, +a, +a2, +b, +b2, +pa, +pb, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Tup{q, a, b}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Tup{q, a2, b2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Tup{q, a, b})>; Th.Par.tup{q, a2, dev(ds, a), b2, dev(ds, b), tri(ds, a, a2, pa), tri(ds, b, b2, pb), {==}, {==}}
    case MP.Step.prj{+h, +h2, +ph, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Prj{h}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Prj{h2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Prj{h})>; Th.Par.prj{h2, dev(ds, h), tri(ds, h, h2, ph), {==}, {==}}
    case MP.Step.enu{+ks, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Enu{ks}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Enu{ks}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Enu{ks})>; Th.Par.enu{ks, {==}, {==}}
    case MP.Step.lab{+k, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Lab{k}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Lab{k}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Lab{k})>; Th.Par.lab{k, {==}, {==}}
    case MP.Step.mat{+k, +h, +h2, +m, +m2, +ph, +pm, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Mat{k, h, m}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Mat{k, h2, m2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Mat{k, h, m})>; Th.Par.mat{k, h2, dev(ds, h), m2, dev(ds, m), tri(ds, h, h2, ph), tri(ds, m, m2, pm), {==}, {==}}
    case MP.Step.efq{+et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Efq{}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Efq{}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Efq{})>; Th.Par.efq{{==}, {==}}
    case MP.Step.eql{+a, +a2, +b, +b2, +T, +T2, +pa, +pb, +pT, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Eql{a, b, T}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Eql{a2, b2, T2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Eql{a, b, T})>; Th.Par.eql{a2, dev(ds, a), b2, dev(ds, b), T2, dev(ds, T), tri(ds, a, a2, pa), tri(ds, b, b2, pb), tri(ds, T, T2, pT), {==}, {==}}
    case MP.Step.rfl{+et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Rfl{}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Rfl{}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Rfl{})>; Th.Par.rfl{{==}, {==}}
    case MP.Step.rwt{+e, +e2, +P, +P2, +f, +f2, +pe, +pP, +pf, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Rwt{e, P, f}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.Rwt{e2, P2, f2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.Rwt{e, P, f})>; Tri.rwt(ds, e, e2, P2, f2, dev(ds, e), dev(ds, P), dev(ds, f), pe, tri(ds, e, e2, pe), tri(ds, P, P2, pP), tri(ds, f, f2, pf))
    case MP.Step.delta{+k, +n, +T, +o, +eg, +ec, +et}: %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Some{Bk.Def{n, T, u, o}}, eg) : Th.Par<ds, u, Dev.ref(_, k)>; %Equal.sym(Bool, Th.Term.is_closed(u, 0n), True{}, ec) : Th.Par<ds, u, Dev.if(_, u, Bk.Term.Ref{k})>; Tri.same(ds, u, MP.Got.of(u, Ev.Book.get(ds, k), n, T, o, eg))
    case MP.Step.unann{+x, +T, +px, +et}: %Equal.sym(Bk.Term, t, Bk.Term.Ann{x, T}, et) : Th.Par<ds, u, dev(ds, _)>; tri(ds, x, u, px)
    case MP.Step.unlet{+q, +v, +v2, +f, +f2, +pv, +pf, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Let{q, v, f}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, v2), eu) : Th.Par<ds, _, dev(ds, Bk.Term.Let{q, v, f})>; MP.par_inst(ds, f2, dev(ds, f), v2, dev(ds, v), tri(ds, f, f2, pf), tri(ds, v, v2, pv))
    case MP.Step.beta{+q, +p, +f, +f2, +x, +x2, +pf, +px, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Lam{p, f}, x}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Ev.Term.inst(f2, x2), eu) : Th.Par<ds, _, dev(ds, Bk.Term.App{q, Bk.Term.Lam{p, f}, x})>; MP.par_inst(ds, f2, dev(ds, f), x2, dev(ds, x), tri(ds, f, f2, pf), tri(ds, x, x2, px))
    case MP.Step.split{+q, +r, +h, +h2, +a, +a2, +b, +b2, +ph, +pa, +pb, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}})>; Th.Par.app{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, Bk.Term.App{Ev.Quan.fld(r, q), dev(ds, h), dev(ds, a)}, b2, dev(ds, b), Th.Par.app{Ev.Quan.fld(r, q), h2, dev(ds, h), a2, dev(ds, a), tri(ds, h, h2, ph), tri(ds, a, a2, pa), {==}, {==}}, tri(ds, b, b2, pb), {==}, {==}}
    case MP.Step.hit{+q, +k, +h, +m, +ph, +et}: %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Pk.name.refl(k)) : Th.Par<ds, u, Dev.if(_, dev(ds, h), Bk.Term.App{q, dev(ds, m), Bk.Term.Lab{k}})>; tri(ds, h, u, ph)
    case MP.Step.miss{+q, +j, +k, +h, +m, +m2, +pm, +ne, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, eu) : Th.Par<ds, _, dev(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}})>; %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, ne) : Th.Par<ds, Bk.Term.App{q, m2, Bk.Term.Lab{j}}, Dev.if(_, dev(ds, h), Bk.Term.App{q, dev(ds, m), Bk.Term.Lab{j}})>; Th.Par.app{q, m2, dev(ds, m), Bk.Term.Lab{j}, Bk.Term.Lab{j}, tri(ds, m, m2, pm), Th.Par.lab{j, {==}, {==}}, {==}, {==}}
    case MP.Step.cast{+P, +f, +pf, +et}: %Equal.sym(Bk.Term, t, Bk.Term.Rwt{Bk.Term.Rfl{}, P, f}, et) : Th.Par<ds, u, dev(ds, _)>; tri(ds, f, u, pf)
    case MP.Step.meet{+a, +a2, +b, +b2, +pa, +pb, +et, +eu}: %Equal.sym(Bk.Term, t, Bk.Term.Min{a, b}, et) : Th.Par<ds, u, dev(ds, _)>; %Equal.sym(Bk.Term, u, Th.Term.qmin(a2, b2), eu) : Th.Par<ds, _, dev(ds, Bk.Term.Min{a, b})>; qmin_par(ds, a2, dev(ds, a), b2, dev(ds, b), tri(ds, a, a2, pa), tri(ds, b, b2, pb), MP.QV.of(a2, b2))

# The diamond property, and confluence
# ------------------------------------

# a term that b and c both reach in one step
type Dia<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Dia{d: Bk.Term, pb: Th.Par<ds, b, d>, pc: Th.Par<ds, c, d>}

# the diamond property: two steps from one term meet in one step each
def diamond(+ds: List<&2, Bk.Def>, +a: Bk.Term, -b: Bk.Term, -c: Bk.Term, p: Th.Par<ds, a, b>, q: Th.Par<ds, a, c>) -> Dia<ds, b, c>:
  Dia{dev(ds, a), tri(ds, a, b, MP.Step.of(ds, a, b, p)), tri(ds, a, c, MP.Step.of(ds, a, c, q))}

# a term that b reaches in a run of steps and c in one step
type Strip<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Strip{d: Bk.Term, pb: Th.Pars<ds, b, d>, pc: Th.Par<ds, c, d>}

def Strip.pre(-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term, +m: Bk.Term, p: Th.Par<ds, b, m>, r: Strip<ds, m, c>) -> Strip<ds, b, c>:
  match r:
    case Strip{d, pb, pc}: Strip{d, Th.Pars.step{m, p, pb}, pc}

# the strip lemma (Lean: strip); a1 and b1 are a and b as values
def strip(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -c: Bk.Term, ps: Th.Pars<ds, a, c>, h: Th.Par<ds, a, b>, +a1: Bk.Term, +b1: Bk.Term, +ea: {a == a1 : Bk.Term}, +eb: {b1 == b : Bk.Term}) -> Strip<ds, b, c>:
  match ps:
    case Th.Pars.refl{e}: Strip{b1, Th.Pars.refl{Equal.sym(Bk.Term, b1, b, eb)}, (%Equal.sym(Bk.Term, b1, b, eb) : Th.Par<ds, c, _>; %e : Th.Par<ds, _, b>; h)}
    case Th.Pars.step{+m, s, rest}: Strip.pre(ds, b, c, dev(ds, a1), (%Equal.cong(Bk.Term, Bk.Term, x => dev(ds, x), a, a1, ea) : Th.Par<ds, b, _>; tri(ds, a, b, MP.Step.of(ds, a, b, h))), (%Equal.cong(Bk.Term, Bk.Term, x => dev(ds, x), a, a1, ea) : Strip<ds, _, c>; strip(ds, m, dev(ds, a), c, rest, tri(ds, a, m, MP.Step.of(ds, a, m, s)), m, dev(ds, a1), {==}, Equal.sym(Bk.Term, dev(ds, a), dev(ds, a1), Equal.cong(Bk.Term, Bk.Term, x => dev(ds, x), a, a1, ea)))))

# a term that b and c both reach
type Join<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Join{d: Bk.Term, pb: Th.Pars<ds, b, d>, pc: Th.Pars<ds, c, d>}

def Join.of(-ds: List<&2, Bk.Def>, -m: Bk.Term, +d: Bk.Term, -c: Bk.Term, st: Strip<ds, m, d>, h2: Th.Pars<ds, c, d>) -> Join<ds, m, c>:
  match st:
    case Strip{+d2, pb, pc}: Join{d2, pb, P.trans(ds, c, d, d2, h2, P.one(ds, d, d2, pc))}

def Join.go(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -c: Bk.Term, p: Th.Pars<ds, a, b>, w: Join<ds, a, c>, +a1: Bk.Term, +ea: {a == a1 : Bk.Term}) -> Join<ds, b, c>:
  match p w:
    case Th.Pars.refl{e} Join{d, h1, h2}: Join{d, (%e : Th.Pars<ds, _, d>; h1), h2}
    case Th.Pars.step{+m, s, rest} Join{+d, h1, h2}: Join.go(ds, m, b, c, rest, Join.of(ds, m, d, c, strip(ds, a, m, d, h1, s, a1, m, ea, {==}), h2), m, {==})

# confluence (Lean: confluent): two runs of steps from one term reach one term
def confluent(+ds: List<&2, Bk.Def>, +a: Bk.Term, -b: Bk.Term, +c: Bk.Term, p: Th.Pars<ds, a, b>, q: Th.Pars<ds, a, c>) -> Join<ds, b, c>:
  Join.go(ds, a, b, c, p, Join{c, q, Th.Pars.refl{{==}}}, a, {==})

def conv_trans.of(-ds: List<&2, Bk.Def>, -a: Bk.Term, -c: Bk.Term, -m1: Bk.Term, -m2: Bk.Term, j: Join<ds, m1, m2>, h1: Th.Pars<ds, a, m1>, h4: Th.Pars<ds, c, m2>) -> Th.Conv<ds, a, c>:
  match j:
    case Join{+d, h5, h6}: Th.Conv{d, P.trans(ds, a, m1, d, h1, h5), P.trans(ds, c, m2, d, h4, h6)}

# conversion is transitive (Lean: conv_trans)
def conv_trans(+ds: List<&2, Bk.Def>, -a: Bk.Term, +b: Bk.Term, -c: Bk.Term, x: Th.Conv<ds, a, b>, y: Th.Conv<ds, b, c>) -> Th.Conv<ds, a, c>:
  match x y:
    case Th.Conv{m1, h1, h2} Th.Conv{+m2, h3, h4}: conv_trans.of(ds, a, c, m1, m2, confluent(ds, b, m1, m2, h2, h3), h1, h4)
