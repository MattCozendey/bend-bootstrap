import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Compiler/Prims/proofs/kit.bend as Pk
import ../impl.bend as Th
import ./par.bend as P
import ./act.bend as At
import ./meta_par.bend as MP
import ./run_type_step.bend as RS
import ../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# Confluence
# ==========
#
# bend/bend2/bendtt.lean, S2: Takahashi's complete development (dev, triangle), the strip
# lemma, the diamond property and confluence. The book and the terms that a result holds are
# values.

# What a term is to a redex around it
# -----------------------------------

type Red is Data:
  Red.lam{q: Bk.Quan, g: Bk.Term}
  Red.prj{h: Bk.Term}
  Red.mat{k: List<&2, Word(8n)>, h: Bk.Term, m: Bk.Term}
  Red.tup{r: Bk.Quan, a: Bk.Term, b: Bk.Term}
  Red.lab{k: List<&2, Word(8n)>}
  Red.rfl{}
  Red.other{}

def Red.of(t: Bk.Term) -> Red:
  match t:
    case Bk.Term.Lam{q, g}:
      Red.lam{q, g}
    case Bk.Term.Prj{h}:
      Red.prj{h}
    case Bk.Term.Mat{k, h, m}:
      Red.mat{k, h, m}
    case Bk.Term.Tup{r, a, b}:
      Red.tup{r, a, b}
    case Bk.Term.Lab{k}:
      Red.lab{k}
    case Bk.Term.Rfl{}:
      Red.rfl{}
    case _:
      Red.other{}

# the term, which t is when it is another one
def Red.tm(r: Red, t: Bk.Term) -> Bk.Term:
  match r:
    case Red.lam{q, g}:
      Bk.Term.Lam{q, g}
    case Red.prj{h}:
      Bk.Term.Prj{h}
    case Red.mat{k, h, m}:
      Bk.Term.Mat{k, h, m}
    case Red.tup{q, a, b}:
      Bk.Term.Tup{q, a, b}
    case Red.lab{k}:
      Bk.Term.Lab{k}
    case Red.rfl{}:
      Bk.Term.Rfl{}
    case Red.other{}:
      t

def Red.back(t: Bk.Term) -> {t == Red.tm(Red.of(t), t) : Bk.Term}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

# The complete development
# ------------------------

def Dev.if(b: Bool, x: Bk.Term, y: Bk.Term) -> Bk.Term:
  match b:
    case True{}:
      x
    case False{}:
      y

def Dev.ref(m: Maybe<Bk.Def>, k: List<&2, Word(8n)>) -> Bk.Term:
  match m:
    case None{}:
      Bk.Term.Ref{k}
    case Some{Bk.Def{_, _, +v, _}}:
      Dev.if(Th.Term.is_closed(v, 0n), v, Bk.Term.Ref{k})

def Dev.beta(q: Bk.Quan, df: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match df:
    case Bk.Term.Lam{_, g}:
      Ev.Term.inst(g, dx)
    case o:
      Bk.Term.App{q, o, dx}

def Dev.split(+q: Bk.Quan, r: Bk.Quan, df: Bk.Term, da: Bk.Term, db: Bk.Term) -> Bk.Term:
  match df:
    case Bk.Term.Prj{h}:
      Te.App.App(q, r, h, da, db)
    case o:
      Bk.Term.App{q, o, Bk.Term.Tup{r, da, db}}

def Dev.prj(q: Bk.Quan, df: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match dx:
    case Bk.Term.Tup{r, a, b}:
      Dev.split(q, r, df, a, b)
    case o:
      Bk.Term.App{q, df, o}

def Dev.case(q: Bk.Quan, +j: List<&2, Word(8n)>, df: Bk.Term) -> Bk.Term:
  match df:
    case Bk.Term.Mat{k, h, m}:
      Dev.if(Sd.Name.is_eq(j, k), h, Te.App.Lab(q, m, j))
    case o:
      Te.App.Lab(q, o, j)

# the development of an application, from what its parts are and their developments
def Dev.app(q: Bk.Quan, f: Red, x: Red, df: Bk.Term, dx: Bk.Term) -> Bk.Term:
  match f x:
    case Red.lam{_, _} x:
      Dev.beta(q, df, dx)
    case Red.prj{_} Red.tup{_, _, _}:
      Dev.prj(q, df, dx)
    case Red.mat{_, _, _} Red.lab{j}:
      Dev.case(q, j, df)
    case f x:
      Bk.Term.App{q, df, dx}

def Dev.rwt(e: Red, de: Bk.Term, dP: Bk.Term, df: Bk.Term) -> Bk.Term:
  match e:
    case Red.rfl{}:
      df
    case _:
      Bk.Term.Rwt{de, dP, df}

# each redex of t, at once (Lean: Term.dev)
def dev(+ds: List<&2, Bk.Def>, t: Bk.Term) -> Bk.Term:
  match t:
    case Bk.Term.Var{_}:
      t
    case Bk.Term.Ref{+k}:
      Dev.ref(Ev.Book.get(ds, k), k)
    case Bk.Term.Ann{x, _}:
      dev(ds, x)
    case Bk.Term.Let{_, v, f}:
      Ev.Term.inst(dev(ds, f), dev(ds, v))
    case Bk.Term.Typ{q}:
      Bk.Term.Typ{dev(ds, q)}
    case Bk.Term.Min{a, b}:
      Th.Term.qmin(dev(ds, a), dev(ds, b))
    case Bk.Term.All{q, A, B}:
      Bk.Term.All{q, dev(ds, A), dev(ds, B)}
    case Bk.Term.Lam{q, f}:
      Bk.Term.Lam{Th.Quan.lin(q), dev(ds, f)}
    case Bk.Term.App{q, +f, +x}:
      Dev.app(q, Red.of(f), Red.of(x), dev(ds, f), dev(ds, x))
    case Bk.Term.Sig{q, A, B}:
      Bk.Term.Sig{q, dev(ds, A), dev(ds, B)}
    case Bk.Term.Tup{q, a, b}:
      Bk.Term.Tup{q, dev(ds, a), dev(ds, b)}
    case Bk.Term.Prj{h}:
      Bk.Term.Prj{dev(ds, h)}
    case Bk.Term.Enu{_}:
      t
    case Bk.Term.Lab{_}:
      t
    case Bk.Term.Mat{k, h, m}:
      Bk.Term.Mat{k, dev(ds, h), dev(ds, m)}
    case Bk.Term.Efq{}:
      t
    case Bk.Term.Eql{a, b, A}:
      Bk.Term.Eql{dev(ds, a), dev(ds, b), dev(ds, A)}
    case Bk.Term.Rfl{}:
      t
    case Bk.Term.Rwt{+e, P, f}:
      Dev.rwt(Red.of(e), dev(ds, e), dev(ds, P), dev(ds, f))

# The triangle
# ------------

def Tri.beta(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +p: Bk.Quan, +g2: Bk.Term, +x2: Bk.Term, -DF: Bk.Term, +DX: Bk.Term, i: RS.FromLam<ds, p, g2, DF>, ihx: MP.Step<ds, x2, DX>) -> MP.Step<ds, Bk.Term.App{q, Bk.Term.Lam{p, g2}, x2}, Dev.beta(q, DF, DX)>:
  match i:
    case RS.FromLam.same{+p2, +G, pg, _, e}:
      %Equal.sym(Bk.Term, DF, Bk.Term.Lam{p2, G}, e) : MP.Step<ds, Bk.Term.App{q, Bk.Term.Lam{p, g2}, x2}, Dev.beta(q, _, DX)>
      MP.Step.two{MP.R2.beta{q, p}, x2, DX, g2, G, ihx, pg, {==}, {==}}

def Tri.split(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +r: Bk.Quan, +h2: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, -DF: Bk.Term, -DX: Bk.Term, i1: RS.FromPrj<ds, h2, DF>, i2: RS.FromTup<ds, r, a2, b2, DX>) -> MP.Step<ds, Te.App.Prj(q, h2, r, a2, b2), Dev.prj(q, DF, DX)>:
  match i1 i2:
    case RS.FromPrj.same{+H, ph, e1} RS.FromTup.same{+A, +B, pa, pb, e2}:
      %Equal.sym(Bk.Term, DF, Bk.Term.Prj{H}, e1) : MP.Step<ds, Te.App.Prj(q, h2, r, a2, b2), Dev.prj(q, _, DX)>
      %Equal.sym(Bk.Term, DX, Bk.Term.Tup{r, A, B}, e2) : MP.Step<ds, Te.App.Prj(q, h2, r, a2, b2), Dev.prj(q, Bk.Term.Prj{H}, _)>
      MP.Step.three{MP.R3.split{q, r}, h2, H, a2, A, b2, B, ph, pa, pb, {==}, {==}}

def Tri.case(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, -DF: Bk.Term, i: RS.FromMat<ds, k, h2, m2, DF>) -> MP.Step<ds, Te.App.Mat(q, k, h2, m2, j), Dev.case(q, j, DF)>:
  match i:
    case RS.FromMat.same{+H, +M, ph, pm, e}:
      +t1 = Sd.Name.is_eq(j, k)
      %Equal.sym(Bk.Term, DF, Bk.Term.Mat{k, H, M}, e) : MP.Step<ds, Te.App.Mat(q, k, h2, m2, j), Dev.case(q, j, _)>
      By.bool(t1, b => @+hb: {b == t1 : Bool} -> MP.Step<ds, Te.App.Mat(q, k, h2, m2, j), Dev.if(b, H, Bk.Term.App{q, M, Bk.Term.Lab{j}})>, +hb => (%Equal.sym(List<&2, Word(8n)>, j, k, Pk.name.eq(j, k, Equal.sym(Bool, True{}, t1, hb))) : MP.Step<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{_}}, H>; MP.Step.to{MP.R0.hit{q, k, m2}, h2, ph, {==}}), hb => MP.Step.one{MP.R1.miss{q, j, k, h2, Equal.sym(Bool, False{}, t1, hb)}, m2, M, pm, {==}, {==}})({==})

def Tri.ref(-ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>, +k: List<&2, Word(8n)>, e: {m == Ev.Book.get(ds, k) : Maybe<Bk.Def>}) -> MP.Step<ds, Bk.Term.Ref{k}, Dev.ref(m, k)>:
  match m:
    case None{}:
      MP.Step.leaf{At.Leaf.ref{k}, {==}, {==}}
    case Some{Bk.Def{+n, +T, +v, +o}}:
      +t1 = Th.Term.is_closed(v, 0n)
      By.bool(t1, b => @hb: {b == t1 : Bool} -> MP.Step<ds, Bk.Term.Ref{k}, Dev.if(b, v, Bk.Term.Ref{k})>, hb => MP.Step.delta{k, n, T, o, Equal.sym(Maybe<Bk.Def>, Some{Bk.Def{n, T, v, o}}, Ev.Book.get(ds, k), e), Equal.sym(Bool, True{}, t1, hb), {==}}, hb => MP.Step.leaf{At.Leaf.ref{k}, {==}, {==}})({==})

# the meets of two steps make a step (Lean: qmin_par)
def qmin_par(-ds: List<&2, Bk.Def>, +a: Bk.Term, +A: Bk.Term, +b: Bk.Term, +B: Bk.Term, pa: MP.Step<ds, a, A>, pb: MP.Step<ds, b, B>, v: MP.QV<a, b>) -> MP.Step<ds, Th.Term.qmin(a, b), Th.Term.qmin(A, B)>:
  match v:
    case MP.QV.l2{+ea}:
      %ea : MP.Step<ds, Th.Term.qmin(_, b), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, A, Th.Term.quan(Bk.Quan.Q2{}), RS.lab(ds, Ev.Quan.name(Bk.Quan.Q2{}), A, (%Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), a, ea) : MP.Step<ds, _, A>; pa))) : MP.Step<ds, b, Th.Term.qmin(_, B)>
      pb
    case MP.QV.r2{+eb}:
      -t1 = Th.Term.quan(Bk.Quan.Q2{})
      %eb : MP.Step<ds, Th.Term.qmin(a, _), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, B, t1, RS.lab(ds, Ev.Quan.name(Bk.Quan.Q2{}), B, (%Equal.sym(Bk.Term, t1, b, eb) : MP.Step<ds, _, B>; pb))) : MP.Step<ds, Th.Term.qmin(a, t1), Th.Term.qmin(A, _)>
      %MP.qmin_r2(a) : MP.Step<ds, _, Th.Term.qmin(A, t1)>
      %MP.qmin_r2(A) : MP.Step<ds, a, _>
      pa
    case MP.QV.l0{+ea}:
      -t2 = Th.Term.quan(Bk.Quan.Q0{})
      %ea : MP.Step<ds, Th.Term.qmin(_, b), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, A, t2, RS.lab(ds, Ev.Quan.name(Bk.Quan.Q0{}), A, (%Equal.sym(Bk.Term, t2, a, ea) : MP.Step<ds, _, A>; pa))) : MP.Step<ds, Th.Term.qmin(t2, b), Th.Term.qmin(_, B)>
      %MP.qmin_l0(b) : MP.Step<ds, _, Th.Term.qmin(t2, B)>
      %MP.qmin_l0(B) : MP.Step<ds, t2, _>
      MP.Step.form{At.F0.lab{Ev.Quan.name(Bk.Quan.Q0{})}, {==}, {==}}
    case MP.QV.r0{+eb}:
      -t3 = Th.Term.quan(Bk.Quan.Q0{})
      %eb : MP.Step<ds, Th.Term.qmin(a, _), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, B, t3, RS.lab(ds, Ev.Quan.name(Bk.Quan.Q0{}), B, (%Equal.sym(Bk.Term, t3, b, eb) : MP.Step<ds, _, B>; pb))) : MP.Step<ds, Th.Term.qmin(a, t3), Th.Term.qmin(A, _)>
      %MP.qmin_r0(a) : MP.Step<ds, _, Th.Term.qmin(A, t3)>
      %MP.qmin_r0(A) : MP.Step<ds, t3, _>
      MP.Step.form{At.F0.lab{Ev.Quan.name(Bk.Quan.Q0{})}, {==}, {==}}
    case MP.QV.b1{+ea, +eb}:
      +t5 = Ev.Quan.name(Bk.Quan.Q1{})
      -t4 = Th.Term.quan(Bk.Quan.Q1{})
      %ea : MP.Step<ds, Th.Term.qmin(_, b), Th.Term.qmin(A, B)>
      %eb : MP.Step<ds, Th.Term.qmin(t4, _), Th.Term.qmin(A, B)>
      %Equal.sym(Bk.Term, A, t4, RS.lab(ds, t5, A, (%Equal.sym(Bk.Term, t4, a, ea) : MP.Step<ds, _, A>; pa))) : MP.Step<ds, Th.Term.qmin(t4, t4), Th.Term.qmin(_, B)>
      %Equal.sym(Bk.Term, B, t4, RS.lab(ds, t5, B, (%Equal.sym(Bk.Term, t4, b, eb) : MP.Step<ds, _, B>; pb))) : MP.Step<ds, Th.Term.qmin(t4, t4), Th.Term.qmin(t4, _)>
      MP.Step.form{At.F0.lab{t5}, {==}, {==}}
    case MP.QV.min{e}:
      %e : MP.Step<ds, _, Th.Term.qmin(A, B)>
      MP.Step.two{MP.R2.meet{}, a, A, b, B, pa, pb, {==}, {==}}

def Tri.app(rf: Red, rx: Red, +ds: List<&2, Bk.Def>, +q: Bk.Quan, -f: Bk.Term, +f2: Bk.Term, -x: Bk.Term, +x2: Bk.Term, +DF: Bk.Term, +DX: Bk.Term, +pf: MP.Step<ds, Red.tm(rf, f), f2>, +px: MP.Step<ds, Red.tm(rx, x), x2>, +ihf: MP.Step<ds, f2, DF>, +ihx: MP.Step<ds, x2, DX>) -> MP.Step<ds, Bk.Term.App{q, f2, x2}, Dev.app(q, rf, rx, DF, DX)>:
  match rf rx:
    case Red.lam{+q0, +g} rx:
      {\{RS.FromLam.same: +p => +g2 => _ => _ => +eu => (%Equal.sym(Bk.Term, f2, Bk.Term.Lam{p, g2}, eu) : MP.Step<ds, Bk.Term.App{q, _, x2}, Dev.beta(q, DF, DX)>; Tri.beta(ds, q, p, g2, x2, DF, DX, RS.from(ds, Bk.Term.Lam{p, g2}, DF, (%eu : MP.Step<ds, _, DF>; ihf)), ihx)); \{}} : @i: RS.FromLam<ds, q0, g, f2> -> MP.Step<ds, Bk.Term.App{q, f2, x2}, Dev.beta(q, DF, DX)>}(RS.from(ds, Bk.Term.Lam{q0, g}, f2, pf))
    case Red.prj{+h} Red.tup{+r, +a, +b}:
      {\{RS.FromPrj.same: +h2 => _ => +eu => \{RS.FromTup.same: +a2 => +b2 => _ => _ => +ex => (%Equal.sym(Bk.Term, f2, Bk.Term.Prj{h2}, eu) : MP.Step<ds, Bk.Term.App{q, _, x2}, Dev.prj(q, DF, DX)>; %Equal.sym(Bk.Term, x2, Bk.Term.Tup{r, a2, b2}, ex) : MP.Step<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, _}, Dev.prj(q, DF, DX)>; Tri.split(ds, q, r, h2, a2, b2, DF, DX, RS.from(ds, Bk.Term.Prj{h2}, DF, (%eu : MP.Step<ds, _, DF>; ihf)), RS.from(ds, Bk.Term.Tup{r, a2, b2}, DX, (%ex : MP.Step<ds, _, DX>; ihx)))); \{}}; \{}} : @i: RS.FromPrj<ds, h, f2> -> @k: RS.FromTup<ds, r, a, b, x2> -> MP.Step<ds, Bk.Term.App{q, f2, x2}, Dev.prj(q, DF, DX)>}(RS.from(ds, Bk.Term.Prj{h}, f2, pf), RS.from(ds, Bk.Term.Tup{r, a, b}, x2, px))
    case Red.mat{+k, +h, +m} Red.lab{+j}:
      %Equal.sym(Bk.Term, x2, Bk.Term.Lab{j}, RS.lab(ds, j, x2, px)) : MP.Step<ds, Bk.Term.App{q, f2, _}, Dev.case(q, j, DF)>
      {\{RS.FromMat.same: +h2 => +m2 => _ => _ => +eu => (%Equal.sym(Bk.Term, f2, Bk.Term.Mat{k, h2, m2}, eu) : MP.Step<ds, Bk.Term.App{q, _, Bk.Term.Lab{j}}, Dev.case(q, j, DF)>; Tri.case(ds, q, j, k, h2, m2, DF, RS.from(ds, Bk.Term.Mat{k, h2, m2}, DF, (%eu : MP.Step<ds, _, DF>; ihf)))); \{}} : @i: RS.FromMat<ds, k, h, m, f2> -> MP.Step<ds, Te.App.Lab(q, f2, j), Dev.case(q, j, DF)>}(RS.from(ds, Bk.Term.Mat{k, h, m}, f2, pf))
    case Red.tup{_, _, _} rx:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case Red.lab{_} rx:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case Red.rfl{} rx:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case Red.other{} rx:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case rf Red.lam{_, _}:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case rf Red.prj{_}:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case rf Red.mat{_, _, _}:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case rf Red.tup{_, _, _}:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case rf Red.lab{_}:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case rf Red.rfl{}:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}
    case rf Red.other{}:
      MP.Step.two{MP.R2.same{At.F2.app{q}}, f2, DF, x2, DX, ihf, ihx, {==}, {==}}

def Tri.rwt(r: Red, +ds: List<&2, Bk.Def>, -e: Bk.Term, +e2: Bk.Term, +P2: Bk.Term, +f2: Bk.Term, +De: Bk.Term, +DP: Bk.Term, +Df: Bk.Term, pe: MP.Step<ds, Red.tm(r, e), e2>, ihe: MP.Step<ds, e2, De>, ihP: MP.Step<ds, P2, DP>, ihf: MP.Step<ds, f2, Df>) -> MP.Step<ds, Bk.Term.Rwt{e2, P2, f2}, Dev.rwt(r, De, DP, Df)>:
  match r:
    case Red.rfl{}:
      {\{RS.FromRfl.same: eu => (%Equal.sym(Bk.Term, e2, Bk.Term.Rfl{}, eu) : MP.Step<ds, Bk.Term.Rwt{_, P2, f2}, Df>; MP.Step.to{MP.R0.cast{P2}, f2, ihf, {==}}); \{}} : @i: RS.FromRfl<ds, e2> -> MP.Step<ds, Bk.Term.Rwt{e2, P2, f2}, Df>}(RS.from(ds, Bk.Term.Rfl{}, e2, pe))
    case Red.lam{_, _}:
      MP.Step.three{MP.R3.same{At.F3.rwt{}}, e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case Red.prj{_}:
      MP.Step.three{MP.R3.same{At.F3.rwt{}}, e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case Red.mat{_, _, _}:
      MP.Step.three{MP.R3.same{At.F3.rwt{}}, e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case Red.tup{_, _, _}:
      MP.Step.three{MP.R3.same{At.F3.rwt{}}, e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case Red.lab{_}:
      MP.Step.three{MP.R3.same{At.F3.rwt{}}, e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
    case Red.other{}:
      MP.Step.three{MP.R3.same{At.F3.rwt{}}, e2, De, P2, DP, f2, Df, ihe, ihP, ihf, {==}, {==}}
# the result of a rule steps to the development of its term, when what the parts step to does
def Tri.to(r: MP.R0, +ds: List<&2, Bk.Def>, +a: Bk.Term, -u: Bk.Term, ia: MP.Step<ds, u, dev(ds, a)>) -> MP.Step<ds, u, dev(ds, MP.Lhs0(r, a))>:
  match r:
    case MP.R0.unann{_}:
      ia
    case MP.R0.hit{+q, +k, +m}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Pk.name.refl(k)) : MP.Step<ds, u, Dev.if(_, dev(ds, a), Bk.Term.App{q, dev(ds, m), Bk.Term.Lab{k}})>
      ia
    case MP.R0.cast{_}:
      ia
def Tri.one(r: MP.R1, +ds: List<&2, Bk.Def>, +a: Bk.Term, +a2: Bk.Term, ia: MP.Step<ds, a2, dev(ds, a)>) -> MP.Step<ds, MP.Rhs1(r, a2), dev(ds, MP.Lhs1(r, a))>:
  match r:
    case MP.R1.typ{}:
      MP.Step.one{MP.R1.typ{}, a2, dev(ds, a), ia, {==}, {==}}
    case MP.R1.prj{}:
      MP.Step.one{MP.R1.prj{}, a2, dev(ds, a), ia, {==}, {==}}
    case MP.R1.lam{+q, +p, +ep}:
      MP.Step.one{MP.R1.lam{p, Th.Quan.lin(q), {\{Bk.Quan.Q0: \{Bk.Quan.Q0: ep2 => {==}; \{Bk.Quan.Q1: ep2 => K.ff(K.Yes(Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q1{}), Bk.Quan.Q0{})), ep2); \{Bk.Quan.Q2: ep2 => K.ff(K.Yes(Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q2{}), Bk.Quan.Q0{})), ep2); \{}}}}; \{Bk.Quan.Q1: \{Bk.Quan.Q0: ep2 => K.ff(K.Yes(Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q0{}), Bk.Quan.Q1{})), ep2); \{Bk.Quan.Q1: ep2 => {==}; \{Bk.Quan.Q2: ep2 => {==}; \{}}}}; \{Bk.Quan.Q2: \{Bk.Quan.Q0: ep2 => K.ff(K.Yes(Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q0{}), Bk.Quan.Q2{})), ep2); \{Bk.Quan.Q1: ep2 => K.ff(K.Yes(Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q1{}), Bk.Quan.Q2{})), ep2); \{Bk.Quan.Q2: ep2 => {==}; \{}}}}; \{}}}} : @p2: Bk.Quan -> @q3: Bk.Quan -> @ep2: K.Yes(Th.Quan.lams_as(p2, q3)) -> K.Yes(Th.Quan.lams_as(Th.Quan.lin(q3), p2))}(p, q, ep)}, a2, dev(ds, a), ia, {==}, {==}}
    case MP.R1.miss{+q, +j, +k, +h, +ne}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, ne) : MP.Step<ds, Te.App.Lab(q, a2, j), Dev.if(_, dev(ds, h), Bk.Term.App{q, dev(ds, a), Bk.Term.Lab{j}})>
      MP.Step.two{MP.R2.same{At.F2.app{q}}, a2, dev(ds, a), Bk.Term.Lab{j}, Bk.Term.Lab{j}, ia, MP.Step.form{At.F0.lab{j}, {==}, {==}}, {==}, {==}}

def Tri.two(r: MP.R2, +ds: List<&2, Bk.Def>, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, pa: MP.Step<ds, a, a2>, pb: MP.Step<ds, b, b2>, ia: MP.Step<ds, a2, dev(ds, a)>, ib: MP.Step<ds, b2, dev(ds, b)>) -> MP.Step<ds, MP.Rhs2(r, a2, b2), dev(ds, MP.Lhs2(r, a, b))>:
  match r:
    case MP.R2.same{At.F2.ann{}}:
      MP.Step.to{MP.R0.unann{b2}, a2, ia, {==}}
    case MP.R2.same{At.F2.let{+q}}:
      MP.Step.two{MP.R2.unlet{q}, a2, dev(ds, a), b2, dev(ds, b), ia, ib, {==}, {==}}
    case MP.R2.same{At.F2.min{}}:
      MP.Step.two{MP.R2.meet{}, a2, dev(ds, a), b2, dev(ds, b), ia, ib, {==}, {==}}
    case MP.R2.same{At.F2.all{+q}}:
      MP.Step.two{MP.R2.same{At.F2.all{q}}, a2, dev(ds, a), b2, dev(ds, b), ia, ib, {==}, {==}}
    case MP.R2.same{At.F2.sig{+q}}:
      MP.Step.two{MP.R2.same{At.F2.sig{q}}, a2, dev(ds, a), b2, dev(ds, b), ia, ib, {==}, {==}}
    case MP.R2.same{At.F2.tup{+q}}:
      MP.Step.two{MP.R2.same{At.F2.tup{q}}, a2, dev(ds, a), b2, dev(ds, b), ia, ib, {==}, {==}}
    case MP.R2.same{At.F2.mat{+q}}:
      MP.Step.two{MP.R2.same{At.F2.mat{q}}, a2, dev(ds, a), b2, dev(ds, b), ia, ib, {==}, {==}}
    case MP.R2.same{At.F2.app{+q}}:
      Tri.app(Red.of(a), Red.of(b), ds, q, a, a2, b, b2, dev(ds, a), dev(ds, b), (%Red.back(a) : MP.Step<ds, _, a2>; pa), (%Red.back(b) : MP.Step<ds, _, b2>; pb), ia, ib)
    case MP.R2.unlet{_}:
      MP.step_inst(ds, b2, dev(ds, b), a2, dev(ds, a), ib, ia)
    case MP.R2.beta{_, _}:
      MP.step_inst(ds, b2, dev(ds, b), a2, dev(ds, a), ib, ia)
    case MP.R2.meet{}:
      qmin_par(ds, a2, dev(ds, a), b2, dev(ds, b), ia, ib, MP.QV.of(a2, b2))
def Tri.three(r: MP.R3, +ds: List<&2, Bk.Def>, +a: Bk.Term, +a2: Bk.Term, +b: Bk.Term, +b2: Bk.Term, +c: Bk.Term, +c2: Bk.Term, pa: MP.Step<ds, a, a2>, ia: MP.Step<ds, a2, dev(ds, a)>, ib: MP.Step<ds, b2, dev(ds, b)>, ic: MP.Step<ds, c2, dev(ds, c)>) -> MP.Step<ds, MP.Rhs3(r, a2, b2, c2), dev(ds, MP.Lhs3(r, a, b, c))>:
  match r:
    case MP.R3.same{At.F3.eql{}}:
      MP.Step.three{MP.R3.same{At.F3.eql{}}, a2, dev(ds, a), b2, dev(ds, b), c2, dev(ds, c), ia, ib, ic, {==}, {==}}
    case MP.R3.same{At.F3.rwt{}}:
      Tri.rwt(Red.of(a), ds, a, a2, b2, c2, dev(ds, a), dev(ds, b), dev(ds, c), (%Red.back(a) : MP.Step<ds, _, a2>; pa), ia, ib, ic)
    case MP.R3.split{+q, +r0}:
      +q1 = Ev.Quan.fld(r0, q)
      MP.Step.two{MP.R2.same{At.F2.app{q}}, Bk.Term.App{q1, a2, b2}, Bk.Term.App{q1, dev(ds, a), dev(ds, b)}, c2, dev(ds, c), MP.Step.two{MP.R2.same{At.F2.app{q1}}, a2, dev(ds, a), b2, dev(ds, b), ia, ib, {==}, {==}}, ic, {==}, {==}}

# Takahashi: the development of t is a step from each term that t steps to (Lean: triangle)
def tri(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: MP.Step<ds, t, u>) -> MP.Step<ds, u, dev(ds, t)>:
  match s:
    case MP.Step.leaf{At.Leaf.var{+i}, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Var{i}, et) : MP.Step<ds, u, dev(ds, _)>
      MP.Step.leaf{At.Leaf.var{i}, eu, {==}}
    case MP.Step.leaf{At.Leaf.ref{+k}, +et, +eu}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : MP.Step<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, Bk.Term.Ref{k}, eu) : MP.Step<ds, _, dev(ds, Bk.Term.Ref{k})>
      Tri.ref(ds, Ev.Book.get(ds, k), k, {==})
    case MP.Step.form{+f, +et, +eu}:
      %Equal.sym(Bk.Term, t, At.of0(f), et) : MP.Step<ds, u, dev(ds, _)>
      MP.Step.form{f, eu, {\{At.F0.enu: _ => {==}; \{At.F0.lab: _ => {==}; \{At.F0.efq: {==}; \{At.F0.rfl: {==}; \{}}}}} : @f2: At.F0 -> {dev(ds, At.of0(f2)) == At.of0(f2) : Bk.Term}}(f)}
    case MP.Step.delta{+k, +n, +T, +o, +eg, +ec, +et}:
      %Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, et) : MP.Step<ds, u, dev(ds, _)>
      %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(ds, k), Some{Bk.Def{n, T, u, o}}, eg) : MP.Step<ds, u, Dev.ref(_, k)>
      %Equal.sym(Bool, Th.Term.is_closed(u, 0n), True{}, ec) : MP.Step<ds, u, Dev.if(_, u, Bk.Term.Ref{k})>
      MP.Body.closed(ds, u, MP.Body{k, n, T, o, eg, ec}, v => MP.Step<ds, v, v>, +v => _ => MP.Step.of(ds, v, v, P.refl(ds, v)))
    case MP.Step.to{+r, +a, pa, +et}:
      %Equal.sym(Bk.Term, t, MP.Lhs0(r, a), et) : MP.Step<ds, u, dev(ds, _)>
      Tri.to(r, ds, a, u, tri(ds, a, u, pa))
    case MP.Step.one{+r, +a, +a2, pa, +et, +eu}:
      %Equal.sym(Bk.Term, t, MP.Lhs1(r, a), et) : MP.Step<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, MP.Rhs1(r, a2), eu) : MP.Step<ds, _, dev(ds, MP.Lhs1(r, a))>
      Tri.one(r, ds, a, a2, tri(ds, a, a2, pa))
    case MP.Step.two{+r, +a, +a2, +b, +b2, +pa, +pb, +et, +eu}:
      %Equal.sym(Bk.Term, t, MP.Lhs2(r, a, b), et) : MP.Step<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, MP.Rhs2(r, a2, b2), eu) : MP.Step<ds, _, dev(ds, MP.Lhs2(r, a, b))>
      Tri.two(r, ds, a, a2, b, b2, pa, pb, tri(ds, a, a2, pa), tri(ds, b, b2, pb))
    case MP.Step.three{+r, +a, +a2, +b, +b2, +c, +c2, +pa, pb, pc, +et, +eu}:
      %Equal.sym(Bk.Term, t, MP.Lhs3(r, a, b, c), et) : MP.Step<ds, u, dev(ds, _)>
      %Equal.sym(Bk.Term, u, MP.Rhs3(r, a2, b2, c2), eu) : MP.Step<ds, _, dev(ds, MP.Lhs3(r, a, b, c))>
      Tri.three(r, ds, a, a2, b, b2, c, c2, pa, tri(ds, a, a2, pa), tri(ds, b, b2, pb), tri(ds, c, c2, pc))

# The diamond property, and confluence
# ------------------------------------

# a term that b reaches in a run of steps and c in one step
type Strip<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Strip{d: Bk.Term, pb: Th.Pars<ds, b, d>, pc: Th.Par<ds, c, d>}

# the strip lemma (Lean: strip); a1 and b1 are a and b as values
def strip(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -c: Bk.Term, ps: Th.Pars<ds, a, c>, h: Th.Par<ds, a, b>, +a1: Bk.Term, +b1: Bk.Term, +ea: {a == a1 : Bk.Term}, +eb: {b1 == b : Bk.Term}) -> Strip<ds, b, c>:
  match ps:
    case Th.Pars.refl{e}:
      Strip{b1, Th.Pars.refl{Equal.sym(Bk.Term, b1, b, eb)}, (%Equal.sym(Bk.Term, b1, b, eb) : Th.Par<ds, c, _>; %e : Th.Par<ds, _, b>; h)}
    case Th.Pars.step{+m, s, rest}:
      {\{Strip: d => pb => pc => Strip{d, Th.Pars.step{dev(ds, a1), (%ea : Th.Par<ds, b, dev(ds, _)>; MP.Step.par(ds, b, dev(ds, a), tri(ds, a, b, MP.Step.of(ds, a, b, h)))), pb}, pc}; \{}} : @r2: Strip<ds, dev(ds, a1), c> -> Strip<ds, b, c>}((%ea : Strip<ds, dev(ds, _), c>; strip(ds, m, dev(ds, a), c, rest, MP.Step.par(ds, m, dev(ds, a), tri(ds, a, m, MP.Step.of(ds, a, m, s))), m, dev(ds, a1), {==}, Equal.sym(Bk.Term, dev(ds, a), dev(ds, a1), (%ea : {dev(ds, a) == dev(ds, _) : Bk.Term}; {==})))))

# a term that b and c both reach
type Join<-ds: List<&2, Bk.Def>, -b: Bk.Term, -c: Bk.Term> is Type:
  Join{d: Bk.Term, pb: Th.Pars<ds, b, d>, pc: Th.Pars<ds, c, d>}

def Join.go(+ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, -c: Bk.Term, p: Th.Pars<ds, a, b>, w: Join<ds, a, c>, +a1: Bk.Term, +ea: {a == a1 : Bk.Term}) -> Join<ds, b, c>:
  match p w:
    case Th.Pars.refl{e} Join{d, h1, h2}:
      Join{d, (%e : Th.Pars<ds, _, d>; h1), h2}
    case Th.Pars.step{+m, s, rest} Join{+d, h1, h2}:
      Join.go(ds, m, b, c, rest, {\{Strip: +d2 => pb => pc => Join{d2, pb, P.trans(ds, c, d, d2, h2, P.one(ds, d, d2, pc))}; \{}} : @st2: Strip<ds, m, d> -> Join<ds, m, c>}(strip(ds, a, m, d, h1, s, a1, m, ea, {==})), m, {==})

# conversion is transitive (Lean: conv_trans)
def conv_trans(+ds: List<&2, Bk.Def>, -a: Bk.Term, +b: Bk.Term, -c: Bk.Term, x: Th.Conv<ds, a, b>, y: Th.Conv<ds, b, c>) -> Th.Conv<ds, a, c>:
  match x y:
    case Th.Conv{m1, h1, h2} Th.Conv{+m2, h3, h4}:
      {\{Join: +d => h5 => h6 => Th.Conv{d, P.trans(ds, a, m1, d, h1, h5), P.trans(ds, c, m2, d, h4, h6)}; \{}} : @j2: Join<ds, m1, m2> -> Th.Conv<ds, a, c>}(Join.go(ds, b, m1, m2, h2, Join{m2, h3, Th.Pars.refl{{==}}}, b, {==}))
