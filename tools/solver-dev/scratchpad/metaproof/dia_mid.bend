
# The triangle
# ------------

def Tri.beta(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +p: Bk.Quan, +g2: Bk.Term, +x2: Bk.Term, -DF: Bk.Term, +DX: Bk.Term, i: InvLam<ds, g2, DF>, ihx: Th.Par<ds, x2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Lam{p, g2}, x2}, Dev.beta(q, DF, DX)>:
  match i:
    case InvLam{+p2, +G, pg, e}:
      %Equal.sym(Bk.Term, DF, Bk.Term.Lam{p2, G}, e) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Lam{p, g2}, x2}, Dev.beta(q, _, DX)>
      Th.Par.beta{q, p, g2, G, x2, DX, pg, ihx, {==}, {==}}

def Tri.split(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +r: Bk.Quan, +h2: Bk.Term, +a2: Bk.Term, +b2: Bk.Term, -DF: Bk.Term, -DX: Bk.Term, i1: InvPrj<ds, h2, DF>, i2: InvTup<ds, r, a2, b2, DX>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, Bk.Term.Tup{r, a2, b2}}, Dev.prj(q, DF, DX)>:
  match i1 i2:
    case InvPrj{+H, ph, e1} InvTup{+A, +B, pa, pb, e2}:
      %Equal.sym(Bk.Term, DF, Bk.Term.Prj{H}, e1) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, Bk.Term.Tup{r, a2, b2}}, Dev.prj(q, _, DX)>
      %Equal.sym(Bk.Term, DX, Bk.Term.Tup{r, A, B}, e2) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Prj{h2}, Bk.Term.Tup{r, a2, b2}}, Dev.prj(q, Bk.Term.Prj{H}, _)>
      Th.Par.split{q, r, h2, H, a2, A, b2, B, ph, pa, pb, {==}, {==}}

def Tri.case.if(b: Bool, -ds: List<&2, Bk.Def>, +q: Bk.Quan, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, +H: Bk.Term, +M: Bk.Term, ph: Th.Par<ds, h2, H>, pm: Th.Par<ds, m2, M>, +hb: {b == Sd.Name.is_eq(j, k) : Bool}) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{j}}, Dev.if(b, H, Bk.Term.App{q, M, Bk.Term.Lab{j}})>:
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Pk.name.eq(j, k, Equal.sym(Bool, True{}, Sd.Name.is_eq(j, k), hb))) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{_}}, H>
      Th.Par.hit{q, k, h2, m2, ph, {==}}
    case False{}:
      Th.Par.miss{q, j, k, h2, m2, M, pm, Equal.sym(Bool, False{}, Sd.Name.is_eq(j, k), hb), {==}, {==}}

def Tri.case(-ds: List<&2, Bk.Def>, +q: Bk.Quan, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +h2: Bk.Term, +m2: Bk.Term, -DF: Bk.Term, i: InvMat<ds, k, h2, m2, DF>) -> Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{j}}, Dev.case(q, j, DF)>:
  match i:
    case InvMat{+H, +M, ph, pm, e}:
      %Equal.sym(Bk.Term, DF, Bk.Term.Mat{k, H, M}, e) : Th.Par<ds, Bk.Term.App{q, Bk.Term.Mat{k, h2, m2}, Bk.Term.Lab{j}}, Dev.case(q, j, _)>
      Tri.case.if(Sd.Name.is_eq(j, k), ds, q, j, k, h2, m2, H, M, ph, pm, {==})

def Tri.ref.if(b: Bool, -ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +n: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, +o: Bool, e: {Some{Bk.Def{n, T, v, o}} == Ev.Book.get(ds, k) : Maybe<Bk.Def>}, hb: {b == Th.Term.is_closed(v, 0n) : Bool}) -> Th.Par<ds, Bk.Term.Ref{k}, Dev.if(b, v, Bk.Term.Ref{k})>:
  match b:
    case True{}:
      Th.Par.delta{k, n, T, o, Equal.sym(Maybe<Bk.Def>, Some{Bk.Def{n, T, v, o}}, Ev.Book.get(ds, k), e), Equal.sym(Bool, True{}, Th.Term.is_closed(v, 0n), hb), {==}}
    case False{}:
      Th.Par.ref{k, {==}, {==}}

def Tri.ref(-ds: List<&2, Bk.Def>, m: Maybe<Bk.Def>, +k: List<&2, Word(8n)>, e: {m == Ev.Book.get(ds, k) : Maybe<Bk.Def>}) -> Th.Par<ds, Bk.Term.Ref{k}, Dev.ref(m, k)>:
  match m:
    case None{}:
      Th.Par.ref{k, {==}, {==}}
    case Some{Bk.Def{+n, +T, +v, +o}}:
      Tri.ref.if(Th.Term.is_closed(v, 0n), ds, k, n, T, v, o, e, {==})

def Tri.same(-ds: List<&2, Bk.Def>, -u: Bk.Term, g: MP.Got<u>) -> Th.Par<ds, u, u>:
  match g:
    case MP.Got{+v, e}:
      %e : Th.Par<ds, _, _>
      P.refl(ds, v)

def Tri.lams(p: Bk.Quan, q: Bk.Quan, ep: {Th.Quan.lams_as(p, q) == True{} : Bool}) -> {Th.Quan.lams_as(Th.Quan.lin(q), p) == True{} : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q1{}), Bk.Quan.Q0{}) == True{} : Bool}, ep)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q2{}), Bk.Quan.Q0{}) == True{} : Bool}, ep)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q0{}), Bk.Quan.Q1{}) == True{} : Bool}, ep)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q0{}), Bk.Quan.Q2{}) == True{} : Bool}, ep)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.ff({Th.Quan.lams_as(Th.Quan.lin(Bk.Quan.Q1{}), Bk.Quan.Q2{}) == True{} : Bool}, ep)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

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
    case MP.QV.min{e}:
      %e : Th.Par<ds, _, Th.Term.qmin(A, B)>
      Th.Par.meet{a, A, b, B, pa, pb, {==}, {==}}
