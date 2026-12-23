# The meet of two quantities
# -------------------------

# a term that passes the test of a quantity is its label
def is_quan_lab(+t: Bk.Term, +q: Bk.Quan, +h: {True{} == Th.Term.is_quan(t, q) : Bool}) -> {Th.Term.quan(q) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{p0}:
      K.ft({Th.Term.quan(q) == Bk.Term.Var{p0} : Bk.Term}, h)
    case Bk.Term.Ref{p0}:
      K.ft({Th.Term.quan(q) == Bk.Term.Ref{p0} : Bk.Term}, h)
    case Bk.Term.Ann{p0, p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Ann{p0, p1} : Bk.Term}, h)
    case Bk.Term.Let{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Let{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Typ{p0}:
      K.ft({Th.Term.quan(q) == Bk.Term.Typ{p0} : Bk.Term}, h)
    case Bk.Term.Min{p0, p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Min{p0, p1} : Bk.Term}, h)
    case Bk.Term.All{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.All{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Lam{p0, p1}:
      K.ft({Th.Term.quan(q) == Bk.Term.Lam{p0, p1} : Bk.Term}, h)
    case Bk.Term.App{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.App{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Sig{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Sig{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Tup{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Tup{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Prj{p0}:
      K.ft({Th.Term.quan(q) == Bk.Term.Prj{p0} : Bk.Term}, h)
    case Bk.Term.Enu{p0}:
      K.ft({Th.Term.quan(q) == Bk.Term.Enu{p0} : Bk.Term}, h)
    case Bk.Term.Mat{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Mat{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.ft({Th.Term.quan(q) == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Eql{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Rfl{}:
      K.ft({Th.Term.quan(q) == Bk.Term.Rfl{} : Bk.Term}, h)
    case Bk.Term.Rwt{p0, p1, p2}:
      K.ft({Th.Term.quan(q) == Bk.Term.Rwt{p0, p1, p2} : Bk.Term}, h)
    case Bk.Term.Lab{k}:
      Equal.cong(List<&2, Word(8n)>, Bk.Term, n => Bk.Term.Lab{n}, Ev.Quan.name(q), k, Equal.sym(List<&2, Word(8n)>, k, Ev.Quan.name(q), Pk.name.eq(k, Ev.Quan.name(q), Equal.sym(Bool, True{}, Sd.Name.is_eq(k, Ev.Quan.name(q)), h))))

# how the meet of a and b comes (Lean: qmin_view)
type QV<-a: Bk.Term, -b: Bk.Term> is Data:
  QV.l2{ea: {Th.Term.quan(Bk.Quan.Q2{}) == a : Bk.Term}}
  QV.r2{eb: {Th.Term.quan(Bk.Quan.Q2{}) == b : Bk.Term}}
  QV.l0{ea: {Th.Term.quan(Bk.Quan.Q0{}) == a : Bk.Term}}
  QV.r0{eb: {Th.Term.quan(Bk.Quan.Q0{}) == b : Bk.Term}}
  QV.b1{ea: {Th.Term.quan(Bk.Quan.Q1{}) == a : Bk.Term}, eb: {Th.Term.quan(Bk.Quan.Q1{}) == b : Bk.Term}}
  QV.min{e: {Bk.Term.Min{a, b} == Th.Term.qmin(a, b) : Bk.Term}}

def QV.go(b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +a: Bk.Term, +b: Bk.Term, +h1: {b1 == Th.Term.is_quan(a, Bk.Quan.Q2{}) : Bool}, +h2: {b2 == Th.Term.is_quan(b, Bk.Quan.Q2{}) : Bool}, +h3: {b3 == Th.Term.is_quan(a, Bk.Quan.Q0{}) : Bool}, +h4: {b4 == Th.Term.is_quan(b, Bk.Quan.Q0{}) : Bool}, +h5: {b5 == Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})) : Bool}) -> QV<a, b>:
  match b1 b2 b3 b4 b5:
    case True{} _ _ _ _:
      QV.l2{is_quan_lab(a, Bk.Quan.Q2{}, h1)}
    case False{} True{} _ _ _:
      QV.r2{is_quan_lab(b, Bk.Quan.Q2{}, h2)}
    case False{} False{} True{} _ _:
      QV.l0{is_quan_lab(a, Bk.Quan.Q0{}, h3)}
    case False{} False{} False{} True{} _:
      QV.r0{is_quan_lab(b, Bk.Quan.Q0{}, h4)}
    case False{} False{} False{} False{} True{}:
      QV.b1{is_quan_lab(a, Bk.Quan.Q1{}, Equal.sym(Bool, Th.Term.is_quan(a, Bk.Quan.Q1{}), True{}, K.and.l(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{}), Equal.sym(Bool, True{}, Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), h5)))), is_quan_lab(b, Bk.Quan.Q1{}, Equal.sym(Bool, Th.Term.is_quan(b, Bk.Quan.Q1{}), True{}, K.and.r(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{}), Equal.sym(Bool, True{}, Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), h5))))}
    case False{} False{} False{} False{} False{}:
      QV.min{(
      %h1 : {Bk.Term.Min{a, b} == Th.Term.qmin.pick(_, Th.Term.is_quan(b, Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b) : Bk.Term}
      %h2 : {Bk.Term.Min{a, b} == Th.Term.qmin.pick(False{}, _, Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b) : Bk.Term}
      %h3 : {Bk.Term.Min{a, b} == Th.Term.qmin.pick(False{}, False{}, _, Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b) : Bk.Term}
      %h4 : {Bk.Term.Min{a, b} == Th.Term.qmin.pick(False{}, False{}, False{}, _, Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b) : Bk.Term}
      %h5 : {Bk.Term.Min{a, b} == Th.Term.qmin.pick(False{}, False{}, False{}, False{}, _, a, b) : Bk.Term}
      {==})}

def QV.of(+a: Bk.Term, +b: Bk.Term) -> QV<a, b>:
  QV.go(Th.Term.is_quan(a, Bk.Quan.Q2{}), Th.Term.is_quan(b, Bk.Quan.Q2{}), Th.Term.is_quan(a, Bk.Quan.Q0{}), Th.Term.is_quan(b, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(a, Bk.Quan.Q1{}), Th.Term.is_quan(b, Bk.Quan.Q1{})), a, b, {==}, {==}, {==}, {==}, {==})

def qmin_r2.if(bx: Bool, +x: Bk.Term, +h: {bx == Th.Term.is_quan(x, Bk.Quan.Q2{}) : Bool}) -> {x == Th.Term.qmin.pick(bx, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q2{}), Th.Term.is_quan(x, Bk.Quan.Q0{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(x, Bk.Quan.Q1{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q2{}), Bk.Quan.Q1{})), x, Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}:
  match bx:
    case True{}:
      Equal.sym(Bk.Term, Th.Term.quan(Bk.Quan.Q2{}), x, is_quan_lab(x, Bk.Quan.Q2{}, h))
    case False{}:
      {==}

# the meet with the label of 2 on the right (Lean: qmin_eq)
def qmin_r2(+x: Bk.Term) -> {x == Th.Term.qmin(x, Th.Term.quan(Bk.Quan.Q2{})) : Bk.Term}:
  qmin_r2.if(Th.Term.is_quan(x, Bk.Quan.Q2{}), x, {==})

def qmin_l0.if(bx: Bool, -x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), bx, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Th.Term.is_quan(x, Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{}), Th.Term.is_quan(x, Bk.Quan.Q1{})), Th.Term.quan(Bk.Quan.Q0{}), x) : Bk.Term}:
  match bx:
    case True{}:
      {==}
    case False{}:
      {==}

# the meet with the label of 0 on the left (Lean: qmin_eq)
def qmin_l0(+x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(Th.Term.quan(Bk.Quan.Q0{}), x) : Bk.Term}:
  qmin_l0.if(Th.Term.is_quan(x, Bk.Quan.Q2{}), x)

def qmin_r0.if(bx: Bool, by: Bool, -x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin.pick(bx, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q2{}), by, Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q0{}), Bool.and(Th.Term.is_quan(x, Bk.Quan.Q1{}), Th.Term.is_quan(Th.Term.quan(Bk.Quan.Q0{}), Bk.Quan.Q1{})), x, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}:
  match bx by:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the meet with the label of 0 on the right (Lean: qmin_eq)
def qmin_r0(+x: Bk.Term) -> {Th.Term.quan(Bk.Quan.Q0{}) == Th.Term.qmin(x, Th.Term.quan(Bk.Quan.Q0{})) : Bk.Term}:
  qmin_r0.if(Th.Term.is_quan(x, Bk.Quan.Q2{}), Th.Term.is_quan(x, Bk.Quan.Q0{}), x)

# Shift
# -----
