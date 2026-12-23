import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as Ev

# Theory
# ======
#
# The kernel's declarative theory (bend/bend2/bendtt.lean, CLAIMS) as Bend types: Par, Pars,
# Conv, Fits and Typed, rule for rule. A value of one of these types is a derivation. Every
# field of a rule is live, so that a closed, live value holds no part that the kernel could
# not read. Where the kernel's rule takes any substitution, the rule here takes a list of
# terms, as Ev.Term.subst reads it.

# Quantities
# ----------

def Quan.is_eq(p: Bk.Quan, q: Bk.Quan) -> Bool:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      True{}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      True{}
    case _ _:
      False{}

# a λ's quantity, as far as conversion sees it
def Quan.lin(q: Bk.Quan) -> Bk.Quan:
  match q:
    case Bk.Quan.Q2{}:
      Bk.Quan.Q1{}
    case r:
      r

# p is q, or q as conversion sees it
def Quan.lams_as(+p: Bk.Quan, +q: Bk.Quan) -> Bool:
  Quan.is_eq(p, q) || Quan.is_eq(p, Quan.lin(q))

# the label of a quantity
def Term.quan(q: Bk.Quan) -> Bk.Term:
  Bk.Term.Lab{Ev.Quan.name(q)}

# Type
def Term.T1() -> Bk.Term:
  Bk.Term.Typ{Term.quan(Bk.Quan.Q1{})}

# Data
def Term.T2() -> Bk.Term:
  Bk.Term.Typ{Term.quan(Bk.Quan.Q2{})}

# the kind a q binder's domain needs, inside a type of kind K
def Term.kindof(q: Bk.Quan, K: Bk.Term) -> Bk.Term:
  match q:
    case Bk.Quan.Q0{}:
      Term.T1()
    case Bk.Quan.Q1{}:
      K
    case Bk.Quan.Q2{}:
      Term.T2()

# the labels of a quantity
def Names.quans() -> List<&2, List<&2, Word(8n)>>:
  [Ev.Quan.name(Bk.Quan.Q0{}), Ev.Quan.name(Bk.Quan.Q1{}), Ev.Quan.name(Bk.Quan.Q2{})]

# t is the label of q
def Term.is_quan(t: Bk.Term, q: Bk.Quan) -> Bool:
  match t:
    case Bk.Term.Lab{k}:
      Sd.Name.is_eq(k, Ev.Quan.name(q))
    case _:
      False{}

def Term.qmin.pick(a2: Bool, b2: Bool, a0: Bool, b0: Bool, both1: Bool, a: Bk.Term, b: Bk.Term) -> Bk.Term:
  match a2 b2 a0 b0 both1:
    case True{} _ _ _ _:
      b
    case False{} True{} _ _ _:
      a
    case False{} False{} True{} _ _:
      Term.quan(Bk.Quan.Q0{})
    case False{} False{} False{} True{} _:
      Term.quan(Bk.Quan.Q0{})
    case False{} False{} False{} False{} True{}:
      Term.quan(Bk.Quan.Q1{})
    case False{} False{} False{} False{} False{}:
      Bk.Term.Min{a, b}

# the meet of two quantities, as far as they are known
def Term.qmin(+a: Bk.Term, +b: Bk.Term) -> Bk.Term:
  Term.qmin.pick(
    Term.is_quan(a, Bk.Quan.Q2{}),
    Term.is_quan(b, Bk.Quan.Q2{}),
    Term.is_quan(a, Bk.Quan.Q0{}),
    Term.is_quan(b, Bk.Quan.Q0{}),
    Term.is_quan(a, Bk.Quan.Q1{}) && Term.is_quan(b, Bk.Quan.Q1{}),
    a,
    b
  )

# Names and contexts
# ------------------

# ks has the name k
def Names.has(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Sd.Name.is_eq(j, k) || Names.has(rest, k)

# each name of ks is in js
def Names.within(ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Names.has(js, k) && Names.within(rest, js)

def Names.erase.if(is_k: Bool, j: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>, erased: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match is_k:
    case True{}:
      rest
    case False{}:
      Con{j, erased}

# ks without its first k
def Names.erase(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+j, +rest}:
      Names.erase.if(Sd.Name.is_eq(j, k), j, rest, Names.erase(rest, k))

# the type of the variable i
def Ctx.get(G: List<&2, Bk.Term>, i: Nat) -> Maybe<Bk.Term>:
  match G i:
    case Nil{} _:
      None{}
    case Con{A, _} 0n:
      Some{A}
    case Con{_, rest} 1n+j:
      Ctx.get(rest, j)

# Terms
# -----

# each variable of t is below d: t is closed under d binders
def Term.is_closed(t: Bk.Term, +d: Nat) -> Bool:
  match t:
    case Bk.Term.Var{i}:
      Nat.is_lt(i, d)
    case Bk.Term.Ref{_}:
      True{}
    case Bk.Term.Ann{x, T}:
      Term.is_closed(x, d) && Term.is_closed(T, d)
    case Bk.Term.Let{_, v, f}:
      Term.is_closed(v, d) && Term.is_closed(f, 1n+d)
    case Bk.Term.Typ{q}:
      Term.is_closed(q, d)
    case Bk.Term.Min{a, b}:
      Term.is_closed(a, d) && Term.is_closed(b, d)
    case Bk.Term.All{_, A, B}:
      Term.is_closed(A, d) && Term.is_closed(B, 1n+d)
    case Bk.Term.Lam{_, f}:
      Term.is_closed(f, 1n+d)
    case Bk.Term.App{_, f, x}:
      Term.is_closed(f, d) && Term.is_closed(x, d)
    case Bk.Term.Sig{_, A, B}:
      Term.is_closed(A, d) && Term.is_closed(B, 1n+d)
    case Bk.Term.Tup{_, a, b}:
      Term.is_closed(a, d) && Term.is_closed(b, d)
    case Bk.Term.Prj{h}:
      Term.is_closed(h, d)
    case Bk.Term.Enu{_}:
      True{}
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Mat{_, h, m}:
      Term.is_closed(h, d) && Term.is_closed(m, d)
    case Bk.Term.Efq{}:
      True{}
    case Bk.Term.Eql{a, b, T}:
      Term.is_closed(a, d) && Term.is_closed(b, d) && Term.is_closed(T, d)
    case Bk.Term.Rfl{}:
      True{}
    case Bk.Term.Rwt{e, P, f}:
      Term.is_closed(e, d) && Term.is_closed(P, 2n+d) && Term.is_closed(f, d)

# t under one more binder
def Term.up(t: Bk.Term) -> Bk.Term:
  Ev.Term.shift(t, 1n, 0n)

# a pair match's motive P, at the pair of its two new variables
def Term.at_pair(r: Bk.Quan, P: Bk.Term) -> Bk.Term:
  Ev.Term.subst(
    Ev.Term.shift(P, 2n, 1n),
    [Bk.Term.Tup{r, Bk.Term.Var{1n}, Bk.Term.Var{0n}}],
    0n
  )

# Reduction
# ---------

# t reduces to u in one parallel step
type Par<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Type:
  Par.var{i: Nat, et: {t == Bk.Term.Var{i} : Bk.Term}, eu: {u == Bk.Term.Var{i} : Bk.Term}}
  Par.ref{k: List<&2, Word(8n)>, et: {t == Bk.Term.Ref{k} : Bk.Term}, eu: {u == Bk.Term.Ref{k} : Bk.Term}}
  Par.ann{
    x: Bk.Term,
    x2: Bk.Term,
    T: Bk.Term,
    T2: Bk.Term,
    px: Par<ds, x, x2>,
    pT: Par<ds, T, T2>,
    et: {t == Bk.Term.Ann{x, T} : Bk.Term},
    eu: {u == Bk.Term.Ann{x2, T2} : Bk.Term}
  }
  Par.lett{
    q: Bk.Quan,
    v: Bk.Term,
    v2: Bk.Term,
    f: Bk.Term,
    f2: Bk.Term,
    pv: Par<ds, v, v2>,
    pf: Par<ds, f, f2>,
    et: {t == Bk.Term.Let{q, v, f} : Bk.Term},
    eu: {u == Bk.Term.Let{q, v2, f2} : Bk.Term}
  }
  Par.typ{
    q: Bk.Term,
    q2: Bk.Term,
    pq: Par<ds, q, q2>,
    et: {t == Bk.Term.Typ{q} : Bk.Term},
    eu: {u == Bk.Term.Typ{q2} : Bk.Term}
  }
  Par.min{
    a: Bk.Term,
    a2: Bk.Term,
    b: Bk.Term,
    b2: Bk.Term,
    pa: Par<ds, a, a2>,
    pb: Par<ds, b, b2>,
    et: {t == Bk.Term.Min{a, b} : Bk.Term},
    eu: {u == Bk.Term.Min{a2, b2} : Bk.Term}
  }
  Par.all{
    q: Bk.Quan,
    A: Bk.Term,
    A2: Bk.Term,
    B: Bk.Term,
    B2: Bk.Term,
    pA: Par<ds, A, A2>,
    pB: Par<ds, B, B2>,
    et: {t == Bk.Term.All{q, A, B} : Bk.Term},
    eu: {u == Bk.Term.All{q, A2, B2} : Bk.Term}
  }
  Par.lam{
    q: Bk.Quan,
    p: Bk.Quan,
    f: Bk.Term,
    f2: Bk.Term,
    pf: Par<ds, f, f2>,
    ep: {Quan.lams_as(p, q) == True{} : Bool},
    et: {t == Bk.Term.Lam{q, f} : Bk.Term},
    eu: {u == Bk.Term.Lam{p, f2} : Bk.Term}
  }
  Par.app{
    q: Bk.Quan,
    f: Bk.Term,
    f2: Bk.Term,
    x: Bk.Term,
    x2: Bk.Term,
    pf: Par<ds, f, f2>,
    px: Par<ds, x, x2>,
    et: {t == Bk.Term.App{q, f, x} : Bk.Term},
    eu: {u == Bk.Term.App{q, f2, x2} : Bk.Term}
  }
  Par.sig{
    q: Bk.Quan,
    A: Bk.Term,
    A2: Bk.Term,
    B: Bk.Term,
    B2: Bk.Term,
    pA: Par<ds, A, A2>,
    pB: Par<ds, B, B2>,
    et: {t == Bk.Term.Sig{q, A, B} : Bk.Term},
    eu: {u == Bk.Term.Sig{q, A2, B2} : Bk.Term}
  }
  Par.tup{
    q: Bk.Quan,
    a: Bk.Term,
    a2: Bk.Term,
    b: Bk.Term,
    b2: Bk.Term,
    pa: Par<ds, a, a2>,
    pb: Par<ds, b, b2>,
    et: {t == Bk.Term.Tup{q, a, b} : Bk.Term},
    eu: {u == Bk.Term.Tup{q, a2, b2} : Bk.Term}
  }
  Par.prj{
    h: Bk.Term,
    h2: Bk.Term,
    ph: Par<ds, h, h2>,
    et: {t == Bk.Term.Prj{h} : Bk.Term},
    eu: {u == Bk.Term.Prj{h2} : Bk.Term}
  }
  Par.enu{
    ks: List<&2, List<&2, Word(8n)>>,
    et: {t == Bk.Term.Enu{ks} : Bk.Term},
    eu: {u == Bk.Term.Enu{ks} : Bk.Term}
  }
  Par.lab{k: List<&2, Word(8n)>, et: {t == Bk.Term.Lab{k} : Bk.Term}, eu: {u == Bk.Term.Lab{k} : Bk.Term}}
  Par.mat{
    k: List<&2, Word(8n)>,
    h: Bk.Term,
    h2: Bk.Term,
    m: Bk.Term,
    m2: Bk.Term,
    ph: Par<ds, h, h2>,
    pm: Par<ds, m, m2>,
    et: {t == Bk.Term.Mat{k, h, m} : Bk.Term},
    eu: {u == Bk.Term.Mat{k, h2, m2} : Bk.Term}
  }
  Par.efq{et: {t == Bk.Term.Efq{} : Bk.Term}, eu: {u == Bk.Term.Efq{} : Bk.Term}}
  Par.eql{
    a: Bk.Term,
    a2: Bk.Term,
    b: Bk.Term,
    b2: Bk.Term,
    T: Bk.Term,
    T2: Bk.Term,
    pa: Par<ds, a, a2>,
    pb: Par<ds, b, b2>,
    pT: Par<ds, T, T2>,
    et: {t == Bk.Term.Eql{a, b, T} : Bk.Term},
    eu: {u == Bk.Term.Eql{a2, b2, T2} : Bk.Term}
  }
  Par.rfl{et: {t == Bk.Term.Rfl{} : Bk.Term}, eu: {u == Bk.Term.Rfl{} : Bk.Term}}
  Par.rwt{
    e: Bk.Term,
    e2: Bk.Term,
    P: Bk.Term,
    P2: Bk.Term,
    f: Bk.Term,
    f2: Bk.Term,
    pe: Par<ds, e, e2>,
    pP: Par<ds, P, P2>,
    pf: Par<ds, f, f2>,
    et: {t == Bk.Term.Rwt{e, P, f} : Bk.Term},
    eu: {u == Bk.Term.Rwt{e2, P2, f2} : Bk.Term}
  }
  # δ unfolds only a closed body
  Par.delta{
    k: List<&2, Word(8n)>,
    n: List<&2, Word(8n)>,
    T: Bk.Term,
    o: Bool,
    eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, T, u, o}} : Maybe<Bk.Def>},
    ec: {Term.is_closed(u, 0n) == True{} : Bool},
    et: {t == Bk.Term.Ref{k} : Bk.Term}
  }
  Par.unann{x: Bk.Term, T: Bk.Term, px: Par<ds, x, u>, et: {t == Bk.Term.Ann{x, T} : Bk.Term}}
  Par.unlet{
    q: Bk.Quan,
    v: Bk.Term,
    v2: Bk.Term,
    f: Bk.Term,
    f2: Bk.Term,
    pv: Par<ds, v, v2>,
    pf: Par<ds, f, f2>,
    et: {t == Bk.Term.Let{q, v, f} : Bk.Term},
    eu: {u == Ev.Term.inst(f2, v2) : Bk.Term}
  }
  Par.beta{
    q: Bk.Quan,
    p: Bk.Quan,
    f: Bk.Term,
    f2: Bk.Term,
    x: Bk.Term,
    x2: Bk.Term,
    pf: Par<ds, f, f2>,
    px: Par<ds, x, x2>,
    et: {t == Bk.Term.App{q, Bk.Term.Lam{p, f}, x} : Bk.Term},
    eu: {u == Ev.Term.inst(f2, x2) : Bk.Term}
  }
  Par.split{
    q: Bk.Quan,
    r: Bk.Quan,
    h: Bk.Term,
    h2: Bk.Term,
    a: Bk.Term,
    a2: Bk.Term,
    b: Bk.Term,
    b2: Bk.Term,
    ph: Par<ds, h, h2>,
    pa: Par<ds, a, a2>,
    pb: Par<ds, b, b2>,
    et: {t == Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a, b}} : Bk.Term},
    eu: {u == Bk.Term.App{q, Bk.Term.App{Ev.Quan.fld(r, q), h2, a2}, b2} : Bk.Term}
  }
  Par.hit{
    q: Bk.Quan,
    k: List<&2, Word(8n)>,
    h: Bk.Term,
    m: Bk.Term,
    ph: Par<ds, h, u>,
    et: {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{k}} : Bk.Term}
  }
  Par.miss{
    q: Bk.Quan,
    j: List<&2, Word(8n)>,
    k: List<&2, Word(8n)>,
    h: Bk.Term,
    m: Bk.Term,
    m2: Bk.Term,
    pm: Par<ds, m, m2>,
    ne: {Sd.Name.is_eq(j, k) == False{} : Bool},
    et: {t == Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lab{j}} : Bk.Term},
    eu: {u == Bk.Term.App{q, m2, Bk.Term.Lab{j}} : Bk.Term}
  }
  Par.cast{P: Bk.Term, f: Bk.Term, pf: Par<ds, f, u>, et: {t == Bk.Term.Rwt{Bk.Term.Rfl{}, P, f} : Bk.Term}}
  Par.meet{
    a: Bk.Term,
    a2: Bk.Term,
    b: Bk.Term,
    b2: Bk.Term,
    pa: Par<ds, a, a2>,
    pb: Par<ds, b, b2>,
    et: {t == Bk.Term.Min{a, b} : Bk.Term},
    eu: {u == Term.qmin(a2, b2) : Bk.Term}
  }

# t reduces to u in any number of parallel steps
type Pars<-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term> is Type:
  Pars.refl{e: {t == u : Bk.Term}}
  Pars.step{m: Bk.Term, p: Par<ds, t, m>, rest: Pars<ds, m, u>}

# a and b reduce to one term
type Conv<-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term> is Type:
  Conv{c: Bk.Term, pa: Pars<ds, a, c>, pb: Pars<ds, b, c>}

# Fitting
# -------

# U fits T: they convert; or they are kinds, and U's is Data wherever T's is; or enums, U's
# labels among T's; or ∀s at one quantity, T's domain fitting U's and U's codomain T's; or by
# a term between
type Fits<-ds: List<&2, Bk.Def>, -U: Bk.Term, -T: Bk.Term> is Type:
  Fits.conv{c: Conv<ds, U, T>}
  Fits.typ{
    g: Bk.Term,
    h: Bk.Term,
    f: @e: List<&2, Bk.Term> -> Conv<ds, Ev.Term.subst(h, e, 0n), Term.quan(Bk.Quan.Q2{})> -> Conv<
      ds,
      Ev.Term.subst(g, e, 0n),
      Term.quan(Bk.Quan.Q2{})>,
    eU: {U == Bk.Term.Typ{g} : Bk.Term},
    eT: {T == Bk.Term.Typ{h} : Bk.Term}
  }
  Fits.enu{
    ks: List<&2, List<&2, Word(8n)>>,
    js: List<&2, List<&2, Word(8n)>>,
    es: {Names.within(ks, js) == True{} : Bool},
    eU: {U == Bk.Term.Enu{ks} : Bk.Term},
    eT: {T == Bk.Term.Enu{js} : Bk.Term}
  }
  Fits.all{
    q: Bk.Quan,
    A: Bk.Term,
    B: Bk.Term,
    C: Bk.Term,
    D: Bk.Term,
    pA: Fits<ds, C, A>,
    pB: Fits<ds, B, D>,
    eU: {U == Bk.Term.All{q, A, B} : Bk.Term},
    eT: {T == Bk.Term.All{q, C, D} : Bk.Term}
  }
  Fits.trans{M: Bk.Term, p1: Fits<ds, U, M>, p2: Fits<ds, M, T>}

# Typing
# ------

# what a rule asks of the domain A of a q binder: a Data kind when q is 2
def Typed.data(ds: List<&2, Bk.Def>, G: List<&2, Bk.Term>, q: Bk.Quan, A: Bk.Term) -> Type:
  match q:
    case Bk.Quan.Q2{}:
      Typed<ds, G, A, Term.T2()>
    case _:
      Unit

# t has the type T, under the types G of its variables, the last one first
type Typed<-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -T: Bk.Term> is Type:
  Typed.var{
    i: Nat,
    A: Bk.Term,
    eg: {Ctx.get(G, i) == Some{A} : Maybe<Bk.Term>},
    et: {t == Bk.Term.Var{i} : Bk.Term},
    eT: {T == Ev.Term.shift(A, 1n+i, 0n) : Bk.Term}
  }
  # any instance of a def's type
  Typed.ref{
    k: List<&2, Word(8n)>,
    n: List<&2, Word(8n)>,
    D: Bk.Term,
    v: Bk.Term,
    o: Bool,
    e: List<&2, Bk.Term>,
    eg: {Ev.Book.get(ds, k) == Some{Bk.Def{n, D, v, o}} : Maybe<Bk.Def>},
    et: {t == Bk.Term.Ref{k} : Bk.Term},
    eT: {T == Ev.Term.subst(D, e, 0n) : Bk.Term}
  }
  Typed.ann{
    x: Bk.Term,
    pT: Typed<ds, G, T, Term.T1()>,
    px: Typed<ds, G, x, T>,
    et: {t == Bk.Term.Ann{x, T} : Bk.Term}
  }
  Typed.lett{
    q: Bk.Quan,
    v: Bk.Term,
    V: Bk.Term,
    f: Bk.Term,
    pv: Typed<ds, G, v, V>,
    pd: Typed.data(ds, G, q, V),
    pf: Typed<ds, G, Ev.Term.inst(f, v), T>,
    et: {t == Bk.Term.Let{q, v, f} : Bk.Term}
  }
  Typed.typ{
    q: Bk.Term,
    pq: Typed<ds, G, q, Bk.Term.Enu{Names.quans()}>,
    et: {t == Bk.Term.Typ{q} : Bk.Term},
    eT: {T == Term.T1() : Bk.Term}
  }
  Typed.min{
    a: Bk.Term,
    b: Bk.Term,
    pa: Typed<ds, G, a, Bk.Term.Enu{Names.quans()}>,
    pb: Typed<ds, G, b, Bk.Term.Enu{Names.quans()}>,
    et: {t == Bk.Term.Min{a, b} : Bk.Term},
    eT: {T == Bk.Term.Enu{Names.quans()} : Bk.Term}
  }
  Typed.all{
    q: Bk.Quan,
    A: Bk.Term,
    B: Bk.Term,
    pA: Typed<ds, G, A, Term.kindof(q, Term.T1())>,
    pB: Typed<ds, Con{A, G}, B, Term.T1()>,
    et: {t == Bk.Term.All{q, A, B} : Bk.Term},
    eT: {T == Term.T1() : Bk.Term}
  }
  Typed.lam{
    q: Bk.Quan,
    p: Bk.Quan,
    A: Bk.Term,
    B: Bk.Term,
    f: Bk.Term,
    el: {Ev.Quan.lives_as(p, q) == True{} : Bool},
    pd: Typed.data(ds, G, q, A),
    pf: Typed<ds, Con{A, G}, f, B>,
    et: {t == Bk.Term.Lam{q, f} : Bk.Term},
    eT: {T == Bk.Term.All{p, A, B} : Bk.Term}
  }
  Typed.app{
    q: Bk.Quan,
    f: Bk.Term,
    x: Bk.Term,
    A: Bk.Term,
    B: Bk.Term,
    pf: Typed<ds, G, f, Bk.Term.All{q, A, B}>,
    px: Typed<ds, G, x, A>,
    et: {t == Bk.Term.App{q, f, x} : Bk.Term},
    eT: {T == Ev.Term.inst(B, x) : Bk.Term}
  }
  Typed.sig{
    q: Bk.Quan,
    A: Bk.Term,
    B: Bk.Term,
    g: Bk.Term,
    pA: Typed<ds, G, A, Term.kindof(q, Bk.Term.Typ{g})>,
    pB: Typed<ds, Con{A, G}, B, Bk.Term.Typ{Term.up(g)}>,
    et: {t == Bk.Term.Sig{q, A, B} : Bk.Term},
    eT: {T == Bk.Term.Typ{g} : Bk.Term}
  }
  Typed.tup{
    q: Bk.Quan,
    a: Bk.Term,
    b: Bk.Term,
    A: Bk.Term,
    B: Bk.Term,
    pa: Typed<ds, G, a, A>,
    pb: Typed<ds, G, b, Ev.Term.inst(B, a)>,
    et: {t == Bk.Term.Tup{q, a, b} : Bk.Term},
    eT: {T == Bk.Term.Sig{q, A, B} : Bk.Term}
  }
  Typed.prj{
    q: Bk.Quan,
    r: Bk.Quan,
    h: Bk.Term,
    A: Bk.Term,
    B: Bk.Term,
    P: Bk.Term,
    el: {Ev.Quan.live(q) == True{} : Bool},
    ph: Typed<ds, G, h, Bk.Term.All{Ev.Quan.fld(r, q), A, Bk.Term.All{q, B, Term.at_pair(r, P)}}>,
    et: {t == Bk.Term.Prj{h} : Bk.Term},
    eT: {T == Bk.Term.All{q, Bk.Term.Sig{r, A, B}, P} : Bk.Term}
  }
  Typed.enu{
    ks: List<&2, List<&2, Word(8n)>>,
    et: {t == Bk.Term.Enu{ks} : Bk.Term},
    eT: {T == Term.T2() : Bk.Term}
  }
  Typed.lab{
    k: List<&2, Word(8n)>,
    ks: List<&2, List<&2, Word(8n)>>,
    ek: {Names.has(ks, k) == True{} : Bool},
    et: {t == Bk.Term.Lab{k} : Bk.Term},
    eT: {T == Bk.Term.Enu{ks} : Bk.Term}
  }
  Typed.mat{
    q: Bk.Quan,
    k: List<&2, Word(8n)>,
    ks: List<&2, List<&2, Word(8n)>>,
    h: Bk.Term,
    m: Bk.Term,
    P: Bk.Term,
    el: {Ev.Quan.live(q) == True{} : Bool},
    ek: {Names.has(ks, k) == True{} : Bool},
    ph: Typed<ds, G, h, Ev.Term.inst(P, Bk.Term.Lab{k})>,
    pm: Typed<ds, G, m, Bk.Term.All{q, Bk.Term.Enu{Names.erase(ks, k)}, P}>,
    et: {t == Bk.Term.Mat{k, h, m} : Bk.Term},
    eT: {T == Bk.Term.All{q, Bk.Term.Enu{ks}, P} : Bk.Term}
  }
  Typed.efq{
    q: Bk.Quan,
    P: Bk.Term,
    el: {Ev.Quan.live(q) == True{} : Bool},
    et: {t == Bk.Term.Efq{} : Bk.Term},
    eT: {T == Bk.Term.All{q, Bk.Term.Enu{Nil{}}, P} : Bk.Term}
  }
  Typed.eql{
    a: Bk.Term,
    b: Bk.Term,
    A: Bk.Term,
    pA: Typed<ds, G, A, Term.T1()>,
    pa: Typed<ds, G, a, A>,
    pb: Typed<ds, G, b, A>,
    et: {t == Bk.Term.Eql{a, b, A} : Bk.Term},
    eT: {T == Term.T2() : Bk.Term}
  }
  Typed.rfl{
    a: Bk.Term,
    b: Bk.Term,
    A: Bk.Term,
    c: Conv<ds, a, b>,
    et: {t == Bk.Term.Rfl{} : Bk.Term},
    eT: {T == Bk.Term.Eql{a, b, A} : Bk.Term}
  }
  # J: P binds x, then h : {a == x}
  Typed.rwt{
    e: Bk.Term,
    P: Bk.Term,
    f: Bk.Term,
    a: Bk.Term,
    b: Bk.Term,
    A: Bk.Term,
    pe: Typed<ds, G, e, Bk.Term.Eql{a, b, A}>,
    pP: Typed<ds, Con{Bk.Term.Eql{Term.up(a), Bk.Term.Var{0n}, Term.up(A)}, Con{A, G}}, P, Term.T1()>,
    pt: Fits<ds, Ev.Term.inst(Ev.Term.inst(P, Term.up(e)), b), T>,
    pf: Typed<ds, G, f, Ev.Term.inst(Ev.Term.inst(P, Bk.Term.Rfl{}), a)>,
    et: {t == Bk.Term.Rwt{e, P, f} : Bk.Term}
  }
  Typed.conv{U: Bk.Term, p: Typed<ds, G, t, U>, c: Fits<ds, U, T>}

# the def's type is a type, and its closed body has it
type Def.Typed<-ds: List<&2, Bk.Def>, -d: Bk.Def> is Type:
  Def.Typed{
    k: List<&2, Word(8n)>,
    T: Bk.Term,
    v: Bk.Term,
    o: Bool,
    pT: Typed<ds, Nil{}, T, Term.T1()>,
    pv: Typed<ds, Nil{}, v, T>,
    ec: {Term.is_closed(v, 0n) == True{} : Bool},
    ed: {d == Bk.Def{k, T, v, o} : Bk.Def}
  }
