# Prims: values, and steps in a context
# =====================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./kit.bend as K

# Values
# ------

# v has no step, and it is a value
def Vl(-ds: List<&2, Bk.Def>, -v: Bk.Term) -> Data:
  K.P2({El.Eval.step(ds, v) == None{} : Maybe<Bk.Term>}, {El.Eval.vals(ds, v, False{}) == True{} : Bool})

# labels, and pairs of the quantity Q1 of such terms: the terms of numbers
def plain(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Tup{Bk.Quan.Q1{}, a, b}:
      plain(a) && plain(b)
    case _:
      False{}

def Pl(-t: Bk.Term) -> Data:
  {plain(t) == True{} : Bool}

# a plain term is a value
def pl.vl(t: Bk.Term, +ds: List<&2, Bk.Def>, +h: Pl(t)) -> Vl(ds, t):
  match t:
    case Bk.Term.Lab{_}:
      ({==}, {==})
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      {\{Tuple: +sa => +wa => \{Tuple: sb => wb => ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, sa) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}; %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, wa) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, _, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}; %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, sb) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, True{}, _) == None{} : Maybe<Bk.Term>}; {==}), (%Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, wa) : {Bool.and(_, El.Eval.vals(ds, b, False{})) == True{} : Bool}; wb)); \{}}; \{}} : @va2: Vl(ds, a) -> @vb2: Vl(ds, b) -> Vl(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b})}(pl.vl(a, ds, K.and.l(plain(a), plain(b), h)), pl.vl(b, ds, K.and.r(plain(a), plain(b), h)))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Var{_}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Ref{_}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Ann{_, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Let{_, _, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Typ{_}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Min{_, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.All{_, _, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Lam{_, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.App{_, _, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Sig{_, _, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Prj{_}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Enu{_}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Mat{_, _, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Efq{}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Eql{_, _, _}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Rfl{}:
      K.ff(Vl(ds, t), h)
    case Bk.Term.Rwt{+a, _, _}:
      K.ff(Vl(ds, t), h)

# a plain term is Data
def pl.data(t: Bk.Term, +h: Pl(t)) -> {El.Term.is_data(t) == True{} : Bool}:
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      K.and.i(El.Term.is_data(a), El.Term.is_data(b), pl.data(a, K.and.l(plain(a), plain(b), h)), pl.data(b, K.and.r(plain(a), plain(b), h)))
    case Bk.Term.Tup{Bk.Quan.Q0{}, _, _}:
      K.ff({El.Term.is_data(t) == True{} : Bool}, h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, _, _}:
      K.ff({El.Term.is_data(t) == True{} : Bool}, h)
    case Bk.Term.Var{_}:
      h
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Ann{_, _}:
      h
    case Bk.Term.Let{_, _, _}:
      h
    case Bk.Term.Typ{_}:
      h
    case Bk.Term.Min{_, _}:
      h
    case Bk.Term.All{_, _, _}:
      h
    case Bk.Term.Lam{_, _}:
      h
    case Bk.Term.App{_, _, _}:
      h
    case Bk.Term.Sig{_, _, _}:
      h
    case Bk.Term.Prj{_}:
      h
    case Bk.Term.Enu{_}:
      h
    case Bk.Term.Mat{_, _, _}:
      h
    case Bk.Term.Efq{}:
      h
    case Bk.Term.Eql{_, _, _}:
      h
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, _}:
      h

# Contexts
# --------

# a term around the one that has the next step
type Cx is Data:
  # applied to x; the argument of f; in a pair with b or a; what a let binds in f
  Cx.fun{q: Bk.Quan, x: Bk.Term}
  Cx.arg{q: Bk.Quan, f: Bk.Term}
  Cx.fst{b: Bk.Term}
  Cx.snd{a: Bk.Term}
  Cx.let{q: Bk.Quan, f: Bk.Term}

def plug(c: Cx, t: Bk.Term) -> Bk.Term:
  match c:
    case Cx.fun{q, x}:
      Bk.Term.App{q, t, x}
    case Cx.arg{q, f}:
      Bk.Term.App{q, f, t}
    case Cx.fst{b}:
      Bk.Term.Tup{Bk.Quan.Q1{}, t, b}
    case Cx.snd{a}:
      Bk.Term.Tup{Bk.Quan.Q1{}, a, t}
    case Cx.let{q, f}:
      Bk.Term.Let{q, t, f}

def Live(-q: Bk.Quan) -> Data:
  {El.Quan.live(q) == True{} : Bool}

# what ran before is a value
def Ready(-ds: List<&2, Bk.Def>, c: Cx) -> Data:
  match c:
    case Cx.fun{_, _}:
      Unit
    case Cx.arg{q, f}:
      K.P2(Live(q), Vl(ds, f))
    case Cx.fst{_}:
      Unit
    case Cx.snd{a}:
      Vl(ds, a)
    case Cx.let{q, _}:
      Live(q)

def step.elim(-G: Type, m: Maybe<Bk.Term>, n: @+e: {None{} == m : Maybe<Bk.Term>} -> G, s: @+u: Bk.Term -> @+e: {Some{u} == m : Maybe<Bk.Term>} -> G) -> G:
  match m:
    case None{}:
      n({==})
    case Some{+u}:
      s(u, {==})

def plug.go(m: Nat, +c: Cx, +ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, +r: Ready(ds, c), +h: {El.Eval.run(m, ds, Some{t}) == Some{v} : Maybe<Bk.Term>}) ->
  {El.Eval.run(m, ds, Some{plug(c, t)}) == Some{plug(c, v)} : Maybe<Bk.Term>}:
  match m:
    case 0n:
      Equal.cong(Bk.Term, Maybe<Bk.Term>, z => Some{plug(c, z)}, t, v, K.inj(Bk.Term, t, v, h))
    case 1n++p:
      step.elim({El.Eval.run(p, ds, El.Eval.step(ds, plug(c, t))) == Some{plug(c, v)} : Maybe<Bk.Term>}, El.Eval.step(ds, t),
        e => K.ns(Bk.Term, v, {El.Eval.run(p, ds, El.Eval.step(ds, plug(c, t))) == Some{plug(c, v)} : Maybe<Bk.Term>},
          (%K.run.none(p, ds) : {_ == Some{v} : Maybe<Bk.Term>}; (%Equal.sym(Maybe<Bk.Term>, None{}, El.Eval.step(ds, t), e) : {El.Eval.run(p, ds, _) == Some{v} : Maybe<Bk.Term>}; h : {El.Eval.run(p, ds, None{}) == Some{v} : Maybe<Bk.Term>}) : {None{} == Some{v} : Maybe<Bk.Term>})),
        u => e => (
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, plug(c, t)), Some{plug(c, u)}, {\{Cx.fun: +q => +x => r2 => (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, Equal.sym(Maybe<Bk.Term>, Some{u}, El.Eval.step(ds, t), e)) : {El.Eval.step.app(q, t, x, _, El.Eval.vals(ds, t, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, t, x)) == Some{Bk.Term.App{q, u, x}} : Maybe<Bk.Term>}; {==}); \{Cx.arg: +q => +f => \{Tuple: hq => \{Tuple: sf => wf => (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, sf) : {El.Eval.step.app(q, f, t, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.redex(ds, q, f, t)) == Some{Bk.Term.App{q, f, u}} : Maybe<Bk.Term>}; %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, wf) : {El.Eval.step.app(q, f, t, None{}, _, El.Quan.live(q), El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.redex(ds, q, f, t)) == Some{Bk.Term.App{q, f, u}} : Maybe<Bk.Term>}; %Equal.sym(Bool, El.Quan.live(q), True{}, hq) : {El.Eval.step.app(q, f, t, None{}, True{}, _, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.redex(ds, q, f, t)) == Some{Bk.Term.App{q, f, u}} : Maybe<Bk.Term>}; %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, Equal.sym(Maybe<Bk.Term>, Some{u}, El.Eval.step(ds, t), e)) : {El.Eval.step.app(q, f, t, None{}, True{}, True{}, _, El.Eval.vals(ds, t, False{}), El.Eval.redex(ds, q, f, t)) == Some{Bk.Term.App{q, f, u}} : Maybe<Bk.Term>}; {==}); \{}}; \{}}; \{Cx.fst: +b => r2 => (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, Equal.sym(Maybe<Bk.Term>, Some{u}, El.Eval.step(ds, t), e)) : {El.Eval.step.tup(Bk.Quan.Q1{}, t, b, True{}, _, El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, u, b}} : Maybe<Bk.Term>}; {==}); \{Cx.snd: +a => \{Tuple: sa => wa => (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, sa) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, t, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, t)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, u}} : Maybe<Bk.Term>}; %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, wa) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, t, True{}, None{}, _, El.Eval.step(ds, t)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, u}} : Maybe<Bk.Term>}; %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, Equal.sym(Maybe<Bk.Term>, Some{u}, El.Eval.step(ds, t), e)) : {El.Eval.step.tup(Bk.Quan.Q1{}, a, t, True{}, None{}, True{}, _) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, u}} : Maybe<Bk.Term>}; {==}); \{}}; \{Cx.let: +q => +f => r2 => (%Equal.sym(Bool, El.Quan.live(q), True{}, r2) : {El.Eval.step.let(q, t, f, _, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Quan.fits(q, t)) == Some{Bk.Term.Let{q, u, f}} : Maybe<Bk.Term>}; %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, Equal.sym(Maybe<Bk.Term>, Some{u}, El.Eval.step(ds, t), e)) : {El.Eval.step.let(q, t, f, True{}, _, El.Eval.vals(ds, t, False{}), El.Quan.fits(q, t)) == Some{Bk.Term.Let{q, u, f}} : Maybe<Bk.Term>}; {==}); \{}}}}}} : @c2: Cx -> @r2: Ready(ds, c2) -> {El.Eval.step(ds, plug(c2, t)) == Some{plug(c2, u)} : Maybe<Bk.Term>}}(c, r)) :
            {El.Eval.run(p, ds, _) == Some{plug(c, v)} : Maybe<Bk.Term>}
          plug.go(p, c, ds, u, v, r, (%Equal.sym(Maybe<Bk.Term>, Some{u}, El.Eval.step(ds, t), e) : {El.Eval.run(p, ds, _) == Some{v} : Maybe<Bk.Term>}; h : {El.Eval.run(p, ds, Some{u}) == Some{v} : Maybe<Bk.Term>}))))

# a run inside of a context
def plug.run(+c: Cx, +ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, +r: Ready(ds, c), h: K.Rn(ds, t, v)) -> K.Rn(ds, plug(c, t), plug(c, v)):
  (+m, e) = h
  (m, plug.go(m, c, ds, t, v, r, e))

# a let of a plain term
def let.step(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, hq: Live(q), +p: Pl(v)) -> {El.Eval.step(ds, Bk.Term.Let{q, v, f}) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}:
  +vv = {pl.vl(v, ds, p) : Vl(ds, v)}
  %Equal.sym(Bool, El.Quan.live(q), True{}, hq) :
    {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, {\{Tuple: a => _ => a; \{}} : @h2: Vl(ds, v) -> {El.Eval.step(ds, v) == None{} : Maybe<Bk.Term>}}(vv)) :
    {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, {\{Tuple: _ => b => b; \{}} : @h3: Vl(ds, v) -> {El.Eval.vals(ds, v, False{}) == True{} : Bool}}(vv)) :
    {El.Eval.step.let(q, v, f, True{}, None{}, _, El.Quan.fits(q, v)) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Quan.fits(q, v), True{}, {\{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: pl.data(v, p); \{}}}} : @q2: Bk.Quan -> {El.Quan.fits(q2, v) == True{} : Bool}}(q)) :
    {El.Eval.step.let(q, v, f, True{}, None{}, True{}, _) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  {==}
