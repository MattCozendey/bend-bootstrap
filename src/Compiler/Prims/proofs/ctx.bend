# Prims: values, and steps in a context
# =====================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ./kit.bend as K
import ../../../Shared/proofs/kit.bend as Sk

# Values
# ------

# v has no step, and it is a value
def Vl(-ds: List<&2, Bk.Def>, -v: Bk.Term) -> Data:
  K.P2({El.Eval.step(ds, v) == None{} : Maybe<Bk.Term>}, {El.Eval.vals(ds, v, False{}) == True{} : Bool})

# Number terms are trees of linear pairs. The label test also describes
# the subset of trees whose names survive a renaming.
def tree(~accept: List<&2, Word(8n)> -> Bool, t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{k}:
      accept(k)
    case Bk.Term.Tup{Bk.Quan.Q1{}, a, b}:
      tree(~accept, a) && tree(~accept, b)
    case _:
      False{}

def tree.ind(~accept: List<&2, Word(8n)> -> Bool, ~Ctx: Data, ~G: Ctx -> Bk.Term -> Data,
    ~label: @+c: Ctx -> @+k: List<&2, Word(8n)> -> {accept(k) == True{} : Bool} -> G(c, Bk.Term.Lab{k}),
    ~pair: @+c: Ctx -> @+a: Bk.Term -> @+b: Bk.Term -> G(c, a) -> G(c, b) -> G(c, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}),
    +c: Ctx, t: Bk.Term, +h: {tree(~accept, t) == True{} : Bool}) -> G(c, t):
  match t:
    case Bk.Term.Lab{+k}:
      label(c, k, h)
    case Bk.Term.Tup{Bk.Quan.Q1{}, +a, +b}:
      pair(c, a, b,
        tree.ind(~accept, ~Ctx, ~G, ~label, ~pair, c, a, K.and.l(tree(~accept, a), tree(~accept, b), h)),
        tree.ind(~accept, ~Ctx, ~G, ~label, ~pair, c, b, K.and.r(tree(~accept, a), tree(~accept, b), h)))
    case Bk.Term.Tup{Bk.Quan.Q0{}, +a, +b}:
      K.ff(G(c, Bk.Term.Tup{Bk.Quan.Q0{}, a, b}), h)
    case Bk.Term.Tup{Bk.Quan.Q2{}, +a, +b}:
      K.ff(G(c, Bk.Term.Tup{Bk.Quan.Q2{}, a, b}), h)
    case Bk.Term.Var{+a}:
      K.ff(G(c, Bk.Term.Var{a}), h)
    case Bk.Term.Ref{+a}:
      K.ff(G(c, Bk.Term.Ref{a}), h)
    case Bk.Term.Ann{+a, +b}:
      K.ff(G(c, Bk.Term.Ann{a, b}), h)
    case Bk.Term.Let{+a, +b, +z}:
      K.ff(G(c, Bk.Term.Let{a, b, z}), h)
    case Bk.Term.Typ{+a}:
      K.ff(G(c, Bk.Term.Typ{a}), h)
    case Bk.Term.Min{+a, +b}:
      K.ff(G(c, Bk.Term.Min{a, b}), h)
    case Bk.Term.All{+a, +b, +z}:
      K.ff(G(c, Bk.Term.All{a, b, z}), h)
    case Bk.Term.Lam{+a, +b}:
      K.ff(G(c, Bk.Term.Lam{a, b}), h)
    case Bk.Term.App{+a, +b, +z}:
      K.ff(G(c, Bk.Term.App{a, b, z}), h)
    case Bk.Term.Sig{+a, +b, +z}:
      K.ff(G(c, Bk.Term.Sig{a, b, z}), h)
    case Bk.Term.Prj{+a}:
      K.ff(G(c, Bk.Term.Prj{a}), h)
    case Bk.Term.Enu{+a}:
      K.ff(G(c, Bk.Term.Enu{a}), h)
    case Bk.Term.Mat{+a, +b, +z}:
      K.ff(G(c, Bk.Term.Mat{a, b, z}), h)
    case Bk.Term.Efq{}:
      K.ff(G(c, Bk.Term.Efq{}), h)
    case Bk.Term.Eql{+a, +b, +z}:
      K.ff(G(c, Bk.Term.Eql{a, b, z}), h)
    case Bk.Term.Rfl{}:
      K.ff(G(c, Bk.Term.Rfl{}), h)
    case Bk.Term.Rwt{+a, +b, +z}:
      K.ff(G(c, Bk.Term.Rwt{a, b, z}), h)

def any.label(k: List<&2, Word(8n)>) -> Bool:
  True{}

def plain(t: Bk.Term) -> Bool:
  tree(~any.label, t)

def pair.eq(-x: Bk.Term, -a: Bk.Term, -y: Bk.Term, -b: Bk.Term, h: {x == a : Bk.Term}, g: {y == b : Bk.Term}) ->
    {Bk.Term.Tup{Bk.Quan.Q1{}, x, y} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}:
  Sk.cong2(Bk.Term, Bk.Term, Bk.Term, l => r => Bk.Term.Tup{Bk.Quan.Q1{}, l, r}, x, a, y, b, h, g)

def Pl(-t: Bk.Term) -> Data:
  {plain(t) == True{} : Bool}

def vl.tup(-ds: List<&2, Bk.Def>, -a: Bk.Term, -b: Bk.Term, va: Vl(ds, a), vb: Vl(ds, b)) -> Vl(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, b}):
  (+sa, +wa) = va
  (sb, wb) = vb
  ((%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, sa) :
      {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>};
    %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, wa) :
      {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, _, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>};
    %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, sb) :
      {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, True{}, _) == None{} : Maybe<Bk.Term>};
    {==}),
    (%Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, wa) : {Bool.and(_, El.Eval.vals(ds, b, False{})) == True{} : Bool}; wb))

# A plain term is a value and is Data.
def pl.vl(t: Bk.Term, +ds: List<&2, Bk.Def>, +h: Pl(t)) -> Vl(ds, t):
  tree.ind(~any.label, ~(List<&2, Bk.Def>), ~(defs => v => Vl(defs, v)), ~(+_ => +_ => _ => ({==}, {==})),
    ~(+defs => +a => +b => x => y => vl.tup(defs, a, b, x, y)), ds, t, h)

def pl.data(t: Bk.Term, +h: Pl(t)) -> {El.Term.is_data(t) == True{} : Bool}:
  tree.ind(~any.label, ~Unit, ~(_ => x => {El.Term.is_data(x) == True{} : Bool}),
    ~(+_ => +_ => _ => {==}), ~(+_ => +a => +b => x => y => K.and.i(El.Term.is_data(a), El.Term.is_data(b), x, y)), Unit{}, t, h)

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

def plug.step(c: Cx, -ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, r: Ready(ds, c), h: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, plug(c, t)) == Some{plug(c, u)} : Maybe<Bk.Term>}:
  match c:
    case Cx.fun{+q, +x}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, h) :
        {El.Eval.step.app(q, t, x, _, El.Eval.vals(ds, t, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, t, x)) == Some{Bk.Term.App{q, u, x}} : Maybe<Bk.Term>}
      {==}
    case Cx.arg{+q, +f}:
      (hq, vf) = r
      (sf, wf) = vf
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, sf) :
        {El.Eval.step.app(q, f, t, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.redex(ds, q, f, t)) == Some{Bk.Term.App{q, f, u}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, wf) :
        {El.Eval.step.app(q, f, t, None{}, _, El.Quan.live(q), El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.redex(ds, q, f, t)) == Some{Bk.Term.App{q, f, u}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Quan.live(q), True{}, hq) :
        {El.Eval.step.app(q, f, t, None{}, True{}, _, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Eval.redex(ds, q, f, t)) == Some{Bk.Term.App{q, f, u}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, h) :
        {El.Eval.step.app(q, f, t, None{}, True{}, True{}, _, El.Eval.vals(ds, t, False{}), El.Eval.redex(ds, q, f, t)) == Some{Bk.Term.App{q, f, u}} : Maybe<Bk.Term>}
      {==}
    case Cx.fst{+b}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, h) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, t, b, True{}, _, El.Eval.vals(ds, t, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, u, b}} : Maybe<Bk.Term>}
      {==}
    case Cx.snd{+a}:
      (sa, wa) = r
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, sa) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, t, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, t)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, u}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, wa) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, t, True{}, None{}, _, El.Eval.step(ds, t)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, u}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, h) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, t, True{}, None{}, True{}, _) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, u}} : Maybe<Bk.Term>}
      {==}
    case Cx.let{+q, +f}:
      %Equal.sym(Bool, El.Quan.live(q), True{}, r) :
        {El.Eval.step.let(q, t, f, _, El.Eval.step(ds, t), El.Eval.vals(ds, t, False{}), El.Quan.fits(q, t)) == Some{Bk.Term.Let{q, u, f}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, h) :
        {El.Eval.step.let(q, t, f, True{}, _, El.Eval.vals(ds, t, False{}), El.Quan.fits(q, t)) == Some{Bk.Term.Let{q, u, f}} : Maybe<Bk.Term>}
      {==}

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
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, plug(c, t)), Some{plug(c, u)}, plug.step(c, ds, t, u, r, Equal.sym(Maybe<Bk.Term>, Some{u}, El.Eval.step(ds, t), e))) :
            {El.Eval.run(p, ds, _) == Some{plug(c, v)} : Maybe<Bk.Term>}
          plug.go(p, c, ds, u, v, r, (%Equal.sym(Maybe<Bk.Term>, Some{u}, El.Eval.step(ds, t), e) : {El.Eval.run(p, ds, _) == Some{v} : Maybe<Bk.Term>}; h : {El.Eval.run(p, ds, Some{u}) == Some{v} : Maybe<Bk.Term>}))))

# a run inside of a context
def plug.run(+c: Cx, +ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, +r: Ready(ds, c), h: K.Rn(ds, t, v)) -> K.Rn(ds, plug(c, t), plug(c, v)):
  (+m, e) = h
  (m, plug.go(m, c, ds, t, v, r, e))

# Lets
# ----

def fits.data(q: Bk.Quan, -v: Bk.Term, h: {El.Term.is_data(v) == True{} : Bool}) -> {El.Quan.fits(q, v) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      h

def vl.step(-ds: List<&2, Bk.Def>, -v: Bk.Term, h: Vl(ds, v)) -> {El.Eval.step(ds, v) == None{} : Maybe<Bk.Term>}:
  (a, _) = h
  a

def vl.vals(-ds: List<&2, Bk.Def>, -v: Bk.Term, h: Vl(ds, v)) -> {El.Eval.vals(ds, v, False{}) == True{} : Bool}:
  (_, b) = h
  b

# a let of a plain term
def let.step(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, hq: Live(q), +p: Pl(v)) -> {El.Eval.step(ds, Bk.Term.Let{q, v, f}) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}:
  +vv = {pl.vl(v, ds, p) : Vl(ds, v)}
  %Equal.sym(Bool, El.Quan.live(q), True{}, hq) :
    {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, vl.step(ds, v, vv)) :
    {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, vl.vals(ds, v, vv)) :
    {El.Eval.step.let(q, v, f, True{}, None{}, _, El.Quan.fits(q, v)) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  %Equal.sym(Bool, El.Quan.fits(q, v), True{}, fits.data(q, v, pl.data(v, p))) :
    {El.Eval.step.let(q, v, f, True{}, None{}, True{}, _) == Some{El.Term.inst(f, v)} : Maybe<Bk.Term>}
  {==}
