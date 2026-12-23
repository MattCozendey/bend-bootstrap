import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/par.bend as P
import ../../../Theory/proofs/meta_subst.bend as MS
import ../../../Theory/proofs/meta_conv.bend as MC
import ../../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as T
import ../show.bend as Sh
import ../meaning.bend as Mn
import ../machine.bend as M
import ../values.bend as V
import ../conv.bend as C
import ../check.bend as Ck
import ../scopes.bend as S
import ./subst.bend as Sp
import ./machine.bend as Mp
import ./scoped.bend as Ss
import ./conv.bend as Cv
import ./sound.bend as Sd
import ./fits.bend as Ft
import ./labels.bend as La

# The typing rules are sound for the theory
# =========================================
#
# For each case of Ck.Check.go, a lemma: when the jobs that the case starts keep S.Job.Post
# (IH), the case keeps it. A case is named by its job and the form of its term or weak head.

# Hypotheses
# ----------

# what the type D of the def d in the table of types asks of the book ds: the first def of
# d's name in ds has the term of D as its type, and that term is closed. That the type is a
# type in the theory is not asked: the rule for a reference (Th.Typed.ref) asks only that the
# def is in the book
def Type.Agrees(ds: List<&2, Bk.Def>, +ns: Sh.Names, d: Nat, ty: Maybe<&2, T.Tm>) -> Type:
  match ty:
    case None{}:
      Unit
    case Some{D}:
      Sigma<
        List<&2, Word(8n)>,
        n => Sigma<
          Bk.Term,
          v => Sigma<
            Bool,
            o => Sigma<
              {Ev.Book.get(ds, Sh.Names.def(ns, d)) == Some{Bk.Def{n, Mn.Tm.back(ns, D), v, o}} : Maybe<Bk.Def>},
              _ => {Th.Term.is_closed(Mn.Tm.back(ns, D), 0n) == True{} : Bool}>>>>

# the table of types tt agrees with the book ds under the names ns: each type that it has
def Types.Agree(ds: List<&2, Bk.Def>, ns: Sh.Names, tt: M.Table<T.Tm>) -> Type:
  @d: Nat -> Type.Agrees(ds, ns, d, M.Table.get(T.Tm, tt, d))

# what the jobs of a case give: each keeps S.Job.Post, from any log
def IH(ds: List<&2, Bk.Def>, ns: Sh.Names, tt: M.Table<T.Tm>, tb: M.Table<T.Tm>, p: Nat, job: Ck.Job) -> Type:
  @lg: List<&2, Nat> -> S.Job.Pre(ns, job) -> S.Job.Post(ds, ns, job, Ck.Check.go(p, tt, tb, job, lg))

# One level up
# ------------

def add_one(k: Nat) -> {Nat.add(k, 1n) == 1n+k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      %add_one(j) : {1n+Nat.add(j, 1n) == 1n+_ : Nat}
      {==}

# the term of a well scoped value under one more binder is its term, moved up by one
def up1(~ns: Sh.Names, ~b1: Sd.Bind1(ns), +l: Nat, +v: M.Val, s: V.Val.Scoped(ns, l, v)) -> {V.Val.back(ns, 1n+l, v) == Th.Term.up(V.Val.back(ns, l, v)) : Bk.Term}:
  b1(l, T.Tm.Var{1n}, Con{v, Nil{}}, {==}, s)

# a term moved up by k and then by one is the term moved up by 1 + k
def shift_up(+X: Bk.Term, +k: Nat) -> {Th.Term.up(Ev.Term.shift(X, k, 0n)) == Ev.Term.shift(X, 1n+k, 0n) : Bk.Term}:
  %add_one(k) : {Th.Term.up(Ev.Term.shift(X, k, 0n)) == Ev.Term.shift(X, _, 0n) : Bk.Term}
  MS.shift_merge(X, 0n, k, 0n, 1n)

# a term of a scope, with the variables of the scope as its values, is the term. An equation
# of the kernel's substitution, as Sd.Bind1: a template parameter of the lemmas here, proven in
# ./ident.bend (ident), and true of one term below (ident_at)
def Ident(ns: Sh.Names) -> Type:
  @l: Nat -> @t: T.Tm -> @env: List<&2, M.Val> -> V.Tm.Closed(ns, t, l) -> S.Env.Vars(l, env) -> {V.Val.back(ns, l, M.Val.Lazy{t, env}) == Mn.Tm.back(ns, t) : Bk.Term}

def ident_at(ns: Sh.Names) -> {V.Val.back(ns, 2n, M.Val.Lazy{T.Tm.Lam{Bk.Quan.Q1{}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{0n}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{1n}, T.Tm.Var{2n}}}}, Con{C.Val.var(1n), Con{C.Val.var(0n), Nil{}}}}) == Mn.Tm.back(ns, T.Tm.Lam{Bk.Quan.Q1{}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{0n}, T.Tm.App{Bk.Quan.Q1{}, T.Tm.Var{1n}, T.Tm.Var{2n}}}}) : Bk.Term}:
  {==}

# Scopes
# ------

def vars_len(l: Nat, env: List<&2, M.Val>, vs: S.Env.Vars(l, env)) -> {V.Env.len(env) == l : Nat}:
  match l env:
    case 0n Nil{}:
      {==}
    case 0n Con{v, rest}:
      match vs:
    case 1n+p Nil{}:
      match vs:
    case 1n+p Con{v, rest}:
      match vs:
        case (e, vr):
          %vars_len(p, rest, vr) : {1n+V.Env.len(rest) == 1n+_ : Nat}
          {==}

# the variables of a scope are well scoped under its binders
def vars_scoped(-ns: Sh.Names, l: Nat, env: List<&2, M.Val>, vs: S.Env.Vars(l, env)) -> V.Env.Scoped(ns, l, env):
  match l env:
    case 0n Nil{}:
      Unit{}
    case 0n Con{v, rest}:
      match vs:
    case 1n+p Nil{}:
      match vs:
    case 1n++p Con{v, +rest}:
      match vs:
        case (e, vr):
          %Equal.sym(M.Val, v, C.Val.var(p), e) : V.Env.Scoped(ns, 1n+p, Con{_, rest})
          (Sd.lt_self(p), Sd.up_env(ns, p, rest, vars_scoped(ns, p, rest, vr)))

# a term of the scope as a value: its term is the term
def lazy_back(~ns: Sh.Names, ~id: Ident(ns), c: Ck.Scope, t: T.Tm, ok: S.Scope.Ok(ns, c), cl: S.Tm.In(ns, c, 0n, t)) -> {V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{t, Ck.Scope.env(c)}) == Mn.Tm.back(ns, t) : Bk.Term}:
  match c:
    case Ck.Scope{l, types, env}:
      match ok:
        case (_, vs):
          id(l, t, env, cl, vs)

# a term of the scope as a value is well scoped
def lazy_scoped(-ns: Sh.Names, c: Ck.Scope, -t: T.Tm, ok: S.Scope.Ok(ns, c), cl: S.Tm.In(ns, c, 0n, t)) -> S.Val.In(ns, c, M.Val.Lazy{t, Ck.Scope.env(c)}):
  match c:
    case Ck.Scope{+l, types, +env}:
      match ok:
        case (_, +vs):
          (((%Equal.sym(Nat, V.Env.len(env), l, vars_len(l, env, vs)) : {Th.Term.is_closed(Mn.Tm.back(ns, t), _) == True{} : Bool}; cl), vars_scoped(ns, l, env, vs)), Unit{})

# a term at a type that is the same term
def Typed.to(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -A: Bk.Term, -B: Bk.Term, e: {A == B : Bk.Term}, p: Th.Typed<ds, G, t, A>) -> Th.Typed<ds, G, t, B>:
  %e : Th.Typed<ds, G, t, _>
  p

# The variable
# ------------

# what the type of the variable i of a scope gives: the context has a type at i whose term,
# moved over the binders from i on, is the term of the scope's type, which is well scoped
def Var.Fact(ns: Sh.Names, l: Nat, G: List<&2, Bk.Term>, i: Nat, A: Maybe<&2, M.Val>) -> Type:
  match A:
    case None{}:
      Unit
    case Some{B}:
      Sigma<
        Bk.Term,
        X => Sigma<
          {Th.Ctx.get(G, i) == Some{X} : Maybe<Bk.Term>},
          _ => Sigma<{V.Val.back(ns, l, B) == Ev.Term.shift(X, 1n+i, 0n) : Bk.Term}, _ => V.Val.Scoped(ns, l, B)>>>

def var_eq(~ns: Sh.Names, ~b1: Sd.Bind1(ns), +p: Nat, +j: Nat, +B: M.Val, +X: Bk.Term, sB: V.Val.Scoped(ns, p, B), eT: {V.Val.back(ns, p, B) == Ev.Term.shift(X, 1n+j, 0n) : Bk.Term}) -> {V.Val.back(ns, 1n+p, B) == Ev.Term.shift(X, 2n+j, 0n) : Bk.Term}:
  %Equal.sym(Bk.Term, V.Val.back(ns, 1n+p, B), Th.Term.up(V.Val.back(ns, p, B)), up1(ns, b1, p, B, sB)) : {_ == Ev.Term.shift(X, 2n+j, 0n) : Bk.Term}
  %Equal.sym(Bk.Term, V.Val.back(ns, p, B), Ev.Term.shift(X, 1n+j, 0n), eT) : {Th.Term.up(_) == Ev.Term.shift(X, 2n+j, 0n) : Bk.Term}
  shift_up(X, 1n+j)

def var_step(~ns: Sh.Names, ~b1: Sd.Bind1(ns), +p: Nat, -G: List<&2, Bk.Term>, -X0: Bk.Term, +j: Nat, A: Maybe<&2, M.Val>, f: Var.Fact(ns, p, G, j, A)) -> Var.Fact(ns, 1n+p, Con{X0, G}, 1n+j, A):
  match A:
    case None{}:
      Unit{}
    case Some{+B}:
      match f:
        case (+X, (eg, (eT, +sB))):
          (X, (eg, (var_eq(ns, b1, p, j, B, X, sB, eT), Sd.up_env(ns, p, Con{B, Nil{}}, sB))))

def var_fact(~ns: Sh.Names, ~b1: Sd.Bind1(ns), l: Nat, types: List<&2, M.Val>, i: Nat, ok: S.Types.Ok(ns, l, types)) -> Var.Fact(ns, l, S.Types.back(ns, l, types), i, Ck.Types.at(types, i)):
  match l types i:
    case 0n Nil{} j:
      Unit{}
    case 0n Con{A, rest} j:
      match ok:
    case 1n+p Nil{} j:
      match ok:
    case 1n++p Con{+A, rest} 0n:
      match ok:
        case (+sA, sr):
          (V.Val.back(ns, p, A), ({==}, (up1(ns, b1, p, A, sA), Sd.up_env(ns, p, Con{A, Nil{}}, sA))))
    case 1n++p Con{+A, +rest} 1n++j:
      match ok:
        case (sA, sr):
          var_step(ns, b1, p, S.Types.back(ns, p, rest), V.Val.back(ns, p, A), j, Ck.Types.at(rest, j), var_fact(ns, b1, p, rest, j, sr))

def var_res(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -l: Nat, -G: List<&2, Bk.Term>, i: Nat, A: Maybe<&2, M.Val>, -log: List<&2, Nat>, f: Var.Fact(ns, l, G, i, A)) -> S.Res.Types(Ck.Res.var(A, log), B => Sigma<V.Val.Scoped(ns, l, B), _ => Th.Typed<ds, G, Bk.Term.Var{i}, V.Val.back(ns, l, B)>>):
  match A:
    case None{}:
      Unit{}
    case Some{B}:
      match f:
        case (X, (eg, (eT, sB))):
          (sB, Th.Typed.var{i, X, eg, {==}, eT})

# Infer
# -----

# Th.Typed.var
def infer_var(~ns: Sh.Names, ~b1: Sd.Bind1(ns), -ds: List<&2, Bk.Def>, -tt: M.Table<T.Tm>, -tb: M.Table<T.Tm>, -p: Nat, c: Ck.Scope, +i: Nat, -log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.infer{c, T.Tm.Var{i}})) -> S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Var{i}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.infer{c, T.Tm.Var{i}}, log)):
  match c:
    case Ck.Scope{+l, +types, env}:
      match pre:
        case ((ok, _), _):
          var_res(ds, ns, l, S.Types.back(ns, l, types), i, Ck.Types.at(types, i), log, var_fact(ns, b1, l, types, i, ok))

def ref_res(-ds: List<&2, Bk.Def>, +ns: Sh.Names, -c: Ck.Scope, +d: Nat, ty: Maybe<&2, T.Tm>, -log: List<&2, Nat>, ag: Type.Agrees(ds, ns, d, ty)) -> S.Res.Types(Ck.Res.ref(ty, log), A => Sigma<S.Val.In(ns, c, A), _ => S.Val.Has(ds, ns, c, Bk.Term.Ref{Sh.Names.def(ns, d)}, A)>):
  match ty:
    case None{}:
      Unit{}
    case Some{D}:
      match ag:
        case (n, (v, (o, (eg, ec)))):
          (((ec, Unit{}), Unit{}), Th.Typed.ref{Sh.Names.def(ns, d), n, Mn.Tm.back(ns, D), v, o, Nil{}, eg, {==}, {==}})

# Th.Typed.ref, at the def's type as it is: no instance
def infer_ref(+ns: Sh.Names, -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, -tb: M.Table<T.Tm>, -p: Nat, -c: Ck.Scope, +d: Nat, -log: List<&2, Nat>, ag: Types.Agree(ds, ns, tt)) -> S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Ref{d}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.infer{c, T.Tm.Ref{d}}, log)):
  ref_res(ds, ns, c, d, M.Table.get(T.Tm, tt, d), M.Log.put(log, M.Log.type(d)), ag(d))

# Results
# -------

# a job after a job that goes on
def Then(-R: Ck.Res -> Type, -Q: Type, r: Ck.Res, post: S.Res.Gives(r, Q), -next: List<&2, Nat> -> Ck.Res, no: R(Ck.Res.no{}), stop: R(Ck.Res.stop{}), k: @lg: List<&2, Nat> -> Q -> R(next(lg))) -> R(Ck.Res.then(r, next)):
  match r:
    case Ck.Res.ok{log}:
      k(log, post)
    case Ck.Res.ty{A, log}:
      k(log, post)
    case Ck.Res.no{}:
      no
    case Ck.Res.stop{}:
      stop

# a job after a job that gives a type
def With(-R: Ck.Res -> Type, -Q: M.Val -> Type, r: Ck.Res, post: S.Res.Types(r, Q), -next: M.Val -> List<&2, Nat> -> Ck.Res, no: R(Ck.Res.no{}), stop: R(Ck.Res.stop{}), k: @A: M.Val -> @lg: List<&2, Nat> -> Q(A) -> R(next(A, lg))) -> R(Ck.Res.with(r, next)):
  match r:
    case Ck.Res.ty{A, log}:
      k(A, log, post)
    case Ck.Res.ok{log}:
      no
    case Ck.Res.no{}:
      no
    case Ck.Res.stop{}:
      stop

# Infer: the forms that only go on
# ---------------------------------
# written by scratchpad/checkproof/gen2.py: the cases of infer that only go on

def t1_in(-ns: Sh.Names, -l: Nat) -> V.Val.Scoped(ns, l, Ck.Val.t1()):
  ((Unit{}, Unit{}), Unit{})

def t2_in(-ns: Sh.Names, -l: Nat) -> V.Val.Scoped(ns, l, Ck.Val.t2()):
  ((Unit{}, Unit{}), Unit{})

def quans_in(-ns: Sh.Names, -l: Nat) -> V.Val.Scoped(ns, l, Ck.Val.quans()):
  (Unit{}, Unit{})

# Th.Typed.ann
def infer_ann(~ns: Sh.Names, ~id: Ident(ns), -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +x: T.Tm, +A: T.Tm, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.infer{c, T.Tm.Ann{x, A}}), ih1: IH(ds, ns, tt, tb, p, Ck.Job.check{c, A, Ck.Val.t1()}), ih2: IH(ds, ns, tt, tb, p, Ck.Job.check{c, x, M.Val.Lazy{A, Ck.Scope.env(c)}})) -> S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Ann{x, A}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.infer{c, T.Tm.Ann{x, A}}, log)):
  match pre:
    case (+ok, +cl):
      Then(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Ann{x, A}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, A), Ck.Val.t1()), Ck.Check.go(p, tt, tb, Ck.Job.check{c, A, Ck.Val.t1()}, log), ih1(log, (ok, (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, x), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl), t1_in(ns, Ck.Scope.size(c))))), l1 => Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, x, M.Val.Lazy{A, Ck.Scope.env(c)}}, l1), l2 => Ck.Res.ty{M.Val.Lazy{A, Ck.Scope.env(c)}, l2}), Unit{}, Unit{}, lg10 => pT => (+lg1 = lg10; Then(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Ann{x, A}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, x), M.Val.Lazy{A, Ck.Scope.env(c)}), Ck.Check.go(p, tt, tb, Ck.Job.check{c, x, M.Val.Lazy{A, Ck.Scope.env(c)}}, lg1), ih2(lg1, (ok, (K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, x), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl), lazy_scoped(ns, c, A, ok, K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, x), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl))))), l2 => Ck.Res.ty{M.Val.Lazy{A, Ck.Scope.env(c)}, l2}, Unit{}, Unit{}, lg20 => px => (+lg2 = lg20; (lazy_scoped(ns, c, A, ok, K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, x), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl)), Typed.to(ds, S.Scope.ctx(ns, c), Bk.Term.Ann{Mn.Tm.back(ns, x), Mn.Tm.back(ns, A)}, Mn.Tm.back(ns, A), V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{A, Ck.Scope.env(c)}), Equal.sym(Bk.Term, V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{A, Ck.Scope.env(c)}), Mn.Tm.back(ns, A), lazy_back(ns, id, c, A, ok, K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, x), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl))), Th.Typed.ann{Mn.Tm.back(ns, x), pT, Typed.to(ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, x), V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{A, Ck.Scope.env(c)}), Mn.Tm.back(ns, A), lazy_back(ns, id, c, A, ok, K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, x), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl)), px), {==}}))))))

# Th.Typed.typ
def infer_typ(~ns: Sh.Names, -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: T.Tm, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.infer{c, T.Tm.Typ{q}}), ih1: IH(ds, ns, tt, tb, p, Ck.Job.check{c, q, Ck.Val.quans()})) -> S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Typ{q}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.infer{c, T.Tm.Typ{q}}, log)):
  match pre:
    case (ok, cl):
      Then(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Typ{q}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, q), Ck.Val.quans()), Ck.Check.go(p, tt, tb, Ck.Job.check{c, q, Ck.Val.quans()}, log), ih1(log, (ok, (cl, quans_in(ns, Ck.Scope.size(c))))), l1 => Ck.Res.ty{Ck.Val.t1(), l1}, Unit{}, Unit{}, lg10 => pq => (+lg1 = lg10; (t1_in(ns, Ck.Scope.size(c)), Th.Typed.typ{Mn.Tm.back(ns, q), pq, {==}, {==}})))

# Th.Typed.min
def infer_min(~ns: Sh.Names, -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +a: T.Tm, +b: T.Tm, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.infer{c, T.Tm.Min{a, b}}), ih1: IH(ds, ns, tt, tb, p, Ck.Job.check{c, a, Ck.Val.quans()}), ih2: IH(ds, ns, tt, tb, p, Ck.Job.check{c, b, Ck.Val.quans()})) -> S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Min{a, b}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.infer{c, T.Tm.Min{a, b}}, log)):
  match pre:
    case (+ok, +cl):
      Then(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Min{a, b}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, a), Ck.Val.quans()), Ck.Check.go(p, tt, tb, Ck.Job.check{c, a, Ck.Val.quans()}, log), ih1(log, (ok, (K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c)), cl), quans_in(ns, Ck.Scope.size(c))))), l1 => Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, b, Ck.Val.quans()}, l1), l2 => Ck.Res.ty{Ck.Val.quans(), l2}), Unit{}, Unit{}, lg10 => pa => (+lg1 = lg10; Then(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Min{a, b}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, b), Ck.Val.quans()), Ck.Check.go(p, tt, tb, Ck.Job.check{c, b, Ck.Val.quans()}, lg1), ih2(lg1, (ok, (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c)), cl), quans_in(ns, Ck.Scope.size(c))))), l2 => Ck.Res.ty{Ck.Val.quans(), l2}, Unit{}, Unit{}, lg20 => pb => (+lg2 = lg20; (quans_in(ns, Ck.Scope.size(c)), Th.Typed.min{Mn.Tm.back(ns, a), Mn.Tm.back(ns, b), pa, pb, {==}, {==}})))))

# Th.Typed.enu
def infer_enu(~ns: Sh.Names, -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, -c: Ck.Scope, ks: List<&2, T.Label>, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.infer{c, T.Tm.Enu{ks}})) -> S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Enu{ks}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.infer{c, T.Tm.Enu{ks}}, log)):
  (t2_in(ns, Ck.Scope.size(c)), Th.Typed.enu{Mn.Labels.back(ns, ks), {==}, {==}})

# Th.Typed.eql
def infer_eql(~ns: Sh.Names, ~id: Ident(ns), -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +a: T.Tm, +b: T.Tm, +A: T.Tm, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.infer{c, T.Tm.Eql{a, b, A}}), ih1: IH(ds, ns, tt, tb, p, Ck.Job.check{c, A, Ck.Val.t1()}), ih2: IH(ds, ns, tt, tb, p, Ck.Job.check{c, a, M.Val.Lazy{A, Ck.Scope.env(c)}}), ih3: IH(ds, ns, tt, tb, p, Ck.Job.check{c, b, M.Val.Lazy{A, Ck.Scope.env(c)}})) -> S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Eql{a, b, A}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.infer{c, T.Tm.Eql{a, b, A}}, log)):
  match pre:
    case (+ok, +cl):
      Then(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Eql{a, b, A}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, A), Ck.Val.t1()), Ck.Check.go(p, tt, tb, Ck.Job.check{c, A, Ck.Val.t1()}, log), ih1(log, (ok, (K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c))), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl), t1_in(ns, Ck.Scope.size(c))))), l1 => Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, a, M.Val.Lazy{A, Ck.Scope.env(c)}}, l1), l2 => Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, b, M.Val.Lazy{A, Ck.Scope.env(c)}}, l2), l3 => Ck.Res.ty{Ck.Val.t2(), l3})), Unit{}, Unit{}, lg10 => pA => (+lg1 = lg10; Then(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Eql{a, b, A}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, a), M.Val.Lazy{A, Ck.Scope.env(c)}), Ck.Check.go(p, tt, tb, Ck.Job.check{c, a, M.Val.Lazy{A, Ck.Scope.env(c)}}, lg1), ih2(lg1, (ok, (K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c))), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl)), lazy_scoped(ns, c, A, ok, K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c))), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl))))), l2 => Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, b, M.Val.Lazy{A, Ck.Scope.env(c)}}, l2), l3 => Ck.Res.ty{Ck.Val.t2(), l3}), Unit{}, Unit{}, lg20 => pa => (+lg2 = lg20; Then(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.Eql{a, b, A}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, b), M.Val.Lazy{A, Ck.Scope.env(c)}), Ck.Check.go(p, tt, tb, Ck.Job.check{c, b, M.Val.Lazy{A, Ck.Scope.env(c)}}, lg2), ih3(lg2, (ok, (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c)), K.and.l(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c))), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl)), lazy_scoped(ns, c, A, ok, K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c))), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl))))), l3 => Ck.Res.ty{Ck.Val.t2(), l3}, Unit{}, Unit{}, lg30 => pb => (+lg3 = lg30; (t2_in(ns, Ck.Scope.size(c)), Th.Typed.eql{Mn.Tm.back(ns, a), Mn.Tm.back(ns, b), Mn.Tm.back(ns, A), pA, Typed.to(ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, a), V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{A, Ck.Scope.env(c)}), Mn.Tm.back(ns, A), lazy_back(ns, id, c, A, ok, K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c))), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl)), pa), Typed.to(ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, b), V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{A, Ck.Scope.env(c)}), Mn.Tm.back(ns, A), lazy_back(ns, id, c, A, ok, K.and.r(Bool.and(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c))), Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), cl)), pb), {==}, {==}})))))))

# Check: by the type that infer gives
# -----------------------------------
# fitting says yes only for types that fit in the theory: the hypothesis on C.Val.fits, in the
# shape of Sd.same_sound, and on C.Val.suits, in the shape of Sd.alike_sound
def Fits.Sound(ds: List<&2, Bk.Def>, ns: Sh.Names, tb: M.Table<T.Tm>) -> Type:
  @m: Nat -> @l: Nat -> @a: M.Val -> @b: M.Val -> @log: List<&2, Nat> -> V.Val.Scoped(ns, l, a) -> V.Val.Scoped(ns, l, b) -> {Cv.Got.yes(C.Val.fits(m, tb, l, a, b, log)) == True{} : Bool} -> Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>

def Suits.Sound(ds: List<&2, Bk.Def>, ns: Sh.Names) -> Type:
  @l: Nat -> @a: M.Val -> @b: M.Val -> V.Val.Scoped(ns, l, a) -> V.Val.Scoped(ns, l, b) -> {C.Val.suits(l, a, b) == True{} : Bool} -> Th.Fits<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)>

def fits_got(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), -G: List<&2, Bk.Term>, -t: Bk.Term, +l: Nat, +U: M.Val, +A: M.Val, +lg: List<&2, Nat>, g: C.Got, hg: {g == C.Val.fits(4000000000n, tb, l, U, A, lg) : C.Got}, sU: V.Val.Scoped(ns, l, U), sA: V.Val.Scoped(ns, l, A), pu: Th.Typed<ds, G, t, V.Val.back(ns, l, U)>) -> S.Res.Gives(Ck.Res.of(g), Th.Typed<ds, G, t, V.Val.back(ns, l, A)>):
  match g:
    case C.Got{C.Ans.yes{}, lg2}:
      Th.Typed.conv{V.Val.back(ns, l, U), pu, fs(4000000000n, l, U, A, lg, sU, sA, (%hg : {Cv.Got.yes(_) == True{} : Bool}; {==}))}
    case C.Got{C.Ans.no{}, lg2}:
      Unit{}
    case C.Got{C.Ans.stop{}, lg2}:
      Unit{}

# Ck.Check.fits: a term of the type U has the type A, when it says yes
def fits_res(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), -G: List<&2, Bk.Term>, -t: Bk.Term, +l: Nat, +U: M.Val, +A: M.Val, +lg: List<&2, Nat>, su: Sigma<V.Val.Scoped(ns, l, U), _ => Th.Typed<ds, G, t, V.Val.back(ns, l, U)>>, sA: V.Val.Scoped(ns, l, A), same: Bool, hs: {same == C.Val.suits(l, U, A) : Bool}) -> S.Res.Gives(Ck.Check.same.if(same, lg, x => C.Val.fits(4000000000n, tb, l, U, A, x)), Th.Typed<ds, G, t, V.Val.back(ns, l, A)>):
  match su:
    case (sU, pu):
      match same:
        case True{}:
          Th.Typed.conv{V.Val.back(ns, l, U), pu, ss(l, U, A, sU, sA, (%hs : {_ == True{} : Bool}; {==}))}
        case False{}:
          fits_got(ds, ns, tb, fs, G, t, l, U, A, lg, C.Val.fits(4000000000n, tb, l, U, A, lg), {==}, sU, sA, pu)

# written by scratchpad/checkproof/gen3.py: Th.Typed.conv, one lemma for each form of term
# that Check.go has no case of check for

def check_by_var(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +i: Nat, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Var{i}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.Var{i}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Var{i}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Var{i}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Var{i}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.Var{i}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.Var{i}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.Var{i}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_ref(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +i: Nat, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Ref{i}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.Ref{i}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Ref{i}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Ref{i}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Ref{i}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.Ref{i}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.Ref{i}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.Ref{i}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_out(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +n0: List<&2, Word(8n)>, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Out{n0}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.Out{n0}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Out{n0}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Out{n0}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Out{n0}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.Out{n0}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.Out{n0}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.Out{n0}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_ann(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +x: T.Tm, +B: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Ann{x, B}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.Ann{x, B}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Ann{x, B}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Ann{x, B}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Ann{x, B}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.Ann{x, B}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.Ann{x, B}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.Ann{x, B}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_typ(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +x: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Typ{x}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.Typ{x}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Typ{x}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Typ{x}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Typ{x}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.Typ{x}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.Typ{x}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.Typ{x}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_min(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +a: T.Tm, +b: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Min{a, b}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.Min{a, b}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Min{a, b}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Min{a, b}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Min{a, b}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.Min{a, b}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.Min{a, b}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.Min{a, b}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_all(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +B: T.Tm, +D: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.All{q, B, D}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.All{q, B, D}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.All{q, B, D}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.All{q, B, D}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.All{q, B, D}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.All{q, B, D}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.All{q, B, D}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.All{q, B, D}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_enu(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +ks: List<&2, T.Label>, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Enu{ks}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.Enu{ks}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Enu{ks}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Enu{ks}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Enu{ks}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.Enu{ks}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.Enu{ks}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.Enu{ks}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_eql(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +a: T.Tm, +b: T.Tm, +B: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Eql{a, b, B}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.Eql{a, b, B}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Eql{a, b, B}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Eql{a, b, B}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Eql{a, b, B}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.Eql{a, b, B}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.Eql{a, b, B}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.Eql{a, b, B}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_ref(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +i0: Nat, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Ref{i0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Ref{i0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Ref{i0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Ref{i0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Ref{i0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Ref{i0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Ref{i0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Ref{i0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_out(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +n0: List<&2, Word(8n)>, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Out{n0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Out{n0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Out{n0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Out{n0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Out{n0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Out{n0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Out{n0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Out{n0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_ann(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +x0: T.Tm, +A0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Ann{x0, A0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Ann{x0, A0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Ann{x0, A0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Ann{x0, A0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Ann{x0, A0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Ann{x0, A0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Ann{x0, A0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Ann{x0, A0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_let(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +q0: Bk.Quan, +v0: T.Tm, +f0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Let{q0, v0, f0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Let{q0, v0, f0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Let{q0, v0, f0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Let{q0, v0, f0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Let{q0, v0, f0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Let{q0, v0, f0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Let{q0, v0, f0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Let{q0, v0, f0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_typ(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +x0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Typ{x0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Typ{x0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Typ{x0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Typ{x0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Typ{x0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Typ{x0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Typ{x0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Typ{x0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_min(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +a0: T.Tm, +b0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Min{a0, b0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Min{a0, b0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Min{a0, b0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Min{a0, b0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Min{a0, b0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Min{a0, b0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Min{a0, b0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Min{a0, b0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_all(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +q0: Bk.Quan, +A0: T.Tm, +B0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.All{q0, A0, B0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.All{q0, A0, B0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.All{q0, A0, B0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.All{q0, A0, B0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.All{q0, A0, B0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.All{q0, A0, B0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.All{q0, A0, B0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.All{q0, A0, B0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_lam(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +q0: Bk.Quan, +f0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Lam{q0, f0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Lam{q0, f0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Lam{q0, f0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Lam{q0, f0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Lam{q0, f0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Lam{q0, f0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Lam{q0, f0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Lam{q0, f0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_app(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +q0: Bk.Quan, +f0: T.Tm, +x0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.App{q0, f0, x0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.App{q0, f0, x0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.App{q0, f0, x0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.App{q0, f0, x0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.App{q0, f0, x0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.App{q0, f0, x0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.App{q0, f0, x0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.App{q0, f0, x0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_sig(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +q0: Bk.Quan, +A0: T.Tm, +B0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Sig{q0, A0, B0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Sig{q0, A0, B0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Sig{q0, A0, B0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Sig{q0, A0, B0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Sig{q0, A0, B0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Sig{q0, A0, B0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Sig{q0, A0, B0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Sig{q0, A0, B0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_tup(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +q0: Bk.Quan, +a0: T.Tm, +b0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Tup{q0, a0, b0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Tup{q0, a0, b0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Tup{q0, a0, b0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Tup{q0, a0, b0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Tup{q0, a0, b0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Tup{q0, a0, b0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Tup{q0, a0, b0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Tup{q0, a0, b0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_prj(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +h0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Prj{h0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Prj{h0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Prj{h0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Prj{h0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Prj{h0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Prj{h0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Prj{h0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Prj{h0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_enu(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +ks0: List<&2, T.Label>, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Enu{ks0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Enu{ks0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Enu{ks0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Enu{ks0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Enu{ks0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Enu{ks0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Enu{ks0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Enu{ks0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_lab(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +k0: T.Label, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Lab{k0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Lab{k0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Lab{k0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Lab{k0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Lab{k0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Lab{k0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Lab{k0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Lab{k0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_mat(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +k0: T.Label, +h0: T.Tm, +m0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Mat{k0, h0, m0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Mat{k0, h0, m0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Mat{k0, h0, m0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Mat{k0, h0, m0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Mat{k0, h0, m0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Mat{k0, h0, m0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Mat{k0, h0, m0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Mat{k0, h0, m0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_efq(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Efq{}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Efq{}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Efq{}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Efq{}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Efq{}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Efq{}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Efq{}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Efq{}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_eql(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +a0: T.Tm, +b0: T.Tm, +A0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Eql{a0, b0, A0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Eql{a0, b0, A0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Eql{a0, b0, A0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Eql{a0, b0, A0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Eql{a0, b0, A0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Eql{a0, b0, A0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Eql{a0, b0, A0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Eql{a0, b0, A0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_rfl(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Rfl{}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Rfl{}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Rfl{}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Rfl{}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Rfl{}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Rfl{}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Rfl{}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Rfl{}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

def check_by_app_rwt(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~fs: Fits.Sound(ds, ns, tb), ~ss: Suits.Sound(ds, ns), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +e0: T.Tm, +P0: T.Tm, +f0: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Rwt{e0, P0, f0}}, A}), ih: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Rwt{e0, P0, f0}}})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Rwt{e0, P0, f0}}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Rwt{e0, P0, f0}}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      With(r => S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.App{q, f, T.Tm.Rwt{e0, P0, f0}}, A}, r), U => Sigma<S.Val.In(ns, c, U), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Rwt{e0, P0, f0}}), U)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, T.Tm.Rwt{e0, P0, f0}}}, log), ih(log, (ok, cl)), U => l1 => Ck.Check.fits(tb, Ck.Scope.size(c), U, A, l1), Unit{}, Unit{}, U0 => lg0 => su => (+U = U0; +lg = lg0; fits_res(ds, ns, tb, fs, ss, S.Scope.ctx(ns, c), Mn.Tm.back(ns, T.Tm.App{q, f, T.Tm.Rwt{e0, P0, f0}}), Ck.Scope.size(c), U, A, lg, su, sA, C.Val.suits(Ck.Scope.size(c), U, A), {==})))

# Weak heads
# ----------

# s reduces to h, when the fuel did not end
def Reach.if(stop: Bool, ds: List<&2, Bk.Def>, s: Bk.Term, h: Bk.Term) -> Type:
  match stop:
    case True{}:
      Unit
    case False{}:
      Th.Pars<ds, s, h>

# what Ck.Val.head gives for a well scoped type v under l binders, when it is w: w is well
# scoped, and when the fuel did not end the term of v reduces to the term of w
def Head.Ok(ds: List<&2, Bk.Def>, ns: Sh.Names, l: Nat, v: M.Val, w: M.Val) -> Type:
  Sigma<V.Val.Scoped(ns, l, w), _ => Reach.if(C.Val.is_stop(w), ds, V.Val.back(ns, l, v), V.Val.back(ns, l, w))>

# the hypothesis on Ck.Val.head, with its short ways (Ck.Head.of): see Open
def Heads(ds: List<&2, Bk.Def>, ns: Sh.Names, tb: M.Table<T.Tm>) -> Type:
  @l: Nat -> @v: M.Val -> @log: List<&2, Nat> -> V.Val.Scoped(ns, l, v) -> Head.Ok(ds, ns, l, v, M.Ran.val(Ck.Val.head(tb, v, log)))

def Went.pars(stop: Bool, -ds: List<&2, Bk.Def>, -s: Bk.Term, -h: Bk.Term, e: {stop == False{} : Bool}, pr: Reach.if(stop, ds, s, h)) -> Th.Pars<ds, s, h>:
  match stop:
    case True{}:
      K.ft(Th.Pars<ds, s, h>, e)
    case False{}:
      pr

# Th.Typed.conv: a term of a type has the weak head of that type
def head_down(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, A: Bk.Term, +W: Bk.Term, pr: Th.Pars<ds, A, W>, p: Th.Typed<ds, G, t, A>) -> Th.Typed<ds, G, t, W>:
  Th.Typed.conv{A, p, Th.Fits.conv{Th.Conv{W, pr, Th.Pars.refl{{==}}}}}

# Th.Typed.conv: a term of the weak head of a type has that type
def head_up(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -t: Bk.Term, -A: Bk.Term, +W: Bk.Term, pr: Th.Pars<ds, A, W>, p: Th.Typed<ds, G, t, W>) -> Th.Typed<ds, G, t, A>:
  Th.Typed.conv{W, p, Th.Fits.conv{Th.Conv{W, Th.Pars.refl{{==}}, pr}}}

def head_gives(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -t: Bk.Term, -A: M.Val, +W: M.Val, r: Ck.Res, post: S.Res.Gives(r, Sigma<S.Val.Went(W), _ => S.Val.Has(ds, ns, c, t, W)>), pr: Reach.if(C.Val.is_stop(W), ds, V.Val.back(ns, Ck.Scope.size(c), A), V.Val.back(ns, Ck.Scope.size(c), W))) -> S.Res.Gives(r, S.Val.Has(ds, ns, c, t, A)):
  match r:
    case Ck.Res.ok{lg}:
      match post:
        case (went, pw):
          head_up(ds, S.Scope.ctx(ns, c), t, V.Val.back(ns, Ck.Scope.size(c), A), V.Val.back(ns, Ck.Scope.size(c), W), Went.pars(C.Val.is_stop(W), ds, V.Val.back(ns, Ck.Scope.size(c), A), V.Val.back(ns, Ck.Scope.size(c), W), went, pr), pw)
    case Ck.Res.ty{B, lg}:
      match post:
        case (went, pw):
          head_up(ds, S.Scope.ctx(ns, c), t, V.Val.back(ns, Ck.Scope.size(c), A), V.Val.back(ns, Ck.Scope.size(c), W), Went.pars(C.Val.is_stop(W), ds, V.Val.back(ns, Ck.Scope.size(c), A), V.Val.back(ns, Ck.Scope.size(c), W), went, pr), pw)
    case Ck.Res.no{}:
      Unit{}
    case Ck.Res.stop{}:
      Unit{}

# a check of t at the type A by the job of t at the weak head W of A (fun, sig, tup, rfl):
# what that job gives for W, the check gives for A
def head_end(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -t: Bk.Term, -A: M.Val, +W: M.Val, r: Ck.Res, h: Head.Ok(ds, ns, Ck.Scope.size(c), A, W), post: V.Val.Scoped(ns, Ck.Scope.size(c), W) -> S.Res.Gives(r, Sigma<S.Val.Went(W), _ => S.Val.Has(ds, ns, c, t, W)>)) -> S.Res.Gives(r, S.Val.Has(ds, ns, c, t, A)):
  match h:
    case (sW, pr):
      head_gives(ds, ns, c, t, A, W, r, post(sW), pr)

# Rfl
# ---

def same_got(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~ag: V.Table.Agrees(ds, ns, tb), ~ap: V.Names.Apart(ns), ~b1: Sd.Bind1(ns), ~b2: Sd.Bind2(ns), -Q: Type, +l: Nat, +a: M.Val, +b: M.Val, +lg: List<&2, Nat>, g: C.Got, hg: {g == C.Val.same(4000000000n, tb, l, a, b, lg) : C.Got}, sa: V.Val.Scoped(ns, l, a), sb: V.Val.Scoped(ns, l, b), k: Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)> -> Q) -> S.Res.Gives(Ck.Res.of(g), Q):
  match g:
    case C.Got{C.Ans.yes{}, lg2}:
      k(Sd.same_sound(ds, ns, tb, ag, ap, b1, b2, 4000000000n, l, a, b, lg, sa, sb, (%hg : {Cv.Got.yes(_) == True{} : Bool}; {==})))
    case C.Got{C.Ans.no{}, lg2}:
      Unit{}
    case C.Got{C.Ans.stop{}, lg2}:
      Unit{}

# Ck.Check.same: the terms of a and b convert, when it says yes
def same_res(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~ag: V.Table.Agrees(ds, ns, tb), ~ap: V.Names.Apart(ns), ~b1: Sd.Bind1(ns), ~b2: Sd.Bind2(ns), -Q: Type, +l: Nat, +a: M.Val, +b: M.Val, +lg: List<&2, Nat>, sa: V.Val.Scoped(ns, l, a), sb: V.Val.Scoped(ns, l, b), k: Th.Conv<ds, V.Val.back(ns, l, a), V.Val.back(ns, l, b)> -> Q, same: Bool, hs: {same == C.Val.alike(l, a, b) : Bool}) -> S.Res.Gives(Ck.Check.same.if(same, lg, x => C.Val.same(4000000000n, tb, l, a, b, x)), Q):
  match same:
    case True{}:
      k(Sd.alike_sound(ds, ns, b1, b2, l, a, b, sa, sb, (%hs : {_ == True{} : Bool}; {==})))
    case False{}:
      same_got(ds, ns, tb, ag, ap, b1, b2, Q, l, a, b, lg, C.Val.same(4000000000n, tb, l, a, b, lg), {==}, sa, sb, k)

# Th.Typed.rfl: the two sides of the equation convert
def job_rfl(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~ag: V.Table.Agrees(ds, ns, tb), ~ap: V.Names.Apart(ns), ~b1: Sd.Bind1(ns), ~b2: Sd.Bind2(ns), -tt: M.Table<T.Tm>, -p: Nat, +c: Ck.Scope, +a: M.Val, +b: M.Val, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.rfl{c, M.Val.Eql{a, b, A}})) -> S.Job.Post(ds, ns, Ck.Job.rfl{c, M.Val.Eql{a, b, A}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.rfl{c, M.Val.Eql{a, b, A}}, log)):
  match pre:
    case (ok, ((sa, (sb, sT)), _)):
      same_res(ds, ns, tb, ag, ap, b1, b2, Sigma<S.Val.Went(M.Val.Eql{a, b, A}), _ => S.Val.Has(ds, ns, c, Bk.Term.Rfl{}, M.Val.Eql{a, b, A})>, Ck.Scope.size(c), a, b, log, sa, sb, cv => ({==}, Th.Typed.rfl{V.Val.back(ns, Ck.Scope.size(c), a), V.Val.back(ns, Ck.Scope.size(c), b), V.Val.back(ns, Ck.Scope.size(c), A), cv, {==}, {==}}), C.Val.alike(Ck.Scope.size(c), a, b), {==})

# a check of {==}: at the weak head of the type
def check_rfl(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Rfl{}, A}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.rfl{c, W})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Rfl{}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Rfl{}, A}, log)):
  match pre:
    case (+ok, (cl, sA)):
      head_end(ds, ns, c, Bk.Term.Rfl{}, A, M.Ran.val(Ck.Val.head(tb, A, log)), Ck.Check.go(p, tt, tb, Ck.Job.rfl{c, M.Ran.val(Ck.Val.head(tb, A, log))}, M.Ran.log(Ck.Val.head(tb, A, log))), hd(Ck.Scope.size(c), A, log, sA), sW => ih(M.Ran.val(Ck.Val.head(tb, A, log)), M.Ran.log(Ck.Val.head(tb, A, log)), (ok, sW)))

# Check: at the weak head of the type
# -----------------------------------
# written by scratchpad/checkproof/gen4.py

# a check of a λ: at the weak head of the type
def check_lam(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Lam{q, f}, A}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.fun{c, T.Tm.Lam{q, f}, W})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Lam{q, f}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Lam{q, f}, A}, log)):
  match pre:
    case (+ok, (cl, sA)):
      head_end(ds, ns, c, Mn.Tm.back(ns, T.Tm.Lam{q, f}), A, M.Ran.val(Ck.Val.head(tb, A, log)), Ck.Check.go(p, tt, tb, Ck.Job.fun{c, T.Tm.Lam{q, f}, M.Ran.val(Ck.Val.head(tb, A, log))}, M.Ran.log(Ck.Val.head(tb, A, log))), hd(Ck.Scope.size(c), A, log, sA), sW => ih(M.Ran.val(Ck.Val.head(tb, A, log)), M.Ran.log(Ck.Val.head(tb, A, log)), (ok, (cl, sW))))

# a check of a pair match: at the weak head of the type
def check_prj(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +h: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Prj{h}, A}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.fun{c, T.Tm.Prj{h}, W})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Prj{h}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Prj{h}, A}, log)):
  match pre:
    case (+ok, (cl, sA)):
      head_end(ds, ns, c, Mn.Tm.back(ns, T.Tm.Prj{h}), A, M.Ran.val(Ck.Val.head(tb, A, log)), Ck.Check.go(p, tt, tb, Ck.Job.fun{c, T.Tm.Prj{h}, M.Ran.val(Ck.Val.head(tb, A, log))}, M.Ran.log(Ck.Val.head(tb, A, log))), hd(Ck.Scope.size(c), A, log, sA), sW => ih(M.Ran.val(Ck.Val.head(tb, A, log)), M.Ran.log(Ck.Val.head(tb, A, log)), (ok, (cl, sW))))

# a check of a label match: at the weak head of the type
def check_mat(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +k: T.Label, +h: T.Tm, +m: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Mat{k, h, m}, A}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.fun{c, T.Tm.Mat{k, h, m}, W})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Mat{k, h, m}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Mat{k, h, m}, A}, log)):
  match pre:
    case (+ok, (cl, sA)):
      head_end(ds, ns, c, Mn.Tm.back(ns, T.Tm.Mat{k, h, m}), A, M.Ran.val(Ck.Val.head(tb, A, log)), Ck.Check.go(p, tt, tb, Ck.Job.fun{c, T.Tm.Mat{k, h, m}, M.Ran.val(Ck.Val.head(tb, A, log))}, M.Ran.log(Ck.Val.head(tb, A, log))), hd(Ck.Scope.size(c), A, log, sA), sW => ih(M.Ran.val(Ck.Val.head(tb, A, log)), M.Ran.log(Ck.Val.head(tb, A, log)), (ok, (cl, sW))))

# a check of the empty match: at the weak head of the type
def check_efq(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, -u: Unit, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Efq{}, A}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.fun{c, T.Tm.Efq{}, W})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Efq{}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Efq{}, A}, log)):
  match pre:
    case (+ok, (cl, sA)):
      head_end(ds, ns, c, Mn.Tm.back(ns, T.Tm.Efq{}), A, M.Ran.val(Ck.Val.head(tb, A, log)), Ck.Check.go(p, tt, tb, Ck.Job.fun{c, T.Tm.Efq{}, M.Ran.val(Ck.Val.head(tb, A, log))}, M.Ran.log(Ck.Val.head(tb, A, log))), hd(Ck.Scope.size(c), A, log, sA), sW => ih(M.Ran.val(Ck.Val.head(tb, A, log)), M.Ran.log(Ck.Val.head(tb, A, log)), (ok, (cl, sW))))

# a check of a Σ: at the weak head of the type
def check_sig(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +D: T.Tm, +B: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Sig{q, D, B}, A}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.sig{c, q, D, B, W})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Sig{q, D, B}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Sig{q, D, B}, A}, log)):
  match pre:
    case (+ok, (+cl, sA)):
      head_end(ds, ns, c, Bk.Term.Sig{q, Mn.Tm.back(ns, D), Mn.Tm.back(ns, B)}, A, M.Ran.val(Ck.Val.head(tb, A, log)), Ck.Check.go(p, tt, tb, Ck.Job.sig{c, q, D, B, M.Ran.val(Ck.Val.head(tb, A, log))}, M.Ran.log(Ck.Val.head(tb, A, log))), hd(Ck.Scope.size(c), A, log, sA), sW => ih(M.Ran.val(Ck.Val.head(tb, A, log)), M.Ran.log(Ck.Val.head(tb, A, log)), (ok, (K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, D), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, B), 1n+Ck.Scope.size(c)), cl), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, D), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, B), 1n+Ck.Scope.size(c)), cl), sW)))))

# a check of a pair: at the weak head of the type
def check_tup(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +a: T.Tm, +b: T.Tm, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Tup{q, a, b}, A}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.tup{c, q, a, b, W})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Tup{q, a, b}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Tup{q, a, b}, A}, log)):
  match pre:
    case (+ok, (+cl, sA)):
      head_end(ds, ns, c, Bk.Term.Tup{q, Mn.Tm.back(ns, a), Mn.Tm.back(ns, b)}, A, M.Ran.val(Ck.Val.head(tb, A, log)), Ck.Check.go(p, tt, tb, Ck.Job.tup{c, q, a, b, M.Ran.val(Ck.Val.head(tb, A, log))}, M.Ran.log(Ck.Val.head(tb, A, log))), hd(Ck.Scope.size(c), A, log, sA), sW => ih(M.Ran.val(Ck.Val.head(tb, A, log)), M.Ran.log(Ck.Val.head(tb, A, log)), (ok, (K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c)), cl), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, a), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, b), Ck.Scope.size(c)), cl), sW)))))

def gives_went(-Q: Type, -W: M.Val, went: S.Val.Went(W), r: Ck.Res, post: S.Res.Gives(r, Q)) -> S.Res.Gives(r, Sigma<S.Val.Went(W), _ => Q>):
  match r:
    case Ck.Res.ok{lg}:
      (went, post)
    case Ck.Res.ty{B, lg}:
      (went, post)
    case Ck.Res.no{}:
      Unit{}
    case Ck.Res.stop{}:
      Unit{}

# a λ or a λ-match at a ∀: the term of the ∀ is the ∀ of its codomain as Ck.Cod.at
def job_fun(~ns: Sh.Names, -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +t: T.Tm, +q: Bk.Quan, +D: M.Val, +P: T.Tm, +env: List<&2, M.Val>, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.fun{c, t, M.Val.All{q, D, P, env}}), ih: IH(ds, ns, tt, tb, p, Ck.Job.all{c, t, q, D, Ck.Cod.at{P, env}})) -> S.Job.Post(ds, ns, Ck.Job.fun{c, t, M.Val.All{q, D, P, env}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.fun{c, t, M.Val.All{q, D, P, env}}, log)):
  match pre:
    case (ok, (cl, ((sD, (clP, senv)), _))):
      gives_went(S.Val.Has(ds, ns, c, Mn.Tm.back(ns, t), M.Val.All{q, D, P, env}), M.Val.All{q, D, P, env}, {==}, Ck.Check.go(p, tt, tb, Ck.Job.all{c, t, q, D, Ck.Cod.at{P, env}}, log), ih(log, (ok, (cl, (sD, (clP, senv))))))


# The matches
# -----------

def efq_res(-ds: List<&2, Bk.Def>, -ns: Sh.Names, +q: Bk.Quan, -log: List<&2, Nat>, live: Bool, hl: {live == Ev.Quan.live(q) : Bool}) -> S.Res.Gives(Ck.Res.bool(live, log), Sigma<S.Val.Went(M.Val.Enu{Nil{}}), _ => @c: Ck.Scope -> @P: Bk.Term -> Th.Typed<ds, S.Scope.ctx(ns, c), Bk.Term.Efq{}, Bk.Term.All{q, V.Val.back(ns, Ck.Scope.size(c), M.Val.Enu{Nil{}}), P}>>):
  match live:
    case True{}:
      ({==}, c => P => Th.Typed.efq{q, P, (%hl : {_ == True{} : Bool}; {==}), {==}, {==}})
    case False{}:
      Unit{}

# Th.Typed.efq
def job_efq(-ds: List<&2, Bk.Def>, -ns: Sh.Names, -tt: M.Table<T.Tm>, -tb: M.Table<T.Tm>, -p: Nat, +q: Bk.Quan, -log: List<&2, Nat>) -> S.Job.Post(ds, ns, Ck.Job.efq{q, M.Val.Enu{Nil{}}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.efq{q, M.Val.Enu{Nil{}}}, log)):
  efq_res(ds, ns, q, log, Ev.Quan.live(q), {==})

def prj_res(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, +h: T.Tm, +q: Bk.Quan, +r: Bk.Quan, +D: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +cod: Ck.Cod, el: {Ev.Quan.live(q) == True{} : Bool}, res: Ck.Res, post: S.Res.Gives(res, Th.Typed<ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, h), S.Cod.type(ns, Ck.Scope.size(c), Ev.Quan.fld(r, q), D, Ck.Cod.snd{q, r, B, env, cod})>)) -> S.Res.Gives(res, Sigma<S.Val.Went(M.Val.Sig{r, D, B, env}), _ => Th.Typed<ds, S.Scope.ctx(ns, c), Bk.Term.Prj{Mn.Tm.back(ns, h)}, S.Cod.type(ns, Ck.Scope.size(c), q, M.Val.Sig{r, D, B, env}, cod)>>):
  match res:
    case Ck.Res.ok{lg}:
      ({==}, Th.Typed.prj{q, r, Mn.Tm.back(ns, h), V.Val.back(ns, Ck.Scope.size(c), D), V.Tm.close(ns, Ck.Scope.size(c), B, env, 1n), S.Cod.body(ns, Ck.Scope.size(c), cod), el, post, {==}, {==}})
    case Ck.Res.ty{T0, lg}:
      ({==}, Th.Typed.prj{q, r, Mn.Tm.back(ns, h), V.Val.back(ns, Ck.Scope.size(c), D), V.Tm.close(ns, Ck.Scope.size(c), B, env, 1n), S.Cod.body(ns, Ck.Scope.size(c), cod), el, post, {==}, {==}})
    case Ck.Res.no{}:
      Unit{}
    case Ck.Res.stop{}:
      Unit{}

def prj_if(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +h: T.Tm, +q: Bk.Quan, +r: Bk.Quan, +D: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +cod: Ck.Cod, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.all{c, h, Ev.Quan.fld(r, q), D, Ck.Cod.snd{q, r, B, env, cod}}), ih: IH(ds, ns, tt, tb, p, Ck.Job.all{c, h, Ev.Quan.fld(r, q), D, Ck.Cod.snd{q, r, B, env, cod}}), live: Bool, hl: {live == Ev.Quan.live(q) : Bool}) -> S.Res.Gives(Ck.Res.if(live, u => Ck.Check.go(p, tt, tb, Ck.Job.all{c, h, Ev.Quan.fld(r, q), D, Ck.Cod.snd{q, r, B, env, cod}}, log)), Sigma<S.Val.Went(M.Val.Sig{r, D, B, env}), _ => Th.Typed<ds, S.Scope.ctx(ns, c), Bk.Term.Prj{Mn.Tm.back(ns, h)}, S.Cod.type(ns, Ck.Scope.size(c), q, M.Val.Sig{r, D, B, env}, cod)>>):
  match live:
    case True{}:
      prj_res(ds, ns, c, h, q, r, D, B, env, cod, (%hl : {_ == True{} : Bool}; {==}), Ck.Check.go(p, tt, tb, Ck.Job.all{c, h, Ev.Quan.fld(r, q), D, Ck.Cod.snd{q, r, B, env, cod}}, log), ih(log, pre))
    case False{}:
      Unit{}

# Th.Typed.prj: the codomain Ck.Cod.snd is the ∀ of the second field at the pair
def job_prj(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +h: T.Tm, +q: Bk.Quan, +r: Bk.Quan, +D: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +cod: Ck.Cod, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.prj{c, h, q, M.Val.Sig{r, D, B, env}, cod}), ih: IH(ds, ns, tt, tb, p, Ck.Job.all{c, h, Ev.Quan.fld(r, q), D, Ck.Cod.snd{q, r, B, env, cod}})) -> S.Job.Post(ds, ns, Ck.Job.prj{c, h, q, M.Val.Sig{r, D, B, env}, cod}, Ck.Check.go(1n+p, tt, tb, Ck.Job.prj{c, h, q, M.Val.Sig{r, D, B, env}, cod}, log)):
  match pre:
    case (ok, (cl, (((sD, (clB, senv)), _), scod))):
      prj_if(ds, ns, tt, tb, p, c, h, q, r, D, B, env, cod, log, (ok, (cl, (sD, (clB, (senv, scod))))), ih, Ev.Quan.live(q), {==})

# Binders, calls and pairs
# -------------------------
# written by scratchpad/checkproof2/gen5.py

def bind_ok(-ns: Sh.Names, c: Ck.Scope, -A: M.Val, ok: S.Scope.Ok(ns, c), sA: S.Val.In(ns, c, A)) -> S.Scope.Ok(ns, Ck.Scope.bind(c, A)):
  match c:
    case Ck.Scope{l, types, env}:
      match ok:
        case (tk, vs):
          ((sA, tk), ({==}, vs))

def bind_in(-ns: Sh.Names, c: Ck.Scope, -A: M.Val, -t: T.Tm, cl: V.Tm.Closed(ns, t, 1n+Ck.Scope.size(c))) -> S.Tm.In(ns, Ck.Scope.bind(c, A), 0n, t):
  match c:
    case Ck.Scope{l, types, env}:
      cl

def bind_val(-ns: Sh.Names, c: Ck.Scope, -A: M.Val, -W: M.Val, s: V.Val.Scoped(ns, 1n+Ck.Scope.size(c), W)) -> S.Val.In(ns, Ck.Scope.bind(c, A), W):
  match c:
    case Ck.Scope{l, types, env}:
      s

# a typing in the scope with one more variable: the context has the term of its type first
def bind_has(-ds: List<&2, Bk.Def>, -ns: Sh.Names, c: Ck.Scope, -A: M.Val, -t: Bk.Term, -W: M.Val, p: S.Val.Has(ds, ns, Ck.Scope.bind(c, A), t, W)) -> Th.Typed<ds, Con{V.Val.back(ns, Ck.Scope.size(c), A), S.Scope.ctx(ns, c)}, t, V.Val.back(ns, 1n+Ck.Scope.size(c), W)>:
  match c:
    case Ck.Scope{l, types, env}:
      p

# a typing under a type that is the same term
def Typed.in(-ds: List<&2, Bk.Def>, -G: List<&2, Bk.Term>, -X: Bk.Term, -Y: Bk.Term, -t: Bk.Term, -A: Bk.Term, e: {X == Y : Bk.Term}, p: Th.Typed<ds, Con{X, G}, t, A>) -> Th.Typed<ds, Con{Y, G}, t, A>:
  %e : Th.Typed<ds, Con{_, G}, t, A>
  p

def kind_back(-ns: Sh.Names, -l: Nat, q: Bk.Quan, -g: M.Val) -> {V.Val.back(ns, l, Ck.Val.kindof(q, M.Val.Typ{g})) == Th.Term.kindof(q, Bk.Term.Typ{V.Val.back(ns, l, g)}) : Bk.Term}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def kind_in(-ns: Sh.Names, -l: Nat, q: Bk.Quan, -K0: M.Val, sK: V.Val.Scoped(ns, l, K0)) -> V.Val.Scoped(ns, l, Ck.Val.kindof(q, K0)):
  match q:
    case Bk.Quan.Q0{}:
      t1_in(ns, l)
    case Bk.Quan.Q1{}:
      sK
    case Bk.Quan.Q2{}:
      t2_in(ns, l)

def gives_map(-P: Type, -Q: Type, r: Ck.Res, post: S.Res.Gives(r, P), f: P -> Q) -> S.Res.Gives(r, Q):
  match r:
    case Ck.Res.ok{lg}:
      f(post)
    case Ck.Res.ty{B, lg}:
      f(post)
    case Ck.Res.no{}:
      Unit{}
    case Ck.Res.stop{}:
      Unit{}

# the value of a variable of the scope is that variable
def of_var(~ns: Sh.Names, ~id: Ident(ns), c: Ck.Scope, +i: Nat, ok: S.Scope.Ok(ns, c), +cl: S.Tm.In(ns, c, 0n, T.Tm.Var{i})) -> {V.Val.back(ns, Ck.Scope.size(c), M.Env.at(Ck.Scope.env(c), i)) == Bk.Term.Var{i} : Bk.Term}:
  match c:
    case Ck.Scope{+l, types, +env}:
      match ok:
        case (_, +vs):
          %Mp.at_back(ns, l, env, i, (%Equal.sym(Nat, V.Env.len(env), l, vars_len(l, env, vs)) : {Nat.is_lt(i, _) == True{} : Bool}; cl)) : {_ == Bk.Term.Var{i} : Bk.Term}
          id(l, T.Tm.Var{i}, env, cl, vs)

def of_var_scoped(-ns: Sh.Names, c: Ck.Scope, i: Nat, ok: S.Scope.Ok(ns, c)) -> S.Val.In(ns, c, M.Env.at(Ck.Scope.env(c), i)):
  match c:
    case Ck.Scope{l, types, +env}:
      match ok:
        case (_, vs):
          Ss.at_scoped(ns, l, env, i, vars_scoped(ns, l, env, vs))

# what Ck.Val.of gives for a term of the scope means that term
def of_back(~ns: Sh.Names, ~id: Ident(ns), +c: Ck.Scope, x: T.Tm, ok: S.Scope.Ok(ns, c), cl: S.Tm.In(ns, c, 0n, x)) -> {V.Val.back(ns, Ck.Scope.size(c), Ck.Val.of(x, Ck.Scope.env(c))) == Mn.Tm.back(ns, x) : Bk.Term}:
  match x:
    case T.Tm.Var{i}:
      of_var(ns, id, c, i, ok, cl)
    case T.Tm.Ref{d}:
      lazy_back(ns, id, c, T.Tm.Ref{d}, ok, cl)
    case T.Tm.Out{n0}:
      lazy_back(ns, id, c, T.Tm.Out{n0}, ok, cl)
    case T.Tm.Ann{x0, A0}:
      lazy_back(ns, id, c, T.Tm.Ann{x0, A0}, ok, cl)
    case T.Tm.Let{q0, v0, f0}:
      lazy_back(ns, id, c, T.Tm.Let{q0, v0, f0}, ok, cl)
    case T.Tm.Typ{x0}:
      lazy_back(ns, id, c, T.Tm.Typ{x0}, ok, cl)
    case T.Tm.Min{a0, b0}:
      lazy_back(ns, id, c, T.Tm.Min{a0, b0}, ok, cl)
    case T.Tm.All{q0, A0, B0}:
      lazy_back(ns, id, c, T.Tm.All{q0, A0, B0}, ok, cl)
    case T.Tm.Lam{q0, f0}:
      lazy_back(ns, id, c, T.Tm.Lam{q0, f0}, ok, cl)
    case T.Tm.App{q0, f0, x0}:
      lazy_back(ns, id, c, T.Tm.App{q0, f0, x0}, ok, cl)
    case T.Tm.Sig{q0, A0, B0}:
      lazy_back(ns, id, c, T.Tm.Sig{q0, A0, B0}, ok, cl)
    case T.Tm.Tup{q0, a0, b0}:
      lazy_back(ns, id, c, T.Tm.Tup{q0, a0, b0}, ok, cl)
    case T.Tm.Prj{h0}:
      lazy_back(ns, id, c, T.Tm.Prj{h0}, ok, cl)
    case T.Tm.Enu{ks0}:
      lazy_back(ns, id, c, T.Tm.Enu{ks0}, ok, cl)
    case T.Tm.Lab{k0}:
      {==}
    case T.Tm.Mat{k0, h0, m0}:
      lazy_back(ns, id, c, T.Tm.Mat{k0, h0, m0}, ok, cl)
    case T.Tm.Efq{}:
      lazy_back(ns, id, c, T.Tm.Efq{}, ok, cl)
    case T.Tm.Eql{a0, b0, A0}:
      lazy_back(ns, id, c, T.Tm.Eql{a0, b0, A0}, ok, cl)
    case T.Tm.Rfl{}:
      lazy_back(ns, id, c, T.Tm.Rfl{}, ok, cl)
    case T.Tm.Rwt{e0, P0, f0}:
      lazy_back(ns, id, c, T.Tm.Rwt{e0, P0, f0}, ok, cl)

def of_scoped(-ns: Sh.Names, +c: Ck.Scope, x: T.Tm, ok: S.Scope.Ok(ns, c), cl: S.Tm.In(ns, c, 0n, x)) -> S.Val.In(ns, c, Ck.Val.of(x, Ck.Scope.env(c))):
  match x:
    case T.Tm.Var{i}:
      of_var_scoped(ns, c, i, ok)
    case T.Tm.Ref{d}:
      lazy_scoped(ns, c, T.Tm.Ref{d}, ok, cl)
    case T.Tm.Out{n0}:
      lazy_scoped(ns, c, T.Tm.Out{n0}, ok, cl)
    case T.Tm.Ann{x0, A0}:
      lazy_scoped(ns, c, T.Tm.Ann{x0, A0}, ok, cl)
    case T.Tm.Let{q0, v0, f0}:
      lazy_scoped(ns, c, T.Tm.Let{q0, v0, f0}, ok, cl)
    case T.Tm.Typ{x0}:
      lazy_scoped(ns, c, T.Tm.Typ{x0}, ok, cl)
    case T.Tm.Min{a0, b0}:
      lazy_scoped(ns, c, T.Tm.Min{a0, b0}, ok, cl)
    case T.Tm.All{q0, A0, B0}:
      lazy_scoped(ns, c, T.Tm.All{q0, A0, B0}, ok, cl)
    case T.Tm.Lam{q0, f0}:
      lazy_scoped(ns, c, T.Tm.Lam{q0, f0}, ok, cl)
    case T.Tm.App{q0, f0, x0}:
      lazy_scoped(ns, c, T.Tm.App{q0, f0, x0}, ok, cl)
    case T.Tm.Sig{q0, A0, B0}:
      lazy_scoped(ns, c, T.Tm.Sig{q0, A0, B0}, ok, cl)
    case T.Tm.Tup{q0, a0, b0}:
      lazy_scoped(ns, c, T.Tm.Tup{q0, a0, b0}, ok, cl)
    case T.Tm.Prj{h0}:
      lazy_scoped(ns, c, T.Tm.Prj{h0}, ok, cl)
    case T.Tm.Enu{ks0}:
      lazy_scoped(ns, c, T.Tm.Enu{ks0}, ok, cl)
    case T.Tm.Lab{k0}:
      (Unit{}, Unit{})
    case T.Tm.Mat{k0, h0, m0}:
      lazy_scoped(ns, c, T.Tm.Mat{k0, h0, m0}, ok, cl)
    case T.Tm.Efq{}:
      lazy_scoped(ns, c, T.Tm.Efq{}, ok, cl)
    case T.Tm.Eql{a0, b0, A0}:
      lazy_scoped(ns, c, T.Tm.Eql{a0, b0, A0}, ok, cl)
    case T.Tm.Rfl{}:
      lazy_scoped(ns, c, T.Tm.Rfl{}, ok, cl)
    case T.Tm.Rwt{e0, P0, f0}:
      lazy_scoped(ns, c, T.Tm.Rwt{e0, P0, f0}, ok, cl)

# the body of a ∀ or of a Σ at the value of a term: the instance of its term at that term
def at_eq(~ns: Sh.Names, ~id: Ident(ns), +c: Ck.Scope, +x: T.Tm, +B: T.Tm, +env: List<&2, M.Val>, ok: S.Scope.Ok(ns, c), cl: S.Tm.In(ns, c, 0n, x)) -> {Ev.Term.inst(V.Tm.close(ns, Ck.Scope.size(c), B, env, 1n), Mn.Tm.back(ns, x)) == V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{B, Con{Ck.Val.of(x, Ck.Scope.env(c)), env}}) : Bk.Term}:
  %of_back(ns, id, c, x, ok, cl) : {Ev.Term.inst(V.Tm.close(ns, Ck.Scope.size(c), B, env, 1n), _) == V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{B, Con{Ck.Val.of(x, Ck.Scope.env(c)), env}}) : Bk.Term}
  Mp.close_con(ns, Ck.Scope.size(c), B, env, Ck.Val.of(x, Ck.Scope.env(c)))

def at_scoped(-ns: Sh.Names, +c: Ck.Scope, +x: T.Tm, -B: T.Tm, +env: List<&2, M.Val>, ok: S.Scope.Ok(ns, c), cl: S.Tm.In(ns, c, 0n, x), clB: V.Tm.Closed(ns, B, 1n+V.Env.len(env)), senv: V.Env.Scoped(ns, Ck.Scope.size(c), env)) -> S.Val.In(ns, c, M.Val.Lazy{B, Con{Ck.Val.of(x, Ck.Scope.env(c)), env}}):
  ((clB, Ss.con_scoped(ns, Ck.Scope.size(c), Ck.Val.of(x, Ck.Scope.env(c)), env, of_scoped(ns, c, x, ok, cl), senv)), Unit{})

# Th.Typed.all
def infer_all(~ns: Sh.Names, ~id: Ident(ns), -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +A: T.Tm, +B: T.Tm, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.infer{c, T.Tm.All{q, A, B}}), ih1: IH(ds, ns, tt, tb, p, Ck.Job.check{c, A, Ck.Val.kindof(q, Ck.Val.t1())}), ih2: IH(ds, ns, tt, tb, p, Ck.Job.check{Ck.Scope.bind(c, M.Val.Lazy{A, Ck.Scope.env(c)}), B, Ck.Val.t1()})) -> S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.All{q, A, B}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.infer{c, T.Tm.All{q, A, B}}, log)):
  match pre:
    case (+ok, +cl):
      Then(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.All{q, A, B}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, A), Ck.Val.kindof(q, Ck.Val.t1())), Ck.Check.go(p, tt, tb, Ck.Job.check{c, A, Ck.Val.kindof(q, Ck.Val.t1())}, log), ih1(log, (ok, (K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, B), 1n+Ck.Scope.size(c)), cl), kind_in(ns, Ck.Scope.size(c), q, Ck.Val.t1(), t1_in(ns, Ck.Scope.size(c)))))), l1 => Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{Ck.Scope.bind(c, M.Val.Lazy{A, Ck.Scope.env(c)}), B, Ck.Val.t1()}, l1), l2 => Ck.Res.ty{Ck.Val.t1(), l2}), Unit{}, Unit{}, lg10 => pA => (+lg1 = lg10; Then(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.All{q, A, B}}, r), S.Val.Has(ds, ns, Ck.Scope.bind(c, M.Val.Lazy{A, Ck.Scope.env(c)}), Mn.Tm.back(ns, B), Ck.Val.t1()), Ck.Check.go(p, tt, tb, Ck.Job.check{Ck.Scope.bind(c, M.Val.Lazy{A, Ck.Scope.env(c)}), B, Ck.Val.t1()}, lg1), ih2(lg1, (bind_ok(ns, c, M.Val.Lazy{A, Ck.Scope.env(c)}, ok, lazy_scoped(ns, c, A, ok, K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, B), 1n+Ck.Scope.size(c)), cl))), (bind_in(ns, c, M.Val.Lazy{A, Ck.Scope.env(c)}, B, K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, B), 1n+Ck.Scope.size(c)), cl)), bind_val(ns, c, M.Val.Lazy{A, Ck.Scope.env(c)}, Ck.Val.t1(), t1_in(ns, 1n+Ck.Scope.size(c)))))), l2 => Ck.Res.ty{Ck.Val.t1(), l2}, Unit{}, Unit{}, lg20 => pB => (+lg2 = lg20; (t1_in(ns, Ck.Scope.size(c)), Th.Typed.all{q, Mn.Tm.back(ns, A), Mn.Tm.back(ns, B), Typed.to(ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, A), V.Val.back(ns, Ck.Scope.size(c), Ck.Val.kindof(q, Ck.Val.t1())), Th.Term.kindof(q, Th.Term.T1()), kind_back(ns, Ck.Scope.size(c), q, Ck.Val.quan(Bk.Quan.Q1{})), pA), Typed.in(ds, S.Scope.ctx(ns, c), V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{A, Ck.Scope.env(c)}), Mn.Tm.back(ns, A), Mn.Tm.back(ns, B), Th.Term.T1(), lazy_back(ns, id, c, A, ok, K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, A), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, B), 1n+Ck.Scope.size(c)), cl)), bind_has(ds, ns, c, M.Val.Lazy{A, Ck.Scope.env(c)}, Mn.Tm.back(ns, B), Ck.Val.t1(), pB)), {==}, {==}})))))

def app_then(~ns: Sh.Names, ~id: Ident(ns), -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +x: T.Tm, +A: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.app{c, q, x, M.Val.All{q, A, B, env}}), ih: IH(ds, ns, tt, tb, p, Ck.Job.check{c, x, A})) -> S.Job.Post(ds, ns, Ck.Job.app{c, q, x, M.Val.All{q, A, B, env}}, Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, x, A}, log), l1 => Ck.Res.ty{M.Val.Lazy{B, Con{Ck.Val.of(x, Ck.Scope.env(c)), env}}, l1})):
  match pre:
    case (+ok, (+clx, ((sA, (clB, senv)), _))):
      Then(r => S.Job.Post(ds, ns, Ck.Job.app{c, q, x, M.Val.All{q, A, B, env}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, x), A), Ck.Check.go(p, tt, tb, Ck.Job.check{c, x, A}, log), ih(log, (ok, (clx, sA))), l1 => Ck.Res.ty{M.Val.Lazy{B, Con{Ck.Val.of(x, Ck.Scope.env(c)), env}}, l1}, Unit{}, Unit{}, lg10 => px => (+lg1 = lg10; ({==}, (at_scoped(ns, c, x, B, env, ok, clx, clB, senv), g => pg => Typed.to(ds, S.Scope.ctx(ns, c), Bk.Term.App{q, g, Mn.Tm.back(ns, x)}, Ev.Term.inst(V.Tm.close(ns, Ck.Scope.size(c), B, env, 1n), Mn.Tm.back(ns, x)), V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{B, Con{Ck.Val.of(x, Ck.Scope.env(c)), env}}), at_eq(ns, id, c, x, B, env, ok, clx), Th.Typed.app{q, g, Mn.Tm.back(ns, x), V.Val.back(ns, Ck.Scope.size(c), A), V.Tm.close(ns, Ck.Scope.size(c), B, env, 1n), pg, px, {==}, {==}})))))

def app_if(~ns: Sh.Names, ~id: Ident(ns), -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +x: T.Tm, +r: Bk.Quan, +A: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.app{c, q, x, M.Val.All{r, A, B, env}}), ih: IH(ds, ns, tt, tb, p, Ck.Job.check{c, x, A}), same: Bool, hs: {same == Th.Quan.is_eq(r, q) : Bool}) -> S.Job.Post(ds, ns, Ck.Job.app{c, q, x, M.Val.All{r, A, B, env}}, Ck.Res.if(same, u => Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, x, A}, log), l1 => Ck.Res.ty{M.Val.Lazy{B, Con{Ck.Val.of(x, Ck.Scope.env(c)), env}}, l1}))):
  match same:
    case True{}:
      %Equal.sym(Bk.Quan, r, q, Sp.quan_same(r, q, (%hs : {_ == True{} : Bool}; {==}))) : S.Job.Post(ds, ns, Ck.Job.app{c, q, x, M.Val.All{_, A, B, env}}, Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, x, A}, log), l1 => Ck.Res.ty{M.Val.Lazy{B, Con{Ck.Val.of(x, Ck.Scope.env(c)), env}}, l1}))
      app_then(ns, id, ds, tt, tb, p, c, q, x, A, B, env, log, pre, ih)
    case False{}:
      Unit{}

# Th.Typed.app: the type is the body of the ∀ at the value of the argument
def job_app(~ns: Sh.Names, ~id: Ident(ns), -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +x: T.Tm, +r: Bk.Quan, +A: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.app{c, q, x, M.Val.All{r, A, B, env}}), ih: IH(ds, ns, tt, tb, p, Ck.Job.check{c, x, A})) -> S.Job.Post(ds, ns, Ck.Job.app{c, q, x, M.Val.All{r, A, B, env}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.app{c, q, x, M.Val.All{r, A, B, env}}, log)):
  app_if(ns, id, ds, tt, tb, p, c, q, x, r, A, B, env, log, pre, ih, Th.Quan.is_eq(r, q), {==})

def app_types(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -q: Bk.Quan, f: Bk.Term, -x: Bk.Term, +F: M.Val, +W: M.Val, r: Ck.Res, pf: S.Val.Has(ds, ns, c, f, F), pr: Reach.if(C.Val.is_stop(W), ds, V.Val.back(ns, Ck.Scope.size(c), F), V.Val.back(ns, Ck.Scope.size(c), W)), post: S.Res.Types(r, B => Sigma<S.Val.Went(W), _ => Sigma<S.Val.In(ns, c, B), _ => @g: Bk.Term -> S.Val.Has(ds, ns, c, g, W) -> S.Val.Has(ds, ns, c, Bk.Term.App{q, g, x}, B)>>)) -> S.Res.Types(r, B => Sigma<S.Val.In(ns, c, B), _ => S.Val.Has(ds, ns, c, Bk.Term.App{q, f, x}, B)>):
  match r:
    case Ck.Res.ty{B, lg}:
      match post:
        case (went, (sB, k)):
          (sB, k(f, head_down(ds, S.Scope.ctx(ns, c), f, V.Val.back(ns, Ck.Scope.size(c), F), V.Val.back(ns, Ck.Scope.size(c), W), Went.pars(C.Val.is_stop(W), ds, V.Val.back(ns, Ck.Scope.size(c), F), V.Val.back(ns, Ck.Scope.size(c), W), went, pr), pf)))
    case Ck.Res.ok{lg}:
      Unit{}
    case Ck.Res.no{}:
      Unit{}
    case Ck.Res.stop{}:
      Unit{}

def app_head(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -q: Bk.Quan, f: Bk.Term, -x: Bk.Term, +F: M.Val, +W: M.Val, r: Ck.Res, pf: S.Val.Has(ds, ns, c, f, F), h: Head.Ok(ds, ns, Ck.Scope.size(c), F, W), post: V.Val.Scoped(ns, Ck.Scope.size(c), W) -> S.Res.Types(r, B => Sigma<S.Val.Went(W), _ => Sigma<S.Val.In(ns, c, B), _ => @g: Bk.Term -> S.Val.Has(ds, ns, c, g, W) -> S.Val.Has(ds, ns, c, Bk.Term.App{q, g, x}, B)>>)) -> S.Res.Types(r, B => Sigma<S.Val.In(ns, c, B), _ => S.Val.Has(ds, ns, c, Bk.Term.App{q, f, x}, B)>):
  match h:
    case (sW, pr):
      app_types(ds, ns, c, q, f, x, F, W, r, pf, pr, post(sW))

# a call: the function at the weak head of its type
def app_end(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -q: Bk.Quan, f: Bk.Term, -x: Bk.Term, +F: M.Val, +W: M.Val, r: Ck.Res, su: Sigma<S.Val.In(ns, c, F), _ => S.Val.Has(ds, ns, c, f, F)>, hd: V.Val.Scoped(ns, Ck.Scope.size(c), F) -> Head.Ok(ds, ns, Ck.Scope.size(c), F, W), post: V.Val.Scoped(ns, Ck.Scope.size(c), W) -> S.Res.Types(r, B => Sigma<S.Val.Went(W), _ => Sigma<S.Val.In(ns, c, B), _ => @g: Bk.Term -> S.Val.Has(ds, ns, c, g, W) -> S.Val.Has(ds, ns, c, Bk.Term.App{q, g, x}, B)>>)) -> S.Res.Types(r, B => Sigma<S.Val.In(ns, c, B), _ => S.Val.Has(ds, ns, c, Bk.Term.App{q, f, x}, B)>):
  match su:
    case (sF, pf):
      app_head(ds, ns, c, q, f, x, F, W, r, pf, hd(sF), post)

# infer of a call: Job.app at the weak head of the function's type
def infer_app(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +f: T.Tm, +x: T.Tm, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.infer{c, T.Tm.App{q, f, x}}), ih1: IH(ds, ns, tt, tb, p, Ck.Job.infer{c, f}), ih2: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.app{c, q, x, W})) -> S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.App{q, f, x}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.infer{c, T.Tm.App{q, f, x}}, log)):
  match pre:
    case (+ok, +cl):
      With(r => S.Job.Post(ds, ns, Ck.Job.infer{c, T.Tm.App{q, f, x}}, r), F => Sigma<S.Val.In(ns, c, F), _ => S.Val.Has(ds, ns, c, Mn.Tm.back(ns, f), F)>, Ck.Check.go(p, tt, tb, Ck.Job.infer{c, f}, log), ih1(log, (ok, K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, f), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, x), Ck.Scope.size(c)), cl))), F => l1 => Ck.Check.go(p, tt, tb, Ck.Job.app{c, q, x, M.Ran.val(Ck.Val.head(tb, F, l1))}, M.Ran.log(Ck.Val.head(tb, F, l1))), Unit{}, Unit{}, F0 => lg0 => su => (+F = F0; +lg = lg0; app_end(ds, ns, c, q, Mn.Tm.back(ns, f), Mn.Tm.back(ns, x), F, M.Ran.val(Ck.Val.head(tb, F, lg)), Ck.Check.go(p, tt, tb, Ck.Job.app{c, q, x, M.Ran.val(Ck.Val.head(tb, F, lg))}, M.Ran.log(Ck.Val.head(tb, F, lg))), su, sF => hd(Ck.Scope.size(c), F, lg, sF), sW => ih2(M.Ran.val(Ck.Val.head(tb, F, lg)), M.Ran.log(Ck.Val.head(tb, F, lg)), (ok, (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, f), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, x), Ck.Scope.size(c)), cl), sW))))))

def tup_then(~ns: Sh.Names, ~id: Ident(ns), -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +a: T.Tm, +b: T.Tm, +A: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.tup{c, q, a, b, M.Val.Sig{q, A, B, env}}), ih1: IH(ds, ns, tt, tb, p, Ck.Job.check{c, a, A}), ih2: IH(ds, ns, tt, tb, p, Ck.Job.check{c, b, M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}})) -> S.Job.Post(ds, ns, Ck.Job.tup{c, q, a, b, M.Val.Sig{q, A, B, env}}, Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, a, A}, log), l1 => Ck.Check.go(p, tt, tb, Ck.Job.check{c, b, M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}}, l1))):
  match pre:
    case (+ok, (+cla, (clb, ((sA, (clB, senv)), _)))):
      Then(r => S.Job.Post(ds, ns, Ck.Job.tup{c, q, a, b, M.Val.Sig{q, A, B, env}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, a), A), Ck.Check.go(p, tt, tb, Ck.Job.check{c, a, A}, log), ih1(log, (ok, (cla, sA))), l1 => Ck.Check.go(p, tt, tb, Ck.Job.check{c, b, M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}}, l1), Unit{}, Unit{}, lg10 => pa => (+lg1 = lg10; gives_map(S.Val.Has(ds, ns, c, Mn.Tm.back(ns, b), M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}), Sigma<S.Val.Went(M.Val.Sig{q, A, B, env}), _ => S.Val.Has(ds, ns, c, Bk.Term.Tup{q, Mn.Tm.back(ns, a), Mn.Tm.back(ns, b)}, M.Val.Sig{q, A, B, env})>, Ck.Check.go(p, tt, tb, Ck.Job.check{c, b, M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}}, lg1), ih2(lg1, (ok, (clb, at_scoped(ns, c, a, B, env, ok, cla, clB, senv)))), pb => ({==}, Th.Typed.tup{q, Mn.Tm.back(ns, a), Mn.Tm.back(ns, b), V.Val.back(ns, Ck.Scope.size(c), A), V.Tm.close(ns, Ck.Scope.size(c), B, env, 1n), pa, Typed.to(ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, b), V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}), Ev.Term.inst(V.Tm.close(ns, Ck.Scope.size(c), B, env, 1n), Mn.Tm.back(ns, a)), Equal.sym(Bk.Term, Ev.Term.inst(V.Tm.close(ns, Ck.Scope.size(c), B, env, 1n), Mn.Tm.back(ns, a)), V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}), at_eq(ns, id, c, a, B, env, ok, cla)), pb), {==}, {==}}))))

def tup_if(~ns: Sh.Names, ~id: Ident(ns), -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +a: T.Tm, +b: T.Tm, +r: Bk.Quan, +A: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.tup{c, q, a, b, M.Val.Sig{r, A, B, env}}), ih1: IH(ds, ns, tt, tb, p, Ck.Job.check{c, a, A}), ih2: IH(ds, ns, tt, tb, p, Ck.Job.check{c, b, M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}}), same: Bool, hs: {same == Th.Quan.is_eq(r, q) : Bool}) -> S.Job.Post(ds, ns, Ck.Job.tup{c, q, a, b, M.Val.Sig{r, A, B, env}}, Ck.Res.if(same, u => Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, a, A}, log), l1 => Ck.Check.go(p, tt, tb, Ck.Job.check{c, b, M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}}, l1)))):
  match same:
    case True{}:
      %Equal.sym(Bk.Quan, r, q, Sp.quan_same(r, q, (%hs : {_ == True{} : Bool}; {==}))) : S.Job.Post(ds, ns, Ck.Job.tup{c, q, a, b, M.Val.Sig{_, A, B, env}}, Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Job.check{c, a, A}, log), l1 => Ck.Check.go(p, tt, tb, Ck.Job.check{c, b, M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}}, l1)))
      tup_then(ns, id, ds, tt, tb, p, c, q, a, b, A, B, env, log, pre, ih1, ih2)
    case False{}:
      Unit{}

# Th.Typed.tup: the second part at the body of the Σ at the value of the first
def job_tup(~ns: Sh.Names, ~id: Ident(ns), -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +a: T.Tm, +b: T.Tm, +r: Bk.Quan, +A: M.Val, +B: T.Tm, +env: List<&2, M.Val>, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.tup{c, q, a, b, M.Val.Sig{r, A, B, env}}), ih1: IH(ds, ns, tt, tb, p, Ck.Job.check{c, a, A}), ih2: IH(ds, ns, tt, tb, p, Ck.Job.check{c, b, M.Val.Lazy{B, Con{Ck.Val.of(a, Ck.Scope.env(c)), env}}})) -> S.Job.Post(ds, ns, Ck.Job.tup{c, q, a, b, M.Val.Sig{r, A, B, env}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.tup{c, q, a, b, M.Val.Sig{r, A, B, env}}, log)):
  tup_if(ns, id, ds, tt, tb, p, c, q, a, b, r, A, B, env, log, pre, ih1, ih2, Th.Quan.is_eq(r, q), {==})

# Th.Typed.sig: the kind under the binder is the kind, moved up
def job_sig(~ns: Sh.Names, ~id: Ident(ns), ~b1: Sd.Bind1(ns), -ds: List<&2, Bk.Def>, +tt: M.Table<T.Tm>, +tb: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +q: Bk.Quan, +D: T.Tm, +B: T.Tm, +g: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.sig{c, q, D, B, M.Val.Typ{g}}), ih1: IH(ds, ns, tt, tb, p, Ck.Job.check{c, D, Ck.Val.kindof(q, M.Val.Typ{g})}), ih2: IH(ds, ns, tt, tb, p, Ck.Job.check{Ck.Scope.bind(c, M.Val.Lazy{D, Ck.Scope.env(c)}), B, M.Val.Typ{g}})) -> S.Job.Post(ds, ns, Ck.Job.sig{c, q, D, B, M.Val.Typ{g}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.sig{c, q, D, B, M.Val.Typ{g}}, log)):
  match pre:
    case (+ok, (+clD, (clB, (+sg, _)))):
      Then(r => S.Job.Post(ds, ns, Ck.Job.sig{c, q, D, B, M.Val.Typ{g}}, r), S.Val.Has(ds, ns, c, Mn.Tm.back(ns, D), Ck.Val.kindof(q, M.Val.Typ{g})), Ck.Check.go(p, tt, tb, Ck.Job.check{c, D, Ck.Val.kindof(q, M.Val.Typ{g})}, log), ih1(log, (ok, (clD, kind_in(ns, Ck.Scope.size(c), q, M.Val.Typ{g}, (sg, Unit{}))))), l1 => Ck.Check.go(p, tt, tb, Ck.Job.check{Ck.Scope.bind(c, M.Val.Lazy{D, Ck.Scope.env(c)}), B, M.Val.Typ{g}}, l1), Unit{}, Unit{}, lg10 => pD => (+lg1 = lg10; gives_map(S.Val.Has(ds, ns, Ck.Scope.bind(c, M.Val.Lazy{D, Ck.Scope.env(c)}), Mn.Tm.back(ns, B), M.Val.Typ{g}), Sigma<S.Val.Went(M.Val.Typ{g}), _ => S.Val.Has(ds, ns, c, Bk.Term.Sig{q, Mn.Tm.back(ns, D), Mn.Tm.back(ns, B)}, M.Val.Typ{g})>, Ck.Check.go(p, tt, tb, Ck.Job.check{Ck.Scope.bind(c, M.Val.Lazy{D, Ck.Scope.env(c)}), B, M.Val.Typ{g}}, lg1), ih2(lg1, (bind_ok(ns, c, M.Val.Lazy{D, Ck.Scope.env(c)}, ok, lazy_scoped(ns, c, D, ok, clD)), (bind_in(ns, c, M.Val.Lazy{D, Ck.Scope.env(c)}, B, clB), bind_val(ns, c, M.Val.Lazy{D, Ck.Scope.env(c)}, M.Val.Typ{g}, Sd.up_env(ns, Ck.Scope.size(c), Con{M.Val.Typ{g}, Nil{}}, (sg, Unit{})))))), pB => ({==}, Th.Typed.sig{q, Mn.Tm.back(ns, D), Mn.Tm.back(ns, B), V.Val.back(ns, Ck.Scope.size(c), g), Typed.to(ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, D), V.Val.back(ns, Ck.Scope.size(c), Ck.Val.kindof(q, M.Val.Typ{g})), Th.Term.kindof(q, Bk.Term.Typ{V.Val.back(ns, Ck.Scope.size(c), g)}), kind_back(ns, Ck.Scope.size(c), q, g), pD), Typed.to(ds, Con{Mn.Tm.back(ns, D), S.Scope.ctx(ns, c)}, Mn.Tm.back(ns, B), V.Val.back(ns, 1n+Ck.Scope.size(c), M.Val.Typ{g}), Bk.Term.Typ{Th.Term.up(V.Val.back(ns, Ck.Scope.size(c), g))}, up1(ns, b1, Ck.Scope.size(c), M.Val.Typ{g}, (sg, Unit{})), Typed.in(ds, S.Scope.ctx(ns, c), V.Val.back(ns, Ck.Scope.size(c), M.Val.Lazy{D, Ck.Scope.env(c)}), Mn.Tm.back(ns, D), Mn.Tm.back(ns, B), V.Val.back(ns, 1n+Ck.Scope.size(c), M.Val.Typ{g}), lazy_back(ns, id, c, D, ok, clD), bind_has(ds, ns, c, M.Val.Lazy{D, Ck.Scope.env(c)}, Mn.Tm.back(ns, B), M.Val.Typ{g}, pB))), {==}, {==}}))))

# Labels, and matches at the weak head of the domain
# --------------------------------------------------
# written by scratchpad/checkproof2/gen6.py

def lab_res(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +k: T.Label, +ks: List<&2, T.Label>, -log: List<&2, Nat>, has: Bool, hh: {has == C.Labels.has(ks, k) : Bool}) -> S.Res.Gives(Ck.Res.bool(has, log), Sigma<S.Val.Went(M.Val.Enu{ks}), _ => @c: Ck.Scope -> S.Val.Has(ds, ns, c, Bk.Term.Lab{Mn.Label.back(ns, k)}, M.Val.Enu{ks})>):
  match has:
    case True{}:
      ({==}, c => Th.Typed.lab{Mn.Label.back(ns, k), Mn.Labels.back(ns, ks), Ft.has_back(ns, ks, k, (%hh : {_ == True{} : Bool}; {==})), {==}, {==}})
    case False{}:
      Unit{}

# Th.Typed.lab
def job_lab(-ds: List<&2, Bk.Def>, +ns: Sh.Names, -tt: M.Table<T.Tm>, -tb: M.Table<T.Tm>, -p: Nat, +k: T.Label, +ks: List<&2, T.Label>, -log: List<&2, Nat>) -> S.Job.Post(ds, ns, Ck.Job.lab{k, M.Val.Enu{ks}}, Ck.Check.go(1n+p, tt, tb, Ck.Job.lab{k, M.Val.Enu{ks}}, log)):
  lab_res(ds, ns, k, ks, log, C.Labels.has(ks, k), {==})

def lab_at(-ds: List<&2, Bk.Def>, -ns: Sh.Names, c: Ck.Scope, -k: T.Label, -W: M.Val, pw: Sigma<S.Val.Went(W), _ => @c: Ck.Scope -> S.Val.Has(ds, ns, c, Bk.Term.Lab{Mn.Label.back(ns, k)}, W)>) -> Sigma<S.Val.Went(W), _ => S.Val.Has(ds, ns, c, Bk.Term.Lab{Mn.Label.back(ns, k)}, W)>:
  match pw:
    case (w, f):
      (w, f(c))

# a check of a label: at the weak head of the type
def check_lab(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +k: T.Label, +A: M.Val, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.check{c, T.Tm.Lab{k}, A}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.lab{k, W})) -> S.Job.Post(ds, ns, Ck.Job.check{c, T.Tm.Lab{k}, A}, Ck.Check.go(1n+p, tt, tb, Ck.Job.check{c, T.Tm.Lab{k}, A}, log)):
  match pre:
    case (ok, (cl, sA)):
      head_end(ds, ns, c, Bk.Term.Lab{Mn.Label.back(ns, k)}, A, M.Ran.val(Ck.Val.head(tb, A, log)), Ck.Check.go(p, tt, tb, Ck.Job.lab{k, M.Ran.val(Ck.Val.head(tb, A, log))}, M.Ran.log(Ck.Val.head(tb, A, log))), hd(Ck.Scope.size(c), A, log, sA), sW => gives_map(Sigma<S.Val.Went(M.Ran.val(Ck.Val.head(tb, A, log))), _ => @c: Ck.Scope -> S.Val.Has(ds, ns, c, Bk.Term.Lab{Mn.Label.back(ns, k)}, M.Ran.val(Ck.Val.head(tb, A, log)))>, Sigma<S.Val.Went(M.Ran.val(Ck.Val.head(tb, A, log))), _ => S.Val.Has(ds, ns, c, Bk.Term.Lab{Mn.Label.back(ns, k)}, M.Ran.val(Ck.Val.head(tb, A, log)))>, Ck.Check.go(p, tt, tb, Ck.Job.lab{k, M.Ran.val(Ck.Val.head(tb, A, log))}, M.Ran.log(Ck.Val.head(tb, A, log))), ih(M.Ran.val(Ck.Val.head(tb, A, log)), M.Ran.log(Ck.Val.head(tb, A, log)), Unit{}), pw => lab_at(ds, ns, c, k, M.Ran.val(Ck.Val.head(tb, A, log)), pw)))

# Th.Typed.conv: the ∀ of the weak head of a domain converts with the ∀ of the domain
def all_conv(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -t: Bk.Term, +q: Bk.Quan, +D: M.Val, +W: M.Val, +cod: Ck.Cod, pr: Reach.if(C.Val.is_stop(W), ds, V.Val.back(ns, Ck.Scope.size(c), D), V.Val.back(ns, Ck.Scope.size(c), W)), pw: Sigma<S.Val.Went(W), _ => Th.Typed<ds, S.Scope.ctx(ns, c), t, S.Cod.type(ns, Ck.Scope.size(c), q, W, cod)>>) -> Th.Typed<ds, S.Scope.ctx(ns, c), t, S.Cod.type(ns, Ck.Scope.size(c), q, D, cod)>:
  match pw:
    case (went, p):
      Th.Typed.conv{S.Cod.type(ns, Ck.Scope.size(c), q, W, cod), p, Th.Fits.conv{MC.conv_all(ds, q, V.Val.back(ns, Ck.Scope.size(c), W), S.Cod.body(ns, Ck.Scope.size(c), cod), V.Val.back(ns, Ck.Scope.size(c), D), S.Cod.body(ns, Ck.Scope.size(c), cod), Th.Conv{V.Val.back(ns, Ck.Scope.size(c), W), Th.Pars.refl{{==}}, Went.pars(C.Val.is_stop(W), ds, V.Val.back(ns, Ck.Scope.size(c), D), V.Val.back(ns, Ck.Scope.size(c), W), went, pr)}, P.conv_refl(ds, S.Cod.body(ns, Ck.Scope.size(c), cod)))}}

# a λ-match at a ∀: what its job gives at the weak head W of the domain D, it gives at D
def all_head(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -t: Bk.Term, +q: Bk.Quan, +D: M.Val, +W: M.Val, +cod: Ck.Cod, r: Ck.Res, h: Head.Ok(ds, ns, Ck.Scope.size(c), D, W), post: V.Val.Scoped(ns, Ck.Scope.size(c), W) -> S.Res.Gives(r, Sigma<S.Val.Went(W), _ => Th.Typed<ds, S.Scope.ctx(ns, c), t, S.Cod.type(ns, Ck.Scope.size(c), q, W, cod)>>)) -> S.Res.Gives(r, Th.Typed<ds, S.Scope.ctx(ns, c), t, S.Cod.type(ns, Ck.Scope.size(c), q, D, cod)>):
  match h:
    case (sW, pr):
      gives_map(Sigma<S.Val.Went(W), _ => Th.Typed<ds, S.Scope.ctx(ns, c), t, S.Cod.type(ns, Ck.Scope.size(c), q, W, cod)>>, Th.Typed<ds, S.Scope.ctx(ns, c), t, S.Cod.type(ns, Ck.Scope.size(c), q, D, cod)>, r, post(sW), pw => all_conv(ds, ns, c, t, q, D, W, cod, pr, pw))

# a pair match at a ∀: at the weak head of the domain
def all_prj(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +h: T.Tm, +q: Bk.Quan, +D: M.Val, +cod: Ck.Cod, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.all{c, T.Tm.Prj{h}, q, D, cod}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.prj{c, h, q, W, cod})) -> S.Job.Post(ds, ns, Ck.Job.all{c, T.Tm.Prj{h}, q, D, cod}, Ck.Check.go(1n+p, tt, tb, Ck.Job.all{c, T.Tm.Prj{h}, q, D, cod}, log)):
  match pre:
    case (ok, (cl, (sD, scod))):
      all_head(ds, ns, c, Bk.Term.Prj{Mn.Tm.back(ns, h)}, q, D, M.Ran.val(Ck.Val.head(tb, D, log)), cod, Ck.Check.go(p, tt, tb, Ck.Job.prj{c, h, q, M.Ran.val(Ck.Val.head(tb, D, log)), cod}, M.Ran.log(Ck.Val.head(tb, D, log))), hd(Ck.Scope.size(c), D, log, sD), sW => ih(M.Ran.val(Ck.Val.head(tb, D, log)), M.Ran.log(Ck.Val.head(tb, D, log)), (ok, (cl, (sW, scod)))))

# a label match at a ∀: at the weak head of the domain
def all_mat(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, +k: T.Label, +h: T.Tm, +m: T.Tm, +q: Bk.Quan, +D: M.Val, +cod: Ck.Cod, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.all{c, T.Tm.Mat{k, h, m}, q, D, cod}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.mat{c, k, h, m, q, W, cod})) -> S.Job.Post(ds, ns, Ck.Job.all{c, T.Tm.Mat{k, h, m}, q, D, cod}, Ck.Check.go(1n+p, tt, tb, Ck.Job.all{c, T.Tm.Mat{k, h, m}, q, D, cod}, log)):
  match pre:
    case (ok, (+cl, (sD, scod))):
      all_head(ds, ns, c, Bk.Term.Mat{Mn.Label.back(ns, k), Mn.Tm.back(ns, h), Mn.Tm.back(ns, m)}, q, D, M.Ran.val(Ck.Val.head(tb, D, log)), cod, Ck.Check.go(p, tt, tb, Ck.Job.mat{c, k, h, m, q, M.Ran.val(Ck.Val.head(tb, D, log)), cod}, M.Ran.log(Ck.Val.head(tb, D, log))), hd(Ck.Scope.size(c), D, log, sD), sW => ih(M.Ran.val(Ck.Val.head(tb, D, log)), M.Ran.log(Ck.Val.head(tb, D, log)), (ok, (K.and.l(Th.Term.is_closed(Mn.Tm.back(ns, h), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, m), Ck.Scope.size(c)), cl), (K.and.r(Th.Term.is_closed(Mn.Tm.back(ns, h), Ck.Scope.size(c)), Th.Term.is_closed(Mn.Tm.back(ns, m), Ck.Scope.size(c)), cl), (sW, scod))))))

def efq_at(-ds: List<&2, Bk.Def>, +ns: Sh.Names, +c: Ck.Scope, -q: Bk.Quan, -W: M.Val, +cod: Ck.Cod, pw: Sigma<S.Val.Went(W), _ => @c: Ck.Scope -> @P: Bk.Term -> Th.Typed<ds, S.Scope.ctx(ns, c), Bk.Term.Efq{}, Bk.Term.All{q, V.Val.back(ns, Ck.Scope.size(c), W), P}>>) -> Sigma<S.Val.Went(W), _ => Th.Typed<ds, S.Scope.ctx(ns, c), Bk.Term.Efq{}, S.Cod.type(ns, Ck.Scope.size(c), q, W, cod)>>:
  match pw:
    case (w, f):
      (w, f(c, S.Cod.body(ns, Ck.Scope.size(c), cod)))

# the empty match at a ∀: at the weak head of the domain
def all_efq(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tb: M.Table<T.Tm>, ~hd: Heads(ds, ns, tb), +tt: M.Table<T.Tm>, +p: Nat, +c: Ck.Scope, -u: Unit, +q: Bk.Quan, +D: M.Val, +cod: Ck.Cod, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.all{c, T.Tm.Efq{}, q, D, cod}), ih: @W: M.Val -> IH(ds, ns, tt, tb, p, Ck.Job.efq{q, W})) -> S.Job.Post(ds, ns, Ck.Job.all{c, T.Tm.Efq{}, q, D, cod}, Ck.Check.go(1n+p, tt, tb, Ck.Job.all{c, T.Tm.Efq{}, q, D, cod}, log)):
  match pre:
    case (ok, (cl, (sD, scod))):
      all_head(ds, ns, c, Bk.Term.Efq{}, q, D, M.Ran.val(Ck.Val.head(tb, D, log)), cod, Ck.Check.go(p, tt, tb, Ck.Job.efq{q, M.Ran.val(Ck.Val.head(tb, D, log))}, M.Ran.log(Ck.Val.head(tb, D, log))), hd(Ck.Scope.size(c), D, log, sD), sW => gives_map(Sigma<S.Val.Went(M.Ran.val(Ck.Val.head(tb, D, log))), _ => @c: Ck.Scope -> @P: Bk.Term -> Th.Typed<ds, S.Scope.ctx(ns, c), Bk.Term.Efq{}, Bk.Term.All{q, V.Val.back(ns, Ck.Scope.size(c), M.Ran.val(Ck.Val.head(tb, D, log))), P}>>, Sigma<S.Val.Went(M.Ran.val(Ck.Val.head(tb, D, log))), _ => Th.Typed<ds, S.Scope.ctx(ns, c), Bk.Term.Efq{}, S.Cod.type(ns, Ck.Scope.size(c), q, M.Ran.val(Ck.Val.head(tb, D, log)), cod)>>, Ck.Check.go(p, tt, tb, Ck.Job.efq{q, M.Ran.val(Ck.Val.head(tb, D, log))}, M.Ran.log(Ck.Val.head(tb, D, log))), ih(M.Ran.val(Ck.Val.head(tb, D, log)), M.Ran.log(Ck.Val.head(tb, D, log)), Unit{}), pw => efq_at(ds, ns, c, q, M.Ran.val(Ck.Val.head(tb, D, log)), cod, pw)))

# The label match
# ---------------
# written by scratchpad/checkproof2/gen7.py

# what the job of t against a codomain at the value v gives: t has the instance of the
# codomain's body at the term of v. A hypothesis: see Open, Job.mat
def Cod.At(ds: List<&2, Bk.Def>, ns: Sh.Names, tt: M.Table<T.Tm>, tb: M.Table<T.Tm>) -> Type:
  @p: Nat -> @c: Ck.Scope -> @cod: Ck.Cod -> @v: M.Val -> @t: T.Tm -> @lg: List<&2, Nat> -> S.Scope.Ok(ns, c) -> S.Tm.In(ns, c, 0n, t) -> S.Val.In(ns, c, v) -> S.Cod.Scoped(ns, Ck.Scope.size(c), cod) -> IH(ds, ns, tt, tb, p, Ck.Cod.job(cod, v, c, t)) -> S.Res.Gives(Ck.Check.go(p, tt, tb, Ck.Cod.job(cod, v, c, t), lg), Th.Typed<ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, t), Ev.Term.inst(S.Cod.body(ns, Ck.Scope.size(c), cod), V.Val.back(ns, Ck.Scope.size(c), v))>)

def mat_then(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tt: M.Table<T.Tm>, ~tb: M.Table<T.Tm>, ~ap: V.Names.Apart(ns), ~ca: Cod.At(ds, ns, tt, tb), +p: Nat, +c: Ck.Scope, +k: T.Label, +h: T.Tm, +m: T.Tm, +q: Bk.Quan, +ks: List<&2, T.Label>, +cod: Ck.Cod, +log: List<&2, Nat>, +e: {Bool.and(Ev.Quan.live(q), C.Labels.has(ks, k)) == True{} : Bool}, +ok: S.Scope.Ok(ns, c), clh: S.Tm.In(ns, c, 0n, h), clm: S.Tm.In(ns, c, 0n, m), +scod: S.Cod.Scoped(ns, Ck.Scope.size(c), cod), ih1: IH(ds, ns, tt, tb, p, Ck.Cod.job(cod, M.Val.Lab{k}, c, h)), ih2: IH(ds, ns, tt, tb, p, Ck.Job.all{c, m, q, M.Val.Enu{Ck.Labels.erase(ks, k)}, cod})) -> S.Job.Post(ds, ns, Ck.Job.mat{c, k, h, m, q, M.Val.Enu{ks}, cod}, Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Cod.job(cod, M.Val.Lab{k}, c, h), log), l1 => Ck.Check.go(p, tt, tb, Ck.Job.all{c, m, q, M.Val.Enu{Ck.Labels.erase(ks, k)}, cod}, l1))):
  Then(r => S.Job.Post(ds, ns, Ck.Job.mat{c, k, h, m, q, M.Val.Enu{ks}, cod}, r), Th.Typed<ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, h), Ev.Term.inst(S.Cod.body(ns, Ck.Scope.size(c), cod), V.Val.back(ns, Ck.Scope.size(c), M.Val.Lab{k}))>, Ck.Check.go(p, tt, tb, Ck.Cod.job(cod, M.Val.Lab{k}, c, h), log), ca(p, c, cod, M.Val.Lab{k}, h, log, ok, clh, (Unit{}, Unit{}), scod, ih1), l1 => Ck.Check.go(p, tt, tb, Ck.Job.all{c, m, q, M.Val.Enu{Ck.Labels.erase(ks, k)}, cod}, l1), Unit{}, Unit{}, lg10 => ph => (+lg1 = lg10; gives_map(Th.Typed<ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, m), S.Cod.type(ns, Ck.Scope.size(c), q, M.Val.Enu{Ck.Labels.erase(ks, k)}, cod)>, Sigma<S.Val.Went(M.Val.Enu{ks}), _ => Th.Typed<ds, S.Scope.ctx(ns, c), Bk.Term.Mat{Mn.Label.back(ns, k), Mn.Tm.back(ns, h), Mn.Tm.back(ns, m)}, S.Cod.type(ns, Ck.Scope.size(c), q, M.Val.Enu{ks}, cod)>>, Ck.Check.go(p, tt, tb, Ck.Job.all{c, m, q, M.Val.Enu{Ck.Labels.erase(ks, k)}, cod}, lg1), ih2(lg1, (ok, (clm, ((Unit{}, Unit{}), scod)))), pm => ({==}, Th.Typed.mat{q, Mn.Label.back(ns, k), Mn.Labels.back(ns, ks), Mn.Tm.back(ns, h), Mn.Tm.back(ns, m), S.Cod.body(ns, Ck.Scope.size(c), cod), K.and.l(Ev.Quan.live(q), C.Labels.has(ks, k), e), Ft.has_back(ns, ks, k, K.and.r(Ev.Quan.live(q), C.Labels.has(ks, k), e)), ph, Typed.to(ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, m), Bk.Term.All{q, Bk.Term.Enu{Mn.Labels.back(ns, Ck.Labels.erase(ks, k))}, S.Cod.body(ns, Ck.Scope.size(c), cod)}, Bk.Term.All{q, Bk.Term.Enu{Th.Names.erase(Mn.Labels.back(ns, ks), Mn.Label.back(ns, k))}, S.Cod.body(ns, Ck.Scope.size(c), cod)}, Equal.cong(List<&2, List<&2, Word(8n)>>, Bk.Term, x => Bk.Term.All{q, Bk.Term.Enu{x}, S.Cod.body(ns, Ck.Scope.size(c), cod)}, Mn.Labels.back(ns, Ck.Labels.erase(ks, k)), Th.Names.erase(Mn.Labels.back(ns, ks), Mn.Label.back(ns, k)), La.erase_back(ns, ap, ks, k)), pm), {==}, {==}}))))

def mat_if(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tt: M.Table<T.Tm>, ~tb: M.Table<T.Tm>, ~ap: V.Names.Apart(ns), ~ca: Cod.At(ds, ns, tt, tb), +p: Nat, +c: Ck.Scope, +k: T.Label, +h: T.Tm, +m: T.Tm, +q: Bk.Quan, +ks: List<&2, T.Label>, +cod: Ck.Cod, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.mat{c, k, h, m, q, M.Val.Enu{ks}, cod}), ih1: IH(ds, ns, tt, tb, p, Ck.Cod.job(cod, M.Val.Lab{k}, c, h)), ih2: IH(ds, ns, tt, tb, p, Ck.Job.all{c, m, q, M.Val.Enu{Ck.Labels.erase(ks, k)}, cod}), both: Bool, hb: {both == Bool.and(Ev.Quan.live(q), C.Labels.has(ks, k)) : Bool}) -> S.Job.Post(ds, ns, Ck.Job.mat{c, k, h, m, q, M.Val.Enu{ks}, cod}, Ck.Res.if(both, u => Ck.Res.then(Ck.Check.go(p, tt, tb, Ck.Cod.job(cod, M.Val.Lab{k}, c, h), log), l1 => Ck.Check.go(p, tt, tb, Ck.Job.all{c, m, q, M.Val.Enu{Ck.Labels.erase(ks, k)}, cod}, l1)))):
  match pre:
    case (ok, (clh, (clm, (sW, scod)))):
      match both:
        case True{}:
          mat_then(ds, ns, tt, tb, ap, ca, p, c, k, h, m, q, ks, cod, log, (%hb : {_ == True{} : Bool}; {==}), ok, clh, clm, scod, ih1, ih2)
        case False{}:
          Unit{}

# Th.Typed.mat: the arm at the codomain's instance at its label, the rest at the enum without it
def job_mat(~ds: List<&2, Bk.Def>, ~ns: Sh.Names, ~tt: M.Table<T.Tm>, ~tb: M.Table<T.Tm>, ~ap: V.Names.Apart(ns), ~ca: Cod.At(ds, ns, tt, tb), +p: Nat, +c: Ck.Scope, +k: T.Label, +h: T.Tm, +m: T.Tm, +q: Bk.Quan, +ks: List<&2, T.Label>, +cod: Ck.Cod, +log: List<&2, Nat>, pre: S.Job.Pre(ns, Ck.Job.mat{c, k, h, m, q, M.Val.Enu{ks}, cod}), ih1: IH(ds, ns, tt, tb, p, Ck.Cod.job(cod, M.Val.Lab{k}, c, h)), ih2: IH(ds, ns, tt, tb, p, Ck.Job.all{c, m, q, M.Val.Enu{Ck.Labels.erase(ks, k)}, cod})) -> S.Job.Post(ds, ns, Ck.Job.mat{c, k, h, m, q, M.Val.Enu{ks}, cod}, Ck.Check.go(1n+p, tt, tb, Ck.Job.mat{c, k, h, m, q, M.Val.Enu{ks}, cod}, log)):
  mat_if(ds, ns, tt, tb, ap, ca, p, c, k, h, m, q, ks, cod, log, pre, ih1, ih2, Bool.and(Ev.Quan.live(q), C.Labels.has(ks, k)), {==})

# Statements
# ----------
#
# Stated, not proven: no def here has one of these types. See Open.

# THE INDUCTION: each job keeps S.Job.Post, for any fuel
def Sound(ds: List<&2, Bk.Def>, ns: Sh.Names, tt: M.Table<T.Tm>, tb: M.Table<T.Tm>) -> Type:
  @n: Nat -> @job: Ck.Job -> IH(ds, ns, tt, tb, n, job)

# check_sound: when Ck.Check.go on Job.check{c, t, A} goes on, the term of t has the type that
# A is, in the context that the scope c stands for
def Check.Sound(ds: List<&2, Bk.Def>, ns: Sh.Names, tt: M.Table<T.Tm>, tb: M.Table<T.Tm>) -> Type:
  @n: Nat -> @c: Ck.Scope -> @t: T.Tm -> @A: M.Val -> @log: List<&2, Nat> -> S.Scope.Ok(ns, c) -> S.Tm.In(ns, c, 0n, t) -> S.Val.In(ns, c, A) -> S.Res.Gives(
    Ck.Check.go(n, tt, tb, Ck.Job.check{c, t, A}, log),
    Th.Typed<ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, t), V.Val.back(ns, Ck.Scope.size(c), A)>
  )

# infer_sound: when Ck.Check.go on Job.infer{c, t} gives the type A, A is well scoped and the
# term of t has the type that A is, in the context that the scope c stands for
def Infer.Sound(ds: List<&2, Bk.Def>, ns: Sh.Names, tt: M.Table<T.Tm>, tb: M.Table<T.Tm>) -> Type:
  @n: Nat -> @c: Ck.Scope -> @t: T.Tm -> @log: List<&2, Nat> -> S.Scope.Ok(ns, c) -> S.Tm.In(ns, c, 0n, t) -> S.Res.Types(
    Ck.Check.go(n, tt, tb, Ck.Job.infer{c, t}, log),
    A => Sigma<
      S.Val.In(ns, c, A),
      _ => Th.Typed<ds, S.Scope.ctx(ns, c), Mn.Tm.back(ns, t), V.Val.back(ns, Ck.Scope.size(c), A)>>
  )

# Open
# ----
#
# Sound is to prove by induction on the fuel, with one case for each constructor of the job,
# of its term and of its weak head, from the lemmas of the cases. Check.Sound and Infer.Sound
# are Sound at Job.check and at Job.infer. Its hypotheses, each used by the lemmas above:
# Types.Agree (tt), V.Table.Agrees (tb), V.Names.Apart, Sd.Bind1, Sd.Bind2, Ident, Fits.Sound,
# Suits.Sound, Heads and Cod.At. Proven in other files: Ident (./ident.bend), Sd.Bind1 and Sd.Bind2
# (./bind.bend). Fitting is in work (./fits.bend).
#
# The hypotheses that are to prove, and are not facts of another part:
# - Heads. Ck.Val.head is C.Val.peel, then a short way (Ck.Head.at: the body of a def that is
#   its own weak head, by Th.Par.delta, or its arm at a label, by Th.Par.hit and Th.Par.miss
#   with V.Names.Apart; none of the three rules asks anything of the quantity of the call,
#   which the short way does not read), or the machine's walk of the def (Mp.run_pars from
#   Mode.of_def), or M.Val.force (Mp.force_pars, Ss.force_scoped). Sd.peels is for 1000 steps
#   of fuel only: the short way's peel of 2 steps needs it for any fuel.
#
# Cases with no lemma yet, and the rule of each:
# - Cod.At, the hypothesis of job_mat: what Ck.Cod.job gives at a value v is the instance of
#   S.Cod.body at the term of v. To prove by induction on the codomain. At Ck.Cod.at it is
#   Mp.close_con (as at_eq). At Ck.Cod.pair it needs
#   inst(inst(shift(B, 1, 1), Tup{r, up(X), Var{0}}), Y) == inst(B, Tup{r, X, Y}), and at
#   Ck.Cod.snd the same for Th.Term.at_pair under one binder: two equations of the kernel's
#   substitution that ../../../Theory/proofs/meta_subst.bend does not have.
# - Job.all at a λ: Th.Typed.lam, with Cod.At at the new variable, one binder up (Sd.Bind1 at
#   Ck.Cod.at). At the quantity 2 the checker checks the weak head of the domain as a term, so
#   the rule is used at that weak head, and the body is typed in a context that has the domain
#   itself: this needs that a typing is kept when a type of the context is replaced by one
#   that it converts with (not proven for Th.Typed), and that the term that Q.Val.quote gives
#   means the term of the value (not proven for Q.Quote.go).
# - Job.all at another term (16 forms): the ∀ as a value (Ck.Cod.all) converts with S.Cod.type
#   by β steps (Th.Par.beta), with the equations of Cod.At.
# - check Rwt, Job.rwt: Th.Typed.rwt, with Sd.Bind2 for the motive and Fits.Sound.
# - check of a call on a variable (Ck.Check.pick), Job.pick: Th.Typed.app at the motive that
#   S.Tm.pick makes; needs the meaning of Q.Val.quote, and MS.pick_inst.
# - check Let, Job.let, Job.data: Th.Typed.lett. NOT COVERED BY THE STATEMENT: S.Scope.Ok asks
#   that each value of the scope is the variable of its level, and Ck.Scope.let breaks both
#   halves (a value that is a term, and a level that no variable has). A scope with a let is
#   to mean a context with no type at the let's level, and a substitution: the term of t in
#   the scope is the term of t with the let's value for its variable (so that Th.Typed.lett,
#   which types the instance of the body, is met with no substitution lemma for typing, and
#   a conversion that unfolds the variable stays a conversion). Two things block it. (1) A
#   derivation of the value's typing is needed once for each use of the variable, and a
#   derivation is not copied: the statement must give as many as the fuel allows. (2) The
#   value is typed outside the binders that come after the let, so its typing must be moved
#   under them: this needs that Th.Typed is stable under shift (not proven).
# - the theory's side of the three items above (../../../Theory/proofs/typed_*.bend: Th.Typed
#   under shift, under substitution, and under a context whose types convert) is not written.
# - the cases that refuse or stop: S.Job.Post asks nothing of them.
