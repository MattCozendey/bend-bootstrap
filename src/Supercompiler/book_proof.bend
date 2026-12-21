import Base
import ../Shared/shared.bend as Sd
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ../Incremental/impl.bend as Inc
import ../Incremental/proof.bend as IncP
import ./Rules/impl.bend as Rl
import ./Rules/proof.bend as RPr
import ./impl.bend as Opt
import ./proof.bend as OPr

# Whole-Book Supercompiler Soundness Proof
# ========================================
#
# Proves that optimizing EVERY def in ANY book ds (typed or untyped, stuck or
# looping) with Opt.book_safe(fuel, ds) preserves:
#   1. Eval.vals(ds', t, as_args) == Eval.vals(ds, t, as_args)
#   2. Eval.vals(ds, v, False) == True -> Eval.step(ds, v) == None{}
#   3. Every Eval.step in ds' equals >= 1 exact Eval.steps in ds
#   4. Every Program.result of ds' equals a Program.result of ds

# 0. Tiny equality & Bool helpers
# -------------------------------

def BP.bool_ty(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def BP.true_ne_false(h: {True{} == False{} : Bool}) -> Empty:
  %h : BP.bool_ty(_)
  Unit{}

def BP.false_ne_true(h: {False{} == True{} : Bool}) -> Empty:
  BP.true_ne_false(Equal.sym(Bool, False{}, True{}, h))

def BP.dup_eq(-A: Type, -a: A, -b: A, h: {a == b : A}, -R: Type) -> ({a == b : A} -> {a == b : A} -> R) -> R:
  %h : ({a == _ : A} -> {a == _ : A} -> R) -> R
  k => k({==}, {==})

# 1. De Bruijn identity: Term.subst(t, Nil{}, d) == t
# ---------------------------------------------------

def BP.add_zero(n: Nat) -> {Nat.add(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, BP.add_zero(p))

def BP.add_succ(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 1n+b), 1n+Nat.add(p, b), BP.add_succ(p, b))

def BP.lt_zero(n: Nat) -> {Nat.is_lt(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def BP.sub_add_cancel(i: Nat, d: Nat) ->
  {Nat.is_lt(i, d) == False{} : Bool} ->
  {Nat.add(Nat.sub(i, d), d) == i : Nat}:
  match i d:
    case i0 0n:
      _ => BP.add_zero(i0)
    case 0n 1n+q:
      h => Empty.absurd({Nat.add(0n, 1n+q) == 0n : Nat}, BP.true_ne_false(h))
    case 1n+(+p) 1n+(+q):
      h =>
        Equal.trans(Nat,
          Nat.add(Nat.sub(p, q), 1n+q),
          1n+Nat.add(Nat.sub(p, q), q),
          1n+p,
          BP.add_succ(Nat.sub(p, q), q),
          Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.sub(p, q), q), p, BP.sub_add_cancel(p, q)(h)))

def BP.lift_nil.if(lt: Bool, +i: Nat, +d: Nat) ->
  {Nat.is_lt(i, 1n+d) == lt : Bool} ->
  {El.Term.lift.at(lt, i, El.Term.shift(Bk.Term.Var{Nat.sub(i, 1n+d)}, 1n+d, 0n)) == Bk.Term.Var{i} : Bk.Term}:
  match lt:
    case True{}:
      _ => {==}
    case False{}:
      h =>
        %Equal.sym(Bool, Nat.is_lt(Nat.sub(i, 1n+d), 0n), False{}, BP.lt_zero(Nat.sub(i, 1n+d))) :
          {Bk.Term.Var{El.Term.shift.at(_, Nat.sub(i, 1n+d), 1n+d)} == Bk.Term.Var{i} : Bk.Term}
        Equal.cong(Nat, Bk.Term, x => Bk.Term.Var{x}, Nat.add(Nat.sub(i, 1n+d), 1n+d), i,
          BP.sub_add_cancel(i, 1n+d)(h))

def BP.lift_nil(d: Nat, +i: Nat) -> {El.Term.lift([], d, i) == Bk.Term.Var{i} : Bk.Term}:
  match d:
    case 0n:
      {==}
    case 1n+(+p):
      BP.lift_nil.if(Nat.is_lt(i, 1n+p), i, p)({==})

def BP.subst_nil(t: Bk.Term, +d: Nat) -> {El.Term.subst(t, [], d) == t : Bk.Term}:
  match t:
    case Bk.Term.Var{i}:
      BP.lift_nil(d, i)
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+x, +T}:
      %Equal.sym(Bk.Term, El.Term.subst(x, [], d), x, BP.subst_nil(x, d)) :
        {Bk.Term.Ann{_, El.Term.subst(T, [], d)} == Bk.Term.Ann{x, T} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(T, [], d), T, BP.subst_nil(T, d)) :
        {Bk.Term.Ann{x, _} == Bk.Term.Ann{x, T} : Bk.Term}
      {==}
    case Bk.Term.Let{+q, +v, +f}:
      %Equal.sym(Bk.Term, El.Term.subst(v, [], d), v, BP.subst_nil(v, d)) :
        {Bk.Term.Let{q, _, El.Term.subst(f, [], 1n+d)} == Bk.Term.Let{q, v, f} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(f, [], 1n+d), f, BP.subst_nil(f, 1n+d)) :
        {Bk.Term.Let{q, v, _} == Bk.Term.Let{q, v, f} : Bk.Term}
      {==}
    case Bk.Term.Typ{+q}:
      Equal.cong(Bk.Term, Bk.Term, u => Bk.Term.Typ{u}, El.Term.subst(q, [], d), q, BP.subst_nil(q, d))
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(Bk.Term, El.Term.subst(a, [], d), a, BP.subst_nil(a, d)) :
        {Bk.Term.Min{_, El.Term.subst(b, [], d)} == Bk.Term.Min{a, b} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(b, [], d), b, BP.subst_nil(b, d)) :
        {Bk.Term.Min{a, _} == Bk.Term.Min{a, b} : Bk.Term}
      {==}
    case Bk.Term.All{+q, +A, +B}:
      %Equal.sym(Bk.Term, El.Term.subst(A, [], d), A, BP.subst_nil(A, d)) :
        {Bk.Term.All{q, _, El.Term.subst(B, [], 1n+d)} == Bk.Term.All{q, A, B} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(B, [], 1n+d), B, BP.subst_nil(B, 1n+d)) :
        {Bk.Term.All{q, A, _} == Bk.Term.All{q, A, B} : Bk.Term}
      {==}
    case Bk.Term.Lam{+q, +f}:
      Equal.cong(Bk.Term, Bk.Term, u => Bk.Term.Lam{q, u}, El.Term.subst(f, [], 1n+d), f, BP.subst_nil(f, 1n+d))
    case Bk.Term.App{+q, +f, +x}:
      %Equal.sym(Bk.Term, El.Term.subst(f, [], d), f, BP.subst_nil(f, d)) :
        {Bk.Term.App{q, _, El.Term.subst(x, [], d)} == Bk.Term.App{q, f, x} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(x, [], d), x, BP.subst_nil(x, d)) :
        {Bk.Term.App{q, f, _} == Bk.Term.App{q, f, x} : Bk.Term}
      {==}
    case Bk.Term.Sig{+q, +A, +B}:
      %Equal.sym(Bk.Term, El.Term.subst(A, [], d), A, BP.subst_nil(A, d)) :
        {Bk.Term.Sig{q, _, El.Term.subst(B, [], 1n+d)} == Bk.Term.Sig{q, A, B} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(B, [], 1n+d), B, BP.subst_nil(B, 1n+d)) :
        {Bk.Term.Sig{q, A, _} == Bk.Term.Sig{q, A, B} : Bk.Term}
      {==}
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(Bk.Term, El.Term.subst(a, [], d), a, BP.subst_nil(a, d)) :
        {Bk.Term.Tup{q, _, El.Term.subst(b, [], d)} == Bk.Term.Tup{q, a, b} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(b, [], d), b, BP.subst_nil(b, d)) :
        {Bk.Term.Tup{q, a, _} == Bk.Term.Tup{q, a, b} : Bk.Term}
      {==}
    case Bk.Term.Prj{+h}:
      Equal.cong(Bk.Term, Bk.Term, u => Bk.Term.Prj{u}, El.Term.subst(h, [], d), h, BP.subst_nil(h, d))
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{+k, +h, +m}:
      %Equal.sym(Bk.Term, El.Term.subst(h, [], d), h, BP.subst_nil(h, d)) :
        {Bk.Term.Mat{k, _, El.Term.subst(m, [], d)} == Bk.Term.Mat{k, h, m} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(m, [], d), m, BP.subst_nil(m, d)) :
        {Bk.Term.Mat{k, h, _} == Bk.Term.Mat{k, h, m} : Bk.Term}
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +T}:
      %Equal.sym(Bk.Term, El.Term.subst(a, [], d), a, BP.subst_nil(a, d)) :
        {Bk.Term.Eql{_, El.Term.subst(b, [], d), El.Term.subst(T, [], d)} == Bk.Term.Eql{a, b, T} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(b, [], d), b, BP.subst_nil(b, d)) :
        {Bk.Term.Eql{a, _, El.Term.subst(T, [], d)} == Bk.Term.Eql{a, b, T} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(T, [], d), T, BP.subst_nil(T, d)) :
        {Bk.Term.Eql{a, b, _} == Bk.Term.Eql{a, b, T} : Bk.Term}
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+e, +P, +f}:
      %Equal.sym(Bk.Term, El.Term.subst(e, [], d), e, BP.subst_nil(e, d)) :
        {Bk.Term.Rwt{_, El.Term.subst(P, [], 2n+d), El.Term.subst(f, [], d)} == Bk.Term.Rwt{e, P, f} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(P, [], 2n+d), P, BP.subst_nil(P, 2n+d)) :
        {Bk.Term.Rwt{e, _, El.Term.subst(f, [], d)} == Bk.Term.Rwt{e, P, f} : Bk.Term}
      %Equal.sym(Bk.Term, El.Term.subst(f, [], d), f, BP.subst_nil(f, d)) :
        {Bk.Term.Rwt{e, P, _} == Bk.Term.Rwt{e, P, f} : Bk.Term}
      {==}

# 2. Spine & Context Evaluation Lifting
# -------------------------------------

def BP.run_none(m: Nat, +ds: List<&2, Bk.Def>, -f2: Bk.Term, h: {El.Eval.run(m, ds, None{}) == Some{f2} : Maybe<Bk.Term>}) ->
  {None{} == Some{f2} : Maybe<Bk.Term>}:
  match m:
    case 0n:
      h
    case 1n+_:
      h

def BP.some1_inj(-A: Data, +x: A, +y: A, h: {Some{x} == Some{y} : Maybe<A>}) -> {x == y : A}:
  Equal.cong(Maybe<A>, A, m => Maybe.default(&1, A, m, x), Some{x}, Some{y}, h)

def BP.step_app_f(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +f2: Bk.Term, +x: Bk.Term,
  hf: {El.Eval.step(ds, f) == Some{f2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{Bk.Term.App{q, f2, x}} : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), Some{f2}, hf) :
    {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x))
      == Some{Bk.Term.App{q, f2, x}} : Maybe<Bk.Term>}
  {==}

def BP.step_spine(xs: List<&2, El.Arg>, +ds: List<&2, Bk.Def>, +f: Bk.Term, +f2: Bk.Term,
  hf: {El.Eval.step(ds, f) == Some{f2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, El.Term.spine(xs, f)) == Some{El.Term.spine(xs, f2)} : Maybe<Bk.Term>}:
  match xs:
    case Nil{}:
      hf
    case Con{El.Arg{+q, +x}, rest}:
      BP.step_spine(rest, ds, Bk.Term.App{q, f, x}, Bk.Term.App{q, f2, x}, BP.step_app_f(ds, q, f, f2, x, hf))

# First-order evaluation context (Data) for lifting Eval.steps across all 8 contexts
type BP.Ctx is Data:
  BP.Ctx.spine{xs: List<&2, El.Arg>}
  BP.Ctx.app_x{q: Bk.Quan, f: Bk.Term}
  BP.Ctx.let_v{q: Bk.Quan, f: Bk.Term}
  BP.Ctx.tup_a{q: Bk.Quan, b: Bk.Term}
  BP.Ctx.tup_b{q: Bk.Quan, a: Bk.Term}
  BP.Ctx.rwt_e{P: Bk.Term, f: Bk.Term}
  BP.Ctx.min_a{b: Bk.Term}
  BP.Ctx.min_b{a: Bk.Term}

def BP.ctx_plug(c: BP.Ctx, u: Bk.Term) -> Bk.Term:
  match c:
    case BP.Ctx.spine{xs}: El.Term.spine(xs, u)
    case BP.Ctx.app_x{q, f}: Bk.Term.App{q, f, u}
    case BP.Ctx.let_v{q, f}: Bk.Term.Let{q, u, f}
    case BP.Ctx.tup_a{q, b}: Bk.Term.Tup{q, u, b}
    case BP.Ctx.tup_b{q, a}: Bk.Term.Tup{q, a, u}
    case BP.Ctx.rwt_e{P, f}: Bk.Term.Rwt{u, P, f}
    case BP.Ctx.min_a{b}: Bk.Term.Min{u, b}
    case BP.Ctx.min_b{a}: Bk.Term.Min{a, u}

def BP.ctx_ok(+ds: List<&2, Bk.Def>, c: BP.Ctx) -> Type:
  match c:
    case BP.Ctx.spine{_}: Unit
    case BP.Ctx.app_x{q, f}:
      Sigma<{El.Eval.step(ds, f) == None{} : Maybe<Bk.Term>},
        _ => Sigma<{El.Eval.vals(ds, f, False{}) == True{} : Bool},
          _ => {El.Quan.live(q) == True{} : Bool}>>
    case BP.Ctx.let_v{q, _}:
      {El.Quan.live(q) == True{} : Bool}
    case BP.Ctx.tup_a{q, _}:
      {El.Quan.live(q) == True{} : Bool}
    case BP.Ctx.tup_b{q, a}:
      Either<{El.Quan.live(q) == False{} : Bool},
        Sigma<{El.Eval.step(ds, a) == None{} : Maybe<Bk.Term>},
          _ => {El.Eval.vals(ds, a, False{}) == True{} : Bool}>>
    case BP.Ctx.rwt_e{_, _}: Unit
    case BP.Ctx.min_a{_}: Unit
    case BP.Ctx.min_b{a}:
      Sigma<{El.Eval.step(ds, a) == None{} : Maybe<Bk.Term>},
        _ => {El.Eval.vals(ds, a, False{}) == True{} : Bool}>

def BP.step_ctx(+ds: List<&2, Bk.Def>, c: BP.Ctx, ok: BP.ctx_ok(ds, c), +u: Bk.Term, +u2: Bk.Term,
  hu: {El.Eval.step(ds, u) == Some{u2} : Maybe<Bk.Term>}) ->
  {El.Eval.step(ds, BP.ctx_plug(c, u)) == Some{BP.ctx_plug(c, u2)} : Maybe<Bk.Term>}:
  match c ok:
    case BP.Ctx.spine{xs} _:
      BP.step_spine(xs, ds, u, u2, hu)
    case BP.Ctx.app_x{+q, +f} Tuple{hsf, Tuple{hvf, hlq}}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, hsf) :
        {El.Eval.step.app(q, f, u, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.redex(ds, q, f, u)) == Some{Bk.Term.App{q, f, u2}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, hvf) :
        {El.Eval.step.app(q, f, u, None{}, _, El.Quan.live(q), El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.redex(ds, q, f, u)) == Some{Bk.Term.App{q, f, u2}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Quan.live(q), True{}, hlq) :
        {El.Eval.step.app(q, f, u, None{}, True{}, _, El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.redex(ds, q, f, u)) == Some{Bk.Term.App{q, f, u2}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u2}, hu) :
        {El.Eval.step.app(q, f, u, None{}, True{}, True{}, _, El.Eval.vals(ds, u, False{}), El.Eval.redex(ds, q, f, u)) == Some{Bk.Term.App{q, f, u2}} : Maybe<Bk.Term>}
      {==}
    case BP.Ctx.let_v{+q, +f} hlq:
      %Equal.sym(Bool, El.Quan.live(q), True{}, hlq) :
        {El.Eval.step.let(q, u, f, _, El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Quan.fits(q, u)) == Some{Bk.Term.Let{q, u2, f}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u2}, hu) :
        {El.Eval.step.let(q, u, f, True{}, _, El.Eval.vals(ds, u, False{}), El.Quan.fits(q, u)) == Some{Bk.Term.Let{q, u2, f}} : Maybe<Bk.Term>}
      {==}
    case BP.Ctx.tup_a{+q, +b} hlq:
      %Equal.sym(Bool, El.Quan.live(q), True{}, hlq) :
        {El.Eval.step.tup(q, u, b, _, El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, u2, b}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u2}, hu) :
        {El.Eval.step.tup(q, u, b, True{}, _, El.Eval.vals(ds, u, False{}), El.Eval.step(ds, b)) == Some{Bk.Term.Tup{q, u2, b}} : Maybe<Bk.Term>}
      {==}
    case BP.Ctx.tup_b{Bk.Quan.Q0{}, +a} _:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u2}, hu) :
        {El.Eval.step.tup_b(Bk.Quan.Q0{}, a, _) == Some{Bk.Term.Tup{Bk.Quan.Q0{}, a, u2}} : Maybe<Bk.Term>}
      {==}
    case BP.Ctx.tup_b{Bk.Quan.Q1{}, +a} Inl{hdead}:
      Empty.absurd({El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q1{}, a, u}) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, u2}} : Maybe<Bk.Term>}, BP.true_ne_false(hdead))
    case BP.Ctx.tup_b{Bk.Quan.Q1{}, +a} Inr{Tuple{hsa, hva}}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hsa) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, u, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, u)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, u2}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, hva) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, u, True{}, None{}, _, El.Eval.step(ds, u)) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, u2}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u2}, hu) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, u, True{}, None{}, True{}, _) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, a, u2}} : Maybe<Bk.Term>}
      {==}
    case BP.Ctx.tup_b{Bk.Quan.Q2{}, +a} Inl{hdead}:
      Empty.absurd({El.Eval.step(ds, Bk.Term.Tup{Bk.Quan.Q2{}, a, u}) == Some{Bk.Term.Tup{Bk.Quan.Q2{}, a, u2}} : Maybe<Bk.Term>}, BP.true_ne_false(hdead))
    case BP.Ctx.tup_b{Bk.Quan.Q2{}, +a} Inr{Tuple{hsa, hva}}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hsa) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, u, True{}, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, u)) == Some{Bk.Term.Tup{Bk.Quan.Q2{}, a, u2}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, hva) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, u, True{}, None{}, _, El.Eval.step(ds, u)) == Some{Bk.Term.Tup{Bk.Quan.Q2{}, a, u2}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u2}, hu) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, u, True{}, None{}, True{}, _) == Some{Bk.Term.Tup{Bk.Quan.Q2{}, a, u2}} : Maybe<Bk.Term>}
      {==}
    case BP.Ctx.rwt_e{+P, +f} _:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u2}, hu) :
        {El.Eval.step.rwt(u, P, f, _, El.Eval.vals(ds, u, False{})) == Some{Bk.Term.Rwt{u2, P, f}} : Maybe<Bk.Term>}
      {==}
    case BP.Ctx.min_a{+b} _:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u2}, hu) :
        {El.Eval.step.min(u, b, _, El.Eval.vals(ds, u, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(u, b)) == Some{Bk.Term.Min{u2, b}} : Maybe<Bk.Term>}
      {==}
    case BP.Ctx.min_b{+a} Tuple{hsa, hva}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hsa) :
        {El.Eval.step.min(a, u, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.meet(a, u)) == Some{Bk.Term.Min{a, u2}} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, hva) :
        {El.Eval.step.min(a, u, None{}, _, El.Eval.step(ds, u), El.Eval.vals(ds, u, False{}), El.Eval.meet(a, u)) == Some{Bk.Term.Min{a, u2}} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, u), Some{u2}, hu) :
        {El.Eval.step.min(a, u, None{}, True{}, _, El.Eval.vals(ds, u, False{}), El.Eval.meet(a, u)) == Some{Bk.Term.Min{a, u2}} : Maybe<Bk.Term>}
      {==}

def BP.dup_ctx_ok(+ds: List<&2, Bk.Def>, c: BP.Ctx, ok: BP.ctx_ok(ds, c), -R: Type) ->
  (BP.ctx_ok(ds, c) -> BP.ctx_ok(ds, c) -> R) -> R:
  match c ok:
    case BP.Ctx.spine{_} _: k => k(Unit{}, Unit{})
    case BP.Ctx.app_x{+q, +f} Tuple{hsf, Tuple{hvf, hlq}}:
      k =>
        BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, hsf, R)(
          hsf1 => hsf2 =>
            BP.dup_eq(Bool, El.Eval.vals(ds, f, False{}), True{}, hvf, R)(
              hvf1 => hvf2 =>
                BP.dup_eq(Bool, El.Quan.live(q), True{}, hlq, R)(
                  hlq1 => hlq2 => k(Tuple{hsf1, Tuple{hvf1, hlq1}}, Tuple{hsf2, Tuple{hvf2, hlq2}}))))
    case BP.Ctx.let_v{+q, _} hlq:
      k => BP.dup_eq(Bool, El.Quan.live(q), True{}, hlq, R)(h1 => h2 => k(h1, h2))
    case BP.Ctx.tup_a{+q, _} hlq:
      k => BP.dup_eq(Bool, El.Quan.live(q), True{}, hlq, R)(h1 => h2 => k(h1, h2))
    case BP.Ctx.tup_b{+q, +a} Inl{hd}:
      k => BP.dup_eq(Bool, El.Quan.live(q), False{}, hd, R)(h1 => h2 => k(Inl{h1}, Inl{h2}))
    case BP.Ctx.tup_b{+q, +a} Inr{Tuple{hsa, hva}}:
      k =>
        BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hsa, R)(
          hsa1 => hsa2 =>
            BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{}, hva, R)(
              hva1 => hva2 => k(Inr{Tuple{hsa1, hva1}}, Inr{Tuple{hsa2, hva2}})))
    case BP.Ctx.rwt_e{_, _} _: k => k(Unit{}, Unit{})
    case BP.Ctx.min_a{_} _: k => k(Unit{}, Unit{})
    case BP.Ctx.min_b{+a} Tuple{hsa, hva}:
      k =>
        BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hsa, R)(
          hsa1 => hsa2 =>
            BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{}, hva, R)(
              hva1 => hva2 => k(Tuple{hsa1, hva1}, Tuple{hsa2, hva2})))

def BP.steps_ctx.next(
  +m: Nat, +ds: List<&2, Bk.Def>, +c: BP.Ctx, ok: BP.ctx_ok(ds, c),
  +f: Bk.Term, +f2: Bk.Term,
  sf: Maybe<Bk.Term>, hsf: {El.Eval.step(ds, f) == sf : Maybe<Bk.Term>},
  ih: @+f1: Bk.Term -> BP.ctx_ok(ds, c) -> {El.Eval.steps(m, ds, f1) == Some{f2} : Maybe<Bk.Term>} ->
    {El.Eval.steps(m, ds, BP.ctx_plug(c, f1)) == Some{BP.ctx_plug(c, f2)} : Maybe<Bk.Term>}
) ->
  {El.Eval.run(m, ds, El.Eval.step(ds, f)) == Some{f2} : Maybe<Bk.Term>} ->
  {El.Eval.run(m, ds, El.Eval.step(ds, BP.ctx_plug(c, f))) == Some{BP.ctx_plug(c, f2)} : Maybe<Bk.Term>}:
  match sf:
    case None{}:
      h =>
        Empty.absurd({El.Eval.run(m, ds, El.Eval.step(ds, BP.ctx_plug(c, f))) == Some{BP.ctx_plug(c, f2)} : Maybe<Bk.Term>},
          (%BP.run_none(m, ds, f2,
            Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), El.Eval.run(m, ds, El.Eval.step(ds, f)), Some{f2},
              Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), None{}, El.Eval.step(ds, f),
                Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, hsf)), h)) : OPr.SP.is_none_1(_); Unit{}))
    case Some{+f1}:
      h =>
        BP.dup_ctx_ok(ds, c, ok,
          {El.Eval.run(m, ds, El.Eval.step(ds, BP.ctx_plug(c, f))) == Some{BP.ctx_plug(c, f2)} : Maybe<Bk.Term>})(
          ok1 => ok2 =>
            BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(ds, f), Some{f1}, hsf,
              {El.Eval.run(m, ds, El.Eval.step(ds, BP.ctx_plug(c, f))) == Some{BP.ctx_plug(c, f2)} : Maybe<Bk.Term>})(
              hsf1 => hsf2 =>
                %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, BP.ctx_plug(c, f)), Some{BP.ctx_plug(c, f1)},
                  BP.step_ctx(ds, c, ok1, f, f1, hsf1)) :
                  {El.Eval.run(m, ds, _) == Some{BP.ctx_plug(c, f2)} : Maybe<Bk.Term>}
                ih(f1, ok2, Equal.trans(Maybe<Bk.Term>, El.Eval.run(m, ds, Some{f1}), El.Eval.run(m, ds, El.Eval.step(ds, f)), Some{f2},
                  Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, ds, r), Some{f1}, El.Eval.step(ds, f),
                    Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), Some{f1}, hsf2)), h))))

def BP.steps_ctx(
  k: Nat, +ds: List<&2, Bk.Def>, +c: BP.Ctx, ok: BP.ctx_ok(ds, c),
  +f: Bk.Term, +f2: Bk.Term
) ->
  {El.Eval.steps(k, ds, f) == Some{f2} : Maybe<Bk.Term>} ->
  {El.Eval.steps(k, ds, BP.ctx_plug(c, f)) == Some{BP.ctx_plug(c, f2)} : Maybe<Bk.Term>}:
  match k:
    case 0n:
      h =>
        +eq = BP.some1_inj(Bk.Term, f, f2, h)
        Equal.cong(Bk.Term, Maybe<Bk.Term>, u => Some{BP.ctx_plug(c, u)}, f, f2, eq)
    case 1n+(+m):
      BP.steps_ctx.next(m, ds, c, ok, f, f2, El.Eval.step(ds, f), {==},
        +f1 => ok2 => h1 => BP.steps_ctx(m, ds, c, ok2, f1, f2)(h1))

# 3. Plain-leaf Eval.walk & Eval.vals invariance
# ----------------------------------------------

def BP.not_true_false(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool}, BP.false_ne_true(h))

def BP.walk_leaf_eq(+t: Bk.Term, xs: List<&2, El.Arg>) ->
  {Some{Some{El.Term.spine(xs, El.Term.subst(t, [], 0n))}} == Some{Some{El.Term.spine(xs, t)}} : Maybe<Maybe<Bk.Term>>}:
  match xs:
    case Nil{}:
      Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, u => Some{Some{u}}, El.Term.subst(t, [], 0n), t, BP.subst_nil(t, 0n))
    case Con{a, r}:
      Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, u => Some{Some{El.Term.spine(Con{a, r}, u)}}, El.Term.subst(t, [], 0n), t, BP.subst_nil(t, 0n))

def BP.walk_app_x(+q: Bk.Quan, +f: Bk.Term, x: Bk.Term, +xs: List<&2, El.Arg>) ->
  {Bool.not(El.Term.takes(El.Term.head(f))) == True{} : Bool} ->
  {El.Eval.walk(Bk.Term.App{q, f, x}, [], xs) == Some{Some{El.Term.spine(xs, Bk.Term.App{q, f, x})}} : Maybe<Maybe<Bk.Term>>}:
  match x:
    case Bk.Term.Var{+i}:
      h =>
        +hf = BP.not_true_false(El.Term.takes(El.Term.head(f)), h)
        %Equal.sym(Bool, El.Term.takes(El.Term.head(f)), False{}, hf) :
          {El.Eval.walk.app(_, El.Eval.walk(f, [], Con{El.Arg{q, El.Env.sub([], i)}, xs}),
            El.Term.spine(xs, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i}}, [], 0n)))
            == Some{Some{El.Term.spine(xs, Bk.Term.App{q, f, Bk.Term.Var{i}})}} : Maybe<Maybe<Bk.Term>>}
        BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Var{i}}, xs)
    case Bk.Term.Ref{k}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Ref{k}}, xs)
    case Bk.Term.Ann{a, T}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Ann{a, T}}, xs)
    case Bk.Term.Let{ql, v, g}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Let{ql, v, g}}, xs)
    case Bk.Term.Typ{qt}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Typ{qt}}, xs)
    case Bk.Term.Min{a, b}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Min{a, b}}, xs)
    case Bk.Term.All{qa, A, B}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.All{qa, A, B}}, xs)
    case Bk.Term.Lam{ql, g}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Lam{ql, g}}, xs)
    case Bk.Term.App{qa, g, y}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.App{qa, g, y}}, xs)
    case Bk.Term.Sig{qs, A, B}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Sig{qs, A, B}}, xs)
    case Bk.Term.Tup{qt, a, b}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Tup{qt, a, b}}, xs)
    case Bk.Term.Prj{g}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Prj{g}}, xs)
    case Bk.Term.Enu{ks}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Enu{ks}}, xs)
    case Bk.Term.Lab{k}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Lab{k}}, xs)
    case Bk.Term.Mat{k, g, m}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Mat{k, g, m}}, xs)
    case Bk.Term.Efq{}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Efq{}}, xs)
    case Bk.Term.Eql{a, b, T}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Eql{a, b, T}}, xs)
    case Bk.Term.Rfl{}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Rfl{}}, xs)
    case Bk.Term.Rwt{e, P, g}: _ => BP.walk_leaf_eq(Bk.Term.App{q, f, Bk.Term.Rwt{e, P, g}}, xs)

def BP.walk_plain_leaf(v: Bk.Term, +xs: List<&2, El.Arg>) ->
  {Opt.Opt.is_plain_leaf(v) == True{} : Bool} ->
  {El.Eval.walk(v, [], xs) == Some{Some{El.Term.spine(xs, v)}} : Maybe<Maybe<Bk.Term>>}:
  match v:
    case Bk.Term.Lam{p, f}:
      h => Empty.absurd({El.Eval.walk(Bk.Term.Lam{p, f}, [], xs) == Some{Some{El.Term.spine(xs, Bk.Term.Lam{p, f})}} : Maybe<Maybe<Bk.Term>>},
        BP.false_ne_true(h))
    case Bk.Term.Prj{g}:
      h => Empty.absurd({El.Eval.walk(Bk.Term.Prj{g}, [], xs) == Some{Some{El.Term.spine(xs, Bk.Term.Prj{g})}} : Maybe<Maybe<Bk.Term>>},
        BP.false_ne_true(h))
    case Bk.Term.Mat{k, g, m}:
      h => Empty.absurd({El.Eval.walk(Bk.Term.Mat{k, g, m}, [], xs) == Some{Some{El.Term.spine(xs, Bk.Term.Mat{k, g, m})}} : Maybe<Maybe<Bk.Term>>},
        BP.false_ne_true(h))
    case Bk.Term.Efq{}:
      h => Empty.absurd({El.Eval.walk(Bk.Term.Efq{}, [], xs) == Some{Some{El.Term.spine(xs, Bk.Term.Efq{})}} : Maybe<Maybe<Bk.Term>>},
        BP.false_ne_true(h))
    case Bk.Term.App{q, f, x}:
      BP.walk_app_x(q, f, x, xs)
    case Bk.Term.Var{i}: _ => BP.walk_leaf_eq(Bk.Term.Var{i}, xs)
    case Bk.Term.Ref{k}: _ => BP.walk_leaf_eq(Bk.Term.Ref{k}, xs)
    case Bk.Term.Ann{a, T}: _ => BP.walk_leaf_eq(Bk.Term.Ann{a, T}, xs)
    case Bk.Term.Let{q, val, f}: _ => BP.walk_leaf_eq(Bk.Term.Let{q, val, f}, xs)
    case Bk.Term.Typ{q}: _ => BP.walk_leaf_eq(Bk.Term.Typ{q}, xs)
    case Bk.Term.Min{a, b}: _ => BP.walk_leaf_eq(Bk.Term.Min{a, b}, xs)
    case Bk.Term.All{q, A, B}: _ => BP.walk_leaf_eq(Bk.Term.All{q, A, B}, xs)
    case Bk.Term.Sig{q, A, B}: _ => BP.walk_leaf_eq(Bk.Term.Sig{q, A, B}, xs)
    case Bk.Term.Tup{q, a, b}: _ => BP.walk_leaf_eq(Bk.Term.Tup{q, a, b}, xs)
    case Bk.Term.Enu{ks}: _ => BP.walk_leaf_eq(Bk.Term.Enu{ks}, xs)
    case Bk.Term.Lab{k}: _ => BP.walk_leaf_eq(Bk.Term.Lab{k}, xs)
    case Bk.Term.Eql{a, b, T}: _ => BP.walk_leaf_eq(Bk.Term.Eql{a, b, T}, xs)
    case Bk.Term.Rfl{}: _ => BP.walk_leaf_eq(Bk.Term.Rfl{}, xs)
    case Bk.Term.Rwt{e, P, f}: _ => BP.walk_leaf_eq(Bk.Term.Rwt{e, P, f}, xs)

def BP.leaf_plain_pres.if(ok: Bool, +cand: Bk.Term, +v: Bk.Term,
  hv: {Opt.Opt.is_plain_leaf(v) == True{} : Bool},
  hok: {Opt.Opt.is_plain_leaf(cand) == ok : Bool}) ->
  {Opt.Opt.is_plain_leaf(Opt.Opt.pick_smaller(ok, v, cand)) == True{} : Bool}:
  match ok:
    case True{}:
      hok
    case False{}:
      hv

def BP.leaf_plain_pres(+fuel: U32, +v: Bk.Term, hv: {Opt.Opt.is_plain_leaf(v) == True{} : Bool}) ->
  {Opt.Opt.is_plain_leaf(Opt.Opt.reduce_leaf(fuel, v)) == True{} : Bool}:
  BP.dup_eq(Bool, Opt.Opt.is_plain_leaf(v), True{}, hv,
    {Opt.Opt.is_plain_leaf(Opt.Opt.reduce_leaf(fuel, v)) == True{} : Bool})(
    hv1 => hv2 =>
      %Equal.sym(Bool, Opt.Opt.is_plain_leaf(v), True{}, hv1) :
        {Opt.Opt.is_plain_leaf(Opt.Opt.reduce_leaf.if(_, fuel, v)) == True{} : Bool}
      +cand = Opt.Opt.reduce_guarded(fuel, v)
      BP.leaf_plain_pres.if(Opt.Opt.is_plain_leaf(cand), cand, v, hv2, {==}))

def BP.map_def_opt(fuel: U32, m: Maybe<Bk.Def>) -> Maybe<Bk.Def>:
  match m:
    case None{}:
      None{}
    case Some{d}:
      Some{Opt.Opt.def_safe(fuel, d)}

def BP.book_get_opt.if(hit: Bool, +fuel: U32, +d: Bk.Def, +rest: List<&2, Bk.Def>, +k: List<&2, Word(8n)>,
  ih: {El.Book.get(Opt.Opt.book_safe(fuel, rest), k) == BP.map_def_opt(fuel, El.Book.get(rest, k)) : Maybe<Bk.Def>}) ->
  {El.Book.get.if(hit, Opt.Opt.def_safe(fuel, d), El.Book.get(Opt.Opt.book_safe(fuel, rest), k))
    == BP.map_def_opt(fuel, El.Book.get.if(hit, d, El.Book.get(rest, k))) : Maybe<Bk.Def>}:
  match hit:
    case True{}:
      {==}
    case False{}:
      ih

def BP.book_get_opt(+fuel: U32, ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) ->
  {El.Book.get(Opt.Opt.book_safe(fuel, ds), k) == BP.map_def_opt(fuel, El.Book.get(ds, k)) : Maybe<Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      BP.book_get_opt.if(Sd.Name.is_eq(n, k), fuel, Bk.Def{n, T, v, o}, rest, k, BP.book_get_opt(fuel, rest, k))

def BP.waits_opt.plain(plain: Bool, +fuel: U32, +v: Bk.Term, +xs: List<&2, El.Arg>,
  hp: {Opt.Opt.is_plain_leaf(v) == plain : Bool}) ->
  {El.Eval.waits(El.Eval.walk(Opt.Opt.reduce_leaf(fuel, v), [], xs)) == El.Eval.waits(El.Eval.walk(v, [], xs)) : Bool}:
  match plain:
    case False{}:
      %Equal.sym(Bool, Opt.Opt.is_plain_leaf(v), False{}, hp) :
        {El.Eval.waits(El.Eval.walk(Opt.Opt.reduce_leaf.if(_, fuel, v), [], xs)) == El.Eval.waits(El.Eval.walk(v, [], xs)) : Bool}
      {==}
    case True{}:
      BP.dup_eq(Bool, Opt.Opt.is_plain_leaf(v), True{}, hp,
        {El.Eval.waits(El.Eval.walk(Opt.Opt.reduce_leaf(fuel, v), [], xs)) == El.Eval.waits(El.Eval.walk(v, [], xs)) : Bool})(
        hp1 => hp2 =>
          +v2 = Opt.Opt.reduce_leaf(fuel, v)
          +h1 = BP.walk_plain_leaf(v, xs)(hp1)
          +h2 = BP.walk_plain_leaf(v2, xs)(BP.leaf_plain_pres(fuel, v, hp2))
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(v2, [], xs), Some{Some{El.Term.spine(xs, v2)}}, h2) :
            {El.Eval.waits(_) == El.Eval.waits(El.Eval.walk(v, [], xs)) : Bool}
          %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(v, [], xs), Some{Some{El.Term.spine(xs, v)}}, h1) :
            {False{} == El.Eval.waits(_) : Bool}
          {==})

def BP.waits_opt.def(+fuel: U32, m: Maybe<Bk.Def>, +xs: List<&2, El.Arg>) ->
  {El.Eval.waits(El.Eval.callWalk.def(BP.map_def_opt(fuel, m), xs)) == El.Eval.waits(El.Eval.callWalk.def(m, xs)) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, +v, _}}:
      BP.waits_opt.plain(Opt.Opt.is_plain_leaf(v), fuel, v, xs, {==})

def BP.waits_opt.head(+fuel: U32, +ds: List<&2, Bk.Def>, h: Bk.Term, +xs: List<&2, El.Arg>) ->
  {El.Eval.waits(El.Eval.callWalk.head(Opt.Opt.book_safe(fuel, ds), h, xs)) == El.Eval.waits(El.Eval.callWalk.head(ds, h, xs)) : Bool}:
  match h:
    case Bk.Term.Ref{+k}:
      %Equal.sym(Maybe<Bk.Def>, El.Book.get(Opt.Opt.book_safe(fuel, ds), k), BP.map_def_opt(fuel, El.Book.get(ds, k)),
        BP.book_get_opt(fuel, ds, k)) :
        {El.Eval.waits(El.Eval.callWalk.def(_, xs)) == El.Eval.waits(El.Eval.callWalk.def(El.Book.get(ds, k), xs)) : Bool}
      BP.waits_opt.def(fuel, El.Book.get(ds, k), xs)
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def BP.waits_opt(+fuel: U32, +ds: List<&2, Bk.Def>, +t: Bk.Term) ->
  {El.Eval.waits(El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), t)) == El.Eval.waits(El.Eval.callWalk(ds, t)) : Bool}:
  BP.waits_opt.head(fuel, ds, El.Term.head(t), El.Term.args(t, []))

# KEY INVARIANT: Eval.vals is IDENTICAL on Opt.book_safe(fuel, ds) and ds!
def BP.vals_opt_eq(+fuel: U32, +ds: List<&2, Bk.Def>, t: Bk.Term, +as_args: Bool) ->
  {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), t, as_args) == El.Eval.vals(ds, t, as_args) : Bool}:
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      match as_args:
        case True{}:
          {==}
        case False{}:
          %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), El.Eval.vals(ds, a, False{}),
            BP.vals_opt_eq(fuel, ds, a, False{})) :
            {((Bool.not(El.Quan.live(q)) || _) && El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}))
              == ((Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{})) && El.Eval.vals(ds, b, False{})) : Bool}
          %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}), El.Eval.vals(ds, b, False{}),
            BP.vals_opt_eq(fuel, ds, b, False{})) :
            {((Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{})) && _)
              == ((Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{})) && El.Eval.vals(ds, b, False{})) : Bool}
          {==}
    case Bk.Term.App{+q, +f, +x}:
      match as_args:
        case True{}:
          %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, True{}), El.Eval.vals(ds, f, True{}),
            BP.vals_opt_eq(fuel, ds, f, True{})) :
            {(_ && (Bool.not(El.Quan.live(q)) || El.Eval.vals(Opt.Opt.book_safe(fuel, ds), x, False{})))
              == (El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) : Bool}
          %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), x, False{}), El.Eval.vals(ds, x, False{}),
            BP.vals_opt_eq(fuel, ds, x, False{})) :
            {(El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || _))
              == (El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) : Bool}
          {==}
        case False{}:
          %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, True{}), El.Eval.vals(ds, f, True{}),
            BP.vals_opt_eq(fuel, ds, f, True{})) :
            {((_ && (Bool.not(El.Quan.live(q)) || El.Eval.vals(Opt.Opt.book_safe(fuel, ds), x, False{}))) && El.Eval.waits(El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), Bk.Term.App{q, f, x})))
              == ((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) && El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x}))) : Bool}
          %Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), x, False{}), El.Eval.vals(ds, x, False{}),
            BP.vals_opt_eq(fuel, ds, x, False{})) :
            {((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || _)) && El.Eval.waits(El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), Bk.Term.App{q, f, x})))
              == ((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) && El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x}))) : Bool}
          %Equal.sym(Bool, El.Eval.waits(El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), Bk.Term.App{q, f, x})), El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})),
            BP.waits_opt(fuel, ds, Bk.Term.App{q, f, x})) :
            {((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) && _)
              == ((El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}))) && El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x}))) : Bool}
          {==}
    case Bk.Term.Ref{+k}:
      match as_args:
        case True{}:
          {==}
        case False{}:
          BP.waits_opt(fuel, ds, Bk.Term.Ref{k})
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

# 4. Values never step: Eval.vals(ds, t, False) == True -> Eval.step(ds, t) == None
# ---------------------------------------------------------------------------------

def BP.and_l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: h

def BP.and_r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: h
    case False{}: Empty.absurd({b == True{} : Bool}, BP.false_ne_true(h))

def BP.or_live(q: Bk.Quan, b: Bool, hl: {El.Quan.live(q) == True{} : Bool}, ho: {(Bool.not(El.Quan.live(q)) || b) == True{} : Bool}) -> {b == True{} : Bool}:
  %hl : {(Bool.not(_) || b) == True{} : Bool}
  ho

def BP.args_app(t: Bk.Term, +xs: List<&2, El.Arg>, +ys: List<&2, El.Arg>) ->
  {El.Term.args(t, List.append(&2, El.Arg, xs, ys)) == List.append(&2, El.Arg, El.Term.args(t, xs), ys) : List<&2, El.Arg>}:
  match t:
    case Bk.Term.App{q, f, x}:
      BP.args_app(f, Con{El.Arg{q, x}, xs}, ys)
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def BP.waits_walk_if(b: Bool, -r1: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>,
  ih: {El.Eval.waits(r1) == True{} : Bool} -> {El.Eval.waits(r2) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.if(b, r1)) == True{} : Bool} ->
  {El.Eval.waits(El.Eval.walk.if(b, r2)) == True{} : Bool}:
  match b:
    case True{}:
      ih
    case False{}:
      h => h

def BP.waits_walk_pick(b: Bool, -r1: Maybe<Maybe<Bk.Term>>, -s1: Maybe<Maybe<Bk.Term>>,
  -r2: Maybe<Maybe<Bk.Term>>, -s2: Maybe<Maybe<Bk.Term>>,
  ih1: {El.Eval.waits(r1) == True{} : Bool} -> {El.Eval.waits(r2) == True{} : Bool},
  ih2: {El.Eval.waits(s1) == True{} : Bool} -> {El.Eval.waits(s2) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.pick(b, r1, s1)) == True{} : Bool} ->
  {El.Eval.waits(El.Eval.walk.pick(b, r2, s2)) == True{} : Bool}:
  match b:
    case True{}:
      ih1
    case False{}:
      ih2

def BP.waits_walk_app(node: Bool, -r1: Maybe<Maybe<Bk.Term>>, -r2: Maybe<Maybe<Bk.Term>>,
  -u1: Bk.Term, -u2: Bk.Term,
  ih: {El.Eval.waits(r1) == True{} : Bool} -> {El.Eval.waits(r2) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.walk.app(node, r1, u1)) == True{} : Bool} ->
  {El.Eval.waits(El.Eval.walk.app(node, r2, u2)) == True{} : Bool}:
  match node:
    case True{}:
      ih
    case False{}:
      h => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h))

def BP.waits_walk_leaf_false(u: Bk.Term, +ys: List<&2, El.Arg>, +zs: List<&2, El.Arg>, +e: List<&2, Bk.Term>) ->
  {El.Term.takes(u) == False{} : Bool} ->
  {El.Eval.waits(El.Eval.walk.leaf(El.Term.takes(u), ys, El.Term.spine(ys, El.Term.subst(u, e, 0n)))) == True{} : Bool} ->
  {El.Eval.waits(El.Eval.walk.leaf(El.Term.takes(u), zs, El.Term.spine(zs, El.Term.subst(u, e, 0n)))) == True{} : Bool}:
  ht =>
    %Equal.sym(Bool, El.Term.takes(u), False{}, ht) :
      {El.Eval.waits(El.Eval.walk.leaf(_, ys, El.Term.spine(ys, El.Term.subst(u, e, 0n)))) == True{} : Bool} ->
      {El.Eval.waits(El.Eval.walk.leaf(_, zs, El.Term.spine(zs, El.Term.subst(u, e, 0n)))) == True{} : Bool}
    h => h

def BP.walk_waits_prefix(v: Bk.Term, +e: List<&2, Bk.Term>, xs: List<&2, El.Arg>, +a: El.Arg) ->
  {El.Eval.waits(El.Eval.walk(v, e, List.append(&2, El.Arg, xs, [a]))) == True{} : Bool} ->
  {El.Eval.waits(El.Eval.walk(v, e, xs)) == True{} : Bool}:
  match v xs:
    case Bk.Term.Lam{_, _} Nil{}:
      _ => {==}
    case Bk.Term.Lam{+p, +f} Con{El.Arg{+q, +x}, +rest}:
      BP.waits_walk_if(El.Quan.binds(p, q, x),
        El.Eval.walk(f, Con{x, e}, List.append(&2, El.Arg, rest, [a])),
        El.Eval.walk(f, Con{x, e}, rest),
        BP.walk_waits_prefix(f, Con{x, e}, rest, a))
    case Bk.Term.Prj{_} Nil{}:
      _ => {==}
    case Bk.Term.Prj{+h} Con{El.Arg{+q, x}, +rest}:
      match x:
        case Bk.Term.Tup{+r, +a1, +b1}:
          BP.waits_walk_if(El.Quan.live(q),
            El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(r, q), a1}, Con{El.Arg{q, b1}, List.append(&2, El.Arg, rest, [a])}}),
            El.Eval.walk(h, e, Con{El.Arg{El.Quan.fld(r, q), a1}, Con{El.Arg{q, b1}, rest}}),
            BP.walk_waits_prefix(h, e, Con{El.Arg{El.Quan.fld(r, q), a1}, Con{El.Arg{q, b1}, rest}}, a))
        case Bk.Term.Var{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Ref{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Ann{_, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Let{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Typ{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Min{_, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.All{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Lam{_, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.App{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Sig{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Prj{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Enu{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Lab{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Mat{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Efq{}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Eql{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Rfl{}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Rwt{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Mat{_, _, _} Nil{}:
      _ => {==}
    case Bk.Term.Mat{+k, +h, +m} Con{El.Arg{+q, x}, +rest}:
      match x:
        case Bk.Term.Lab{+j}:
          BP.waits_walk_if(El.Quan.live(q),
            El.Eval.walk.pick(Sd.Name.is_eq(j, k),
              El.Eval.walk(h, e, List.append(&2, El.Arg, rest, [a])),
              El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, List.append(&2, El.Arg, rest, [a])})),
            El.Eval.walk.pick(Sd.Name.is_eq(j, k),
              El.Eval.walk(h, e, rest),
              El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest})),
            BP.waits_walk_pick(Sd.Name.is_eq(j, k),
              El.Eval.walk(h, e, List.append(&2, El.Arg, rest, [a])),
              El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, List.append(&2, El.Arg, rest, [a])}),
              El.Eval.walk(h, e, rest),
              El.Eval.walk(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}),
              BP.walk_waits_prefix(h, e, rest, a),
              BP.walk_waits_prefix(m, e, Con{El.Arg{q, Bk.Term.Lab{j}}, rest}, a)))
        case Bk.Term.Var{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Ref{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Ann{_, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Let{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Typ{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Min{_, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.All{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Lam{_, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.App{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Sig{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Tup{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Prj{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Enu{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Mat{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Efq{}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Eql{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Rfl{}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
        case Bk.Term.Rwt{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Efq{} Nil{}:
      _ => {==}
    case Bk.Term.Efq{} Con{_, _}:
      h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{+q, +f, Bk.Term.Var{+i}} +ys:
      BP.waits_walk_app(El.Term.takes(El.Term.head(f)),
        El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i)}, List.append(&2, El.Arg, ys, [a])}),
        El.Eval.walk(f, e, Con{El.Arg{q, El.Env.sub(e, i)}, ys}),
        El.Term.spine(List.append(&2, El.Arg, ys, [a]), El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i}}, e, 0n)),
        El.Term.spine(ys, El.Term.subst(Bk.Term.App{q, f, Bk.Term.Var{i}}, e, 0n)),
        BP.walk_waits_prefix(f, e, Con{El.Arg{q, El.Env.sub(e, i)}, ys}, a))
    case Bk.Term.App{_, _, Bk.Term.Ref{_}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Ann{_, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Let{_, _, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Typ{_}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Min{_, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.All{_, _, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Lam{_, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.App{_, _, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Sig{_, _, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Tup{_, _, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Prj{_}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Enu{_}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Lab{_}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Mat{_, _, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Efq{}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Eql{_, _, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Rfl{}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, Bk.Term.Rwt{_, _, _}} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Var{_} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Ref{_} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Ann{_, _} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Let{_, _, _} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Typ{_} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Min{_, _} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.All{_, _, _} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Sig{_, _, _} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Tup{_, _, _} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Enu{_} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Lab{_} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Eql{_, _, _} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Rfl{} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Rwt{_, _, _} _: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))

def BP.callWalk_waits_prefix.def(m: Maybe<Bk.Def>, +xs: List<&2, El.Arg>, +a: El.Arg) ->
  {El.Eval.waits(El.Eval.callWalk.def(m, List.append(&2, El.Arg, xs, [a]))) == True{} : Bool} ->
  {El.Eval.waits(El.Eval.callWalk.def(m, xs)) == True{} : Bool}:
  match m:
    case None{}:
      h => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h))
    case Some{Bk.Def{_, _, v, _}}:
      BP.walk_waits_prefix(v, [], xs, a)

def BP.callWalk_waits_prefix.head(+ds: List<&2, Bk.Def>, h: Bk.Term, +xs: List<&2, El.Arg>, +a: El.Arg) ->
  {El.Eval.waits(El.Eval.callWalk.head(ds, h, List.append(&2, El.Arg, xs, [a]))) == True{} : Bool} ->
  {El.Eval.waits(El.Eval.callWalk.head(ds, h, xs)) == True{} : Bool}:
  match h:
    case Bk.Term.Ref{k}:
      BP.callWalk_waits_prefix.def(El.Book.get(ds, k), xs, a)
    case Bk.Term.Var{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Ann{_, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Let{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Typ{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Min{_, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.All{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Lam{_, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.App{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Sig{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Tup{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Prj{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Enu{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Lab{_}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Mat{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Efq{}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Eql{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Rfl{}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))
    case Bk.Term.Rwt{_, _, _}: h0 => Empty.absurd({False{} == True{} : Bool}, BP.false_ne_true(h0))

def BP.callWalk_waits_app(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term,
  hw: {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) == True{} : Bool}) ->
  {El.Eval.waits(El.Eval.callWalk(ds, f)) == True{} : Bool}:
  BP.callWalk_waits_prefix.head(ds, El.Term.head(f), El.Term.args(f, []), El.Arg{q, x})(
    (%BP.args_app(f, [], [El.Arg{q, x}]) :
      {El.Eval.waits(El.Eval.callWalk.head(ds, El.Term.head(f), _)) == True{} : Bool}; hw))

def BP.waits_call_none(ok: Bool, r: Maybe<Maybe<Bk.Term>>, hw: {El.Eval.waits(r) == True{} : Bool}) ->
  {El.Eval.call.if(ok, r) == None{} : Maybe<Bk.Term>}:
  match ok r:
    case True{} Some{None{}}: {==}
    case False{} Some{None{}}: {==}
    case _ None{}: Empty.absurd({None{} == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hw))
    case True{} Some{Some{u}}: Empty.absurd({Some{u} == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hw))
    case False{} Some{Some{_}}: Empty.absurd({None{} == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hw))

def BP.vals_true_redex_none(+ds: List<&2, Bk.Def>, +q: Bk.Quan, f: Bk.Term, +x: Bk.Term) ->
  {El.Eval.vals(ds, f, True{}) == True{} : Bool} ->
  {El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})) == True{} : Bool} ->
  {El.Eval.redex(ds, q, f, x) == None{} : Maybe<Bk.Term>}:
  match f:
    case Bk.Term.Lam{p, b}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Lam{p, b}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Prj{h}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Prj{h}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Mat{k, h, m}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Mat{k, h, m}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.App{+q0, +f0, +x0}:
      _ => hw => BP.waits_call_none(El.Eval.vals(ds, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}, True{}),
        El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}), hw)
    case Bk.Term.Ref{+k}:
      _ => hw => BP.waits_call_none(El.Eval.vals(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}, True{}),
        El.Eval.callWalk(ds, Bk.Term.App{q, Bk.Term.Ref{k}, x}), hw)
    case Bk.Term.Var{i}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Var{i}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Ann{a, T}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Ann{a, T}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Let{ql, v, g}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Let{ql, v, g}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Typ{qt}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Typ{qt}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Min{a, b}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Min{a, b}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.All{qa, A, B}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.All{qa, A, B}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Sig{qs, A, B}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Sig{qs, A, B}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Tup{qt, a, b}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Tup{qt, a, b}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Enu{ks}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Enu{ks}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Lab{k}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Lab{k}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Efq{}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Efq{}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Eql{a, b, T}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Eql{a, b, T}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Rfl{}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Rfl{}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))
    case Bk.Term.Rwt{e, P, g}: hf => _ => Empty.absurd({El.Eval.redex(ds, q, Bk.Term.Rwt{e, P, g}, x) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hf))

def BP.vals_f_false(+ds: List<&2, Bk.Def>, f: Bk.Term) ->
  {El.Eval.vals(ds, f, True{}) == True{} : Bool} ->
  {El.Eval.waits(El.Eval.callWalk(ds, f)) == True{} : Bool} ->
  {El.Eval.vals(ds, f, False{}) == True{} : Bool}:
  match f:
    case Bk.Term.Ref{_}: _ => hw => hw
    case Bk.Term.App{+q, +f0, +x0}:
      hf => hw =>
        %Equal.sym(Bool, El.Eval.vals(ds, f0, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x0, False{})), True{}, hf) :
          {(_ && El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f0, x0}))) == True{} : Bool}
        hw
    case Bk.Term.Var{_}: hf => _ => hf
    case Bk.Term.Ann{_, _}: hf => _ => hf
    case Bk.Term.Let{_, _, _}: hf => _ => hf
    case Bk.Term.Typ{_}: _ => _ => {==}
    case Bk.Term.Min{_, _}: hf => _ => hf
    case Bk.Term.All{_, _, _}: _ => _ => {==}
    case Bk.Term.Lam{_, _}: _ => _ => {==}
    case Bk.Term.Sig{_, _, _}: _ => _ => {==}
    case Bk.Term.Tup{q, a, b}: hf => _ => Empty.absurd({El.Eval.vals(ds, Bk.Term.Tup{q, a, b}, False{}) == True{} : Bool}, BP.false_ne_true(hf))
    case Bk.Term.Prj{_}: _ => _ => {==}
    case Bk.Term.Enu{_}: _ => _ => {==}
    case Bk.Term.Lab{_}: _ => _ => {==}
    case Bk.Term.Mat{_, _, _}: _ => _ => {==}
    case Bk.Term.Efq{}: _ => _ => {==}
    case Bk.Term.Eql{_, _, _}: _ => _ => {==}
    case Bk.Term.Rfl{}: _ => _ => {==}
    case Bk.Term.Rwt{_, _, _}: hf => _ => hf

def BP.step_app_none_of(q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, vf: Bool, vx: Bool,
  -ds: List<&2, Bk.Def>,
  hsx: {El.Quan.live(q) == True{} : Bool} -> {El.Eval.step(ds, x) == None{} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(ds, q, f, x) == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.app(q, f, x, None{}, vf, El.Quan.live(q), El.Eval.step(ds, x), vx, El.Eval.redex(ds, q, f, x)) == None{} : Maybe<Bk.Term>}:
  match q vf vx:
    case Bk.Quan.Q0{} False{} _: {==}
    case Bk.Quan.Q0{} True{} _: hr
    case Bk.Quan.Q1{} False{} _: {==}
    case Bk.Quan.Q1{} True{} False{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, hsx({==})) :
        {El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, True{}, True{}, _, False{}, El.Eval.redex(ds, Bk.Quan.Q1{}, f, x)) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q1{} True{} True{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, hsx({==})) :
        {El.Eval.step.app(Bk.Quan.Q1{}, f, x, None{}, True{}, True{}, _, True{}, El.Eval.redex(ds, Bk.Quan.Q1{}, f, x)) == None{} : Maybe<Bk.Term>}
      hr
    case Bk.Quan.Q2{} False{} _: {==}
    case Bk.Quan.Q2{} True{} False{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, hsx({==})) :
        {El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, True{}, True{}, _, False{}, El.Eval.redex(ds, Bk.Quan.Q2{}, f, x)) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{} True{} True{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, hsx({==})) :
        {El.Eval.step.app(Bk.Quan.Q2{}, f, x, None{}, True{}, True{}, _, True{}, El.Eval.redex(ds, Bk.Quan.Q2{}, f, x)) == None{} : Maybe<Bk.Term>}
      hr

def BP.step_tup_none_of(q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, va: Bool, -ds: List<&2, Bk.Def>,
  hsa: {El.Quan.live(q) == True{} : Bool} -> {El.Eval.step(ds, a) == None{} : Maybe<Bk.Term>},
  hsb: {El.Eval.step(ds, b) == None{} : Maybe<Bk.Term>}) ->
  {El.Eval.step.tup(q, a, b, El.Quan.live(q), El.Eval.step(ds, a), va, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}:
  match q va:
    case Bk.Quan.Q0{} _:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, hsb) :
        {El.Eval.step.tup_b(Bk.Quan.Q0{}, a, _) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q1{} True{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hsa({==})) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, True{}, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, hsb) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, None{}, True{}, _) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q1{} False{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hsa({==})) :
        {El.Eval.step.tup(Bk.Quan.Q1{}, a, b, True{}, _, False{}, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{} True{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hsa({==})) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, _, True{}, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, hsb) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, None{}, True{}, _) == None{} : Maybe<Bk.Term>}
      {==}
    case Bk.Quan.Q2{} False{}:
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, hsa({==})) :
        {El.Eval.step.tup(Bk.Quan.Q2{}, a, b, True{}, _, False{}, El.Eval.step(ds, b)) == None{} : Maybe<Bk.Term>}
      {==}

# Every Eval value has Eval.step(ds, t) == None{}
def BP.val_no_step(+ds: List<&2, Bk.Def>, t: Bk.Term) ->
  {El.Eval.vals(ds, t, False{}) == True{} : Bool} ->
  {El.Eval.step(ds, t) == None{} : Maybe<Bk.Term>}:
  match t:
    case Bk.Term.Tup{+q, +a, +b}:
      hv =>
        BP.dup_eq(Bool, El.Eval.vals(ds, Bk.Term.Tup{q, a, b}, False{}), True{}, hv,
          {El.Eval.step(ds, Bk.Term.Tup{q, a, b}) == None{} : Maybe<Bk.Term>})(
          hv1 => hv2 =>
            +ha = BP.and_l(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), hv1)
            +hb = BP.and_r(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, b, False{}), hv2)
            BP.step_tup_none_of(q, a, b, El.Eval.vals(ds, a, False{}), ds,
              hl => BP.val_no_step(ds, a)(BP.or_live(q, El.Eval.vals(ds, a, False{}), hl, ha)),
              BP.val_no_step(ds, b)(hb)))
    case Bk.Term.Ref{+k}:
      hv => BP.waits_call_none(True{}, El.Eval.callWalk(ds, Bk.Term.Ref{k}), hv)
    case Bk.Term.App{+q, +f, +x}:
      hv =>
        BP.dup_eq(Bool, El.Eval.vals(ds, Bk.Term.App{q, f, x}, False{}), True{}, hv,
          {El.Eval.step(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>})(
          hv1 => hv2 =>
            +hl = BP.and_l(El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})),
              El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})), hv1)
            +hw = BP.and_r(El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})),
              El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})), hv2)
            BP.dup_eq(Bool, El.Eval.vals(ds, f, True{}) && (Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{})), True{}, hl,
              {El.Eval.step(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>})(
              hl1 => hl2 =>
                BP.dup_eq(Bool, El.Eval.waits(El.Eval.callWalk(ds, Bk.Term.App{q, f, x})), True{}, hw,
                  {El.Eval.step(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>})(
                  hw1 => hw2 =>
                    +hf_t = BP.and_l(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), hl1)
                    +hx_o = BP.and_r(El.Eval.vals(ds, f, True{}), Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, x, False{}), hl2)
                    BP.dup_eq(Bool, El.Eval.vals(ds, f, True{}), True{}, hf_t,
                      {El.Eval.step(ds, Bk.Term.App{q, f, x}) == None{} : Maybe<Bk.Term>})(
                      hf1 => hf2 =>
                        +hsf = BP.val_no_step(ds, f)(BP.vals_f_false(ds, f)(hf1, BP.callWalk_waits_app(ds, q, f, x, hw1)))
                        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, hsf) :
                          {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == None{} : Maybe<Bk.Term>}
                        BP.step_app_none_of(q, f, x, El.Eval.vals(ds, f, False{}), El.Eval.vals(ds, x, False{}),
                          ds,
                          hlive => BP.val_no_step(ds, x)(BP.or_live(q, El.Eval.vals(ds, x, False{}), hlive, hx_o)),
                          BP.vals_true_redex_none(ds, q, f, x)(hf2, hw2))))))
    case Bk.Term.Ann{a, T}: hv => Empty.absurd({El.Eval.step(ds, Bk.Term.Ann{a, T}) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hv))
    case Bk.Term.Let{q, v, f}: hv => Empty.absurd({El.Eval.step(ds, Bk.Term.Let{q, v, f}) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hv))
    case Bk.Term.Rwt{e, P, f}: hv => Empty.absurd({El.Eval.step(ds, Bk.Term.Rwt{e, P, f}) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hv))
    case Bk.Term.Min{a, b}: hv => Empty.absurd({El.Eval.step(ds, Bk.Term.Min{a, b}) == None{} : Maybe<Bk.Term>}, BP.false_ne_true(hv))
    case Bk.Term.Var{_}: _ => {==}
    case Bk.Term.Typ{_}: _ => {==}
    case Bk.Term.All{_, _, _}: _ => {==}
    case Bk.Term.Lam{_, _}: _ => {==}
    case Bk.Term.Sig{_, _, _}: _ => {==}
    case Bk.Term.Prj{_}: _ => {==}
    case Bk.Term.Enu{_}: _ => {==}
    case Bk.Term.Lab{_}: _ => {==}
    case Bk.Term.Mat{_, _, _}: _ => {==}
    case Bk.Term.Efq{}: _ => {==}
    case Bk.Term.Eql{_, _, _}: _ => {==}
    case Bk.Term.Rfl{}: _ => {==}

# 5. Single-Step Simulation: Eval.step(Opt.book_safe(fuel, ds), t) == Some{t2}
#    implies exists m, Eval.steps(1n+m, ds, t) == Some{t2}
# ----------------------------------------------------------------------------

def BP.CallSim(+ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term) -> Type:
  Sigma<Bk.Term, u => Sigma<Nat, m =>
    Sigma<{El.Eval.call(ds, t) == Some{u} : Maybe<Bk.Term>},
      _ => {El.Eval.steps(m, ds, u) == Some{t2} : Maybe<Bk.Term>}>>>

def BP.some_mm_inj(+x: Bk.Term, +y: Bk.Term, h: {Some{Some{x}} == Some{Some{y}} : Maybe<Maybe<Bk.Term>>}) -> {x == y : Bk.Term}:
  BP.some1_inj(Bk.Term, x, y,
    Equal.cong(Maybe<Maybe<Bk.Term>>, Maybe<Bk.Term>, m => Maybe.default(&1, Maybe<Bk.Term>, m, None{}), Some{Some{x}}, Some{Some{y}}, h))

def BP.is_none_mm(m: Maybe<Maybe<Bk.Term>>) -> Type:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def BP.call_if_some(ok: Bool, r: Maybe<Maybe<Bk.Term>>, +t2: Bk.Term,
  h: {El.Eval.call.if(ok, r) == Some{t2} : Maybe<Bk.Term>}) ->
  Sigma<{ok == True{} : Bool}, _ => {r == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}>:
  match ok r:
    case True{} Some{Some{+u}}:
      +eq = BP.some1_inj(Bk.Term, u, t2, h)
      Tuple{{==}, Equal.cong(Bk.Term, Maybe<Maybe<Bk.Term>>, w => Some{Some{w}}, u, t2, eq)}
    case True{} Some{None{}}:
      Empty.absurd(Sigma<{True{} == True{} : Bool}, _ => {Some{None{}} == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))
    case True{} None{}:
      Empty.absurd(Sigma<{True{} == True{} : Bool}, _ => {None{} == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))
    case False{} r0:
      Empty.absurd(Sigma<{False{} == True{} : Bool}, _ => {r0 == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

def BP.call_opt.pack(
  +ds: List<&2, Bk.Def>, +t: Bk.Term, +xs: List<&2, El.Arg>, +v: Bk.Term, +v2: Bk.Term, +t2: Bk.Term,
  hcall: {El.Eval.call(ds, t) == Some{El.Term.spine(xs, v)} : Maybe<Bk.Term>},
  eq_sp: {El.Term.spine(xs, v2) == t2 : Bk.Term},
  sub: Sigma<Nat, m => {El.Eval.steps(m, ds, v) == Some{v2} : Maybe<Bk.Term>}>
) -> BP.CallSim(ds, t, t2):
  match sub:
    case Tuple{+m, hm}:
      +hs = BP.steps_ctx(m, ds, BP.Ctx.spine{xs}, Unit{}, v, v2)(hm)
      Tuple{El.Term.spine(xs, v), Tuple{m, Tuple{hcall,
        Equal.trans(Maybe<Bk.Term>, El.Eval.steps(m, ds, El.Term.spine(xs, v)), Some{El.Term.spine(xs, v2)}, Some{t2},
          hs, Equal.cong(Bk.Term, Maybe<Bk.Term>, w => Some{w}, El.Term.spine(xs, v2), t2, eq_sp))}}}

def BP.call_opt.mk_call(
  +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term,
  hv_t: {El.Eval.vals(ds, t, True{}) == True{} : Bool},
  hc: {El.Eval.callWalk(ds, t) == Some{Some{u}} : Maybe<Maybe<Bk.Term>>}
) -> {El.Eval.call(ds, t) == Some{u} : Maybe<Bk.Term>}:
  %Equal.sym(Bool, El.Eval.vals(ds, t, True{}), True{}, hv_t) : {El.Eval.call.if(_, El.Eval.callWalk(ds, t)) == Some{u} : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, t), Some{Some{u}}, hc) : {El.Eval.call.if(True{}, _) == Some{u} : Maybe<Bk.Term>}
  {==}

def BP.call_opt.rw_false(
  +fuel: U32, +v: Bk.Term, +xs: List<&2, El.Arg>, +t2: Bk.Term,
  hp: {Opt.Opt.is_plain_leaf(v) == False{} : Bool},
  hcw_opt: {El.Eval.walk(Opt.Opt.reduce_leaf(fuel, v), [], xs) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}
) -> {El.Eval.walk(v, [], xs) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}:
  %hp : {El.Eval.walk(Opt.Opt.reduce_leaf.if(_, fuel, v), [], xs) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}
  hcw_opt

def BP.call_opt.plain(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +v: Bk.Term, +xs: List<&2, El.Arg>, +t2: Bk.Term,
  plain: Bool, hp: {Opt.Opt.is_plain_leaf(v) == plain : Bool},
  hv_t: {El.Eval.vals(ds, t, True{}) == True{} : Bool},
  hcw_eq: {El.Eval.callWalk(ds, t) == El.Eval.walk(v, [], xs) : Maybe<Maybe<Bk.Term>>},
  hcw_opt: {El.Eval.walk(Opt.Opt.reduce_leaf(fuel, v), [], xs) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}
) -> BP.CallSim(ds, t, t2):
  match plain:
    case False{}:
      Tuple{t2, Tuple{0n, Tuple{
        BP.call_opt.mk_call(ds, t, t2, hv_t,
          Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, t), El.Eval.walk(v, [], xs), Some{Some{t2}},
            hcw_eq, BP.call_opt.rw_false(fuel, v, xs, t2, hp, hcw_opt))),
        {==}}}}
    case True{}:
      BP.dup_eq(Bool, Opt.Opt.is_plain_leaf(v), True{}, hp, BP.CallSim(ds, t, t2))(
        hp1 => hp2 =>
          +v2 = Opt.Opt.reduce_leaf(fuel, v)
          BP.call_opt.pack(ds, t, xs, v, v2, t2,
            BP.call_opt.mk_call(ds, t, El.Term.spine(xs, v), hv_t,
              Equal.trans(Maybe<Maybe<Bk.Term>>, El.Eval.callWalk(ds, t), El.Eval.walk(v, [], xs), Some{Some{El.Term.spine(xs, v)}},
                hcw_eq, BP.walk_plain_leaf(v, xs)(hp1))),
            BP.some_mm_inj(El.Term.spine(xs, v2), t2,
              Equal.trans(Maybe<Maybe<Bk.Term>>, Some{Some{El.Term.spine(xs, v2)}}, El.Eval.walk(v2, [], xs), Some{Some{t2}},
                Equal.sym(Maybe<Maybe<Bk.Term>>, El.Eval.walk(v2, [], xs), Some{Some{El.Term.spine(xs, v2)}},
                  BP.walk_plain_leaf(v2, xs)(BP.leaf_plain_pres(fuel, v, hp2))), hcw_opt)),
            OPr.SP.opt_reduce_leaf_is_eval_steps(ds, fuel, v)))

def BP.call_opt.def(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +xs: List<&2, El.Arg>, +t2: Bk.Term,
  m: Maybe<Bk.Def>,
  hv_t: {El.Eval.vals(ds, t, True{}) == True{} : Bool},
  hcw_eq: {El.Eval.callWalk(ds, t) == El.Eval.callWalk.def(m, xs) : Maybe<Maybe<Bk.Term>>},
  hcw_opt: {El.Eval.callWalk.def(BP.map_def_opt(fuel, m), xs) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}
) -> BP.CallSim(ds, t, t2):
  match m:
    case None{}:
      Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Some{Bk.Def{_, _, +v, _}}:
      BP.call_opt.plain(ds, fuel, t, v, xs, t2, Opt.Opt.is_plain_leaf(v), {==}, hv_t, hcw_eq, hcw_opt)

def BP.call_opt.mk_cw_eq(
  +ds: List<&2, Bk.Def>, +t: Bk.Term, +h: Bk.Term, +xs: List<&2, El.Arg>,
  hh: {El.Term.head(t) == h : Bk.Term},
  hxs: {El.Term.args(t, []) == xs : List<&2, El.Arg>}
) -> {El.Eval.callWalk(ds, t) == El.Eval.callWalk.head(ds, h, xs) : Maybe<Maybe<Bk.Term>>}:
  %hh : {El.Eval.callWalk.head(ds, El.Term.head(t), El.Term.args(t, [])) == El.Eval.callWalk.head(ds, _, xs) : Maybe<Maybe<Bk.Term>>}
  %hxs : {El.Eval.callWalk.head(ds, El.Term.head(t), El.Term.args(t, [])) == El.Eval.callWalk.head(ds, El.Term.head(t), _) : Maybe<Maybe<Bk.Term>>}
  {==}

def BP.call_opt.head(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, h: Bk.Term, +xs: List<&2, El.Arg>, +t2: Bk.Term,
  hv_t: {El.Eval.vals(ds, t, True{}) == True{} : Bool},
  hh: {El.Term.head(t) == h : Bk.Term},
  hxs: {El.Term.args(t, []) == xs : List<&2, El.Arg>},
  hcw_opt: {El.Eval.callWalk.head(Opt.Opt.book_safe(fuel, ds), h, xs) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}
) -> BP.CallSim(ds, t, t2):
  match h:
    case Bk.Term.Ref{+k}:
      BP.call_opt.def(ds, fuel, t, xs, t2, El.Book.get(ds, k), hv_t,
        BP.call_opt.mk_cw_eq(ds, t, Bk.Term.Ref{k}, xs, hh, hxs),
        Equal.trans(Maybe<Maybe<Bk.Term>>,
          El.Eval.callWalk.def(BP.map_def_opt(fuel, El.Book.get(ds, k)), xs),
          El.Eval.callWalk.def(El.Book.get(Opt.Opt.book_safe(fuel, ds), k), xs),
          Some{Some{t2}},
          Equal.cong(Maybe<Bk.Def>, Maybe<Maybe<Bk.Term>>, dm => El.Eval.callWalk.def(dm, xs),
            BP.map_def_opt(fuel, El.Book.get(ds, k)), El.Book.get(Opt.Opt.book_safe(fuel, ds), k),
            Equal.sym(Maybe<Bk.Def>, El.Book.get(Opt.Opt.book_safe(fuel, ds), k), BP.map_def_opt(fuel, El.Book.get(ds, k)),
              BP.book_get_opt(fuel, ds, k))),
          hcw_opt))
    case Bk.Term.Var{_}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Ann{_, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Let{_, _, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Typ{_}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Min{_, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.All{_, _, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Lam{_, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.App{_, _, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Sig{_, _, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Tup{_, _, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Prj{_}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Enu{_}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Lab{_}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Mat{_, _, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Efq{}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Eql{_, _, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Rfl{}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))
    case Bk.Term.Rwt{_, _, _}: Empty.absurd(BP.CallSim(ds, t, t2), (%hcw_opt : BP.is_none_mm(_); Unit{}))

def BP.call_opt_sim.of(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +t2: Bk.Term,
  pr: Sigma<{El.Eval.vals(Opt.Opt.book_safe(fuel, ds), t, True{}) == True{} : Bool},
           _ => {El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), t) == Some{Some{t2}} : Maybe<Maybe<Bk.Term>>}>
) -> BP.CallSim(ds, t, t2):
  match pr:
    case Tuple{hv_opt, hcw_opt}:
      +hv_ds = Equal.trans(Bool, El.Eval.vals(ds, t, True{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), t, True{}), True{},
        Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), t, True{}), El.Eval.vals(ds, t, True{}), BP.vals_opt_eq(fuel, ds, t, True{})),
        hv_opt)
      BP.call_opt.head(ds, fuel, t, El.Term.head(t), El.Term.args(t, []), t2, hv_ds, {==}, {==}, hcw_opt)

def BP.call_opt_sim(+ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +t2: Bk.Term,
  h: {El.Eval.call(Opt.Opt.book_safe(fuel, ds), t) == Some{t2} : Maybe<Bk.Term>}) ->
  BP.CallSim(ds, t, t2):
  BP.call_opt_sim.of(ds, fuel, t, t2,
    BP.call_if_some(El.Eval.vals(Opt.Opt.book_safe(fuel, ds), t, True{}),
      El.Eval.callWalk(Opt.Opt.book_safe(fuel, ds), t), t2, h))

# 6. Full Single-Step & Multi-Step Whole-Book Supercompiler Soundness
# -------------------------------------------------------------------

def BP.lift_step_sim(
  +ds: List<&2, Bk.Def>, +c: BP.Ctx, ok: BP.ctx_ok(ds, c),
  +u: Bk.Term, +u2: Bk.Term, +t2: Bk.Term,
  eq: {BP.ctx_plug(c, u2) == t2 : Bk.Term},
  sub: Sigma<Nat, m => {El.Eval.steps(1n+m, ds, u) == Some{u2} : Maybe<Bk.Term>}>
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, BP.ctx_plug(c, u)) == Some{t2} : Maybe<Bk.Term>}>:
  match sub:
    case Tuple{+m, hm}:
      Tuple{m,
        Equal.trans(Maybe<Bk.Term>,
          El.Eval.steps(1n+m, ds, BP.ctx_plug(c, u)),
          Some{BP.ctx_plug(c, u2)},
          Some{t2},
          BP.steps_ctx(1n+m, ds, c, ok, u, u2)(hm),
          Equal.cong(Bk.Term, Maybe<Bk.Term>, w => Some{w}, BP.ctx_plug(c, u2), t2, eq))}

def BP.call_to_step_sim(
  +ds: List<&2, Bk.Def>, +t: Bk.Term, +t2: Bk.Term,
  h_eq: @+u: Bk.Term -> {El.Eval.call(ds, t) == Some{u} : Maybe<Bk.Term>} -> {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>},
  cs: BP.CallSim(ds, t, t2)
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, t) == Some{t2} : Maybe<Bk.Term>}>:
  match cs:
    case Tuple{+u, Tuple{+m, Tuple{hc, hs}}}:
      Tuple{m,
        %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, h_eq(u, hc)) :
          {El.Eval.run(m, ds, _) == Some{t2} : Maybe<Bk.Term>}
        hs}

def BP.call_sim_at(
  +ds: List<&2, Bk.Def>, +fuel: U32, +app_t: Bk.Term, +t2: Bk.Term,
  hstep: @+u: Bk.Term -> {El.Eval.call(ds, app_t) == Some{u} : Maybe<Bk.Term>} ->
    {El.Eval.step(ds, app_t) == Some{u} : Maybe<Bk.Term>},
  hr: {El.Eval.call(Opt.Opt.book_safe(fuel, ds), app_t) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, app_t) == Some{t2} : Maybe<Bk.Term>}>:
  BP.call_to_step_sim(ds, app_t, t2, hstep, BP.call_opt_sim(ds, fuel, app_t, t2, hr))

def BP.redex_prj(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, +h: Bk.Term, x: Bk.Term, +t2: Bk.Term,
  hstep_redex: @+u: Bk.Term -> {El.Eval.redex(ds, q, Bk.Term.Prj{h}, x) == Some{u} : Maybe<Bk.Term>} ->
    {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Prj{h}, x}) == Some{u} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(Opt.Opt.book_safe(fuel, ds), q, Bk.Term.Prj{h}, x) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, Bk.Term.Prj{h}, x}) == Some{t2} : Maybe<Bk.Term>}>:
  match x:
    case Bk.Term.Tup{_, _, _}:
      Tuple{0n, hstep_redex(t2, hr)}
    case Bk.Term.Var{i}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Var{i}}, t2, hstep_redex, hr)
    case Bk.Term.Ref{k}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Ref{k}}, t2, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Ann{a, T}}, t2, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Let{ql, v, g}}, t2, hstep_redex, hr)
    case Bk.Term.Typ{qt}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Typ{qt}}, t2, hstep_redex, hr)
    case Bk.Term.Min{a, b}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Min{a, b}}, t2, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.All{qa, A, B}}, t2, hstep_redex, hr)
    case Bk.Term.Lam{ql, g}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Lam{ql, g}}, t2, hstep_redex, hr)
    case Bk.Term.App{qa, g, y}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.App{qa, g, y}}, t2, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Sig{qs, A, B}}, t2, hstep_redex, hr)
    case Bk.Term.Prj{g}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Prj{g}}, t2, hstep_redex, hr)
    case Bk.Term.Enu{ks}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Enu{ks}}, t2, hstep_redex, hr)
    case Bk.Term.Lab{k}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Lab{k}}, t2, hstep_redex, hr)
    case Bk.Term.Mat{k, g, m}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Mat{k, g, m}}, t2, hstep_redex, hr)
    case Bk.Term.Efq{}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Efq{}}, t2, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Eql{a, b, T}}, t2, hstep_redex, hr)
    case Bk.Term.Rfl{}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Rfl{}}, t2, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Prj{h}, Bk.Term.Rwt{e, P, g}}, t2, hstep_redex, hr)

def BP.redex_mat(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, x: Bk.Term, +t2: Bk.Term,
  hstep_redex: @+u: Bk.Term -> {El.Eval.redex(ds, q, Bk.Term.Mat{k, h, m}, x) == Some{u} : Maybe<Bk.Term>} ->
    {El.Eval.step(ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, x}) == Some{u} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(Opt.Opt.book_safe(fuel, ds), q, Bk.Term.Mat{k, h, m}, x) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, n => {El.Eval.steps(1n+n, ds, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, x}) == Some{t2} : Maybe<Bk.Term>}>:
  match x:
    case Bk.Term.Lab{_}:
      Tuple{0n, hstep_redex(t2, hr)}
    case Bk.Term.Var{i}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Var{i}}, t2, hstep_redex, hr)
    case Bk.Term.Ref{r}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Ref{r}}, t2, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Ann{a, T}}, t2, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Let{ql, v, g}}, t2, hstep_redex, hr)
    case Bk.Term.Typ{qt}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Typ{qt}}, t2, hstep_redex, hr)
    case Bk.Term.Min{a, b}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Min{a, b}}, t2, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.All{qa, A, B}}, t2, hstep_redex, hr)
    case Bk.Term.Lam{ql, g}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Lam{ql, g}}, t2, hstep_redex, hr)
    case Bk.Term.App{qa, g, y}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.App{qa, g, y}}, t2, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Sig{qs, A, B}}, t2, hstep_redex, hr)
    case Bk.Term.Tup{qt, a, b}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Tup{qt, a, b}}, t2, hstep_redex, hr)
    case Bk.Term.Prj{g}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Prj{g}}, t2, hstep_redex, hr)
    case Bk.Term.Enu{ks}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Enu{ks}}, t2, hstep_redex, hr)
    case Bk.Term.Mat{k2, g, m2}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Mat{k2, g, m2}}, t2, hstep_redex, hr)
    case Bk.Term.Efq{}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Efq{}}, t2, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Eql{a, b, T}}, t2, hstep_redex, hr)
    case Bk.Term.Rfl{}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Rfl{}}, t2, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Mat{k, h, m}, Bk.Term.Rwt{e, P, g}}, t2, hstep_redex, hr)

def BP.redex_opt_sim(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, f: Bk.Term, +x: Bk.Term, +t2: Bk.Term,
  hstep_redex: @+u: Bk.Term -> {El.Eval.redex(ds, q, f, x) == Some{u} : Maybe<Bk.Term>} ->
    {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{u} : Maybe<Bk.Term>},
  hr: {El.Eval.redex(Opt.Opt.book_safe(fuel, ds), q, f, x) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>:
  match f:
    case Bk.Term.Lam{_, _}:
      Tuple{0n, hstep_redex(t2, hr)}
    case Bk.Term.Prj{h}:
      BP.redex_prj(ds, fuel, q, h, x, t2, hstep_redex, hr)
    case Bk.Term.Mat{k, h, m}:
      BP.redex_mat(ds, fuel, q, k, h, m, x, t2, hstep_redex, hr)
    case Bk.Term.Ref{k}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Ref{k}, x}, t2, hstep_redex, hr)
    case Bk.Term.App{q0, f0, x0}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.App{q0, f0, x0}, x}, t2, hstep_redex, hr)
    case Bk.Term.Var{i}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Var{i}, x}, t2, hstep_redex, hr)
    case Bk.Term.Ann{a, T}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Ann{a, T}, x}, t2, hstep_redex, hr)
    case Bk.Term.Let{ql, v, g}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Let{ql, v, g}, x}, t2, hstep_redex, hr)
    case Bk.Term.Typ{qt}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Typ{qt}, x}, t2, hstep_redex, hr)
    case Bk.Term.Min{a, b}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Min{a, b}, x}, t2, hstep_redex, hr)
    case Bk.Term.All{qa, A, B}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.All{qa, A, B}, x}, t2, hstep_redex, hr)
    case Bk.Term.Sig{qs, A, B}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Sig{qs, A, B}, x}, t2, hstep_redex, hr)
    case Bk.Term.Tup{qt, a, b}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Tup{qt, a, b}, x}, t2, hstep_redex, hr)
    case Bk.Term.Enu{ks}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Enu{ks}, x}, t2, hstep_redex, hr)
    case Bk.Term.Lab{k}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Lab{k}, x}, t2, hstep_redex, hr)
    case Bk.Term.Efq{}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Efq{}, x}, t2, hstep_redex, hr)
    case Bk.Term.Eql{a, b, T}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Eql{a, b, T}, x}, t2, hstep_redex, hr)
    case Bk.Term.Rfl{}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Rfl{}, x}, t2, hstep_redex, hr)
    case Bk.Term.Rwt{e, P, g}: BP.call_sim_at(ds, fuel, Bk.Term.App{q, Bk.Term.Rwt{e, P, g}, x}, t2, hstep_redex, hr)

def BP.step_app_redex_dead(
  +ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +u: Bk.Term,
  hvf: {El.Eval.vals(ds, f, False{}) == True{} : Bool},
  hlq: {El.Quan.live(q) == False{} : Bool},
  hr: {El.Eval.redex(ds, q, f, x) == Some{u} : Maybe<Bk.Term>}
) -> {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{u} : Maybe<Bk.Term>}:
  BP.dup_eq(Bool, El.Eval.vals(ds, f, False{}), True{}, hvf, {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{u} : Maybe<Bk.Term>})(
    hvf1 => hvf2 =>
      %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, BP.val_no_step(ds, f)(hvf1)) :
        {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, hvf2) :
        {El.Eval.step.app(q, f, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}
      %Equal.sym(Bool, El.Quan.live(q), False{}, hlq) :
        {El.Eval.step.app(q, f, x, None{}, True{}, _, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}
      hr)

def BP.step_app_redex_live(
  +ds: List<&2, Bk.Def>, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +u: Bk.Term,
  hvf: {El.Eval.vals(ds, f, False{}) == True{} : Bool},
  hlq: {El.Quan.live(q) == True{} : Bool},
  hvx: {El.Eval.vals(ds, x, False{}) == True{} : Bool},
  hr: {El.Eval.redex(ds, q, f, x) == Some{u} : Maybe<Bk.Term>}
) -> {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{u} : Maybe<Bk.Term>}:
  BP.dup_eq(Bool, El.Eval.vals(ds, f, False{}), True{}, hvf, {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{u} : Maybe<Bk.Term>})(
    hvf1 => hvf2 =>
      BP.dup_eq(Bool, El.Eval.vals(ds, x, False{}), True{}, hvx, {El.Eval.step(ds, Bk.Term.App{q, f, x}) == Some{u} : Maybe<Bk.Term>})(
        hvx1 => hvx2 =>
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, f), None{}, BP.val_no_step(ds, f)(hvf1)) :
            {El.Eval.step.app(q, f, x, _, El.Eval.vals(ds, f, False{}), El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Eval.vals(ds, f, False{}), True{}, hvf2) :
            {El.Eval.step.app(q, f, x, None{}, _, El.Quan.live(q), El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Quan.live(q), True{}, hlq) :
            {El.Eval.step.app(q, f, x, None{}, True{}, _, El.Eval.step(ds, x), El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}
          %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, x), None{}, BP.val_no_step(ds, x)(hvx1)) :
            {El.Eval.step.app(q, f, x, None{}, True{}, True{}, _, El.Eval.vals(ds, x, False{}), El.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}
          %Equal.sym(Bool, El.Eval.vals(ds, x, False{}), True{}, hvx2) :
            {El.Eval.step.app(q, f, x, None{}, True{}, True{}, None{}, _, El.Eval.redex(ds, q, f, x)) == Some{u} : Maybe<Bk.Term>}
          hr))

def BP.step_opt.app(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +t2: Bk.Term,
  sf: Maybe<Bk.Term>, vf: Bool, live: Bool, sx: Maybe<Bk.Term>, vx: Bool,
  hsf: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), f) == sf : Maybe<Bk.Term>},
  hvf: {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, False{}) == vf : Bool},
  hlq: {El.Quan.live(q) == live : Bool},
  hsx: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), x) == sx : Maybe<Bk.Term>},
  hvx: {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), x, False{}) == vx : Bool},
  ihf: @+f2: Bk.Term -> {El.Eval.step(Opt.Opt.book_safe(fuel, ds), f) == Some{f2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, f) == Some{f2} : Maybe<Bk.Term>}>,
  ihx: @+x2: Bk.Term -> {El.Eval.step(Opt.Opt.book_safe(fuel, ds), x) == Some{x2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, x) == Some{x2} : Maybe<Bk.Term>}>,
  h: {El.Eval.step.app(q, f, x, sf, vf, live, sx, vx, El.Eval.redex(Opt.Opt.book_safe(fuel, ds), q, f, x)) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>:
  match sf vf live sx vx:
    case Some{+f2} _ _ _ _:
      BP.lift_step_sim(ds, BP.Ctx.spine{[El.Arg{q, x}]}, Unit{}, f, f2, t2,
        BP.some1_inj(Bk.Term, Bk.Term.App{q, f2, x}, t2, h), ihf(f2, hsf))
    case None{} False{} _ _ _:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))
    case None{} True{} False{} _ _:
      +hvf_ds = Equal.trans(Bool, El.Eval.vals(ds, f, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, False{}), True{},
        Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, False{}), El.Eval.vals(ds, f, False{}), BP.vals_opt_eq(fuel, ds, f, False{})), hvf)
      BP.redex_opt_sim(ds, fuel, q, f, x, t2,
        +u => hr => BP.step_app_redex_dead(ds, q, f, x, u, hvf_ds, hlq, hr), h)
    case None{} True{} True{} Some{+x2} _:
      BP.dup_eq(Bool, El.Eval.vals(ds, f, False{}), True{},
        Equal.trans(Bool, El.Eval.vals(ds, f, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, False{}), True{},
          Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, False{}), El.Eval.vals(ds, f, False{}), BP.vals_opt_eq(fuel, ds, f, False{})), hvf),
        Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>)(
        hvf1 => hvf2 =>
          BP.lift_step_sim(ds, BP.Ctx.app_x{q, f}, Tuple{BP.val_no_step(ds, f)(hvf1), Tuple{hvf2, hlq}}, x, x2, t2,
            BP.some1_inj(Bk.Term, Bk.Term.App{q, f, x2}, t2, h), ihx(x2, hsx)))
    case None{} True{} True{} None{} True{}:
      +hvf_ds = Equal.trans(Bool, El.Eval.vals(ds, f, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, False{}), True{},
        Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, False{}), El.Eval.vals(ds, f, False{}), BP.vals_opt_eq(fuel, ds, f, False{})), hvf)
      +hvx_ds = Equal.trans(Bool, El.Eval.vals(ds, x, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), x, False{}), True{},
        Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), x, False{}), El.Eval.vals(ds, x, False{}), BP.vals_opt_eq(fuel, ds, x, False{})), hvx)
      BP.redex_opt_sim(ds, fuel, q, f, x, t2,
        +u => hr => BP.step_app_redex_live(ds, q, f, x, u, hvf_ds, hlq, hvx_ds, hr), h)
    case None{} True{} True{} None{} False{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.App{q, f, x}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

def BP.step_opt.let(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +t2: Bk.Term,
  live: Bool, sv: Maybe<Bk.Term>, vv: Bool,
  hlq: {El.Quan.live(q) == live : Bool},
  hsv: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), v) == sv : Maybe<Bk.Term>},
  hvv: {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}) == vv : Bool},
  ihv: @+v2: Bk.Term -> {El.Eval.step(Opt.Opt.book_safe(fuel, ds), v) == Some{v2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, v) == Some{v2} : Maybe<Bk.Term>}>,
  h: {El.Eval.step.let(q, v, f, live, sv, vv, El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Let{q, v, f}) == Some{t2} : Maybe<Bk.Term>}>:
  match live sv vv:
    case False{} _ _:
      Tuple{0n,
        (%Equal.sym(Bool, El.Quan.live(q), False{}, hlq) :
          {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>};
          h)}
    case True{} Some{+v2} _:
      BP.lift_step_sim(ds, BP.Ctx.let_v{q, f}, hlq, v, v2, t2,
        BP.some1_inj(Bk.Term, Bk.Term.Let{q, v2, f}, t2, h), ihv(v2, hsv))
    case True{} None{} True{}:
      BP.dup_eq(Bool, El.Eval.vals(ds, v, False{}), True{},
        Equal.trans(Bool, El.Eval.vals(ds, v, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), True{},
          Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), El.Eval.vals(ds, v, False{}), BP.vals_opt_eq(fuel, ds, v, False{})), hvv),
        Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Let{q, v, f}) == Some{t2} : Maybe<Bk.Term>}>)(
        hvv1 => hvv2 =>
          Tuple{0n,
            (%Equal.sym(Bool, El.Quan.live(q), True{}, hlq) :
              {El.Eval.step.let(q, v, f, _, El.Eval.step(ds, v), El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>};
              %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, v), None{}, BP.val_no_step(ds, v)(hvv1)) :
                {El.Eval.step.let(q, v, f, True{}, _, El.Eval.vals(ds, v, False{}), El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>};
              %Equal.sym(Bool, El.Eval.vals(ds, v, False{}), True{}, hvv2) :
                {El.Eval.step.let(q, v, f, True{}, None{}, _, El.Quan.fits(q, v)) == Some{t2} : Maybe<Bk.Term>};
              h)})
    case True{} None{} False{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Let{q, v, f}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

def BP.step_opt.tup(
  +ds: List<&2, Bk.Def>, +fuel: U32, +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +t2: Bk.Term,
  live: Bool, sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>,
  hlq: {El.Quan.live(q) == live : Bool},
  hsa: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), a) == sa : Maybe<Bk.Term>},
  hva: {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}) == va : Bool},
  hsb: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), b) == sb : Maybe<Bk.Term>},
  iha: @+a2: Bk.Term -> {El.Eval.step(Opt.Opt.book_safe(fuel, ds), a) == Some{a2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, a) == Some{a2} : Maybe<Bk.Term>}>,
  ihb: @+b2: Bk.Term -> {El.Eval.step(Opt.Opt.book_safe(fuel, ds), b) == Some{b2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, b) == Some{b2} : Maybe<Bk.Term>}>,
  h: {El.Eval.step.tup(q, a, b, live, sa, va, sb) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>:
  match live sa va sb:
    case False{} _ _ Some{+b2}:
      BP.lift_step_sim(ds, BP.Ctx.tup_b{q, a}, Inl{hlq}, b, b2, t2,
        BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a, b2}, t2, h), ihb(b2, hsb))
    case False{} _ _ None{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))
    case True{} Some{+a2} _ _:
      BP.lift_step_sim(ds, BP.Ctx.tup_a{q, b}, hlq, a, a2, t2,
        BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a2, b}, t2, h), iha(a2, hsa))
    case True{} None{} True{} Some{+b2}:
      BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{},
        Equal.trans(Bool, El.Eval.vals(ds, a, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), True{},
          Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), El.Eval.vals(ds, a, False{}), BP.vals_opt_eq(fuel, ds, a, False{})), hva),
        Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
        hva1 => hva2 =>
          BP.lift_step_sim(ds, BP.Ctx.tup_b{q, a}, Inr{Tuple{BP.val_no_step(ds, a)(hva1), hva2}}, b, b2, t2,
            BP.some1_inj(Bk.Term, Bk.Term.Tup{q, a, b2}, t2, h), ihb(b2, hsb)))
    case True{} None{} True{} None{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))
    case True{} None{} False{} _:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Tup{q, a, b}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

def BP.step_opt.rwt(
  +ds: List<&2, Bk.Def>, +fuel: U32, +e: Bk.Term, +P: Bk.Term, +f: Bk.Term, +t2: Bk.Term,
  se: Maybe<Bk.Term>, ve: Bool,
  hse: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), e) == se : Maybe<Bk.Term>},
  hve: {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), e, False{}) == ve : Bool},
  ihe: @+e2: Bk.Term -> {El.Eval.step(Opt.Opt.book_safe(fuel, ds), e) == Some{e2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, e) == Some{e2} : Maybe<Bk.Term>}>,
  h: {El.Eval.step.rwt(e, P, f, se, ve) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Rwt{e, P, f}) == Some{t2} : Maybe<Bk.Term>}>:
  match se ve:
    case Some{+e2} _:
      BP.lift_step_sim(ds, BP.Ctx.rwt_e{P, f}, Unit{}, e, e2, t2,
        BP.some1_inj(Bk.Term, Bk.Term.Rwt{e2, P, f}, t2, h), ihe(e2, hse))
    case None{} True{}:
      BP.dup_eq(Bool, El.Eval.vals(ds, e, False{}), True{},
        Equal.trans(Bool, El.Eval.vals(ds, e, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), e, False{}), True{},
          Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), e, False{}), El.Eval.vals(ds, e, False{}), BP.vals_opt_eq(fuel, ds, e, False{})), hve),
        Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Rwt{e, P, f}) == Some{t2} : Maybe<Bk.Term>}>)(
        hve1 => hve2 =>
          Tuple{0n,
            (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, e), None{}, BP.val_no_step(ds, e)(hve1)) :
              {El.Eval.step.rwt(e, P, f, _, El.Eval.vals(ds, e, False{})) == Some{t2} : Maybe<Bk.Term>};
              %Equal.sym(Bool, El.Eval.vals(ds, e, False{}), True{}, hve2) :
                {El.Eval.step.rwt(e, P, f, None{}, _) == Some{t2} : Maybe<Bk.Term>};
              h)})
    case None{} False{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Rwt{e, P, f}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

def BP.step_opt.min(
  +ds: List<&2, Bk.Def>, +fuel: U32, +a: Bk.Term, +b: Bk.Term, +t2: Bk.Term,
  sa: Maybe<Bk.Term>, va: Bool, sb: Maybe<Bk.Term>, vb: Bool,
  hsa: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), a) == sa : Maybe<Bk.Term>},
  hva: {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}) == va : Bool},
  hsb: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), b) == sb : Maybe<Bk.Term>},
  hvb: {El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}) == vb : Bool},
  iha: @+a2: Bk.Term -> {El.Eval.step(Opt.Opt.book_safe(fuel, ds), a) == Some{a2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, a) == Some{a2} : Maybe<Bk.Term>}>,
  ihb: @+b2: Bk.Term -> {El.Eval.step(Opt.Opt.book_safe(fuel, ds), b) == Some{b2} : Maybe<Bk.Term>} ->
    Sigma<Nat, m => {El.Eval.steps(1n+m, ds, b) == Some{b2} : Maybe<Bk.Term>}>,
  h: {El.Eval.step.min(a, b, sa, va, sb, vb, El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>}
) -> Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>:
  match sa va sb vb:
    case Some{+a2} _ _ _:
      BP.lift_step_sim(ds, BP.Ctx.min_a{b}, Unit{}, a, a2, t2,
        BP.some1_inj(Bk.Term, Bk.Term.Min{a2, b}, t2, h), iha(a2, hsa))
    case None{} False{} _ _:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))
    case None{} True{} Some{+b2} _:
      BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{},
        Equal.trans(Bool, El.Eval.vals(ds, a, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), True{},
          Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), El.Eval.vals(ds, a, False{}), BP.vals_opt_eq(fuel, ds, a, False{})), hva),
        Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
        hva1 => hva2 =>
          BP.lift_step_sim(ds, BP.Ctx.min_b{a}, Tuple{BP.val_no_step(ds, a)(hva1), hva2}, b, b2, t2,
            BP.some1_inj(Bk.Term, Bk.Term.Min{a, b2}, t2, h), ihb(b2, hsb)))
    case None{} True{} None{} True{}:
      BP.dup_eq(Bool, El.Eval.vals(ds, a, False{}), True{},
        Equal.trans(Bool, El.Eval.vals(ds, a, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), True{},
          Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}), El.Eval.vals(ds, a, False{}), BP.vals_opt_eq(fuel, ds, a, False{})), hva),
        Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
        hva1 => hva2 =>
          BP.dup_eq(Bool, El.Eval.vals(ds, b, False{}), True{},
            Equal.trans(Bool, El.Eval.vals(ds, b, False{}), El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}), True{},
              Equal.sym(Bool, El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}), El.Eval.vals(ds, b, False{}), BP.vals_opt_eq(fuel, ds, b, False{})), hvb),
            Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>)(
            hvb1 => hvb2 =>
              Tuple{0n,
                (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, a), None{}, BP.val_no_step(ds, a)(hva1)) :
                  {El.Eval.step.min(a, b, _, El.Eval.vals(ds, a, False{}), El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>};
                  %Equal.sym(Bool, El.Eval.vals(ds, a, False{}), True{}, hva2) :
                    {El.Eval.step.min(a, b, None{}, _, El.Eval.step(ds, b), El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>};
                  %Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, b), None{}, BP.val_no_step(ds, b)(hvb1)) :
                    {El.Eval.step.min(a, b, None{}, True{}, _, El.Eval.vals(ds, b, False{}), El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>};
                  %Equal.sym(Bool, El.Eval.vals(ds, b, False{}), True{}, hvb2) :
                    {El.Eval.step.min(a, b, None{}, True{}, None{}, _, El.Eval.meet(a, b)) == Some{t2} : Maybe<Bk.Term>};
                  h)}))
    case None{} True{} None{} False{}:
      Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Min{a, b}) == Some{t2} : Maybe<Bk.Term>}>,
        (%h : OPr.SP.is_none_1(_); Unit{}))

# Single-step simulation: EVERY step in Opt.book_safe(fuel, ds) is >= 1 steps in ds!
def BP.step_opt_sim(+ds: List<&2, Bk.Def>, +fuel: U32, t: Bk.Term, +t2: Bk.Term) ->
  {El.Eval.step(Opt.Opt.book_safe(fuel, ds), t) == Some{t2} : Maybe<Bk.Term>} ->
  Sigma<Nat, m => {El.Eval.steps(1n+m, ds, t) == Some{t2} : Maybe<Bk.Term>}>:
  match t:
    case Bk.Term.Ann{x, _}:
      h => Tuple{0n, h}
    case Bk.Term.Ref{+k}:
      h => BP.call_to_step_sim(ds, Bk.Term.Ref{k}, t2, +u => hc => hc,
        BP.call_opt_sim(ds, fuel, Bk.Term.Ref{k}, t2, h))
    case Bk.Term.App{+q, +f, +x}:
      h => BP.step_opt.app(ds, fuel, q, f, x, t2,
        El.Eval.step(Opt.Opt.book_safe(fuel, ds), f),
        El.Eval.vals(Opt.Opt.book_safe(fuel, ds), f, False{}),
        El.Quan.live(q),
        El.Eval.step(Opt.Opt.book_safe(fuel, ds), x),
        El.Eval.vals(Opt.Opt.book_safe(fuel, ds), x, False{}),
        {==}, {==}, {==}, {==}, {==},
        +f2 => hf => BP.step_opt_sim(ds, fuel, f, f2)(hf),
        +x2 => hx => BP.step_opt_sim(ds, fuel, x, x2)(hx),
        h)
    case Bk.Term.Let{+q, +v, +f}:
      h => BP.step_opt.let(ds, fuel, q, v, f, t2,
        El.Quan.live(q),
        El.Eval.step(Opt.Opt.book_safe(fuel, ds), v),
        El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}),
        {==}, {==}, {==},
        +v2 => hv => BP.step_opt_sim(ds, fuel, v, v2)(hv),
        h)
    case Bk.Term.Tup{+q, +a, +b}:
      h => BP.step_opt.tup(ds, fuel, q, a, b, t2,
        El.Quan.live(q),
        El.Eval.step(Opt.Opt.book_safe(fuel, ds), a),
        El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}),
        El.Eval.step(Opt.Opt.book_safe(fuel, ds), b),
        {==}, {==}, {==}, {==},
        +a2 => ha => BP.step_opt_sim(ds, fuel, a, a2)(ha),
        +b2 => hb => BP.step_opt_sim(ds, fuel, b, b2)(hb),
        h)
    case Bk.Term.Rwt{+e, +P, +f}:
      h => BP.step_opt.rwt(ds, fuel, e, P, f, t2,
        El.Eval.step(Opt.Opt.book_safe(fuel, ds), e),
        El.Eval.vals(Opt.Opt.book_safe(fuel, ds), e, False{}),
        {==}, {==},
        +e2 => he => BP.step_opt_sim(ds, fuel, e, e2)(he),
        h)
    case Bk.Term.Min{+a, +b}:
      h => BP.step_opt.min(ds, fuel, a, b, t2,
        El.Eval.step(Opt.Opt.book_safe(fuel, ds), a),
        El.Eval.vals(Opt.Opt.book_safe(fuel, ds), a, False{}),
        El.Eval.step(Opt.Opt.book_safe(fuel, ds), b),
        El.Eval.vals(Opt.Opt.book_safe(fuel, ds), b, False{}),
        {==}, {==}, {==}, {==},
        +a2 => ha => BP.step_opt_sim(ds, fuel, a, a2)(ha),
        +b2 => hb => BP.step_opt_sim(ds, fuel, b, b2)(hb),
        h)
    case Bk.Term.Var{i}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Var{i}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Typ{q}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Typ{q}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.All{q, A, B}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.All{q, A, B}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Lam{q, f}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Lam{q, f}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Sig{q, A, B}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Sig{q, A, B}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Prj{g}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Prj{g}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Enu{ks}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Enu{ks}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Lab{k}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Lab{k}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Mat{k, g, mm}: h => Empty.absurd(Sigma<Nat, n => {El.Eval.steps(1n+n, ds, Bk.Term.Mat{k, g, mm}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Efq{}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Efq{}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Eql{a, b, T}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Eql{a, b, T}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))
    case Bk.Term.Rfl{}: h => Empty.absurd(Sigma<Nat, m => {El.Eval.steps(1n+m, ds, Bk.Term.Rfl{}) == Some{t2} : Maybe<Bk.Term>}>, (%h : OPr.SP.is_none_1(_); Unit{}))

def BP.steps_opt.join(
  +ds: List<&2, Bk.Def>, +t: Bk.Term, +t1: Bk.Term, +v: Bk.Term,
  s1: Sigma<Nat, m1 => {El.Eval.steps(1n+m1, ds, t) == Some{t1} : Maybe<Bk.Term>}>,
  s2: Sigma<Nat, n2 => {El.Eval.steps(n2, ds, t1) == Some{v} : Maybe<Bk.Term>}>
) -> Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>:
  match s1 s2:
    case Tuple{+m1, h1} Tuple{+n2, h2}:
      Tuple{Nat.add(1n+m1, n2), OPr.SP.eval_run_add(1n+m1, n2, ds, Some{t}, t1, Some{v})(h1, h2)}

def BP.steps_opt.next(
  +ds: List<&2, Bk.Def>, +fuel: U32, +m: Nat, +t: Bk.Term, +v: Bk.Term,
  st: Maybe<Bk.Term>, hst: {El.Eval.step(Opt.Opt.book_safe(fuel, ds), t) == st : Maybe<Bk.Term>},
  ih: @+t1: Bk.Term -> {El.Eval.steps(m, Opt.Opt.book_safe(fuel, ds), t1) == Some{v} : Maybe<Bk.Term>} ->
    Sigma<Nat, n => {El.Eval.steps(n, ds, t1) == Some{v} : Maybe<Bk.Term>}>
) ->
  {El.Eval.run(m, Opt.Opt.book_safe(fuel, ds), El.Eval.step(Opt.Opt.book_safe(fuel, ds), t)) == Some{v} : Maybe<Bk.Term>} ->
  Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>:
  match st:
    case None{}:
      h =>
        Empty.absurd(Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>,
          (%BP.run_none(m, Opt.Opt.book_safe(fuel, ds), v,
            Equal.trans(Maybe<Bk.Term>,
              El.Eval.run(m, Opt.Opt.book_safe(fuel, ds), None{}),
              El.Eval.run(m, Opt.Opt.book_safe(fuel, ds), El.Eval.step(Opt.Opt.book_safe(fuel, ds), t)),
              Some{v},
              Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, Opt.Opt.book_safe(fuel, ds), r),
                None{}, El.Eval.step(Opt.Opt.book_safe(fuel, ds), t),
                Equal.sym(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), t), None{}, hst)), h)) : OPr.SP.is_none_1(_); Unit{}))
    case Some{+t1}:
      h =>
        BP.dup_eq(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), t), Some{t1}, hst,
          Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>)(
          hst1 => hst2 =>
            BP.steps_opt.join(ds, t, t1, v,
              BP.step_opt_sim(ds, fuel, t, t1)(hst1),
              ih(t1, Equal.trans(Maybe<Bk.Term>,
                El.Eval.run(m, Opt.Opt.book_safe(fuel, ds), Some{t1}),
                El.Eval.run(m, Opt.Opt.book_safe(fuel, ds), El.Eval.step(Opt.Opt.book_safe(fuel, ds), t)),
                Some{v},
                Equal.cong(Maybe<Bk.Term>, Maybe<Bk.Term>, r => El.Eval.run(m, Opt.Opt.book_safe(fuel, ds), r),
                  Some{t1}, El.Eval.step(Opt.Opt.book_safe(fuel, ds), t),
                  Equal.sym(Maybe<Bk.Term>, El.Eval.step(Opt.Opt.book_safe(fuel, ds), t), Some{t1}, hst2)), h))))

# MAIN THEOREM 1: Whole-book Opt.book_safe(fuel, ds) preserves Eval.steps soundness
# for EVERY book ds (typed or untyped, stuck or looping) and EVERY compiler_opt_fuel!
def BP.book_safe_sound(k: Nat, +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +v: Bk.Term) ->
  {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == Some{v} : Maybe<Bk.Term>} ->
  Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>:
  match k:
    case 0n:
      h => Tuple{0n, h}
    case 1n+(+m):
      BP.steps_opt.next(ds, fuel, m, t, v, El.Eval.step(Opt.Opt.book_safe(fuel, ds), t), {==},
        +t1 => h1 => BP.book_safe_sound(m, ds, fuel, t1, v)(h1))

def BP.is_none_2(m: Maybe<&2, List<&2, Word(8n)>>) -> Type:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def BP.result_sound.pack(
  +ds: List<&2, Bk.Def>, +fuel: U32, +t: Bk.Term, +v: Bk.Term, +o: List<&2, Word(8n)>,
  hres: {Pg.Program.result.if(El.Eval.vals(Opt.Opt.book_safe(fuel, ds), v, False{}), v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>},
  sub: Sigma<Nat, n => {El.Eval.steps(n, ds, t) == Some{v} : Maybe<Bk.Term>}>
) -> Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match sub:
    case Tuple{+n, hn}:
      Tuple{n,
        (%Equal.sym(Maybe<Bk.Term>, El.Eval.steps(n, ds, t), Some{v}, hn) :
          {Pg.Program.result(ds, _) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
          %BP.vals_opt_eq(fuel, ds, v, False{}) :
            {Pg.Program.result.if(_, v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>};
          hres)}

def BP.result_sound.of(
  +ds: List<&2, Bk.Def>, +fuel: U32, +k: Nat, +t: Bk.Term, +o: List<&2, Word(8n)>,
  r: Maybe<Bk.Term>, hr: {El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), t) == r : Maybe<Bk.Term>},
  hres: {Pg.Program.result(Opt.Opt.book_safe(fuel, ds), r) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  match r:
    case None{}:
      Empty.absurd(Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, t)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>,
        (%hres : BP.is_none_2(_); Unit{}))
    case Some{+v}:
      BP.result_sound.pack(ds, fuel, t, v, o, hres, BP.book_safe_sound(k, ds, fuel, t, v)(hr))

# MAIN THEOREM 2: Whole-book Opt.book_safe(fuel, ds) preserves Program.result
# (no_wrong_result for every book ds, input i, and compiler_opt_fuel!)
def BP.book_safe_result_sound(
  +ds: List<&2, Bk.Def>, +fuel: U32, +i: List<&2, Word(8n)>, +k: Nat, +o: List<&2, Word(8n)>,
  hres: {Pg.Program.result(Opt.Opt.book_safe(fuel, ds), El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
) -> Sigma<Nat, n => {Pg.Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}>:
  BP.result_sound.of(ds, fuel, k, Pg.Program.start(i), o,
    El.Eval.steps(k, Opt.Opt.book_safe(fuel, ds), Pg.Program.start(i)), {==}, hres)
