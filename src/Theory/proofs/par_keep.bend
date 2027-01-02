import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Solver/Core/proofs/refs.bend as Rf
import ../impl.bend as Th
import ./act.bend as At
import ./meta_par.bend as MP

# What a step keeps
# =================
#
# A condition on terms that is asked of each part, and that an instance and the meet of two quantities keep, holds after a
# step when it holds before, if the step from a def to its body keeps it (keep). Each rule is asked once: what it takes
# from the condition of its term (lhs) and gives to the condition of its result (rhs).

# Conditions
# ----------

# names: each name of the term passes the test
type Kept is Data:
  Kept.names{e: Rf.Test}

def ok(k: Kept, +t: Bk.Term, +d: Nat) -> Bool:
  match k:
    case Kept.names{e}:
      Rf.Test.term(e, t)

def Ok(+k: Kept, +t: Bk.Term, +d: Nat) -> Data:
  K.Yes(ok(k, t, d))

def ok_lab(k: Kept, +j: List<&2, Word(8n)>, +d: Nat) -> Ok(k, Bk.Term.Lab{j}, d):
  match k:
    case Kept.names{e}:
      Rf.parts(e, Bk.Term.Lab{j})

def ok1(k: Kept, f: At.F1, +a: Bk.Term, +d: Nat) -> {ok(k, At.of1(f, a), d) == ok(k, a, At.up1(f, d)) : Bool}:
  match k f:
    case Kept.names{e} At.F1.typ{}:
      Rf.parts(e, Bk.Term.Typ{a})
    case Kept.names{e} At.F1.lam{+q}:
      Rf.parts(e, Bk.Term.Lam{q, a})
    case Kept.names{e} At.F1.prj{}:
      Rf.parts(e, Bk.Term.Prj{a})

def ok2(k: Kept, f: At.F2, +a: Bk.Term, +b: Bk.Term, +d: Nat) -> {ok(k, At.of2(f, a, b), d) == Bool.and(ok(k, a, d), ok(k, b, At.up2(f, d))) : Bool}:
  match k f:
    case Kept.names{e} At.F2.ann{}:
      Rf.parts(e, Bk.Term.Ann{a, b})
    case Kept.names{e} At.F2.let{+q}:
      Rf.parts(e, Bk.Term.Let{q, a, b})
    case Kept.names{e} At.F2.min{}:
      Rf.parts(e, Bk.Term.Min{a, b})
    case Kept.names{e} At.F2.all{+q}:
      Rf.parts(e, Bk.Term.All{q, a, b})
    case Kept.names{e} At.F2.app{+q}:
      Rf.parts(e, Bk.Term.App{q, a, b})
    case Kept.names{e} At.F2.sig{+q}:
      Rf.parts(e, Bk.Term.Sig{q, a, b})
    case Kept.names{e} At.F2.tup{+q}:
      Rf.parts(e, Bk.Term.Tup{q, a, b})
    case Kept.names{e} At.F2.mat{+j}:
      Rf.parts(e, Bk.Term.Mat{j, a, b})

def ok3(k: Kept, f: At.F3, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +d: Nat) -> {ok(k, At.of3(f, a, b, c), d) == Bool.and(ok(k, a, d), Bool.and(ok(k, b, At.up3(f, d)), ok(k, c, d))) : Bool}:
  match k f:
    case Kept.names{e} At.F3.eql{}:
      Rf.parts(e, Bk.Term.Eql{a, b, c})
    case Kept.names{e} At.F3.rwt{}:
      Rf.parts(e, Bk.Term.Rwt{a, b, c})

# the parts of a term of two parts, and the term from its parts
def two(+k: Kept, +f: At.F2, +a: Bk.Term, +b: Bk.Term, +d: Nat, h: Ok(k, At.of2(f, a, b), d)) -> K.Yes(Bool.and(ok(k, a, d), ok(k, b, At.up2(f, d)))):
  %ok2(k, f, a, b, d) : K.Yes(_)
  h

def two.of(+k: Kept, +f: At.F2, +a: Bk.Term, +b: Bk.Term, +d: Nat, ha: Ok(k, a, d), hb: Ok(k, b, At.up2(f, d))) -> Ok(k, At.of2(f, a, b), d):
  %Equal.sym(Bool, ok(k, At.of2(f, a, b), d), Bool.and(ok(k, a, d), ok(k, b, At.up2(f, d))), ok2(k, f, a, b, d)) : K.Yes(_)
  K.and.i(ok(k, a, d), ok(k, b, At.up2(f, d)), ha, hb)

def two.l(+k: Kept, +f: At.F2, +a: Bk.Term, +b: Bk.Term, +d: Nat, h: Ok(k, At.of2(f, a, b), d)) -> Ok(k, a, d):
  K.and.l(ok(k, a, d), ok(k, b, At.up2(f, d)), two(k, f, a, b, d, h))

def two.r(+k: Kept, +f: At.F2, +a: Bk.Term, +b: Bk.Term, +d: Nat, h: Ok(k, At.of2(f, a, b), d)) -> Ok(k, b, At.up2(f, d)):
  K.and.r(ok(k, a, d), ok(k, b, At.up2(f, d)), two(k, f, a, b, d, h))

def one(+k: Kept, +f: At.F1, +a: Bk.Term, +d: Nat, h: Ok(k, At.of1(f, a), d)) -> Ok(k, a, At.up1(f, d)):
  %ok1(k, f, a, d) : K.Yes(_)
  h

def one.of(+k: Kept, +f: At.F1, +a: Bk.Term, +d: Nat, h: Ok(k, a, At.up1(f, d))) -> Ok(k, At.of1(f, a), d):
  %h : {ok(k, At.of1(f, a), d) == _ : Bool}
  ok1(k, f, a, d)

# Instances and meets
# -------------------

def inst(k: Kept, +f: Bk.Term, +v: Bk.Term, +d: Nat, +hf: Ok(k, f, 1n+d), +hv: Ok(k, v, d)) -> Ok(k, Ev.Term.inst(f, v), d):
  match k:
    case Kept.names{+e}:
      Rf.inst_ok(f, v, e, hf, hv)

def qmin(+k: Kept, +a: Bk.Term, +b: Bk.Term, +d: Nat, ha: Ok(k, a, d), hb: Ok(k, b, d), v: MP.QV<a, b>) -> Ok(k, Th.Term.qmin(a, b), d):
  match v:
    case MP.QV.l2{ea}:
      %ea : K.Yes(ok(k, Th.Term.qmin(_, b), d))
      hb
    case MP.QV.r2{eb}:
      %eb : K.Yes(ok(k, Th.Term.qmin(a, _), d))
      %MP.qmin_r2(a) : K.Yes(ok(k, _, d))
      ha
    case MP.QV.l0{ea}:
      %ea : K.Yes(ok(k, Th.Term.qmin(_, b), d))
      %MP.qmin_l0(b) : K.Yes(ok(k, _, d))
      ok_lab(k, Ev.Quan.name(Bk.Quan.Q0{}), d)
    case MP.QV.r0{eb}:
      %eb : K.Yes(ok(k, Th.Term.qmin(a, _), d))
      %MP.qmin_r0(a) : K.Yes(ok(k, _, d))
      ok_lab(k, Ev.Quan.name(Bk.Quan.Q0{}), d)
    case MP.QV.b1{ea, eb}:
      %ea : K.Yes(ok(k, Th.Term.qmin(_, b), d))
      %eb : K.Yes(ok(k, Th.Term.qmin(Th.Term.quan(Bk.Quan.Q1{}), _), d))
      ok_lab(k, Ev.Quan.name(Bk.Quan.Q1{}), d)
    case MP.QV.min{e}:
      %e : K.Yes(ok(k, _, d))
      two.of(k, At.F2.min{}, a, b, d, ha, hb)

# Rules
# -----

def lhs0(r: MP.R0, +k: Kept, +a: Bk.Term, +d: Nat, +h: Ok(k, MP.Lhs0(r, a), d)) -> Ok(k, a, d):
  match r:
    case MP.R0.unann{+T}:
      two.l(k, At.F2.ann{}, a, T, d, h)
    case MP.R0.hit{+q, +j, +m}:
      two.l(k, At.F2.mat{j}, a, m, d, two.l(k, At.F2.app{q}, Bk.Term.Mat{j, a, m}, Bk.Term.Lab{j}, d, h))
    case MP.R0.cast{+P}:
      K.and.r(ok(k, P, 2n+d), ok(k, a, d), K.and.r(ok(k, Bk.Term.Rfl{}, d), Bool.and(ok(k, P, 2n+d), ok(k, a, d)), (%ok3(k, At.F3.rwt{}, Bk.Term.Rfl{}, P, a, d) : K.Yes(_); h)))

def lhs1(r: MP.R1, +k: Kept, +a: Bk.Term, +d: Nat, +h: Ok(k, MP.Lhs1(r, a), d)) -> Ok(k, a, MP.in1(r, d)):
  match r:
    case MP.R1.typ{}:
      one(k, At.F1.typ{}, a, d, h)
    case MP.R1.prj{}:
      one(k, At.F1.prj{}, a, d, h)
    case MP.R1.lam{+q, _, _}:
      one(k, At.F1.lam{q}, a, d, h)
    case MP.R1.miss{+q, +i, +j, +g, _}:
      two.r(k, At.F2.mat{j}, g, a, d, two.l(k, At.F2.app{q}, Bk.Term.Mat{j, g, a}, Bk.Term.Lab{i}, d, h))

def rhs1(r: MP.R1, +k: Kept, +a: Bk.Term, +d: Nat, +h: Ok(k, a, MP.in1(r, d))) -> Ok(k, MP.Rhs1(r, a), d):
  match r:
    case MP.R1.typ{}:
      one.of(k, At.F1.typ{}, a, d, h)
    case MP.R1.prj{}:
      one.of(k, At.F1.prj{}, a, d, h)
    case MP.R1.lam{_, +p, _}:
      one.of(k, At.F1.lam{p}, a, d, h)
    case MP.R1.miss{+q, +i, _, _, _}:
      two.of(k, At.F2.app{q}, a, Bk.Term.Lab{i}, d, h, ok_lab(k, i, d))

def lhs2(r: MP.R2, +k: Kept, +a: Bk.Term, +b: Bk.Term, +d: Nat, +h: Ok(k, MP.Lhs2(r, a, b), d)) -> K.Yes(Bool.and(ok(k, a, d), ok(k, b, MP.in2(r, d)))):
  match r:
    case MP.R2.same{+f}:
      two(k, f, a, b, d, h)
    case MP.R2.unlet{+q}:
      two(k, At.F2.let{q}, a, b, d, h)
    case MP.R2.beta{+q, +p}:
      K.and.i(ok(k, a, d), ok(k, b, 1n+d), two.r(k, At.F2.app{q}, Bk.Term.Lam{p, b}, a, d, h), one(k, At.F1.lam{p}, b, d, two.l(k, At.F2.app{q}, Bk.Term.Lam{p, b}, a, d, h)))
    case MP.R2.meet{}:
      two(k, At.F2.min{}, a, b, d, h)

def rhs2(r: MP.R2, +k: Kept, +a: Bk.Term, +b: Bk.Term, +d: Nat, ha: Ok(k, a, d), hb: Ok(k, b, MP.in2(r, d))) -> Ok(k, MP.Rhs2(r, a, b), d):
  match r:
    case MP.R2.same{+f}:
      two.of(k, f, a, b, d, ha, hb)
    case MP.R2.unlet{_}:
      inst(k, b, a, d, hb, ha)
    case MP.R2.beta{_, _}:
      inst(k, b, a, d, hb, ha)
    case MP.R2.meet{}:
      qmin(k, a, b, d, ha, hb, MP.QV.of(a, b))
def lhs3(r: MP.R3, +k: Kept, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +d: Nat, +h: Ok(k, MP.Lhs3(r, a, b, c), d)) -> K.Yes(Bool.and(ok(k, a, d), Bool.and(ok(k, b, MP.in3(r, d)), ok(k, c, d)))):
  match r:
    case MP.R3.same{+f}:
      %ok3(k, f, a, b, c, d) : K.Yes(_)
      h
    case MP.R3.split{+q, +r0}:
      K.and.i(ok(k, a, d), Bool.and(ok(k, b, d), ok(k, c, d)), one(k, At.F1.prj{}, a, d, two.l(k, At.F2.app{q}, Bk.Term.Prj{a}, Bk.Term.Tup{r0, b, c}, d, h)), two(k, At.F2.tup{r0}, b, c, d, two.r(k, At.F2.app{q}, Bk.Term.Prj{a}, Bk.Term.Tup{r0, b, c}, d, h)))

def rhs3(r: MP.R3, +k: Kept, +a: Bk.Term, +b: Bk.Term, +c: Bk.Term, +d: Nat, ha: Ok(k, a, d), hb: Ok(k, b, MP.in3(r, d)), hc: Ok(k, c, d)) -> Ok(k, MP.Rhs3(r, a, b, c), d):
  match r:
    case MP.R3.same{+f}:
      -t1 = Bool.and(ok(k, b, At.up3(f, d)), ok(k, c, d))
      %Equal.sym(Bool, ok(k, At.of3(f, a, b, c), d), Bool.and(ok(k, a, d), t1), ok3(k, f, a, b, c, d)) : K.Yes(_)
      K.and.i(ok(k, a, d), t1, ha, K.and.i(ok(k, b, At.up3(f, d)), ok(k, c, d), hb, hc))
    case MP.R3.split{+q, +r0}:
      two.of(k, At.F2.app{q}, Bk.Term.App{Ev.Quan.fld(r0, q), a, b}, c, d, two.of(k, At.F2.app{Ev.Quan.fld(r0, q)}, a, b, d, ha, hb), hc)

# A step
# ------

def keep(~X: List<&2, Bk.Def> -> Data, ~k: @-ds: List<&2, Bk.Def> -> @x: X(ds) -> Kept, ~body: @+ds: List<&2, Bk.Def> -> @+x: X(ds) -> @-u: Bk.Term -> @+s: MP.Body<ds, u> -> @+d: Nat -> @h: Ok(k(ds, x), MP.Body.ref(ds, u, s), d) -> Ok(k(ds, x), u, d), +ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, s: MP.Step<ds, t, u>, +x: X(ds), +d: Nat, +h: Ok(k(ds, x), t, d)) -> Ok(k(ds, x), u, d):
  match s:
    case MP.Step.leaf{+w, +et, +eu}:
      %Equal.sym(Bk.Term, u, At.Leaf.tm(w), eu) : Ok(k(ds, x), _, d)
      %et : Ok(k(ds, x), _, d)
      h
    case MP.Step.form{+f, +et, +eu}:
      %Equal.sym(Bk.Term, u, At.of0(f), eu) : Ok(k(ds, x), _, d)
      %et : Ok(k(ds, x), _, d)
      h
    case MP.Step.delta{+j, +n, +T, +o, +eg, +ec, +et}:
      body(ds, x, u, MP.Body{j, n, T, o, eg, ec}, d, (%et : Ok(k(ds, x), _, d); h))
    case MP.Step.to{+r, +a, pa, +et}:
      keep(~X, ~k, ~body, ds, a, u, pa, x, d, lhs0(r, k(ds, x), a, d, (%et : Ok(k(ds, x), _, d); h)))
    case MP.Step.one{+r, +a, +a2, pa, +et, +eu}:
      %Equal.sym(Bk.Term, u, MP.Rhs1(r, a2), eu) : Ok(k(ds, x), _, d)
      rhs1(r, k(ds, x), a2, d, keep(~X, ~k, ~body, ds, a, a2, pa, x, MP.in1(r, d), lhs1(r, k(ds, x), a, d, (%et : Ok(k(ds, x), _, d); h))))
    case MP.Step.two{+r, +a, +a2, +b, +b2, pa, pb, +et, +eu}:
      +p = lhs2(r, k(ds, x), a, b, d, (%et : Ok(k(ds, x), _, d); h))
      %Equal.sym(Bk.Term, u, MP.Rhs2(r, a2, b2), eu) : Ok(k(ds, x), _, d)
      rhs2(r, k(ds, x), a2, b2, d, keep(~X, ~k, ~body, ds, a, a2, pa, x, d, K.and.l(ok(k(ds, x), a, d), ok(k(ds, x), b, MP.in2(r, d)), p)), keep(~X, ~k, ~body, ds, b, b2, pb, x, MP.in2(r, d), K.and.r(ok(k(ds, x), a, d), ok(k(ds, x), b, MP.in2(r, d)), p)))
    case MP.Step.three{+r, +a, +a2, +b, +b2, +c, +c2, pa, pb, pc, +et, +eu}:
      -t1 = Bool.and(ok(k(ds, x), b, MP.in3(r, d)), ok(k(ds, x), c, d))
      +p = lhs3(r, k(ds, x), a, b, c, d, (%et : Ok(k(ds, x), _, d); h))
      +q = K.and.r(ok(k(ds, x), a, d), t1, p)
      %Equal.sym(Bk.Term, u, MP.Rhs3(r, a2, b2, c2), eu) : Ok(k(ds, x), _, d)
      rhs3(r, k(ds, x), a2, b2, c2, d, keep(~X, ~k, ~body, ds, a, a2, pa, x, d, K.and.l(ok(k(ds, x), a, d), t1, p)), keep(~X, ~k, ~body, ds, b, b2, pb, x, MP.in3(r, d), K.and.l(ok(k(ds, x), b, MP.in3(r, d)), ok(k(ds, x), c, d), q)), keep(~X, ~k, ~body, ds, c, c2, pc, x, d, K.and.r(ok(k(ds, x), b, MP.in3(r, d)), ok(k(ds, x), c, d), q)))
