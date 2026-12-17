# compiler: one round of Mach.round on a codegen state (cg.round.safe / cg.round.tot)
# ===================================================================================
#
# Loads the VM round law's proof (Machine/moves/round.bend) so that
# runs_as_eval can use Mv.round.sim live, and holds the lemmas that turn the
# codegen invariant into the VM one and back.

import Base
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/logic/spec.bend as Lg
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/routines/spec.bend as R
import ../Machine/memory/spec.bend as Me
import ../Machine/moves/spec.bend as Mv
import ../Machine/moves/round.bend as MvR
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Machine/shared.bend as K
import ../Machine/canon/spec.bend as C
import ../Machine/am/impl.bend as AP
import ../Machine/logic/impl.bend as LgP
import ./sem_spec.bend as SS

def sr.round(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS,
  +iv: {R.MInv(x, st, s) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s) == True{} : Bool},
  +cap: Nat, dp: Mv.Dispatch(extra, x, s, cap)) ->
  Lg.Tot.with(R.Funcs(extra), Mc.Mach.round(), st, Mv.Budget.c(x, st, s, cap), Mv.NextMC(x, st, s, cap), Mv.HaltM(x, s)):
  Mv.round.sim(extra, x, st, s, iv, ok, cap, dp)

# TermBound of a term in its frames gives TermBound of the term (sr.tb.plugs)
# ---------------------------------------------------------------------------

# copyable views (as runs_as_eval's cg.*.bang)
def sr.nat.bang(-P: Nat -> Type, n: Nat, f: @+x: Nat -> P(x)) -> P(n):
  match n:
    case 0n:
      f(0n)
    case 1n+p:
      sr.nat.bang(x => (@+y: Nat -> P(y)) -> P(1n+x), p, x => f1 => f1(1n+x))(f)

def sr.bool.bang(-P: Bool -> Type, b: Bool, f: @+x: Bool -> P(x)) -> P(b):
  match b:
    case False{}:
      f(False{})
    case True{}:
      f(True{})

def sr.word.bang(+k: Nat, -P: Word(k) -> Type, w: Word(k), f: @+x: Word(k) -> P(x)) -> P(w):
  match k:
    case 0n:
      match w:
        case WNil{}:
          f(WNil{})
    case 1n+p:
      match w:
        case WCon{b, r}:
          sr.bool.bang(b1 => (@+x: Word(1n+p) -> P(x)) -> P(WCon{b1, r}), b, b1 => f1 =>
            sr.word.bang(p, r1 => (@+x: Word(1n+p) -> P(x)) -> P(WCon{b1, r1}), r, r1 => f2 => f2(WCon{b1, r1}))(f1))(f)

def sr.name.bang(-P: List<&2, Word(8n)> -> Type, xs: List<&2, Word(8n)>, f: @+y: List<&2, Word(8n)> -> P(y)) -> P(xs):
  match xs:
    case Nil{}:
      f(Nil{})
    case Con{x, r}:
      sr.word.bang(8n, x1 => (@+y: List<&2, Word(8n)> -> P(y)) -> P(Con{x1, r}), x, x1 => f1 =>
        sr.name.bang(r1 => (@+y: List<&2, Word(8n)> -> P(y)) -> P(Con{x1, r1}), r, r1 => f2 => f2(Con{x1, r1}))(f1))(f)

def sr.names.bang(-P: List<&2, List<&2, Word(8n)>> -> Type, xs: List<&2, List<&2, Word(8n)>>,
  f: @+y: List<&2, List<&2, Word(8n)>> -> P(y)) -> P(xs):
  match xs:
    case Nil{}:
      f(Nil{})
    case Con{x, r}:
      sr.name.bang(x1 => (@+y: List<&2, List<&2, Word(8n)>> -> P(y)) -> P(Con{x1, r}), x, x1 => f1 =>
        sr.names.bang(r1 => (@+y: List<&2, List<&2, Word(8n)>> -> P(y)) -> P(Con{x1, r1}), r, r1 => f2 => f2(Con{x1, r1}))(f1))(f)

def sr.quan.bang(-P: Bk.Quan -> Type, q: Bk.Quan, f: @+y: Bk.Quan -> P(y)) -> P(q):
  match q:
    case Bk.Quan.Q0{}:
      f(Bk.Quan.Q0{})
    case Bk.Quan.Q1{}:
      f(Bk.Quan.Q1{})
    case Bk.Quan.Q2{}:
      f(Bk.Quan.Q2{})

def sr.term.bang(-P: Bk.Term -> Type, t: Bk.Term, f: @+y: Bk.Term -> P(y)) -> P(t):
  match t:
    case Bk.Term.Var{i}:
      sr.nat.bang(i1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Var{i1}), i, i1 => f1 => f1(Bk.Term.Var{i1}))(f)
    case Bk.Term.Ref{k}:
      sr.name.bang(k1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Ref{k1}), k, k1 => f1 => f1(Bk.Term.Ref{k1}))(f)
    case Bk.Term.Ann{a, b}:
      sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Ann{a1, b}), a, a1 => f1 =>
        sr.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Ann{a1, b1}), b, b1 => f2 => f2(Bk.Term.Ann{a1, b1}))(f1))(f)
    case Bk.Term.Let{q, a, b}:
      sr.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Let{q1, a, b}), q, q1 => f1 =>
        sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Let{q1, a1, b}), a, a1 => f2 =>
          sr.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Let{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Let{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Typ{a}:
      sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Typ{a1}), a, a1 => f1 => f1(Bk.Term.Typ{a1}))(f)
    case Bk.Term.Min{a, b}:
      sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Min{a1, b}), a, a1 => f1 =>
        sr.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Min{a1, b1}), b, b1 => f2 => f2(Bk.Term.Min{a1, b1}))(f1))(f)
    case Bk.Term.All{q, a, b}:
      sr.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.All{q1, a, b}), q, q1 => f1 =>
        sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.All{q1, a1, b}), a, a1 => f2 =>
          sr.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.All{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.All{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Lam{q, a}:
      sr.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Lam{q1, a}), q, q1 => f1 =>
        sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Lam{q1, a1}), a, a1 => f2 => f2(Bk.Term.Lam{q1, a1}))(f1))(f)
    case Bk.Term.App{q, a, b}:
      sr.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.App{q1, a, b}), q, q1 => f1 =>
        sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.App{q1, a1, b}), a, a1 => f2 =>
          sr.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.App{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.App{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Sig{q, a, b}:
      sr.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Sig{q1, a, b}), q, q1 => f1 =>
        sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Sig{q1, a1, b}), a, a1 => f2 =>
          sr.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Sig{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Sig{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Tup{q, a, b}:
      sr.quan.bang(q1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Tup{q1, a, b}), q, q1 => f1 =>
        sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Tup{q1, a1, b}), a, a1 => f2 =>
          sr.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Tup{q1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Tup{q1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Prj{a}:
      sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Prj{a1}), a, a1 => f1 => f1(Bk.Term.Prj{a1}))(f)
    case Bk.Term.Enu{ks}:
      sr.names.bang(ks1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Enu{ks1}), ks, ks1 => f1 => f1(Bk.Term.Enu{ks1}))(f)
    case Bk.Term.Lab{k}:
      sr.name.bang(k1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Lab{k1}), k, k1 => f1 => f1(Bk.Term.Lab{k1}))(f)
    case Bk.Term.Mat{k, a, b}:
      sr.name.bang(k1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Mat{k1, a, b}), k, k1 => f1 =>
        sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Mat{k1, a1, b}), a, a1 => f2 =>
          sr.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Mat{k1, a1, b1}), b, b1 => f3 => f3(Bk.Term.Mat{k1, a1, b1}))(f2))(f1))(f)
    case Bk.Term.Efq{}:
      f(Bk.Term.Efq{})
    case Bk.Term.Eql{a, b, c}:
      sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Eql{a1, b, c}), a, a1 => f1 =>
        sr.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Eql{a1, b1, c}), b, b1 => f2 =>
          sr.term.bang(c1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Eql{a1, b1, c1}), c, c1 => f3 => f3(Bk.Term.Eql{a1, b1, c1}))(f2))(f1))(f)
    case Bk.Term.Rfl{}:
      f(Bk.Term.Rfl{})
    case Bk.Term.Rwt{a, b, c}:
      sr.term.bang(a1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Rwt{a1, b, c}), a, a1 => f1 =>
        sr.term.bang(b1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Rwt{a1, b1, c}), b, b1 => f2 =>
          sr.term.bang(c1 => (@+y: Bk.Term -> P(y)) -> P(Bk.Term.Rwt{a1, b1, c1}), c, c1 => f3 => f3(Bk.Term.Rwt{a1, b1, c1}))(f2))(f1))(f)

def sr.le.z(k: Nat) -> {Nat.is_le(0n, k) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sr.le.add(a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      sr.le.z(b)
    case 1n+p:
      sr.le.add(p, b)

def sr.le.succ(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+_ 0n:
      K.bool.ff({Nat.is_le(a, 1n+b) == True{} : Bool}, h)
    case 1n+p 1n+q:
      sr.le.succ(p, q, h)

def sr.le.add_r(a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      LgP.lg.le_refl(b)
    case 1n+(+p):
      sr.le.succ(b, Nat.add(p, b), sr.le.add_r(p, b))

def sr.le.trans(a: Nat, b: Nat, c: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      sr.le.z(c)
    case 1n+p 0n _:
      K.bool.ff({Nat.is_le(1n+p, c) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n:
      K.bool.ff({False{} == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      sr.le.trans(p, q, r, h1, h2)

def sr.size.plug(fr: A.AF, +t: Bk.Term) -> {Nat.is_le(Pg.Term.size(t), Pg.Term.size(A.AF.plug(fr, t))) == True{} : Bool}:
  match fr:
    case A.AF{kind, _, _, +a, +b}:
      match kind:
        case A.FK.arg{}:
          sr.le.succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), sr.le.add(Pg.Term.size(t), Pg.Term.size(a)))
        case A.FK.val{}:
          sr.le.succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), sr.le.add(Pg.Term.size(t), Pg.Term.size(a)))
        case A.FK.fun{}:
          sr.le.succ(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(t)), sr.le.add_r(Pg.Term.size(a), Pg.Term.size(t)))
        case A.FK.let{}:
          sr.le.succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), sr.le.add(Pg.Term.size(t), Pg.Term.size(a)))
        case A.FK.tupb{}:
          sr.le.succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), sr.le.add(Pg.Term.size(t), Pg.Term.size(a)))
        case A.FK.tupa{}:
          sr.le.succ(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(t)), sr.le.add_r(Pg.Term.size(a), Pg.Term.size(t)))
        case A.FK.rwt{}:
          sr.le.succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(b))),
            sr.le.add(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(b))))
        case A.FK.minb{}:
          sr.le.succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), sr.le.add(Pg.Term.size(t), Pg.Term.size(a)))
        case A.FK.mina{}:
          sr.le.succ(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(t)), sr.le.add_r(Pg.Term.size(a), Pg.Term.size(t)))

def sr.size.plugs(fs: List<&2, A.AF>, +t: Bk.Term) -> {Nat.is_le(Pg.Term.size(t), Pg.Term.size(A.AF.plugs(fs, t))) == True{} : Bool}:
  match fs:
    case Nil{}:
      LgP.lg.le_refl(Pg.Term.size(t))
    case Con{+fr, +rest}:
      sr.le.trans(Pg.Term.size(t), Pg.Term.size(A.AF.plug(fr, t)), Pg.Term.size(A.AF.plugs(rest, A.AF.plug(fr, t))),
        sr.size.plug(fr, t), sr.size.plugs(rest, A.AF.plug(fr, t)))

# the head size of a peak
def sr.peak.size(n: Nat, +ds: List<&2, Bk.Def>, +t: Bk.Term, +u: Bk.Term, +s: Nat,
  +h: {SS.Eval.peak(ds, n, t, u, s) == True{} : Bool}) ->
  {Nat.is_le(Pg.Term.size(t), s) == True{} : Bool}:
  match n:
    case 0n:
      K.bool.and_l(Nat.is_le(Pg.Term.size(t), s), C.Term.is_eq(t, u), h)
    case 1n+p:
      K.bool.and_l(Nat.is_le(Pg.Term.size(t), s), SS.Eval.peak.step(El.Eval.step(ds, t), x => SS.Eval.peak(ds, p, x, u, s)), h)

def sr.TBBody(+ds: List<&2, Bk.Def>, +k2: Nat, +k: Nat, +t: Bk.Term, +S: Nat, -u: Bk.Term) -> Data:
  {Nat.is_le(k2, k) && SS.Eval.peak(ds, k2, t, u, S) && El.Eval.vals(ds, u, False{}) == True{} : Bool}

def sr.TB(+ds: List<&2, Bk.Def>, +k: Nat, +t: Bk.Term, +S: Nat) -> Type:
  &k2:Nat -> &u:Bk.Term ->
    {Nat.is_le(k2, k) && SS.Eval.peak(ds, k2, t, u, S) && El.Eval.vals(ds, u, False{}) == True{} : Bool}

def sr.none.t(m: Maybe<Bk.Term>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{_}:
      Unit

def sr.none.some(-a: Bk.Term, e: {None{} == Some{a} : Maybe<Bk.Term>}) -> Empty:
  %Equal.sym(Maybe<Bk.Term>, None{}, Some{a}, e) : sr.none.t(_)
  Unit{}

# a peak of 0 steps to a value v: the term is v, so a value
def sr.peak0.val(+ds: List<&2, Bk.Def>, +t: Bk.Term, +v: Bk.Term, +S: Nat,
  +hp: {SS.Eval.peak(ds, 0n, t, v, S) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) -> {El.Eval.vals(ds, t, False{}) == True{} : Bool}:
  +e = C.term.is_eq_ok(t, v, K.bool.and_r(Nat.is_le(Pg.Term.size(t), S), C.Term.is_eq(t, v), hp))
  Equal.trans(Bool, El.Eval.vals(ds, t, False{}), El.Eval.vals(ds, v, False{}), True{},
    Equal.cong(Bk.Term, Bool, z => El.Eval.vals(ds, z, False{}), t, v, e), hv)

# t a value: 0 steps
def sr.tbp.val(+ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, +k: Nat, +t: Bk.Term, +v: Bk.Term, +S: Nat,
  +hp: {SS.Eval.peak(ds, k, A.AF.plugs(fs, t), v, S) == True{} : Bool},
  +et: {El.Eval.vals(ds, t, False{}) == True{} : Bool}) -> sr.TB(ds, k, t, S):
  +hsz = sr.le.trans(Pg.Term.size(t), Pg.Term.size(A.AF.plugs(fs, t)), S, sr.size.plugs(fs, t),
    sr.peak.size(k, ds, A.AF.plugs(fs, t), v, S, hp))
  (0n, (t, K.bool.and_i(Nat.is_le(0n, k) && SS.Eval.peak(ds, 0n, t, t, S), El.Eval.vals(ds, t, False{}),
    K.bool.and_i(Nat.is_le(0n, k), SS.Eval.peak(ds, 0n, t, t, S), sr.le.z(k),
      K.bool.and_i(Nat.is_le(Pg.Term.size(t), S), C.Term.is_eq(t, t), hsz, C.term.is_eq_refl(t))), et)))

# plugs(fs, t) stuck: no peak to a value
def sr.tbp.stuck(+ds: List<&2, Bk.Def>, +k: Nat, +w: Bk.Term, +v: Bk.Term, +S: Nat,
  +hp: {SS.Eval.peak(ds, k, w, v, S) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  +sn: {El.Eval.step(ds, w) == None{} : Maybe<Bk.Term>},
  +vf: {El.Eval.vals(ds, w, False{}) == False{} : Bool}) -> Empty:
  match k:
    case 0n:
      K.bool.ff(Empty, Equal.trans(Bool, False{}, El.Eval.vals(ds, w, False{}), True{},
        Equal.sym(Bool, El.Eval.vals(ds, w, False{}), False{}, vf), sr.peak0.val(ds, w, v, S, hp, hv)))
    case 1n+p:
      +hs = K.bool.and_r(Nat.is_le(Pg.Term.size(w), S), SS.Eval.peak.step(El.Eval.step(ds, w), t2 => SS.Eval.peak(ds, p, t2, v, S)), hp)
      +ec = Equal.cong(Maybe<Bk.Term>, Bool, z => SS.Eval.peak.step(z, t2 => SS.Eval.peak(ds, p, t2, v, S)), El.Eval.step(ds, w), None{}, sn)
      K.bool.ff(Empty, Equal.trans(Bool, False{}, SS.Eval.peak.step(El.Eval.step(ds, w), t2 => SS.Eval.peak(ds, p, t2, v, S)), True{},
        Equal.sym(Bool, SS.Eval.peak.step(El.Eval.step(ds, w), t2 => SS.Eval.peak(ds, p, t2, v, S)), False{}, ec), hs))

def sr.tbp.stk(+ds: List<&2, Bk.Def>, +k: Nat, +w: Bk.Term, +v: Bk.Term, +S: Nat,
  +hp: {SS.Eval.peak(ds, k, w, v, S) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  stk: AP.am.Stk(ds, w)) -> Empty:
  match stk:
    case Tuple{+sn, +vf}:
      sr.tbp.stuck(ds, k, w, v, S, hp, hv, sn, vf)

def sr.tbp.lift2b(+ds: List<&2, Bk.Def>, +p: Nat, +t: Bk.Term, +t1: Bk.Term, +S: Nat,
  +es: {El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>},
  +hsz: {Nat.is_le(Pg.Term.size(t), S) == True{} : Bool}, +k2: Nat,
  +u: Bk.Term, +h: sr.TBBody(ds, k2, p, t1, S, u)) ->
  sr.TB(ds, 1n+p, t, S):
  +h12 = K.bool.and_l(Nat.is_le(k2, p) && SS.Eval.peak(ds, k2, t1, u, S), El.Eval.vals(ds, u, False{}), h)
  +hvu = K.bool.and_r(Nat.is_le(k2, p) && SS.Eval.peak(ds, k2, t1, u, S), El.Eval.vals(ds, u, False{}), h)
  +hle = K.bool.and_l(Nat.is_le(k2, p), SS.Eval.peak(ds, k2, t1, u, S), h12)
  +hpk = K.bool.and_r(Nat.is_le(k2, p), SS.Eval.peak(ds, k2, t1, u, S), h12)
  +hst = Equal.trans(Bool, SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, k2, t2, u, S)),
    SS.Eval.peak.step(Some{t1}, t2 => SS.Eval.peak(ds, k2, t2, u, S)), True{},
    Equal.cong(Maybe<Bk.Term>, Bool, z => SS.Eval.peak.step(z, t2 => SS.Eval.peak(ds, k2, t2, u, S)), El.Eval.step(ds, t), Some{t1}, es),
    hpk)
  (1n+k2, (u, K.bool.and_i(Nat.is_le(1n+k2, 1n+p) && SS.Eval.peak(ds, 1n+k2, t, u, S), El.Eval.vals(ds, u, False{}),
    K.bool.and_i(Nat.is_le(1n+k2, 1n+p), SS.Eval.peak(ds, 1n+k2, t, u, S), hle,
      K.bool.and_i(Nat.is_le(Pg.Term.size(t), S), SS.Eval.peak.step(El.Eval.step(ds, t), t2 => SS.Eval.peak(ds, k2, t2, u, S)),
        hsz, hst)), hvu)))

def sr.tbp.lift2(+ds: List<&2, Bk.Def>, +p: Nat, +t: Bk.Term, +t1: Bk.Term, +S: Nat,
  +es: {El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>},
  +hsz: {Nat.is_le(Pg.Term.size(t), S) == True{} : Bool}, +k2: Nat,
  q: &u:Bk.Term -> sr.TBBody(ds, k2, p, t1, S, u)) ->
  sr.TB(ds, 1n+p, t, S):
  match q:
    case Tuple{u0, h0}:
      sr.term.bang(u => sr.TBBody(ds, k2, p, t1, S, u) -> sr.TB(ds, 1n+p, t, S), u0,
        +u => h => sr.tbp.lift2b(ds, p, t, t1, S, es, hsz, k2, u, h))(h0)

def sr.tbp.lift(+ds: List<&2, Bk.Def>, +p: Nat, +t: Bk.Term, +t1: Bk.Term, +S: Nat,
  +es: {El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>},
  +hsz: {Nat.is_le(Pg.Term.size(t), S) == True{} : Bool},
  ih: sr.TB(ds, p, t1, S)) -> sr.TB(ds, 1n+p, t, S):
  match ih:
    case Tuple{k0, q0}:
      sr.nat.bang(k2 => (&u:Bk.Term -> sr.TBBody(ds, k2, p, t1, S, u)) -> sr.TB(ds, 1n+p, t, S), k0,
        +k2 => q => sr.tbp.lift2(ds, p, t, t1, S, es, hsz, k2, q))(q0)

def sr.tbp.case(+ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, +k: Nat, +t: Bk.Term, +v: Bk.Term, +S: Nat,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hp: {SS.Eval.peak(ds, k, A.AF.plugs(fs, t), v, S) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  vt: Bool, +evt: {El.Eval.vals(ds, t, False{}) == vt : Bool},
  mt: Maybe<Bk.Term>, +emt: {El.Eval.step(ds, t) == mt : Maybe<Bk.Term>},
  stepc: @+t1:Bk.Term -> @+es:{El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>} -> sr.TB(ds, k, t, S)) -> sr.TB(ds, k, t, S):
  match vt:
    case True{}:
      sr.tbp.val(ds, fs, k, t, v, S, hp, evt)
    case False{}:
      match mt:
        case None{}:
          Empty.absurd(sr.TB(ds, k, t, S), sr.tbp.stk(ds, k, A.AF.plugs(fs, t), v, S, hp, hv, AP.am.ev.stuck(ds, fs, t, hfs, emt, evt)))
        case Some{+t1}:
          stepc(t1, emt)

def sr.tbp.step0(+ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, +t: Bk.Term, +t1: Bk.Term, +v: Bk.Term, +S: Nat,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hp: {SS.Eval.peak(ds, 0n, A.AF.plugs(fs, t), v, S) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool},
  +es: {El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>}) -> sr.TB(ds, 0n, t, S):
  +w = A.AF.plugs(fs, t)
  +sp = AP.am.plugs.step(ds, fs, t, t1, hfs, es)
  +sn = AP.am.ev.stops(ds, w, sr.peak0.val(ds, w, v, S, hp, hv))
  Empty.absurd(sr.TB(ds, 0n, t, S), sr.none.some(A.AF.plugs(fs, t1),
    Equal.trans(Maybe<Bk.Term>, None{}, El.Eval.step(ds, w), Some{A.AF.plugs(fs, t1)},
      Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, w), None{}, sn), sp)))

def sr.tbp.step1(+ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, +p: Nat, +t: Bk.Term, +t1: Bk.Term, +v: Bk.Term, +S: Nat,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hp: {SS.Eval.peak(ds, 1n+p, A.AF.plugs(fs, t), v, S) == True{} : Bool},
  +es: {El.Eval.step(ds, t) == Some{t1} : Maybe<Bk.Term>},
  rec: @+hp1:{SS.Eval.peak(ds, p, A.AF.plugs(fs, t1), v, S) == True{} : Bool} -> sr.TB(ds, p, t1, S)) -> sr.TB(ds, 1n+p, t, S):
  +w = A.AF.plugs(fs, t)
  +sp = AP.am.plugs.step(ds, fs, t, t1, hfs, es)
  +hs = K.bool.and_r(Nat.is_le(Pg.Term.size(w), S), SS.Eval.peak.step(El.Eval.step(ds, w), t2 => SS.Eval.peak(ds, p, t2, v, S)), hp)
  +hp1 = Equal.trans(Bool, SS.Eval.peak(ds, p, A.AF.plugs(fs, t1), v, S),
    SS.Eval.peak.step(El.Eval.step(ds, w), t2 => SS.Eval.peak(ds, p, t2, v, S)), True{},
    Equal.sym(Bool, SS.Eval.peak.step(El.Eval.step(ds, w), t2 => SS.Eval.peak(ds, p, t2, v, S)),
      SS.Eval.peak(ds, p, A.AF.plugs(fs, t1), v, S),
      Equal.cong(Maybe<Bk.Term>, Bool, z => SS.Eval.peak.step(z, t2 => SS.Eval.peak(ds, p, t2, v, S)),
        El.Eval.step(ds, w), Some{A.AF.plugs(fs, t1)}, sp)), hs)
  +hsz = sr.le.trans(Pg.Term.size(t), Pg.Term.size(w), S, sr.size.plugs(fs, t), sr.peak.size(1n+p, ds, w, v, S, hp))
  sr.tbp.lift(ds, p, t, t1, S, es, hsz, rec(hp1))

def sr.tbp(+ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, k: Nat, +t: Bk.Term, +v: Bk.Term, +S: Nat,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  +hp: {SS.Eval.peak(ds, k, A.AF.plugs(fs, t), v, S) == True{} : Bool},
  +hv: {El.Eval.vals(ds, v, False{}) == True{} : Bool}) -> sr.TB(ds, k, t, S):
  match k:
    case 0n:
      sr.tbp.case(ds, fs, 0n, t, v, S, hfs, hp, hv, El.Eval.vals(ds, t, False{}), {==}, El.Eval.step(ds, t), {==},
        +t1 => +es => sr.tbp.step0(ds, fs, t, t1, v, S, hfs, hp, hv, es))
    case 1n+(+p):
      sr.tbp.case(ds, fs, 1n+p, t, v, S, hfs, hp, hv, El.Eval.vals(ds, t, False{}), {==}, El.Eval.step(ds, t), {==},
        +t1 => +es => sr.tbp.step1(ds, fs, p, t, t1, v, S, hfs, hp, es, +hp1 => sr.tbp(ds, fs, p, t1, v, S, hfs, hp1, hv)))

def sr.tb.fin2b(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +S: Nat, +cap: Nat, +k: Nat,
  +hkn: {Nat.is_le(k, n) == True{} : Bool}, +k2: Nat,
  +u: Bk.Term, +h2: sr.TBBody(ds, k2, k, t, S, u)) ->
  SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}):
  +a12 = K.bool.and_l(Nat.is_le(k2, k) && SS.Eval.peak(ds, k2, t, u, S), El.Eval.vals(ds, u, False{}), h2)
  +avu = K.bool.and_r(Nat.is_le(k2, k) && SS.Eval.peak(ds, k2, t, u, S), El.Eval.vals(ds, u, False{}), h2)
  +ale = K.bool.and_l(Nat.is_le(k2, k), SS.Eval.peak(ds, k2, t, u, S), a12)
  +apk = K.bool.and_r(Nat.is_le(k2, k), SS.Eval.peak(ds, k2, t, u, S), a12)
  (k2, (u, K.bool.and_i(Nat.is_le(k2, n) && SS.Eval.peak(ds, k2, t, u, S), El.Eval.vals(ds, u, False{}),
    K.bool.and_i(Nat.is_le(k2, n), SS.Eval.peak(ds, k2, t, u, S), sr.le.trans(k2, k, n, ale, hkn), apk), avu)))

def sr.tb.fin2(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +S: Nat, +cap: Nat, +k: Nat,
  +hkn: {Nat.is_le(k, n) == True{} : Bool}, +k2: Nat,
  q: &u:Bk.Term -> sr.TBBody(ds, k2, k, t, S, u)) ->
  SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}):
  match q:
    case Tuple{u0, h0}:
      sr.term.bang(u => sr.TBBody(ds, k2, k, t, S, u) -> SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}), u0,
        +u => h2 => sr.tb.fin2b(ds, t, n, S, cap, k, hkn, k2, u, h2))(h0)

def sr.tb.fin(+ds: List<&2, Bk.Def>, +t: Bk.Term, +n: Nat, +S: Nat, +cap: Nat, +k: Nat,
  +hkn: {Nat.is_le(k, n) == True{} : Bool}, r: sr.TB(ds, k, t, S)) -> SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}):
  match r:
    case Tuple{k0, q0}:
      sr.nat.bang(k2 => (&u:Bk.Term -> sr.TBBody(ds, k2, k, t, S, u)) -> SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}), k0,
        +k2 => q => sr.tb.fin2(ds, t, n, S, cap, k, hkn, k2, q))(q0)

def sr.tb.plugs2b(+ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, +t: Bk.Term, +n: Nat, +S: Nat, +cap: Nat,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool}, +k: Nat,
  +v: Bk.Term, +h: sr.TBBody(ds, k, n, A.AF.plugs(fs, t), S, v)) ->
  SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}):
  +h12 = K.bool.and_l(Nat.is_le(k, n) && SS.Eval.peak(ds, k, A.AF.plugs(fs, t), v, S), El.Eval.vals(ds, v, False{}), h)
  +hv = K.bool.and_r(Nat.is_le(k, n) && SS.Eval.peak(ds, k, A.AF.plugs(fs, t), v, S), El.Eval.vals(ds, v, False{}), h)
  +hkn = K.bool.and_l(Nat.is_le(k, n), SS.Eval.peak(ds, k, A.AF.plugs(fs, t), v, S), h12)
  +hp = K.bool.and_r(Nat.is_le(k, n), SS.Eval.peak(ds, k, A.AF.plugs(fs, t), v, S), h12)
  sr.tb.fin(ds, t, n, S, cap, k, hkn, sr.tbp(ds, fs, k, t, v, S, hfs, hp, hv))

def sr.tb.plugs2(+ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, +t: Bk.Term, +n: Nat, +S: Nat, +cap: Nat,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool}, +k: Nat,
  q: &v:Bk.Term -> sr.TBBody(ds, k, n, A.AF.plugs(fs, t), S, v)) ->
  SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}):
  match q:
    case Tuple{u0, h0}:
      sr.term.bang(v => sr.TBBody(ds, k, n, A.AF.plugs(fs, t), S, v) -> SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}), u0,
        +v => h => sr.tb.plugs2b(ds, fs, t, n, S, cap, hfs, k, v, h))(h0)

def sr.tb.plugs(+ds: List<&2, Bk.Def>, +fs: List<&2, A.AF>, +t: Bk.Term, +n: Nat, +S: Nat, +cap: Nat,
  +hfs: {A.AFs.ok(ds, fs) == True{} : Bool},
  tb: SS.TermBound(ds, A.AF.plugs(fs, t), SS.Bound.fin{n, S, cap})) -> SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}):
  match tb:
    case Tuple{k0, q0}:
      sr.nat.bang(k => (&v:Bk.Term -> sr.TBBody(ds, k, n, A.AF.plugs(fs, t), S, v)) -> SS.TermBound(ds, t, SS.Bound.fin{n, S, cap}), k0,
        +k => q => sr.tb.plugs2(ds, fs, t, n, S, cap, hfs, k, q))(q0)

