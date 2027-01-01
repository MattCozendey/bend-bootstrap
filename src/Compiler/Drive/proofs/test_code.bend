# Drive, tests: the law code.tests
# =================================

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_kit.bend as K
import ./code_step.bend as Sp
import ./test_spot.bend as Pl
import ./test_known.bend as Kn
import ./test_case.bend as Tc
import ./test_mat.bend as Tm
import ./sel_code.bend as Sl
import ../../../Shared/proofs/nums.bend as Nu

# few: Flow can count the fields of the constructor k
def case.few(~limits: Cfg.Limits, few: Bool, +s: Dr.Sym, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +hs: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v), +k: List<&2, Word(8n)>, +l: Nat, +ef: {Nat.is_lt(l, Nu.n16()) == few : Bool}, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.case(~limits, few, Sp.at(c, e, fs, t, o), s, k, l, h1, m1, e), x, env):
  match few:
    case True{}:
      Tc.case.of(~limits, Dr.Tab.look(t, s), s, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, T.look.ok(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), s, v, hs), k, l, ef, h1, m1, kk)
    case False{}:
      Unit{}

def or.ok(m: Maybe<&2, Dr.Act>, -other: Unit -> Dr.Act, -x: R.Cx, -env: Fl.Val, h: A.Maybe.right(m, x, env), g: R.Act.is(other(Unit{}), x, env)) -> R.Act.is(Dr.Act.or(m, other), x, env):
  match m:
    case Some{_}:
      h
    case None{}:
      g

def code.case(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, hc: R.Ctx.fits(~limits, cx, R.Cx.env(x)), +a: Cd.Atom, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, cx, x, env):
  Sp.one.use(Cd.Code.case{a, k, l, h1, m1}, a, xs => gs => v => Cd.Step.case(v, k, l, h1, m1, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, cx, x, env), h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => kk =>
      or.ok(Dr.St.select(~limits, Dr.Tab.look(t, Dr.Atom.sym(e, a)), cx, Sp.at(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o), Cd.Code.case{a, k, l, h1, m1}, e), u => Dr.St.case(~limits, Nat.is_lt(l, Nu.n16()), Sp.at(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o), Dr.Atom.sym(e, a), k, l, h1, m1, e), x, env,
        Sl.select.ok(~limits, Dr.Tab.look(t, Dr.Atom.sym(e, a)), Dr.Atom.sym(e, a), Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b)), cx, hc, v,
          T.look.ok(t, x, env, r, Pl.Spot.tab(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b))), Dr.Atom.sym(e, a), v, s), k0),
        case.few(~limits, Nat.is_lt(l, 16n), Dr.Atom.sym(e, a), Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b)), v, s, k, l, {==}, h1, m1, kk)))

def code.mat(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.mat{a, k, h1, m1}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.mat{a, k, h1, m1}, e, fs, t, o, cx, x, env):
  Sp.one.use(Cd.Code.mat{a, k, h1, m1}, a, xs => gs => v => Cd.Step.mat(v, k, h1, m1, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.mat{a, k, h1, m1}, e, fs, t, o, cx, x, env), h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => kk => Tm.mat.of(~limits, Dr.Tab.look(t, Dr.Atom.sym(e, a)), Dr.Atom.sym(e, a), Cd.Code.mat{a, k, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b)), v,
      T.look.ok(t, x, env, r, Pl.Spot.tab(Cd.Code.mat{a, k, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b))), Dr.Atom.sym(e, a), v, s), k, h1, m1, kk))

def A.code.tests(limits, x, cx, hc, c, ic, e, fs, t, o, env, r, n, h, hn, hm):
  match c:
    case Cd.Code.case{+a, +k, +l, +h1, +m1}:
      code.case(~limits, x, cx, hc, a, k, l, h1, m1, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.mat{+a, +k, +h1, +m1}:
      code.mat(~limits, x, cx, a, k, h1, m1, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.ret{+a}:
      K.ff(A.Code.right(~limits, Cd.Code.ret{a}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.lit{+v}:
      K.ff(A.Code.right(~limits, Cd.Code.lit{v}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.eval{+a}:
      K.ff(A.Code.right(~limits, Cd.Code.eval{a}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.app{+d, +f, +y}:
      K.ff(A.Code.right(~limits, Cd.Code.app{d, f, y}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.apply{+d, +f, +p}:
      K.ff(A.Code.right(~limits, Cd.Code.apply{d, f, p}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.call{+k, +as}:
      K.ff(A.Code.right(~limits, Cd.Code.call{k, as}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.jump{+k}:
      K.ff(A.Code.right(~limits, Cd.Code.jump{k}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.push{+f, +as, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.push{f, as, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.tup{+q, +a, +b, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.tup{q, a, b, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.con{+a, +b, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.con{a, b, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.clo{+d, +f, +as, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.clo{d, f, as, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.exp{+f, +as, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.exp{f, as, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.pap{+k, +d, +a, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.pap{k, d, a, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.open{+a, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.open{a, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.split{+d, +a, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.split{d, a, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.unpair{+a, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.unpair{a, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.data{+a, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.data{a, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.rfl{+a, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.rfl{a, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.min{+a, +b}:
      K.ff(A.Code.right(~limits, Cd.Code.min{a, b}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.cut{+as, +c1}:
      K.ff(A.Code.right(~limits, Cd.Code.cut{as, c1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.more{+a, +h1, +m1}:
      K.ff(A.Code.right(~limits, Cd.Code.more{a, h1, m1}, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.stuck{}:
      K.ff(A.Code.right(~limits, Cd.Code.stuck{}, e, fs, t, o, cx, x, env), ic)
