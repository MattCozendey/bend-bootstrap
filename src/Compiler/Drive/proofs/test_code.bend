# Drive, tests: the law code.tests
# =================================

import Base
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
import ../../../Shared/proofs/split.bend as By

# few: Flow can count the fields of the constructor k

def code.case(+x: R.Cx, +cx: Dr.Ctx, hc: R.Ctx.fits(cx, R.Cx.env(x)), +a: Cd.Atom, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, cx, x, env):
  Sp.one.use(Cd.Code.case{a, k, l, h1, m1}, a, xs => gs => v => Cd.Step.case(v, k, l, h1, m1, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, cx, x, env), h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => kk =>
      By.maybe(Dr.Act, Dr.St.select(Dr.Tab.look(t, Dr.Atom.sym(e, a)), cx, Sp.at(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o), Cd.Code.case{a, k, l, h1, m1}, e), m => @h2: A.Maybe.right(m, x, env) -> R.Act.is(Dr.Act.or(m, u => Dr.St.case(Nat.is_lt(l, 16n), Sp.at(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o), Dr.Atom.sym(e, a), k, l, h1, m1, e)), x, env), h2 => By.bool.of(Nat.is_lt(l, 16n), few => R.Act.is(Dr.St.case(few, Sp.at(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o), Dr.Atom.sym(e, a), k, l, h1, m1, e), x, env), +ef => Tc.case.of(Dr.Tab.look(t, Dr.Atom.sym(e, a)), Dr.Atom.sym(e, a), Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b)), v, T.look.ok(t, x, env, r, Pl.Spot.tab(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b))), Dr.Atom.sym(e, a), v, s), k, l, ef, h1, m1, kk), +ef => Unit{}), _ => h2 => h2)(Sl.select.ok(Dr.Tab.look(t, Dr.Atom.sym(e, a)), Dr.Atom.sym(e, a), Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b)), cx, hc, v, T.look.ok(t, x, env, r, Pl.Spot.tab(Cd.Code.case{a, k, l, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b))), Dr.Atom.sym(e, a), v, s), k0)))

def code.mat(+x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.mat{a, k, h1, m1}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.mat{a, k, h1, m1}, e, fs, t, o, cx, x, env):
  Sp.one.use(Cd.Code.mat{a, k, h1, m1}, a, xs => gs => v => Cd.Step.mat(v, k, h1, m1, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.mat{a, k, h1, m1}, e, fs, t, o, cx, x, env), h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => kk => Tm.mat.of(Dr.Tab.look(t, Dr.Atom.sym(e, a)), Dr.Atom.sym(e, a), Cd.Code.mat{a, k, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b)), v,
      T.look.ok(t, x, env, r, Pl.Spot.tab(Cd.Code.mat{a, k, h1, m1}, e, fs, t, o, x, env, r, n, xs, gs, (h, (p, b))), Dr.Atom.sym(e, a), v, s), k, h1, m1, kk))

def A.code.tests(x, cx, hc, c, ic, e, fs, t, o, env, r, n, h, hn, hm):
  match c:
    case Cd.Code.case{+a, +k, +l, +h1, +m1}:
      code.case(x, cx, hc, a, k, l, h1, m1, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.mat{+a, +k, +h1, +m1}:
      code.mat(x, cx, a, k, h1, m1, e, fs, t, o, env, r, n, h, hn)
    case Cd.Code.ret{_}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.lit{_}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.eval{_}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.app{_, _, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.apply{_, _, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.call{_, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.jump{_}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.push{_, _, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.tup{_, _, _, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.con{_, _, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.clo{_, _, _, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.exp{_, _, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.pap{_, _, _, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.open{_, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.split{_, _, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.unpair{_, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.data{_, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.rfl{_, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.min{_, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.cut{_, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.more{_, _, _}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
    case Cd.Code.stuck{}:
      K.ff(A.Code.right(c, e, fs, t, o, cx, x, env), ic)
