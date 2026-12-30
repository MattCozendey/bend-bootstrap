# Drive, tests: bind a value as a constructor
# ===========================================
#
# Dr.St.norm: the code binds the normal form of a value that the program does not know.
# K is stuck where the value is no constructor.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as S
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./code_act.bend as Ac
import ./code_look.bend as Lo
import ./code_name.bend as Na
import ./code_run.bend as Ru
import ./code_st.bend as St
import ./test_ent.bend as En
import ./test_hit.bend as Hi

# the value after those of env
def last.val(+env: Fl.Val, +y: Fl.Val, -n: Nat, e: {n == Fl.Val.length(env) : Nat}) -> {Fl.Val.at(Fl.Val.snoc(env, y), n) == Some{y} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Nat, n, Fl.Val.length(env), e) : {Fl.Val.at(Fl.Val.snoc(env, y), _) == Some{y} : Maybe<&2, Fl.Val>}
  %K.snoc.append(env, y) : {Fl.Val.at(_, Fl.Val.length(env)) == Some{y} : Maybe<&2, Fl.Val>}
  Hi.vals.at(env, y, Fl.Val.nil{})

# the table where the name i has the normal form y, which the code binds next
def norm.tab(t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool},
  +y: Fl.Val, +ny: R.Norm(y, R.Cx.env(x), v)) -> R.TabOk(Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))), x, Fl.Val.snoc(env, y), r):
  match t:
    case Dr.Tab{+es, +m, +j}:
      T.tab.set(Dr.Tab{es, m, 1n+j}, x, Fl.Val.snoc(env, y), r, T.tab.bind(Dr.Tab{es, m, j}, x, env, r, h, y), i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{j}}), v, g,
        En.with.ok(e0, Dr.Node.norm{Fl.Atom.loc{j}}, x, i, env, Fl.Val.snoc(env, y), K.snoc.more(env, y), r, r, L.less.refl(r), v, ke, cl, {==}, (y, (last.val(env, y, j, Na.vals.of(Dr.Tab{es, m, j}, x, env, r, h)), ny))))

def norm.ran(m: Maybe<&2, Fl.Val>, -env: Fl.Val, -x: R.Cx, -s: Dr.St, -v: Cd.Val, h: S.Norm.is(m, R.Cx.env(x), v), f: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>} -> R.Stuck(x), g: @+y: Fl.Val -> R.Norm(y, R.Cx.env(x), v) -> R.Right(s, x, Fl.Val.snoc(env, y))) ->
  R.Ran.is(R.Ran.step(Fl.Step.bind(m, Fl.Code.stuck{}, env, Nil{})), x, s):
  match m:
    case Some{+y}:
      g(y, h)
    case None{}:
      f(h)

# the name i, whose entry is e0, stands for v. f: K is stuck when v is no constructor
def norm.ok(~limits: Cfg.Limits, +e0: Dr.Ent, +i: Nat, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +tb: R.TabOk(t, x, env, r), +v: Cd.Val,
  +g: R.Is(D.Rho.at(r, i), v), +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, f: {R.K.view(v) == None{} : Maybe<&2, R.Ctor>} -> R.Stuck(x)) -> R.Act.is(Dr.St.norm(~limits, e0, Dr.St{u, fs, t, o}, i), x, env):
  Ac.use.ok(~limits, e0, Dr.St{u, fs, t, o}, i, a => Dr.Act.bind{Dr.Bind.norm{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))))}, x, env, r, n, h, (v, g),
    a => q => Lo.place.use(e0, a, x, i, env, r, v, R.Act.is(Dr.Act.bind{Dr.Bind.norm{a}, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))))}, x, env), ke, q,
      w => p => d => tt => ((%Lo.ran.norm(a, env, w, p, tt) : R.Ran.is(_, x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))));
          norm.ran(Fl.Val.norm(w), env, x, Dr.St.names(Dr.St{u, fs, t, o}, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}})))), v, S.val.norm(R.Cx.env(x), w, v, d), f,
            y => ny => (r, (n, T.st.names(Dr.St{u, fs, t, o}, x, env, r, n, h, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent.with(e0, Dr.Node.norm{Fl.Atom.loc{Dr.Tab.vals(t)}}))), Fl.Val.snoc(env, y), r, St.grown.refl(r), norm.tab(t, x, env, r, tb, i, v, g, e0, ke, cl, y, ny)))))),
        Ru.ever.none(x))))
