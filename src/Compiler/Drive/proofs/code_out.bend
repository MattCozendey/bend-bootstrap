# Drive, codes: law leave.ok
# ==========================

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./act_spec.bend as A
import ./code_st.bend as St
import ./code_leave.bend as Le
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./code_kit.bend as Cod
import ./code_tail.bend as Cod2
import ./code_act.bend as Cod3
import ./terms.bend as Te

def count.room(fs: List<&2, Dr.Fr>, e: List<&2, Dr.Sym>) -> Nat:
  Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e)))

def is_ok(m: Dr.Made) -> Bool:
  match m:
    case Dr.Made.ok{_, _}:
      True{}
    case _:
      False{}

# only a state with a code has a template
def no.ok(-G: Type, -g: Dr.Tpl, -as: List<&2, Fl.Atom>, h: {Dr.Made.no{} == Dr.Made.ok{g, as} : Dr.Made}) -> G:
  K1.ff(G, (%h : {is_ok(Dr.Made.no{}) == is_ok(_) : Bool}; {==}))

def leave.run(u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +g: Dr.Tpl, +as: List<&2, Fl.Atom>,
  m: {Dr.St.made(Dr.St.topped(Dr.St{u, fs, t, o})) == Dr.Made.ok{g, as} : Dr.Made}) -> A.Maybe.right(Dr.St.leave(Dr.St{u, fs, t, o}, g, as), x, env):
  match u:
    case Dr.Run.code{+c, +e}:
      +t8 = T.Way.is_first(Fl.Way.run{})
      -t7 = D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(fs), R.Cx.frames(x))
      -t6: Dr.St = Dr.St{Dr.Run.code{c, e}, List.take(&2, Dr.Fr, fs, count.room(fs, e)), t, o}
      -t4 = Dr.Go.tpl(t, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(fs), Dr.Mode.is_slow(o))
      +t3: Fl.Way = Fl.Way.frame{}
      -t1 = Te.st.code(c, e, fs, t, o)
      -t10 = Nat.sub(Dr.Frs.room(), Dr.St.weight(t1))
      -t9 = A.Maybe.right(Dr.St.leave(t1, g, as), x, env)
      -t5 = Dr.St.with(t1, List.take(&2, Dr.Fr, Dr.St.frames(t1), count.room(fs, e)))
      -t2 = A.Maybe.right(Dr.Act.if(Dr.St.keeps.of(Dr.Mode.start(o), t, Dr.Tpl.env(g, as)), u => Dr.St.end(Dr.Frs.pushes(Dr.Abs.fuel(), t, Dr.St.is_slow(t1), Dr.Frs.older(fs)), Dr.Mode.goes(o), t1, Dr.End.goto{g, as})), x, env)
      St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, t9, h, tb => at => w => l => _ => _ => St.here.use(c, e, fs, t, o, x, r, n, t9, at, xs => hs => b => d2 => k2 => By.bool(Nat.is_le(List.length(&2, Fl.Atom, as), Dr.Jump.limit()), few => A.Maybe.right(Dr.St.leave.if(few, t1, g, as), x, env), Cod.sig.use(List<&2, Cd.Frame>, gs => K1.P2({t7 == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.top(fs), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}), t2, Cod2.frs.part(fs, Dr.Frs.count(fs, True{}, Dr.Frs.room()), R.Cx.defs(x), r, R.Cx.frames(x), hs, b), gs => q => K1.both({t7 == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.top(fs), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, t2, q, a => a2 => Le.jump.ev(Dr.Mode.start(o), Dr.Abs.fuel(), c, e, fs, t, o, x, env, r, n, h, w, xs, hs, b, k2, l, Dr.Frs.older(fs), gs, a, g, as, t8, Dr.End.goto{g, as}, e0 => ys => j0 => (%{(%Fu.top.is(c, e, fs, t, o) : {_ == Dr.Made.ok{g, as} : Dr.Made}; m) : {t4 == Dr.Made.ok{g, as} : Dr.Made}} : T.Made.jumps(T.Made.kept(_, t, e0), t8, x, env, r, gs, Te.next.State(c, xs, hs), R.Gives(ys, hs)); (Le.tpl.leads(Fl.Way.run{}, c, e, Dr.Frs.top(fs), Dr.Mode.is_slow(o), t, x, env, r, tb, xs, d2, gs, hs, a2) : Le.Leads(t4, t8, t, x, env, r, gs, Te.next.State(c, xs, hs), hs))(e0, ys, j0)), q => q))), (%Equal.sym(Maybe<&2, Dr.Act>, Dr.St.leave.if(False{}, t1, g, as), Dr.St.box.of(Dr.Frs.count(Dr.St.frames(t1), False{}, t10), t1), {==}) : A.Maybe.right(_, x, env); %Equal.sym(Nat, Dr.Frs.count(Dr.St.frames(t1), False{}, t10), count.room(fs, e), {==}) : A.Maybe.right(Dr.St.box.of(_, t1), x, env); %Equal.sym(Maybe<&2, Dr.Act>, Dr.St.box.of(count.room(fs, e), t1), Dr.St.box.made(Dr.St.tpl(t5, t3, T.Way.abs(t3)), t1, count.room(fs, e)), {==}) : A.Maybe.right(_, x, env); %Equal.sym(Dr.St, t5, t6, {==}) : A.Maybe.right(Dr.St.box.made(Dr.St.tpl(_, t3, T.Way.abs(t3)), t1, count.room(fs, e)), x, env); %Equal.sym(Dr.Made, Dr.St.tpl(t6, t3, T.Way.abs(t3)), Dr.Go.tpl(t, t3, T.Way.abs(t3), c, e, List.take(&2, Dr.Fr, fs, count.room(fs, e)), Dr.Mode.is_slow(o)), Fu.tpl.is(t3, T.Way.abs(t3), c, e, List.take(&2, Dr.Fr, fs, count.room(fs, e)), t, o)) : A.Maybe.right(Dr.St.box.made(_, t1, count.room(fs, e)), x, env); (-t6 = Te.next.State(c, xs, hs); +t4: Fl.Way = Fl.Way.frame{}; -t3 = D.Frs.den(R.Cx.defs(x), r, List.drop(&2, Dr.Fr, fs, count.room(fs, e)), R.Cx.frames(x)); +t2 = Te.st.code(c, e, fs, t, o); +t1 = Dr.Go.tpl(t, t4, T.Way.abs(t4), c, e, List.take(&2, Dr.Fr, fs, count.room(fs, e)), Dr.Mode.is_slow(o)); -t5 = A.Maybe.right(Dr.St.box.made(t1, t2, count.room(fs, e)), x, env); Cod.sig.use(List<&2, Cd.Frame>, gs => K1.P2({t3 == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, {D.Frs.den(R.Cx.defs(x), r, List.take(&2, Dr.Fr, fs, count.room(fs, e)), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}), t5, Cod2.frs.part(fs, count.room(fs, e), R.Cx.defs(x), r, R.Cx.frames(x), hs, b), +gs => q => K1.both({t3 == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, {D.Frs.den(R.Cx.defs(x), r, List.take(&2, Dr.Fr, fs, count.room(fs, e)), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, t5, q, a => a2 => {\{Dr.Made.ok: +g => +as => y2 => j2 => Le.jump.ev(Dr.Mode.start(o), Dr.Abs.fuel(), c, e, fs, t, o, x, env, r, n, h, w, xs, hs, b, k2, l, List.drop(&2, Dr.Fr, fs, count.room(fs, e)), gs, a, g, as, True{}, Dr.End.box{g, as}, e0 => ys => d22 => j2(e0, ys, d22), q3 => {\{Tuple: vs => \{Tuple: e2 => k22 => (vs, (e2, (y2, k22))); \{}}; \{}} : @q2: Sigma<&2, &2, Fl.Val, vs2 => K1.P2({Fl.Atom.vals(env, as) == Some{vs2} : Maybe<&2, Fl.Val>}, R.Enters(g, x, T.First.of(True{}, vs2), gs))> -> R.End.is(Dr.End.box{g, as}, x, env, gs)}(q3)); \{Dr.Made.miss: +i0 => g => y2 => j2 => Cod3.task.act(t2, x, env, r, n, h, i0, Le.miss.of(i0, g, t, x, env, r, True{}, gs, t6, hs, Le.held.use(Dr.Mode.start(o), fs, x, r, n, l), j2)); \{Dr.Made.no: y2 => j2 => Unit{}; \{}}}} : @m2: Dr.Made -> @y2: Le.Made.way(m2, t4) -> @j2: Le.Leads(m2, True{}, t, x, env, r, gs, t6, hs) -> A.Maybe.right(Dr.St.box.made(m2, t2, count.room(fs, e)), x, env)}(t1, Le.tpl.way(t, t4, T.Way.abs(t4), c, e, List.take(&2, Dr.Fr, fs, count.room(fs, e)), Dr.Mode.is_slow(o)), (%{{==} : K1.Yes(T.Way.is_first(t4))} : Le.Leads(t1, _, t, x, env, r, gs, t6, hs); Le.tpl.leads(t4, c, e, List.take(&2, Dr.Fr, fs, count.room(fs, e)), Dr.Mode.is_slow(o), t, x, env, r, tb, xs, d2, gs, hs, a2))))))))))
    case Dr.Run.val{+y}:
      no.ok(A.Maybe.right(Dr.St.leave(Dr.St{u, fs, t, o}, g, as), x, env), g, as, m)
    case Dr.Run.app{+d, +f, +y}:
      no.ok(A.Maybe.right(Dr.St.leave(Dr.St{u, fs, t, o}, g, as), x, env), g, as, m)
    case Dr.Run.args{+k, +p}:
      no.ok(A.Maybe.right(Dr.St.leave(Dr.St{u, fs, t, o}, g, as), x, env), g, as, m)

def A.leave.ok(x, s, env, r, n, h, g, as, m):
  match s:
    case Dr.St{+u, +fs, +t, +o}:
      leave.run(u, fs, t, o, x, env, r, n, h, g, as, m)
