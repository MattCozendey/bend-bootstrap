# Drive, codes: law leave.ok
# ==========================

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./waits.bend as Wa
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./act_spec.bend as A
import ./code_st.bend as St
import ./code_leave.bend as Le

def is_ok(m: Dr.Made) -> Bool:
  match m:
    case Dr.Made.ok{_, _}:
      True{}
    case _:
      False{}

# only a state with a code has a template
def no.ok(-G: Type, -g: Dr.Tpl, -as: List<&2, Fl.Atom>, h: {Dr.Made.no{} == Dr.Made.ok{g, as} : Dr.Made}) -> G:
  K.ff(G, Equal.cong(Dr.Made, Bool, m => is_ok(m), Dr.Made.no{}, Dr.Made.ok{g, as}, h))

def leave.if(~limits: Cfg.Limits, few: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +g: Dr.Tpl, +as: List<&2, Fl.Atom>,
  j: A.Maybe.right(Dr.Act.if(Dr.St.keeps.of(~limits, Dr.Mode.start(o), t, Dr.Tpl.env(g, as)),
    u => Dr.St.end(Dr.Frs.pushes(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, Dr.St.is_slow(Dr.St{Dr.Run.code{c, e}, fs, t, o}), Dr.Frs.older(~limits, fs)), Dr.Mode.goes(o), Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.End.goto{g, as})), x, env),
  b: @+i: Nat -> @ff: R.True(Wa.First.fine(List.drop(&2, Dr.Fr, fs, i))) -> A.Maybe.right(Dr.St.box.made(~limits, Dr.Go.tpl(~limits, t, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, i), Dr.Mode.is_slow(o)), Dr.St{Dr.Run.code{c, e}, fs, t, o}, i), x, env)) ->
  A.Maybe.right(Dr.St.leave.if(~limits, few, Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as), x, env):
  match few:
    case True{}:
      j
    case False{}:
      %Equal.sym(Maybe<&2, Dr.Act>, Dr.St.leave.if(~limits, False{}, Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as), Dr.St.box.of(~limits, Dr.Frs.count(Dr.St.frames(Dr.St{Dr.Run.code{c, e}, fs, t, o}), False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.St.weight(Dr.St{Dr.Run.code{c, e}, fs, t, o}))), Dr.St{Dr.Run.code{c, e}, fs, t, o}), Fu.box.is(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as)) : A.Maybe.right(_, x, env)
      %Equal.sym(Nat, Dr.Frs.count(Dr.St.frames(Dr.St{Dr.Run.code{c, e}, fs, t, o}), False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.St.weight(Dr.St{Dr.Run.code{c, e}, fs, t, o}))), Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e))), Fu.room.is(~limits, c, e, fs, t, o)) : A.Maybe.right(Dr.St.box.of(~limits, _, Dr.St{Dr.Run.code{c, e}, fs, t, o}), x, env)
      %Equal.sym(Maybe<&2, Dr.Act>, Dr.St.box.of(~limits, Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e))), Dr.St{Dr.Run.code{c, e}, fs, t, o}), Dr.St.box.made(~limits, Dr.St.tpl(~limits, Dr.St.with(Dr.St{Dr.Run.code{c, e}, fs, t, o}, List.take(&2, Dr.Fr, Dr.St.frames(Dr.St{Dr.Run.code{c, e}, fs, t, o}), Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e))))), Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{})), Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e)))), Fu.box.of.is(~limits, Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e))), Dr.St{Dr.Run.code{c, e}, fs, t, o})) : A.Maybe.right(_, x, env)
      %Equal.sym(Dr.St, Dr.St.with(Dr.St{Dr.Run.code{c, e}, fs, t, o}, List.take(&2, Dr.Fr, Dr.St.frames(Dr.St{Dr.Run.code{c, e}, fs, t, o}), Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e))))), Dr.St{Dr.Run.code{c, e}, List.take(&2, Dr.Fr, fs, Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e)))), t, o}, Fu.with.is(Dr.Run.code{c, e}, fs, t, o, Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e))))) : A.Maybe.right(Dr.St.box.made(~limits, Dr.St.tpl(~limits, _, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{})), Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e)))), x, env)
      %Equal.sym(Dr.Made, Dr.St.tpl(~limits, Dr.St{Dr.Run.code{c, e}, List.take(&2, Dr.Fr, fs, Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e)))), t, o}, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{})), Dr.Go.tpl(~limits, t, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e)))), Dr.Mode.is_slow(o)), Fu.tpl.is(~limits, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e)))), t, o)) : A.Maybe.right(Dr.St.box.made(~limits, _, Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e)))), x, env)
      b(Dr.Frs.count(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e))))(Wa.drop.fine(fs, False{}, Nat.sub(Cfg.limit(~Dr.Frs.room(limits)), Dr.Syms.weight(e))))

# a state with the code c goes on in the block of its template g
def leave.code(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n), +g: Dr.Tpl, +as: List<&2, Fl.Atom>,
  +m: {Dr.Go.tpl(~limits, t, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(~limits, fs), Dr.Mode.is_slow(o)) == Dr.Made.ok{g, as} : Dr.Made}) ->
  A.Maybe.right(Dr.St.leave(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as), x, env):
  St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, A.Maybe.right(Dr.St.leave(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as), x, env), h,
    tb => at => w => l => _ => _ => St.here.use(c, e, fs, t, o, x, r, n, A.Maybe.right(Dr.St.leave(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as), x, env), at,
      xs => hs => b => d => k => leave.if(~limits, Nat.is_le(List.length(&2, Fl.Atom, as), Cfg.limit(~Dr.Jump.limit(limits))), c, e, fs, t, o, x, env, g, as,
        Le.goto.ok(~limits, c, e, fs, t, o, x, env, r, n, h, tb, w, xs, d, hs, b, k, l, g, as, m), i => ff => Le.box.ok(~limits, c, e, fs, t, o, x, env, r, n, h, tb, w, xs, d, hs, b, k, l, i, ff))))

def leave.run(~limits: Cfg.Limits, u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +g: Dr.Tpl, +as: List<&2, Fl.Atom>,
  m: {Dr.St.made(~limits, Dr.St.topped(~limits, Dr.St{u, fs, t, o})) == Dr.Made.ok{g, as} : Dr.Made}) -> A.Maybe.right(Dr.St.leave(~limits, Dr.St{u, fs, t, o}, g, as), x, env):
  match u:
    case Dr.Run.code{+c, +e}:
      leave.code(~limits, c, e, fs, t, o, x, env, r, n, h, g, as, (%Fu.top.is(~limits, c, e, fs, t, o) : {_ == Dr.Made.ok{g, as} : Dr.Made}; m))
    case Dr.Run.val{+y}:
      no.ok(A.Maybe.right(Dr.St.leave(~limits, Dr.St{Dr.Run.val{y}, fs, t, o}, g, as), x, env), g, as, m)
    case Dr.Run.app{+d, +f, +y}:
      no.ok(A.Maybe.right(Dr.St.leave(~limits, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, g, as), x, env), g, as, m)
    case Dr.Run.args{+k, +p}:
      no.ok(A.Maybe.right(Dr.St.leave(~limits, Dr.St{Dr.Run.args{k, p}, fs, t, o}, g, as), x, env), g, as, m)

def A.leave.ok(limits, x, s, env, r, n, h, g, as, m):
  match s:
    case Dr.St{+u, +fs, +t, +o}:
      leave.run(~limits, u, fs, t, o, x, env, r, n, h, g, as, m)
