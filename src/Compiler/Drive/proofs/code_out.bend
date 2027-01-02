# Drive, codes: law leave.ok
# ==========================

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/kit.bend as K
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

def is_ok(m: Dr.Made) -> Bool:
  match m:
    case Dr.Made.ok{_, _}:
      True{}
    case _:
      False{}

# only a state with a code has a template
def no.ok(-G: Type, -g: Dr.Tpl, -as: List<&2, Fl.Atom>, h: {Dr.Made.no{} == Dr.Made.ok{g, as} : Dr.Made}) -> G:
  K.ff(G, Equal.cong(Dr.Made, Bool, m => is_ok(m), Dr.Made.no{}, Dr.Made.ok{g, as}, h))

def leave.run(u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +g: Dr.Tpl, +as: List<&2, Fl.Atom>,
  m: {Dr.St.made(Dr.St.topped(Dr.St{u, fs, t, o})) == Dr.Made.ok{g, as} : Dr.Made}) -> A.Maybe.right(Dr.St.leave(Dr.St{u, fs, t, o}, g, as), x, env):
  match u:
    case Dr.Run.code{+c, +e}:
      St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, A.Maybe.right(Dr.St.leave(Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as), x, env), h, tb => at => w => l => _ => _ => St.here.use(c, e, fs, t, o, x, r, n, A.Maybe.right(Dr.St.leave(Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as), x, env), at, xs => hs => b => d2 => k2 => By.bool(Nat.is_le(List.length(&2, Fl.Atom, as), Dr.Jump.limit()), few => A.Maybe.right(Dr.St.leave.if(few, Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as), x, env), Le.goto.ok(c, e, fs, t, o, x, env, r, n, h, tb, w, xs, d2, hs, b, k2, l, g, as, (%Fu.top.is(c, e, fs, t, o) : {_ == Dr.Made.ok{g, as} : Dr.Made}; m)), (%Equal.sym(Maybe<&2, Dr.Act>, Dr.St.leave.if(False{}, Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as), Dr.St.box.of(Dr.Frs.count(Dr.St.frames(Dr.St{Dr.Run.code{c, e}, fs, t, o}), False{}, Nat.sub(Dr.Frs.room(), Dr.St.weight(Dr.St{Dr.Run.code{c, e}, fs, t, o}))), Dr.St{Dr.Run.code{c, e}, fs, t, o}), Fu.box.is(Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as)) : A.Maybe.right(_, x, env); %Equal.sym(Nat, Dr.Frs.count(Dr.St.frames(Dr.St{Dr.Run.code{c, e}, fs, t, o}), False{}, Nat.sub(Dr.Frs.room(), Dr.St.weight(Dr.St{Dr.Run.code{c, e}, fs, t, o}))), Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e))), Fu.room.is(c, e, fs, t, o)) : A.Maybe.right(Dr.St.box.of(_, Dr.St{Dr.Run.code{c, e}, fs, t, o}), x, env); %Equal.sym(Maybe<&2, Dr.Act>, Dr.St.box.of(Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e))), Dr.St{Dr.Run.code{c, e}, fs, t, o}), Dr.St.box.made(Dr.St.tpl(Dr.St.with(Dr.St{Dr.Run.code{c, e}, fs, t, o}, List.take(&2, Dr.Fr, Dr.St.frames(Dr.St{Dr.Run.code{c, e}, fs, t, o}), Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e))))), Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{})), Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e)))), Fu.box.of.is(Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e))), Dr.St{Dr.Run.code{c, e}, fs, t, o})) : A.Maybe.right(_, x, env); %Equal.sym(Dr.St, Dr.St.with(Dr.St{Dr.Run.code{c, e}, fs, t, o}, List.take(&2, Dr.Fr, Dr.St.frames(Dr.St{Dr.Run.code{c, e}, fs, t, o}), Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e))))), Dr.St{Dr.Run.code{c, e}, List.take(&2, Dr.Fr, fs, Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e)))), t, o}, Fu.with.is(Dr.Run.code{c, e}, fs, t, o, Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e))))) : A.Maybe.right(Dr.St.box.made(Dr.St.tpl(_, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{})), Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e)))), x, env); %Equal.sym(Dr.Made, Dr.St.tpl(Dr.St{Dr.Run.code{c, e}, List.take(&2, Dr.Fr, fs, Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e)))), t, o}, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{})), Dr.Go.tpl(t, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e)))), Dr.Mode.is_slow(o)), Fu.tpl.is(Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e)))), t, o)) : A.Maybe.right(Dr.St.box.made(_, Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e)))), x, env); Le.box.ok(c, e, fs, t, o, x, env, r, n, h, tb, w, xs, d2, hs, b, k2, l, Dr.Frs.count(fs, False{}, Nat.sub(Dr.Frs.room(), Dr.Syms.weight(e))))))))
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
