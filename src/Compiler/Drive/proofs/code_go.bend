# Drive, codes: the instructions that look into lists
# ===================================================
#
# open and more take a list apart, which the optimizer always knows. cut and stuck.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Sp
import ./code_act.bend as Ac

def code.open(+x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.open{a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.open{a, c2}, e, fs, t, o, cx, x, env):
  Sp.one.use(Cd.Code.open{a, c2}, a, xs => gs => v => Cd.Step.open(v, c2, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.open{a, c2}, e, fs, t, o, cx, x, env), h, Sp.fine.next(x, n, hn), xs => gs => {==},
    +xs => +gs => v => p => b => k0 => d => s => k => {\{Dr.Sym.con: +y => +z => s2 => Sy.con.use(D.Sym.den(R.Cx.defs(x), r, y), D.Sym.den(R.Cx.defs(x), r, z), w => @+k2: {R.Cx.at(x, 1n+n) == Cd.Step.open(w, c2, xs, gs) : Cd.Step} -> R.Right(Dr.St.go(Sp.at(Cd.Code.open{a, c2}, e, fs, t, o), c2, Dr.Syms.append(e, [y, z]), t), x, env), v, s2, u => w => p1 => p2 => k2 => St.go.same(Cd.Code.open{a, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.append(e, [y, z]), gs, p, Cd.Val.snoc(Cd.Val.snoc(xs, u), w), Sy.syms.more2(e, y, z, R.Cx.defs(x), r, xs, u, w, b, p1, p2), k2))(k); \{Dr.Sym.nam: _ => s2 => Unit{}; \{Dr.Sym.imm: _ => s2 => Unit{}; \{}}}} : @p3: Dr.Sym -> @s2: R.Is(D.Sym.den(R.Cx.defs(x), r, p3), v) -> R.Act.is(Dr.St.open(p3, Sp.at(Cd.Code.open{a, c2}, e, fs, t, o), c2, e), x, env)}(Dr.Atom.sym(e, a), s))

def code.more(+x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c1: Cd.Code, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.more{a, c1, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.more{a, c1, c2}, e, fs, t, o, cx, x, env):
  Sp.one.use(Cd.Code.more{a, c1, c2}, a, xs => gs => v => Cd.Step.more(v, c1, c2, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.more{a, c1, c2}, e, fs, t, o, cx, x, env), h, Sp.fine.next(x, n, hn), xs => gs => {==},
    +xs => +gs => +v => +p => +b => k0 => d => s => k => {\{Dr.Sym.con: +y => +z => s2 => Sy.con.use(D.Sym.den(R.Cx.defs(x), r, y), D.Sym.den(R.Cx.defs(x), r, z), w => @+k2: {R.Cx.at(x, 1n+n) == Cd.Step.more(w, c1, c2, xs, gs) : Cd.Step} -> R.Right(Dr.St.go(Sp.at(Cd.Code.more{a, c1, c2}, e, fs, t, o), c1, e, t), x, env), v, s2, u => w => p1 => p2 => k2 => St.go.same(Cd.Code.more{a, c1, c2}, e, fs, t, o, x, env, r, n, h, c1, e, gs, p, xs, b, k2))(k); \{Dr.Sym.imm: \{Fl.Val.nil: s2 => Sy.is.use(Cd.Val.nil{}, w => @+k2: {R.Cx.at(x, 1n+n) == Cd.Step.more(w, c1, c2, xs, gs) : Cd.Step} -> R.Right(Dr.St.go(Sp.at(Cd.Code.more{a, c1, c2}, e, fs, t, o), c2, e, t), x, env), v, s2, k2 => St.go.same(Cd.Code.more{a, c1, c2}, e, fs, t, o, x, env, r, n, h, c2, e, gs, p, xs, b, k2))(k); \{Fl.Val.lab: _ => s2 => Unit{}; \{Fl.Val.rfl: s2 => Unit{}; \{Fl.Val.opq: s2 => Unit{}; \{Fl.Val.tup: _ => _ => _ => s2 => Unit{}; \{Fl.Val.ctor: _ => _ => s2 => Unit{}; \{Fl.Val.nat: _ => s2 => Unit{}; \{Fl.Val.u32: _ => s2 => Unit{}; \{Fl.Val.word: _ => _ => s2 => Unit{}; \{Fl.Val.odd: _ => s2 => Unit{}; \{Fl.Val.fun: _ => _ => s2 => Unit{}; \{Fl.Val.exp: _ => _ => s2 => Unit{}; \{Fl.Val.con: _ => _ => s2 => Unit{}; \{}}}}}}}}}}}}}}; \{Dr.Sym.nam: _ => s2 => Unit{}; \{}}}} : @p3: Dr.Sym -> @s2: R.Is(D.Sym.den(R.Cx.defs(x), r, p3), v) -> R.Act.is(Dr.St.more(p3, Sp.at(Cd.Code.more{a, c1, c2}, e, fs, t, o), c1, c2, e), x, env)}(Dr.Atom.sym(e, a), s))

def cut.if(sh: Bool, +s: Dr.St, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> R.Act.is(Dr.St.cut(sh, s), x, env):
  match sh:
    case True{}:
      Ac.memo.ok(s, x, env, h)
    case False{}:
      h

def code.cut(+x: R.Cx, +cx: Dr.Ctx, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.cut{as, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.cut{as, c2}, e, fs, t, o, cx, x, env):
  Sp.many.use(Cd.Code.cut{as, c2}, as, xs => gs => vs => Cd.Step.next{Cd.State{c2, vs, gs}}, e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.cut{as, c2}, e, fs, t, o, cx, x, env), h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => vs => p => b => k0 => d => s => k => cut.if(Dr.Mode.is_shared(o), Dr.St.go(Sp.at(Cd.Code.cut{as, c2}, e, fs, t, o), c2, Dr.Atom.syms(e, as), t), x, env,
      St.go.same(Cd.Code.cut{as, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Atom.syms(e, as), gs, p, vs, s, k)))

def code.stuck(+x: R.Cx, +cx: Dr.Ctx, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Sp.at(Cd.Code.stuck{}, e, fs, t, o), x, env, r, n)) ->
  A.Code.right(Cd.Code.stuck{}, e, fs, t, o, cx, x, env):
  Sp.step.use(Cd.Code.stuck{}, e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.stuck{}, e, fs, t, o, cx, x, env), h, xs => gs => p => b => k0 => k => Ac.stuck.act(x, env, 1n+n, k))
