# Drive, codes: the instructions that look into lists
# ===================================================
#
# open and more take a list apart, which the optimizer always knows. cut and stuck.

import Base
import ../../shared.bend as Cfg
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

def open.of(p: Dr.Sym, +a: Cd.Atom, +c2: Cd.Code, +x: R.Cx, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.open{a, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +v: Cd.Val, +l: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs),
  s: R.Is(D.Sym.den(R.Cx.defs(x), r, p), v), k: {R.Cx.at(x, 1n+n) == Cd.Step.open(v, c2, xs, gs) : Cd.Step}) -> R.Act.is(Dr.St.open(p, Sp.at(Cd.Code.open{a, c2}, e, fs, t, o), c2, e), x, env):
  match p:
    case Dr.Sym.con{+y, +z}:
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, y), D.Sym.den(R.Cx.defs(x), r, z),
        w => @+k: {R.Cx.at(x, 1n+n) == Cd.Step.open(w, c2, xs, gs) : Cd.Step} -> R.Right(Dr.St.go(Sp.at(Cd.Code.open{a, c2}, e, fs, t, o), c2, Dr.Syms.append(e, [y, z]), t), x, env), v, s,
        u => w => p1 => p2 => k => St.go.same(Cd.Code.open{a, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.append(e, [y, z]), gs, l, Cd.Val.snoc(Cd.Val.snoc(xs, u), w),
          Sy.syms.more2(e, y, z, R.Cx.defs(x), r, xs, u, w, b, p1, p2), k))(k)
    case Dr.Sym.nam{_}:
      Unit{}
    case Dr.Sym.imm{_}:
      Unit{}

def code.open(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.open{a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.open{a, c2}, e, fs, t, o, cx, x, env):
  Sp.one.use(Cd.Code.open{a, c2}, a, xs => gs => v => Cd.Step.open(v, c2, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.open{a, c2}, e, fs, t, o, cx, x, env), h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => k => open.of(Dr.Atom.sym(e, a), a, c2, x, e, fs, t, o, env, r, n, h, xs, gs, v, p, b, s, k))

def more.of(p: Dr.Sym, +a: Cd.Atom, +c1: Cd.Code, +c2: Cd.Code, +x: R.Cx, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.more{a, c1, c2}, e, fs, t, o), x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +v: Cd.Val, +l: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs),
  s: R.Is(D.Sym.den(R.Cx.defs(x), r, p), v), k: {R.Cx.at(x, 1n+n) == Cd.Step.more(v, c1, c2, xs, gs) : Cd.Step}) -> R.Act.is(Dr.St.more(p, Sp.at(Cd.Code.more{a, c1, c2}, e, fs, t, o), c1, c2, e), x, env):
  match p:
    case Dr.Sym.con{+y, +z}:
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, y), D.Sym.den(R.Cx.defs(x), r, z),
        w => @+k: {R.Cx.at(x, 1n+n) == Cd.Step.more(w, c1, c2, xs, gs) : Cd.Step} -> R.Right(Dr.St.go(Sp.at(Cd.Code.more{a, c1, c2}, e, fs, t, o), c1, e, t), x, env), v, s,
        u => w => p1 => p2 => k => St.go.same(Cd.Code.more{a, c1, c2}, e, fs, t, o, x, env, r, n, h, c1, e, gs, l, xs, b, k))(k)
    case Dr.Sym.imm{Fl.Val.nil{}}:
      Sy.is.use(Cd.Val.nil{}, w => @+k: {R.Cx.at(x, 1n+n) == Cd.Step.more(w, c1, c2, xs, gs) : Cd.Step} -> R.Right(Dr.St.go(Sp.at(Cd.Code.more{a, c1, c2}, e, fs, t, o), c2, e, t), x, env), v, s,
        k => St.go.same(Cd.Code.more{a, c1, c2}, e, fs, t, o, x, env, r, n, h, c2, e, gs, l, xs, b, k))(k)
    case Dr.Sym.nam{_}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.lab{_}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.rfl{}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.opq{}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.tup{_, _, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.ctor{_, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.nat{_}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.u32{_}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.word{_, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.odd{_}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.fun{_, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.exp{_, _}}:
      Unit{}
    case Dr.Sym.imm{Fl.Val.con{_, _}}:
      Unit{}

def code.more(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c1: Cd.Code, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.more{a, c1, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.more{a, c1, c2}, e, fs, t, o, cx, x, env):
  Sp.one.use(Cd.Code.more{a, c1, c2}, a, xs => gs => v => Cd.Step.more(v, c1, c2, xs, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.more{a, c1, c2}, e, fs, t, o, cx, x, env), h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => k => more.of(Dr.Atom.sym(e, a), a, c1, c2, x, e, fs, t, o, env, r, n, h, xs, gs, v, p, b, s, k))

def cut.if(~limits: Cfg.Limits, sh: Bool, +s: Dr.St, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> R.Act.is(Dr.St.cut(~limits, sh, s), x, env):
  match sh:
    case True{}:
      Ac.memo.ok(~limits, s, x, env, h)
    case False{}:
      h

def code.cut(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Sp.at(Cd.Code.cut{as, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.cut{as, c2}, e, fs, t, o, cx, x, env):
  Sp.many.use(Cd.Code.cut{as, c2}, as, xs => gs => vs => Cd.Step.next{Cd.State{c2, vs, gs}}, e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.cut{as, c2}, e, fs, t, o, cx, x, env), h, Sp.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => vs => p => b => k0 => d => s => k => cut.if(~limits, Dr.Mode.is_shared(o), Dr.St.go(Sp.at(Cd.Code.cut{as, c2}, e, fs, t, o), c2, Dr.Atom.syms(e, as), t), x, env,
      St.go.same(Cd.Code.cut{as, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Atom.syms(e, as), gs, p, vs, s, k)))

def code.stuck(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Sp.at(Cd.Code.stuck{}, e, fs, t, o), x, env, r, n)) ->
  A.Code.right(~limits, Cd.Code.stuck{}, e, fs, t, o, cx, x, env):
  Sp.step.use(Cd.Code.stuck{}, e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.stuck{}, e, fs, t, o, cx, x, env), h, xs => gs => p => b => k0 => k => Ac.stuck.act(x, env, 1n+n, k))
