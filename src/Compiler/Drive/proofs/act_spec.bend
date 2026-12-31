# Drive: what the optimizer does in a state that is right, is right
# =================================================================

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./waits.bend as Wa

# The run of K
# ------------

# the instruction at the place s takes each value for what it is, and each frame gets what it waits for:
# a list, or the value of a term
def Takes(s: Cd.Step, -kd: List<&2, Cd.Def>) -> Data:
  match s:
    case Cd.Step.next{t}:
      R.P2(R.True(Ks.State.is_fine(kd, t)), R.True(Wa.State.takes(t)))
    case _:
      Unit

# what is known of the run of K after n steps: it is not wrong, now and one step later,
# and its instruction is fine
def Sane(-x: R.Cx, -n: Nat) -> Data:
  R.P3(R.Fine(x, n), R.Fine(x, 1n+n), Takes(R.Cx.at(x, n), R.Cx.defs(x)))

# Names for values
# ----------------

# the names of m stand for more, and its symbol for v
def Makes(m: Dr.Named, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val) -> Data:
  match m:
    case Dr.Named{s, t}:
      Sigma<&2, &2, D.Rho(), p => R.P3(R.Grown(r, p), R.TabOk(t, x, env, p), R.Is(D.Sym.den(R.Cx.defs(x), p, s), v))>

law pair.named:
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +q: Bk.Quan
  for +a: Dr.Sym
  for +b: Dr.Sym
  for +u: Cd.Val
  for +v: Cd.Val
  for ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), u)
  for hb: R.Is(D.Sym.den(R.Cx.defs(x), r, b), v)
  for ta: R.True(Ks.Val.is_term(u))
  for tb: R.True(Ks.Val.is_term(v))
  Makes(Dr.Pair.named(q, t, a, b), x, env, r, Cd.Val.tup{q, u, v})

law lit.named:
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +v: Cd.Val
  for c: R.True(Ks.Val.is_const(v))
  Makes(Dr.Lit.named(v, t), x, env, r, v)

# the parts of the pair v: the name of the quantity, and the components
def Parts.is(p: Dr.Parts, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val) -> Data:
  match p:
    case Dr.Parts.ok{l, a, b, t}:
      Sigma<&2, &2, D.Rho(), p2 => Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z =>
        R.P3(R.Grown(r, p2), R.TabOk(t, x, env, p2),
          R.P4({v == Cd.Val.tup{q, y, z} : Cd.Val}, R.Is(D.Sym.den(R.Cx.defs(x), p2, l), Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}),
            R.Is(D.Sym.den(R.Cx.defs(x), p2, a), y), R.Is(D.Sym.den(R.Cx.defs(x), p2, b), z)))>>>>
    case Dr.Parts.no{}:
      {R.K.is_pair(v) == False{} : Bool}
    case Dr.Parts.ask{i, e}:
      R.P3({s == Dr.Sym.nam{i} : Dr.Sym}, R.Is(D.Rho.at(r, i), v), R.EntOk(e, x, i, env, r, v))

law parts.ok:
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for +h: R.TabOk(t, x, env, r)
  for +s: Dr.Sym
  for +v: Cd.Val
  for hs: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v)
  Parts.is(Dr.Look.parts(Dr.Tab.look(t, s), t), s, x, env, r, v)

# Building
# --------

# build the name i of the state s, which is its first task
law build.ok:
  for ~limits: Cfg.Limits
  for +x: R.Cx
  for +cx: Dr.Ctx
  for hc: R.Ctx.fits(~limits, cx, R.Cx.env(x))
  for +u: Dr.Run
  for +fs: List<&2, Dr.Fr>
  for +t: Dr.Tab
  for +o: Dr.Mode
  for +i: Nat
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(Dr.St.task(Dr.St{u, fs, t, o}, i), x, env, r, n)
  R.Act.is(Dr.St.build(~limits, Dr.Tab.at(t, i), cx, Dr.St.task(Dr.St{u, fs, t, o}, i), i), x, env)

# Values for frames
# -----------------

# the first frame gets the value y
law ret.ok:
  for ~limits: Cfg.Limits
  for +x: R.Cx
  for +u: Dr.Run
  for +fs: List<&2, Dr.Fr>
  for +t: Dr.Tab
  for +o: Dr.Mode
  for +y: Dr.Sym
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(Dr.St{Dr.Run.val{y}, fs, t, o}, x, env, r, n)
  R.Act.is(Dr.St.ret(~limits, Dr.St{u, fs, t, o}, y), x, env)

# Calls
# -----

law call.ok:
  for ~limits: Cfg.Limits
  for +x: R.Cx
  for +cx: Dr.Ctx
  for hc: R.Ctx.fits(~limits, cx, R.Cx.env(x))
  for +d: Bool
  for +f: Dr.Sym
  for +y: Dr.Sym
  for +fs: List<&2, Dr.Fr>
  for +t: Dr.Tab
  for +o: Dr.Mode
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n)
  for hn: Sane(x, n)
  R.Act.is(Dr.St.call(~limits, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), x, env)

law args.ok:
  for ~limits: Cfg.Limits
  for +x: R.Cx
  for +cx: Dr.Ctx
  for hc: R.Ctx.fits(~limits, cx, R.Cx.env(x))
  for +k: List<&2, Word(8n)>
  for +p: Dr.Sym
  for +fs: List<&2, Dr.Fr>
  for +t: Dr.Tab
  for +o: Dr.Mode
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, r, n)
  for hn: Sane(x, n)
  R.Act.is(Dr.St.args(~limits, cx, Dr.St{Dr.Run.args{k, p}, fs, t, o}, k, p), x, env)

# Codes
# -----

# a code that calls
def Code.is_call(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.app{_, _, _}:
      True{}
    case Cd.Code.apply{_, _, _}:
      True{}
    case Cd.Code.call{_, _}:
      True{}
    case Cd.Code.jump{_}:
      True{}
    case _:
      False{}

# what the optimizer does in the state s with the code c and the environment e
def Code.right(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, fs: List<&2, Dr.Fr>, t: Dr.Tab, o: Dr.Mode, cx: Dr.Ctx, -x: R.Cx, +env: Fl.Val) -> Data:
  R.Act.is(Dr.St.code(~limits, c, cx, Dr.St{Dr.Run.code{c, e}, fs, t, o}, e), x, env)

law code.calls:
  for ~limits: Cfg.Limits
  for +x: R.Cx
  for +cx: Dr.Ctx
  for hc: R.Ctx.fits(~limits, cx, R.Cx.env(x))
  for +c: Cd.Code
  for ic: R.True(Code.is_call(c))
  for +e: List<&2, Dr.Sym>
  for +fs: List<&2, Dr.Fr>
  for +t: Dr.Tab
  for +o: Dr.Mode
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n)
  for hn: Sane(x, n)
  for hm: Sane(x, 1n+n)
  Code.right(~limits, c, e, fs, t, o, cx, x, env)

# a code that looks for a constructor or a label
def Code.is_test(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.case{_, _, _, _, _}:
      True{}
    case Cd.Code.mat{_, _, _, _}:
      True{}
    case _:
      False{}

law code.tests:
  for ~limits: Cfg.Limits
  for +x: R.Cx
  for +cx: Dr.Ctx
  for hc: R.Ctx.fits(~limits, cx, R.Cx.env(x))
  for +c: Cd.Code
  for ic: R.True(Code.is_test(c))
  for +e: List<&2, Dr.Sym>
  for +fs: List<&2, Dr.Fr>
  for +t: Dr.Tab
  for +o: Dr.Mode
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n)
  for hn: Sane(x, n)
  for hm: Sane(x, 1n+n)
  Code.right(~limits, c, e, fs, t, o, cx, x, env)

law code.ok:
  for ~limits: Cfg.Limits
  for +x: R.Cx
  for +cx: Dr.Ctx
  for hc: R.Ctx.fits(~limits, cx, R.Cx.env(x))
  for +c: Cd.Code
  for +e: List<&2, Dr.Sym>
  for +fs: List<&2, Dr.Fr>
  for +t: Dr.Tab
  for +o: Dr.Mode
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n)
  for hn: Sane(x, n)
  for hm: Sane(x, 1n+n)
  for hk: Sane(x, 2n+n)
  Code.right(~limits, c, e, fs, t, o, cx, x, env)

# Going on in another block
# -------------------------

# Some act goes on with s in another block
def Maybe.right(a: Maybe<&2, Dr.Act>, -x: R.Cx, +env: Fl.Val) -> Data:
  match a:
    case Some{a0}:
      R.Act.is(a0, x, env)
    case None{}:
      Unit

# h, as: the template of the state s, with its first frames, and what its block gets
law leave.ok:
  for ~limits: Cfg.Limits
  for +x: R.Cx
  for +s: Dr.St
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(s, x, env, r, n)
  for +g: Dr.Tpl
  for +as: List<&2, Fl.Atom>
  for m: {Dr.St.made(~limits, Dr.St.topped(~limits, s)) == Dr.Made.ok{g, as} : Dr.Made}
  Maybe.right(Dr.St.leave(~limits, s, g, as), x, env)

# All states
# ----------

# LAW: what the optimizer does in a state that is right, is right
law act.ok:
  for ~limits: Cfg.Limits
  for +x: R.Cx
  for +cx: Dr.Ctx
  for hc: R.Ctx.fits(~limits, cx, R.Cx.env(x))
  for +s: Dr.St
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(s, x, env, r, n)
  for hn: Sane(x, n)
  for hm: Sane(x, 1n+n)
  for hk: Sane(x, 2n+n)
  R.Act.is(Dr.St.act(~limits, cx, s), x, env)
