# Calls: the instruction jump
# ===========================
#
# K goes to the code of a def that is no function.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./waits.bend as Wa
import ./act_spec.bend as A
import ./info_spec.bend as Is
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_tail.bend as Tl
import ./call_defs.bend as Df
import ./call_const.bend as Co
import ./call_held.bend as He
import ./call_state.bend as Cs
import ./call_ret.bend as Re
import ./call_args.bend as Ca

# After the step of K
# -------------------

# the parts of the next state that do not depend on what it does
def Next(-t: Dr.Tab, -o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat) -> Data:
  R.P4(R.TabOk(t, x, env, r), R.Went(Dr.Mode.goes(Dr.Mode.moved(o)), x, 1n+n), R.Tasks(St.tasks(Dr.Mode.moved(o)), r), {Dr.Mode.has_plain(Dr.Mode.moved(o)) == R.Cx.plain(x) : Bool})

def next.of(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n)) -> Next(t, o, x, env, r, n):
  St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, Next(t, o, x, env, r, n), h,
    tb => _ => w => _ => tk => pl => (tb, (St.went.moved(o, x, 1n+n, St.went.next(Dr.Mode.goes(o), x, n, w)), (St.tasks.moved(o, r, r, St.grown.refl(r), tk), St.plain.moved(o, x, pl)))))

# The jump
# --------

# a jump that is not wrong is one to a def that is no function
def jump.use(m: Maybe<&2, Cd.Def>, -gs: List<&2, Cd.Frame>, -s: Cd.Step, -G: Type, e: {s == Cd.Step.jump(m, gs) : Cd.Step}, w: {R.Step.is_wrong(s) == False{} : Bool},
  f: @+j: List<&2, Word(8n)> -> @+c: Cd.Code -> @+q: {m == Some{Cd.Def.run{j, c}} : Maybe<&2, Cd.Def>} -> @+k: {s == Cd.Step.next{Cd.State{c, Sy.one(Cd.Val.nil{}), gs}} : Cd.Step} -> G) -> G:
  match m:
    case Some{Cd.Def.run{+j, +c}}:
      f(j, c, {==}, e)
    case Some{Cd.Def.fun{_, _, _}}:
      Se.not.wrong(G, s, e, w)
    case None{}:
      Se.not.wrong(G, s, e, w)

# what can go in place of the def k is so in the book of E
def Bodied(~limits: Cfg.Limits, b: Maybe<&2, Fc.Body>, -E: D.Env, +k: List<&2, Word(8n)>) -> Data:
  match b:
    case Some{b0}:
      Sigma<&2, &2, Fc.Info, i => R.P2({D.Info.of(~limits, D.Env.book(E), k) == Some{i} : Maybe<&2, Fc.Info>}, {Is.Info.body(i) == Some{b0} : Maybe<&2, Fc.Body>})>
    case None{}:
      Unit

def body.of(~limits: Cfg.Limits, i: Maybe<&2, Fc.Info>, -E: D.Env, -k: List<&2, Word(8n)>, kn: Ca.Known(~limits, i, E, k)) -> Bodied(~limits, Dr.Info.body(i), E, k):
  match i:
    case Some{Fc.Info{+ds, +w, Some{+b}, +a, +il}}:
      (Fc.Info{ds, w, Some{b}, a, il}, (kn, {==}))
    case Some{Fc.Info{_, _, None{}, _, _}}:
      Unit{}
    case None{}:
      Unit{}

# the frames get the constant v, which is y
def value.ok(+v: Fl.Val, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, nx: Next(t, o, x, env, r, n), +y: Cd.Val, +dy: R.Is(D.Imm.den(R.Cx.defs(x), v), y), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  g: He.Gave(x, 1n+n, y, gs)) -> R.Right(Dr.St{Dr.Run.val{Dr.Sym.imm{v}}, fs, t, Dr.Mode.moved(o)}, x, env):
  (tb, n1) = nx
  (went, n2) = n1
  (tk, pl) = n2
  (+m, g1) = g
  (l, g2) = g1
  (k, hw) = g2
  (r, (m, St.st.val(Dr.Sym.imm{v}, fs, t, Dr.Mode.moved(o), x, env, r, m, tb, gs, a, y, dy, k, Re.went.later(Dr.Mode.goes(Dr.Mode.moved(o)), x, 1n+n, m, went, l), Ru.held.more(x, m, 0n, 4n, R.Hands(y, gs), hw), tk, pl)))

def const.ok(+k: List<&2, Word(8n)>, +v: Fl.Val, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, nx: Next(t, o, x, env, r, n), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  +k1: {R.Cx.at(x, 1n+n) == Cd.Step.jump(Cd.Def.find(R.Cx.defs(x), k), gs) : Cd.Step}, h: Co.Const(D.Env.book(R.Cx.env(x)), k, v, gs)) -> R.Right(Dr.St{Dr.Run.val{Dr.Sym.imm{v}}, fs, t, Dr.Mode.moved(o)}, x, env):
  (+y, h1) = h
  (dn, g) = h1
  (dy, _) = dn
  value.ok(v, fs, t, o, x, env, r, n, nx, y, dy, gs, a, He.gave(x, 1n+n, Cd.Step.jump(Cd.Def.find(R.Cx.defs(x), k), gs), y, gs, k1, g))

# K held the frames
def jump.held(+x: R.Cx, +n: Nat, +k: List<&2, Word(8n)>, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}} : Cd.Step}) -> R.Held(x, 1n+n, 0n, Sp.Frames.words(gs)):
  Ru.held.now(x, n, Cd.State{Cd.Code.jump{k}, xs, gs}, k0, Sp.Frames.words(gs), {==})

# the block ends with a jump to the block of the def k
def jump.tail(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{Cd.Code.jump{k}, e}, fs, t, o}, x, env, r, n), +xs: Cd.Val, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}} : Cd.Step}, +k1: {R.Cx.at(x, 1n+n) == Cd.Step.jump(Cd.Def.find(R.Cx.defs(x), k), gs) : Cd.Step}, +tp: R.Plain(gs), w: R.Fine(x, 1n+n)) ->
  R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.code{Cd.Code.jump{k}, e}, fs, t, o}, True{}, Nil{}, Dr.Fin.call{k}), x, env):
  +s = {Dr.St{Dr.Run.code{Cd.Code.jump{k}, e}, fs, t, o} : Dr.St}
  jump.use(Cd.Def.find(R.Cx.defs(x), k), gs, R.Cx.at(x, 1n+n), R.Act.is(Dr.St.tail(~limits, s, True{}, Nil{}, Dr.Fin.call{k}), x, env), k1, w,
    j => c => q => k2 => St.ok.use(Dr.Run.code{Cd.Code.jump{k}, e}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(~limits, s, True{}, Nil{}, Dr.Fin.call{k}), x, env), h,
      _ => _ => went => _ => _ => _ => Tl.tail.ok(~limits, Dr.Run.code{Cd.Code.jump{k}, e}, fs, t, o, True{}, Nil{}, Dr.Fin.call{k}, x, env, r, n, h, gs, a, Cd.Val.nil{}, {==}, tp,
        as => ea => ws => _ => Ca.end.ok(~limits, as, k, Cd.Def.run{j, c}, Nil{}, x, env, 1n+n, Cd.Val.nil{}, gs, ea, ws, Unit{}, St.went.next(Dr.Mode.goes(o), x, n, went), q, k2,
          Ru.held.more(x, 1n+n, 0n, 2n, Sp.Frames.words(gs), jump.held(x, n, k, xs, gs, k0)), Df.run.flags(D.Env.book(R.Cx.env(x)), k, j, c, q)))))

# The rows that end with jump.tail take some seconds to check: Bend compares the fuel of
# Dr.St.tail one by one (code_tail.bend).
def jump.of(~limits: Cfg.Limits, bd: Maybe<&2, Fc.Body>, stays: Bool, +k: List<&2, Word(8n)>, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{Cd.Code.jump{k}, e}, fs, t, o}, x, env, r, n), +xs: Cd.Val,
  +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.jump{k}, xs, gs}} : Cd.Step}, +k1: {R.Cx.at(x, 1n+n) == Cd.Step.jump(Cd.Def.find(R.Cx.defs(x), k), gs) : Cd.Step}, +tp: R.Plain(gs), w: R.Fine(x, 1n+n), hb: Bodied(~limits, bd, R.Cx.env(x), k)) ->
  R.Act.is(Dr.St.jump.of(~limits, bd, stays, Dr.St{Dr.Run.code{Cd.Code.jump{k}, e}, fs, t, o}, k), x, env):
  match bd stays:
    case Some{Fc.Body.val{+v}} _:
      (+i, p) = hb
      (hi, hv) = p
      const.ok(k, v, fs, t, o, x, env, r, n, next.of(Cd.Code.jump{k}, e, fs, t, o, x, env, r, n, h), gs, a, k1, Co.const(~limits, D.Env.book(R.Cx.env(x)), k, i, hi, v, hv, gs))
    case Some{Fc.Body{+z, Cd.Def.run{+j, +c}}} False{}:
      (+i, p) = hb
      (hi, hd) = p
      +q = {Is.info.code(~limits, D.Env.book(R.Cx.env(x)), k, i, hi, z, Cd.Def.run{j, c}, hd) : {Cd.Def.find(R.Cx.defs(x), k) == Some{Cd.Def.run{j, c}} : Maybe<&2, Cd.Def>}}
      +s = {Dr.St{Dr.Run.code{Cd.Code.jump{k}, e}, fs, t, o} : Dr.St}
      (Ki.p4.use(R.TabOk(t, x, env, r), R.Went(Dr.Mode.goes(Dr.Mode.moved(o)), x, 1n+n), R.Tasks(St.tasks(Dr.Mode.moved(o)), r), {Dr.Mode.has_plain(Dr.Mode.moved(o)) == R.Cx.plain(x) : Bool},
        R.Right(Dr.St.enter(~limits, Dr.St.moved(s), c, [Dr.Sym.nil()]), x, env), next.of(Cd.Code.jump{k}, e, fs, t, o, x, env, r, n, h),
        tb => went => tk => pl => (r, (1n+n, Cs.enter.ok(~limits, Dr.Run.code{Cd.Code.jump{k}, e}, c, [Dr.Sym.nil()], fs, t, Dr.Mode.moved(o), x, env, r, 1n+n, tb, gs, a, Sy.one(Cd.Val.nil{}), {==},
          (%q : {R.Cx.at(x, 1n+n) == Cd.Step.jump(_, gs) : Cd.Step}; k1), went, Ru.held.more(x, 1n+n, 0n, 4n, Sp.Frames.words(gs), jump.held(x, n, k, xs, gs, k0)), tk, pl)))),
        (r, (n, Cs.stay.ok(s, x, env, r, n, h))))
    case Some{Fc.Body{_, Cd.Def.run{_, _}}} True{}:
      jump.tail(~limits, k, e, fs, t, o, x, env, r, n, h, xs, gs, a, k0, k1, tp, w)
    case Some{Fc.Body{+z, Cd.Def.fun{+j, +d, +c}}} _:
      (+i, p) = hb
      (hi, hd) = p
      Se.not.wrong(R.Act.is(Dr.St.jump.of(~limits, Some{Fc.Body{z, Cd.Def.fun{j, d, c}}}, stays, Dr.St{Dr.Run.code{Cd.Code.jump{k}, e}, fs, t, o}, k), x, env), R.Cx.at(x, 1n+n),
        (%Is.info.code(~limits, D.Env.book(R.Cx.env(x)), k, i, hi, z, Cd.Def.fun{j, d, c}, hd) : {R.Cx.at(x, 1n+n) == Cd.Step.jump(_, gs) : Cd.Step}; k1), w)
    case Some{Fc.Body.rec{_, _}} _:
      jump.tail(~limits, k, e, fs, t, o, x, env, r, n, h, xs, gs, a, k0, k1, tp, w)
    case None{} _:
      jump.tail(~limits, k, e, fs, t, o, x, env, r, n, h, xs, gs, a, k0, k1, tp, w)

def code.jump(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +k: List<&2, Word(8n)>, kn: Ca.Known(~limits, Dr.Ctx.info(cx, k), R.Cx.env(x), k), +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.jump{k}, e, fs, t, o), x, env, r, n), w: R.Fine(x, 1n+n), hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.jump{k}, e, fs, t, o, cx, x, env):
  Se.step.use(Cd.Code.jump{k}, e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.jump{k}, e, fs, t, o, cx, x, env), h,
    xs => gs => a => _ => k0 => k1 => jump.of(~limits, Dr.Body.fit(~limits, Dr.Info.body(Dr.Ctx.info(cx, k)), d => Dr.Ctx.runs(cx, Dr.Info.chain(Dr.Ctx.info(cx, k)), d), u => False{}), Dr.Mode.stays(o), k, e, fs, t, o, x, env, r, n, h, xs, gs, a, k0, k1, Wa.plain.of(Cd.Code.jump{k}, xs, gs, Se.waits.at(x, n, Cd.State{Cd.Code.jump{k}, xs, gs}, k0, hn), {==}), w, Ca.fit.or(~limits, Dr.Info.body(Dr.Ctx.info(cx, k)), d => Dr.Ctx.runs(cx, Dr.Info.chain(Dr.Ctx.info(cx, k)), d), False{}, z => Bodied(~limits, z, R.Cx.env(x), k), body.of(~limits, Dr.Ctx.info(cx, k), R.Cx.env(x), k, kn), Unit{})))
