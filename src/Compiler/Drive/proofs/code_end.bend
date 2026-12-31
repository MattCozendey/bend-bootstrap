# Drive, codes: ret and min
# =========================

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/ctx.bend as Cc
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./waits.bend as Wa
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_act.bend as Ac
import ./code_tail.bend as Ta
import ./code_ret.bend as Re

# Values for the frames
# ---------------------

# the frames get the value v of the symbol y, once K has run the code at hand
def ret.next(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n), +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs, x, r, gs), +xs: Cd.Val, k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, xs, gs}} : Cd.Step}, +y: Dr.Sym, +v: Cd.Val, +b: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), en: Ru.Ends(R.Cx.defs(x), Cd.State{c, xs, gs}, v, gs)) ->
  R.Act.is(Dr.St.ret(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, y), x, env):
  Ki.sig.use(Nat, j => R.P2({R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, gs) : Cd.Step}, R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, gs))), R.Act.is(Dr.St.ret(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, y), x, env),
    Ru.at.ends(x, n, Cd.State{c, xs, gs}, v, gs, k0, en),
    j => q => Ki.p2.use({R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, gs) : Cd.Step}, R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, gs)), R.Act.is(Dr.St.ret(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o)}, y), x, env), q,
      k => m => A.ret.ok(~limits, x, Dr.Run.code{c, e}, fs, t, Dr.Mode.moved(o), y, env, r, 1n+Nat.add(n, j),
        St.val.at(c, e, fs, t, o, x, env, r, n, h, y, t, r, St.grown.refl(r), St.tab.of(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, h), gs, a, v, b, j, k, m))))

def ret.leaf(+kd: List<&2, Cd.Def>, +a: Cd.Atom, +E: Cd.Val, +fs: List<&2, Cd.Frame>, +v: Cd.Val, +e: R.Is(Cd.Atom.val(kd, E, a), v)) -> Ru.Ends(kd, Cd.State{Cd.Code.ret{a}, E, fs}, v, fs):
  +s = {Cd.State{Cd.Code.ret{a}, E, fs} : Cd.State}
  (s, (Ru.gets.refl(kd, s), ((%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, E, a), Some{v}, e) : {Cd.Step.with(_, x => Cd.Step.ret(x, fs)) == Cd.Step.ret(v, fs) : Cd.Step}; {==}),
    (%Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, E, a), Some{v}, e) : {Some{Nat.add(Sp.Maybe.words(_), Sp.Frames.words(fs))} == Some{R.Hands(v, fs)} : Maybe<&2, Nat>}; {==}))))

def code.ret(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.ret{a}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.ret{a}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.ret{a}, a, xs => gs => v => Cd.Step.ret(v, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.ret{a}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => k => ret.next(~limits, Cd.Code.ret{a}, e, fs, t, o, x, env, r, n, h, gs, p, xs, k0, Dr.Atom.sym(e, a), v, s, ret.leaf(R.Cx.defs(x), a, xs, gs, v, d)))

# The meet of two labels
# ----------------------

# the block ends with the two values, which K meets next
def min.end(as: List<&2, Fl.Atom>, +x: R.Cx, +env: Fl.Val, +n: Nat, +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, i: Ta.Each(as, R.Cx.env(x), env, Sy.two(u, v)), +w: R.True(Ks.Val.are_terms(Sy.two(u, v))), l: Ki.Lt(R.Cx.start(x), n),
  k: {R.Cx.at(x, n) == Cd.Step.min(u, v, gs) : Cd.Step}, m: R.Held(x, n, 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs))), hd: R.Made(x, gs)) -> R.End.is(Dr.Fin.end(Dr.Fin.min{}, as), x, env, gs):
  match as:
    case Con{+a, Con{+b, _}}:
      (p, q) = i
      (p2, _) = q
      (u, (v, ((p, K.and.l(Ks.Val.is_term(u), Bool.and(Ks.Val.is_term(v), True{}), w)), ((p2, K.and.l(Ks.Val.is_term(v), True{}, K.and.r(Ks.Val.is_term(u), Bool.and(Ks.Val.is_term(v), True{}), w))), ((n, (l, (k, m))), hd)))))
    case Nil{}:
      Empty.absurd(R.End.is(Dr.Fin.end(Dr.Fin.min{}, Nil{}), x, env, gs), i)
    case Con{+a, Nil{}}:
      (_, q) = i
      Empty.absurd(R.End.is(Dr.Fin.end(Dr.Fin.min{}, [a]), x, env, gs), q)

def min.words(-kd: List<&2, Cd.Def>, +a: Cd.Atom, +b: Cd.Atom, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +u: Cd.Val, +v: Cd.Val, d1: R.Is(Cd.Atom.val(kd, xs, a), u), d2: R.Is(Cd.Atom.val(kd, xs, b), v)) ->
  {Sp.State.words(kd, Cd.State{Cd.Code.min{a, b}, xs, gs}) == Some{Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs))} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, xs, a), Some{u}, d1) : {Some{Nat.add(Nat.add(Sp.Maybe.words(_), Sp.Maybe.words(Cd.Atom.val(kd, xs, b))), Sp.Frames.words(gs))} == Some{Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs))} : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, xs, b), Some{v}, d2) : {Some{Nat.add(Nat.add(Sp.Val.words(u, False{}), Sp.Maybe.words(_)), Sp.Frames.words(gs))} == Some{Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs))} : Maybe<&2, Nat>}
  Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, Nat.add(Nat.add(Sp.Val.words(u, False{}), Sp.Val.words(v, False{})), Sp.Frames.words(gs)), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs)),
    Cc.add_assoc(Sp.Val.words(u, False{}), Sp.Val.words(v, False{}), Sp.Frames.words(gs)))

def min.tail(~limits: Cfg.Limits, +a: Cd.Atom, +b: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.min{a, b}, e, fs, t, o), x, env, r, n),
  +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +xs: Cd.Val, +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.min{a, b}, xs, gs}} : Cd.Step}, +u: Cd.Val, +v: Cd.Val, +d1: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), u),
  +d2: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, b), v), +s1: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), u), +s2: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, b)), v), +k: {R.Cx.at(x, 1n+n) == Cd.Step.min(u, v, gs) : Cd.Step}, +tp: R.Plain(gs)) ->
  R.Act.is(Dr.St.tail(~limits, Se.at(Cd.Code.min{a, b}, e, fs, t, o), True{}, [Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)], Dr.Fin.min{}), x, env):
  St.ok.use(Dr.Run.code{Cd.Code.min{a, b}, e}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(~limits, Se.at(Cd.Code.min{a, b}, e, fs, t, o), True{}, [Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)], Dr.Fin.min{}), x, env), h,
    _ => _ => w => _ => _ => _ => Ta.tail.ok(~limits, Dr.Run.code{Cd.Code.min{a, b}, e}, fs, t, o, True{}, [Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)], Dr.Fin.min{}, x, env, r, n, h, gs, p, Sy.two(u, v),
      Sy.syms.two(Dr.Atom.sym(e, a), Dr.Atom.sym(e, b), R.Cx.defs(x), r, u, v, s1, s2), tp,
      as => i => z => q => min.end(as, x, env, 1n+n, u, v, gs, i, z, St.went.next(Dr.Mode.goes(o), x, n, w), k,
        Ru.held.now(x, n, Cd.State{Cd.Code.min{a, b}, xs, gs}, k0, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, gs)), min.words(R.Cx.defs(x), a, b, xs, gs, u, v, d1, d2)), (n, (Cd.State{Cd.Code.min{a, b}, xs, gs}, (Nil{}, (k0, {==})))))))

# two labels, whose quantities are p and q, if they name any
def min.meet(~limits: Cfg.Limits, p: Maybe<Bk.Quan>, q: Maybe<Bk.Quan>, +i: List<&2, Word(8n)>, +j: List<&2, Word(8n)>, +a: Cd.Atom, +b: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.min{a, b}, e, fs, t, o), x, env, r, n), +gs: List<&2, Cd.Frame>, +l: St.Below(fs, x, r, gs), +xs: Cd.Val, +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.min{a, b}, xs, gs}} : Cd.Step},
  +d1: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), Cd.Val.lab{i}), +d2: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, b), Cd.Val.lab{j}), k: {R.Cx.at(x, 1n+n) == Cd.Step.min.of(El.Eval.meet.of(p, q), gs) : Cd.Step}) ->
  R.Act.is(Dr.St.min.of(~limits, El.Eval.meet.of(p, q), Se.at(Cd.Code.min{a, b}, e, fs, t, o)), x, env):
  match p q:
    case Some{+p0} Some{+q0}:
      +m = {Cd.Val.lab{El.Quan.name(El.Quan.min(p0, q0))} : Cd.Val}
      +s = {Cd.State{Cd.Code.min{a, b}, xs, gs} : Cd.State}
      ret.next(~limits, Cd.Code.min{a, b}, e, fs, t, o, x, env, r, n, h, gs, l, xs, k0, Dr.Sym.lab(El.Quan.name(El.Quan.min(p0, q0))), m, {==},
        (s, (Ru.gets.refl(R.Cx.defs(x), s), (Equal.trans(Cd.Step, Cd.State.step(R.Cx.defs(x), s), R.Cx.at(x, 1n+n), Cd.Step.ret(m, gs), Equal.sym(Cd.Step, R.Cx.at(x, 1n+n), Cd.State.step(R.Cx.defs(x), s), Ru.at.next(x, n, s, k0)), k),
          min.words(R.Cx.defs(x), a, b, xs, gs, Cd.Val.lab{i}, Cd.Val.lab{j}, d1, d2)))))
    case Some{_} None{}:
      Ac.stuck.act(x, env, 1n+n, k)
    case None{} _:
      Ac.stuck.act(x, env, 1n+n, k)

# what the optimizer sees of the two values
def min.look(~limits: Cfg.Limits, l1: Dr.Look, l2: Dr.Look, +a: Cd.Atom, +b: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.min{a, b}, e, fs, t, o), x, env, r, n),
  +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +xs: Cd.Val, +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.min{a, b}, xs, gs}} : Cd.Step}, +u: Cd.Val, +v: Cd.Val, +d1: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), u),
  +d2: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, b), v), +k: {R.Cx.at(x, 1n+n) == Cd.Step.min(u, v, gs) : Cd.Step}, i1: T.Look.is(l1, Dr.Atom.sym(e, a), x, env, r, u), i2: T.Look.is(l2, Dr.Atom.sym(e, b), x, env, r, v),
  z: R.Act.is(Dr.St.tail(~limits, Se.at(Cd.Code.min{a, b}, e, fs, t, o), True{}, [Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)], Dr.Fin.min{}), x, env)) -> R.Act.is(Dr.St.min(~limits, l1, l2, Se.at(Cd.Code.min{a, b}, e, fs, t, o), Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)), x, env):
  match l1 l2:
    case Dr.Look.imm{Fl.Val.lab{+i}} Dr.Look.imm{Fl.Val.lab{+j}}:
      Sy.is.use(Cd.Val.lab{i}, u => @+d1: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), u) -> @+k: {R.Cx.at(x, 1n+n) == Cd.Step.min(u, v, gs) : Cd.Step} ->
          R.Act.is(Dr.St.min.of(~limits, El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), Se.at(Cd.Code.min{a, b}, e, fs, t, o)), x, env), u, i1,
        d1 => k => Sy.is.use(Cd.Val.lab{j}, v => @+d2: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, b), v) -> @+k: {R.Cx.at(x, 1n+n) == Cd.Step.min(Cd.Val.lab{i}, v, gs) : Cd.Step} ->
            R.Act.is(Dr.St.min.of(~limits, El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), Se.at(Cd.Code.min{a, b}, e, fs, t, o)), x, env), v, i2,
          d2 => k => min.meet(~limits, El.Quan.read(i), El.Quan.read(j), i, j, a, b, e, fs, t, o, x, env, r, n, h, gs, p, xs, k0, d1, d2, k))(d2, k))(d1, k)
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.rfl{}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.opq{}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.tup{_, _, _}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.ctor{_, _}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.nat{_}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.u32{_}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.word{_, _}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.odd{_}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.fun{_, _}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.exp{_, _}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.nil{}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.imm{Fl.Val.con{_, _}}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.nam{_, _}:
      z
    case Dr.Look.imm{Fl.Val.lab{_}} Dr.Look.con{_, _}:
      z
    case Dr.Look.imm{Fl.Val.rfl{}} _:
      z
    case Dr.Look.imm{Fl.Val.opq{}} _:
      z
    case Dr.Look.imm{Fl.Val.tup{_, _, _}} _:
      z
    case Dr.Look.imm{Fl.Val.ctor{_, _}} _:
      z
    case Dr.Look.imm{Fl.Val.nat{_}} _:
      z
    case Dr.Look.imm{Fl.Val.u32{_}} _:
      z
    case Dr.Look.imm{Fl.Val.word{_, _}} _:
      z
    case Dr.Look.imm{Fl.Val.odd{_}} _:
      z
    case Dr.Look.imm{Fl.Val.fun{_, _}} _:
      z
    case Dr.Look.imm{Fl.Val.exp{_, _}} _:
      z
    case Dr.Look.imm{Fl.Val.nil{}} _:
      z
    case Dr.Look.imm{Fl.Val.con{_, _}} _:
      z
    case Dr.Look.nam{_, _} _:
      z
    case Dr.Look.con{_, _} _:
      z

def code.min(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +b: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.min{a, b}, e, fs, t, o), x, env, r, n), +hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.min{a, b}, e, fs, t, o, cx, x, env):
  Se.two.use(Cd.Code.min{a, b}, a, b, xs => gs => u => v => Cd.Step.min(u, v, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.min{a, b}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => u => v => p => l => k0 => d1 => d2 => s1 => s2 => k => min.look(~limits, Dr.Tab.look(t, Dr.Atom.sym(e, a)), Dr.Tab.look(t, Dr.Atom.sym(e, b)), a, b, e, fs, t, o, x, env, r, n, h, gs, p, xs, k0, u, v, d1, d2, k,
      T.look.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.min{a, b}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), u, s1), T.look.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.min{a, b}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, b), v, s2),
      min.tail(~limits, a, b, e, fs, t, o, x, env, r, n, h, gs, p, xs, k0, u, v, d1, d2, s1, s2, k, Wa.plain.of(Cd.Code.min{a, b}, xs, gs, Se.waits.at(x, n, Cd.State{Cd.Code.min{a, b}, xs, gs}, k0, hn), {==}))))
