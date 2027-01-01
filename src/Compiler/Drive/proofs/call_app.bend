# Calls: law call.ok
# ==================

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../Naive/proofs/ctx.bend as Cc
import ../../Naive/proofs/nodes.bend as N
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_kit.bend as Vk
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_act.bend as Ac
import ./code_tail.bend as Tl
import ./val_spec.bend as V
import ./tab_nat.bend as W
import ./call_defs.bend as Df
import ./call_words.bend as Wo
import ./call_state.bend as Cs
import ./call_calc.bend as Cl
import ./call_args.bend as Ca
import ./call_fun.bend as Fu
import ../../Code/proofs/view.bend as Vc
import ../../Flow/proofs/view.bend as Vf

# The call stays
# --------------

def app.end(as: List<&2, Fl.Atom>, +d: Bool, +x: R.Cx, +env: Fl.Val, +n: Nat, +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, i: Tl.Each(as, R.Cx.env(x), env, Sy.two(u, v)), +w: R.True(Ks.Val.are_terms(Sy.two(u, v))), l: Ki.Lt(R.Cx.start(x), n),
  k: {R.Cx.at(x, n) == Cd.Step.app(R.Cx.defs(x), d, u, v, gs) : Cd.Step}, m: R.Held(x, n, 0n, Nat.add(Wo.one(u), R.Hands(v, gs))), hd: R.Had(x, Cd.Step.app(R.Cx.defs(x), d, u, v, gs), gs)) -> R.End.is(Dr.Fin.end(Dr.Fin.app{d}, as), x, env, gs):
  match as:
    case Con{+a, Con{+b, _}}:
      (p, (p2, _)) = i
      (u, (v, ((p, K.and.l(Ks.Val.is_term(u), Bool.and(Ks.Val.is_term(v), True{}), w)), ((p2, K.and.l(Ks.Val.is_term(v), True{}, K.and.r(Ks.Val.is_term(u), Bool.and(Ks.Val.is_term(v), True{}), w))), ((n, (l, (k, m))), hd)))))
    case Nil{}: Empty.absurd(R.End.is(Dr.Fin.end(Dr.Fin.app{d}, Nil{}), x, env, gs), i)
    case Con{+a, Nil{}}:
      (_, q) = i
      Empty.absurd(R.End.is(Dr.Fin.end(Dr.Fin.app{d}, [a]), x, env, gs), q)

# a state that calls the function u of f with the value v of y
def At(-d: Bool, -f: Dr.Sym, -y: Dr.Sym, -fs: List<&2, Dr.Fr>, -x: R.Cx, -r: D.Rho(), -n: Nat, -u: Cd.Val, -v: Cd.Val, -gs: List<&2, Cd.Frame>) -> Data:
  R.P6(St.Below(fs, x, r, gs), R.Is(D.Sym.den(R.Cx.defs(x), r, f), u), R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), {R.Cx.at(x, n) == Cd.Step.app(R.Cx.defs(x), d, u, v, gs) : Cd.Step},
    R.Held(x, n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(v)), Sp.Frames.words(gs))), Cs.Hads(x, Cd.Step.app(R.Cx.defs(x), d, u, v, gs), gs))

def tail.ok(~limits: Cfg.Limits, +d: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, s: At(d, f, y, fs, x, r, n, u, v, gs)) ->
  R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, Dr.Mode.goes(o), [f, y], Dr.Fin.app{d}), x, env):
  (+a, (+b, (+c, (+k0, (m, (tp, hd)))))) = s
  +m2 = {(%Cc.add_assoc(Wo.one(u), Wo.one(v), Sp.Frames.words(gs)) : R.Held(x, n, 0n, _); m) : R.Held(x, n, 0n, Nat.add(Wo.one(u), R.Hands(v, gs)))}
  St.ok.use(Dr.Run.app{d, f, y}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(~limits, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, Dr.Mode.goes(o), [f, y], Dr.Fin.app{d}), x, env), h,
    _ => _ => went => _ => _ => _ => Tl.tail.ok(~limits, Dr.Run.app{d, f, y}, fs, t, o, Dr.Mode.goes(o), [f, y], Dr.Fin.app{d}, x, env, r, n, h, gs, a, Sy.two(u, v), Sy.syms.two(f, y, R.Cx.defs(x), r, u, v, b, c), tp,
      as => ea => ws => go => app.end(as, d, x, env, n, u, v, gs, ea, ws, (%go : R.Went(_, x, n); went), k0, m2, hd)))

# K is stuck
def stuck.ok(-d: Bool, -f: Dr.Sym, -y: Dr.Sym, -fs: List<&2, Dr.Fr>, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +n: Nat, +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, s: At(d, f, y, fs, x, r, n, u, v, gs), e: {Cd.Step.app(R.Cx.defs(x), d, u, v, gs) == Cd.Step.stuck{} : Cd.Step}) -> R.Act.is(Dr.Act.stuck(), x, env):
  (_, (_, (_, (k0, _)))) = s
  Ac.stuck.act(x, env, n, Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.app(R.Cx.defs(x), d, u, v, gs), Cd.Step.stuck{}, k0, e))

# One argument more
# -----------------

def Arg(+d: Bool, +v: Cd.Val) -> Cd.Val:
  N.ar(d, v, Cd.Val.nil{})

def is_con(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.con{_, _}: True{}
    case _: False{}

def term.con(v: Cd.Val, h: R.True(Ks.Val.is_term(v))) -> {is_con(v) == False{} : Bool}:
  Vc.val.at.f(8n, Bool, v, u => is_con(u), _ => False{}, u => r => R.True(Ks.Val.is_term(u)) -> {r == False{} : Bool}, _ => _ => {==}, {==},
    a => b => h0 => K.ff({True{} == False{} : Bool}, h0))(h)

def append.no(ws: Cd.Val, -zs: Cd.Val, h: {is_con(ws) == False{} : Bool}) -> {Cd.Val.append(ws, zs) == zs : Cd.Val}:
  Vc.val.at.f(8n, Cd.Val, ws, u => Cd.Val.append(u, zs), _ => zs, u => r => {is_con(u) == False{} : Bool} -> {r == zs : Cd.Val}, _ => _ => {==}, {==},
    a => b => h0 => K.ft({Cd.Val.append(Cd.Val.con{a, b}, zs) == zs : Cd.Val}, h0))(h)

# the argument is the first one: the list so far is no list, or empty
def snoc.first(+d: Bool, +y: Dr.Sym, +kd: List<&2, Cd.Def>, +r: D.Rho(), +ws: Cd.Val, +v: Cd.Val, dy: R.Is(D.Sym.den(kd, r, y), v), e: {Cd.Val.append(ws, Arg(d, v)) == Arg(d, v) : Cd.Val}) ->
  R.Is(D.Sym.den(kd, r, Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{y, Dr.Sym.nil()}}), Cd.Val.append(ws, Arg(d, v))):
  %Equal.sym(Cd.Val, Cd.Val.append(ws, Arg(d, v)), Arg(d, v), e) : R.Is(D.Sym.den(kd, r, Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{y, Dr.Sym.nil()}}), _)
  Sy.con.mk(Some{N.fl(d)}, D.Sym.den(kd, r, Dr.Sym.con{y, Dr.Sym.nil()}), N.fl(d), Cd.Val.con{v, Cd.Val.nil{}}, {==}, Sy.con.mk(D.Sym.den(kd, r, y), Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, dy, {==}))

# a constant is no list with a value
def imm.con(w: Fl.Val, +E: D.Env, +ws: Cd.Val, +h: R.Is(D.Imm.den(D.Env.defs(E), w), ws)) -> {is_con(ws) == False{} : Bool}:
  match w:
    case Fl.Val.nil{}: Sy.is.use(Cd.Val.nil{}, z => {is_con(z) == False{} : Bool}, ws, h, {==})
    case Fl.Val.con{_, _}: Sy.no.use({is_con(ws) == False{} : Bool}, ws, h)
    case Fl.Val.odd{_}: Sy.no.use({is_con(ws) == False{} : Bool}, ws, h)
    case Fl.Val.lab{+k}: term.con(ws, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.lab{k}, ws, V.val.imm(E, Fl.Val.lab{k}, ws, h))))
    case Fl.Val.rfl{}: term.con(ws, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.rfl{}, ws, V.val.imm(E, Fl.Val.rfl{}, ws, h))))
    case Fl.Val.opq{}: term.con(ws, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.opq{}, ws, V.val.imm(E, Fl.Val.opq{}, ws, h))))
    case Fl.Val.tup{+q, +a, +b}: term.con(ws, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.tup{q, a, b}, ws, V.val.imm(E, Fl.Val.tup{q, a, b}, ws, h))))
    case Fl.Val.ctor{+k, +us}: term.con(ws, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.ctor{k, us}, ws, V.val.imm(E, Fl.Val.ctor{k, us}, ws, h))))
    case Fl.Val.nat{+i}: term.con(ws, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.nat{i}, ws, V.val.imm(E, Fl.Val.nat{i}, ws, h))))
    case Fl.Val.u32{+i}: term.con(ws, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.u32{i}, ws, V.val.imm(E, Fl.Val.u32{i}, ws, h))))
    case Fl.Val.word{+i, +j}: term.con(ws, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.word{i, j}, ws, V.val.imm(E, Fl.Val.word{i, j}, ws, h))))
    case Fl.Val.fun{+g, +us}: term.con(ws, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.fun{g, us}, ws, V.val.imm(E, Fl.Val.fun{g, us}, ws, h))))
    case Fl.Val.exp{+g, +us}: term.con(ws, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.exp{g, us}, ws, V.val.imm(E, Fl.Val.exp{g, us}, ws, h))))

def Sym.is_con(p: Dr.Sym) -> Bool:
  match p:
    case Dr.Sym.con{_, _}: True{}
    case _: False{}

# neither is the value of a name
def sym.con(p: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), tb: R.TabOk(t, x, env, r), +ws: Cd.Val, dp: R.Is(D.Sym.den(R.Cx.defs(x), r, p), ws), c: {Sym.is_con(p) == False{} : Bool}) -> {is_con(ws) == False{} : Bool}:
  match p:
    case Dr.Sym.nam{+i}: term.con(ws, Cl.ent.term(Dr.Tab.at(t, i), x, i, env, r, ws, T.tab.at(t, x, env, r, tb, i, ws, dp)))
    case Dr.Sym.imm{+w}: imm.con(w, R.Cx.env(x), ws, dp)
    case Dr.Sym.con{_, _}: K.ft({is_con(ws) == False{} : Bool}, c)

# the list p of arguments, then the argument y
def args.snoc(p: Dr.Sym, +d: Bool, +y: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +ws: Cd.Val, +v: Cd.Val, dp: R.Is(D.Sym.den(R.Cx.defs(x), r, p), ws), +dy: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v)) ->
  R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Args.snoc(p, d, y)), Cd.Val.append(ws, Arg(d, v))):
  match p:
    case Dr.Sym.nam{+i}: snoc.first(d, y, R.Cx.defs(x), r, ws, v, dy, append.no(ws, Arg(d, v), sym.con(Dr.Sym.nam{i}, t, x, env, r, tb, ws, dp, {==})))
    case Dr.Sym.imm{+w}: snoc.first(d, y, R.Cx.defs(x), r, ws, v, dy, append.no(ws, Arg(d, v), sym.con(Dr.Sym.imm{w}, t, x, env, r, tb, ws, dp, {==})))
    case Dr.Sym.con{+a, +b}:
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Sym.con{a, Dr.Args.snoc(b, d, y)}), Cd.Val.append(z, Arg(d, v))), ws, dp,
        wa => wb => da => db => Sy.con.mk(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, Dr.Args.snoc(b, d, y)), wa, Cd.Val.append(wb, Arg(d, v)), da, args.snoc(b, d, y, t, x, env, r, tb, wb, v, db, dy)))

# A call of a def on a list of arguments
# --------------------------------------

def pap.not(d: Bool, e: Bool, -kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -ws: Cd.Val, -v: Cd.Val, -gs: List<&2, Cd.Frame>, h: {Nt.Bool.is_eq(d, e) == False{} : Bool}) -> {Cd.Step.app(kd, d, Cd.Val.pap{k, e, ws}, v, gs) == Cd.Step.stuck{} : Cd.Step}:
  match d e:
    case True{} True{}: K.ft({Cd.Step.app(kd, True{}, Cd.Val.pap{k, True{}, ws}, v, gs) == Cd.Step.stuck{} : Cd.Step}, h)
    case False{} False{}: K.ft({Cd.Step.app(kd, False{}, Cd.Val.pap{k, False{}, ws}, v, gs) == Cd.Step.stuck{} : Cd.Step}, h)
    case True{} False{}: {==}
    case False{} True{}: {==}

def pap.yes(d: Bool, e: Bool, +kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -ws: Cd.Val, -v: Cd.Val, -gs: List<&2, Cd.Frame>, h: {Nt.Bool.is_eq(d, e) == True{} : Bool}) ->
  {Cd.Step.app(kd, d, Cd.Val.pap{k, e, ws}, v, gs) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ws, Arg(d, v)), gs) : Cd.Step}:
  match d e:
    case True{} True{}: {==}
    case False{} False{}: {==}
    case True{} False{}: K.ff({Cd.Step.app(kd, True{}, Cd.Val.pap{k, False{}, ws}, v, gs) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ws, Arg(True{}, v)), gs) : Cd.Step}, h)
    case False{} True{}: K.ff({Cd.Step.app(kd, False{}, Cd.Val.pap{k, True{}, ws}, v, gs) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ws, Arg(False{}, v)), gs) : Cd.Step}, h)

# f is the def k on the list ws of arguments, and p2 is this list with y
def pap.when(~limits: Cfg.Limits, b: Bool, +cx: Dr.Ctx, +d: Bool, +e: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), +k: List<&2, Word(8n)>, +ws: Cd.Val, +v: Cd.Val,
  +gs: List<&2, Cd.Frame>, +s: At(d, f, y, fs, x, r, n, Cd.Val.pap{k, e, ws}, v, gs), +p2: Dr.Sym, +b2: R.Is(D.Sym.den(R.Cx.defs(x), r, p2), Cd.Val.append(ws, Arg(d, v))), own: R.Ctx.own(cx, R.Cx.env(x)), +kn: Ca.Known(~limits, Dr.Ctx.info(cx, k), R.Cx.env(x), k), w: R.Fine(x, n),
  +eb: {Nt.Bool.is_eq(d, e) == b : Bool}) -> R.Act.is(Dr.Act.when(b, u => Dr.St.args.as(~limits, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, k, p2)), x, env):
  match b:
    case True{}:
      (+a, (_, (_, (+k0, (m, (tp, _)))))) = s
      +xs = Cd.Val.append(ws, Arg(d, v))
      +fw = Sp.Frames.words(gs)
      +m2 = {Wo.held.by(x, n, 0n, Nat.add(Nat.add(Wo.in(ws), Wo.one(v)), fw), 2n, R.Hands(xs, gs), m, Li.lin([Wo.one(xs), Wo.in(ws), Wo.one(v), fw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.k{2n}}, {==}, (Wo.snoc.le(ws, d, v), {==}))) : R.Held(x, n, 2n, R.Hands(xs, gs))}
      St.ok.use(Dr.Run.app{d, f, y}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.args.as(~limits, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, k, p2), x, env), h,
        tb => _ => went => _ => tk => pl => Ca.args.ok(~limits, cx, k, p2, fs, t, o, x, env, r, n, Cs.st.args(k, p2, fs, t, o, x, env, r, n, tb, gs, a, xs, b2,
          Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.app(R.Cx.defs(x), d, Cd.Val.pap{k, e, ws}, v, gs), Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs), k0, pap.yes(d, e, R.Cx.defs(x), k, ws, v, gs, eb)), went, m2, tp, tk, pl), own, kn, w))
    case False{}: stuck.ok(d, f, y, fs, x, env, r, n, Cd.Val.pap{k, e, ws}, v, gs, s, pap.not(d, e, R.Cx.defs(x), k, ws, v, gs, eb))

# A call of a function whose code is known
# ----------------------------------------

def cell.le(n: Nat) -> Ki.Le(n, Sp.Cell.words(n)):
  match n:
    case 0n: {==}
    case 1n+(+m): Ki.le.up(m, m, Ki.le.refl(m))

def snoc.one(+u: Nat, +v: Cd.Val) -> Ki.Le(Wo.all(Sy.one(v)), Nat.add(u, 1n+Wo.one(v))):
  Ki.le.trans(Wo.all(Sy.one(v)), 1n+Wo.one(v), Nat.add(u, 1n+Wo.one(v)), Wo.all.one(v), Ki.le.after(u, 1n+Wo.one(v)))

# the environment us with the value v more
def snoc.all(us: Cd.Val, +v: Cd.Val) -> Ki.Le(Wo.all(Cd.Val.snoc(us, v)), Nat.add(Wo.all(us), 1n+Wo.one(v))):
  match us:
    case Cd.Val.con{+a, +b}:
      +e0 = Sp.Entry.words(a, Wo.one(a), 0n)
      %Equal.sym(Nat, Wo.all(Cd.Val.snoc(Cd.Val.con{a, b}, v)), Nat.add(e0, Wo.all(Cd.Val.snoc(b, v))), W.entry.add(a, Wo.one(a), Wo.all(Cd.Val.snoc(b, v)))) : Ki.Le(_, Nat.add(Wo.all(Cd.Val.con{a, b}), 1n+Wo.one(v)))
      %Equal.sym(Nat, Wo.all(Cd.Val.con{a, b}), Nat.add(e0, Wo.all(b)), W.entry.add(a, Wo.one(a), Wo.all(b))) : Ki.Le(Nat.add(e0, Wo.all(Cd.Val.snoc(b, v))), Nat.add(_, 1n+Wo.one(v)))
      Li.lin([e0, Wo.all(Cd.Val.snoc(b, v)), Wo.all(b), Wo.one(v)], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{3n}}}, {==}, (snoc.all(b, v), {==}))
    case Cd.Val.tup{+q, +a, +b}: snoc.one(Wo.all(Cd.Val.tup{q, a, b}), v)
    case Cd.Val.lab{+k}: snoc.one(Wo.all(Cd.Val.lab{k}), v)
    case Cd.Val.rfl{}: snoc.one(Wo.all(Cd.Val.rfl{}), v)
    case Cd.Val.opq{}: snoc.one(Wo.all(Cd.Val.opq{}), v)
    case Cd.Val.fun{+d, +f, +vs}: snoc.one(Wo.all(Cd.Val.fun{d, f, vs}), v)
    case Cd.Val.exp{+f, +vs}: snoc.one(Wo.all(Cd.Val.exp{f, vs}), v)
    case Cd.Val.pap{+k, +d, +vs}: snoc.one(Wo.all(Cd.Val.pap{k, d, vs}), v)
    case Cd.Val.nil{}: snoc.one(Wo.all(Cd.Val.nil{}), v)

def fun.not(d: Bool, e: Bool, -kd: List<&2, Cd.Def>, -c: Cd.Code, -us: Cd.Val, -v: Cd.Val, -gs: List<&2, Cd.Frame>, h: {Nt.Bool.is_eq(d, e) == False{} : Bool}) -> {Cd.Step.app(kd, d, Cd.Val.fun{e, c, us}, v, gs) == Cd.Step.stuck{} : Cd.Step}:
  match d e:
    case True{} True{}: K.ft({Cd.Step.app(kd, True{}, Cd.Val.fun{True{}, c, us}, v, gs) == Cd.Step.stuck{} : Cd.Step}, h)
    case False{} False{}: K.ft({Cd.Step.app(kd, False{}, Cd.Val.fun{False{}, c, us}, v, gs) == Cd.Step.stuck{} : Cd.Step}, h)
    case True{} False{}: {==}
    case False{} True{}: {==}

def fun.yes(d: Bool, e: Bool, -kd: List<&2, Cd.Def>, -c: Cd.Code, -us: Cd.Val, -v: Cd.Val, -gs: List<&2, Cd.Frame>, h: {Nt.Bool.is_eq(d, e) == True{} : Bool}) ->
  {Cd.Step.app(kd, d, Cd.Val.fun{e, c, us}, v, gs) == Cd.Step.next{Cd.State{c, Cd.Val.snoc(us, v), gs}} : Cd.Step}:
  match d e:
    case True{} True{}: {==}
    case False{} False{}: {==}
    case True{} False{}: K.ff({Cd.Step.app(kd, True{}, Cd.Val.fun{False{}, c, us}, v, gs) == Cd.Step.next{Cd.State{c, Cd.Val.snoc(us, v), gs}} : Cd.Step}, h)
    case False{} True{}: K.ff({Cd.Step.app(kd, False{}, Cd.Val.fun{True{}, c, us}, v, gs) == Cd.Step.next{Cd.State{c, Cd.Val.snoc(us, v), gs}} : Cd.Step}, h)

# f is the function of the code c with the values vs
def fun.when(~limits: Cfg.Limits, b: Bool, +d: Bool, +e: Bool, +c: Cd.Code, +vs: List<&2, Dr.Sym>, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), +us: Cd.Val, +v: Cd.Val,
  +gs: List<&2, Cd.Frame>, +s: At(d, f, y, fs, x, r, n, Cd.Val.fun{e, c, us}, v, gs), +dv: R.Is(D.Syms.den(R.Cx.defs(x), r, vs), us), +eb: {Nt.Bool.is_eq(d, e) == b : Bool}) ->
  R.Act.is(Dr.Act.when(b, u => Dr.Act.step{Dr.St.enter(~limits, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, c, Dr.Syms.snoc(vs, y))}), x, env):
  match b:
    case True{}:
      (+a, (_, (+dy, (+k0, (m, _))))) = s
      +fw = Sp.Frames.words(gs)
      +es = Cd.Val.snoc(us, v)
      +w = Wo.one(Cd.Val.fun{e, c, us})
      +m2 = {Wo.held.by(x, n, 0n, Nat.add(Nat.add(w, Wo.one(v)), fw), 4n, R.Gives(es, gs), m,
        Li.lin([Wo.all(es), Wo.all(us), Wo.one(v), fw, w], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.k{4n}}, {==}, (snoc.all(us, v), (cell.le(Wo.all(us)), {==})))) : R.Held(x, n, 4n, R.Gives(es, gs))}
      St.ok.use(Dr.Run.app{d, f, y}, fs, t, o, x, env, r, n, R.Right(Dr.St.enter(~limits, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, c, Dr.Syms.snoc(vs, y)), x, env), h,
        tb => _ => went => _ => tk => pl => (r, (n, Cs.enter.ok(~limits, Dr.Run.app{d, f, y}, c, Dr.Syms.snoc(vs, y), fs, t, o, x, env, r, n, tb, gs, a, es, Sy.syms.snoc(vs, y, R.Cx.defs(x), r, us, v, dv, dy),
          Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.app(R.Cx.defs(x), d, Cd.Val.fun{e, c, us}, v, gs), Cd.Step.next{Cd.State{c, es, gs}}, k0, fun.yes(d, e, R.Cx.defs(x), c, us, v, gs, eb)), went, m2, tk, pl))))
    case False{}: stuck.ok(d, f, y, fs, x, env, r, n, Cd.Val.fun{e, c, us}, v, gs, s, fun.not(d, e, R.Cx.defs(x), c, us, v, gs, eb))

# A call of a def by its name
# ---------------------------

def glo.use(m: Maybe<&2, Cd.Def>, -G: Cd.Val -> Type, -u: Cd.Val, h: R.Is(Cd.Val.glo(m), u), f: @+j: List<&2, Word(8n)> -> @+e: Bool -> @+c: Cd.Code -> @+q: {m == Some{Cd.Def.fun{j, e, c}} : Maybe<&2, Cd.Def>} -> G(Cd.Val.pap{j, e, Cd.Val.nil{}})) -> G(u):
  match m:
    case Some{Cd.Def.fun{+j, +e, +c}}: Sy.is.use(Cd.Val.pap{j, e, Cd.Val.nil{}}, G, u, h, f(j, e, c, {==}))
    case Some{Cd.Def.run{_, _}}: Sy.no.use(G(u), u, h)
    case None{}: Sy.no.use(G(u), u, h)

# the arguments that the optimizer knows start with the flag e
def Flags(ds: List<&2, Bool>, -e: Bool) -> Data:
  match ds:
    case Con{e2, _}: {e2 == e : Bool}
    case Nil{}: Unit

def flags.of(~limits: Cfg.Limits, i: Maybe<&2, Fc.Info>, +E: D.Env, +k: List<&2, Word(8n)>, +e: Bool, kn: Ca.Known(~limits, i, E, k), h: Df.Starts(D.Args.of(D.Env.book(E), k), e)) -> Flags(Fc.Info.args(i), e):
  match i:
    case None{}: Unit{}
    case Some{Fc.Info{+ds, +w, +b, +a, +il}}:
      (+rest, q) = h
      %Equal.sym(List<&2, Bool>, ds, Con{e, rest}, Equal.trans(List<&2, Bool>, ds, D.Args.of(D.Env.book(E), k), Con{e, rest},
        Equal.sym(List<&2, Bool>, D.Args.of(D.Env.book(E), k), ds, Df.args.info(~limits, D.Env.book(E), k, Fc.Info{ds, w, b, a, il}, kn)), q)) : Flags(_, e)
      {==}

def glo.ok(~limits: Cfg.Limits, ds: List<&2, Bool>, +cx: Dr.Ctx, +d: Bool, +e: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), +k: List<&2, Word(8n)>, +v: Cd.Val,
  +gs: List<&2, Cd.Frame>, +s: At(d, f, y, fs, x, r, n, Cd.Val.pap{k, e, Cd.Val.nil{}}, v, gs), fl: Flags(ds, e), own: R.Ctx.own(cx, R.Cx.env(x)), +kn: Ca.Known(~limits, Dr.Ctx.info(cx, k), R.Cx.env(x), k), w: R.Fine(x, n)) ->
  R.Act.is(Dr.St.call.glo(~limits, ds, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, k, y), x, env):
  match ds:
    case Nil{}: tail.ok(~limits, d, f, y, fs, t, o, x, env, r, n, h, Cd.Val.pap{k, e, Cd.Val.nil{}}, v, gs, s)
    case Con{+e2, _}:
      (_, (_, (dy, _))) = s
      +p2 = {Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{y, Dr.Sym.nil()}} : Dr.Sym}
      %Equal.sym(Bool, e2, e, fl) : R.Act.is(Dr.Act.when(Nt.Bool.is_eq(d, _), u => Dr.St.args.as(~limits, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, k, p2)), x, env)
      pap.when(~limits, Nt.Bool.is_eq(d, e), cx, d, e, f, y, fs, t, o, x, env, r, n, h, k, Cd.Val.nil{}, v, gs, s, p2, snoc.first(d, y, R.Cx.defs(x), r, Cd.Val.nil{}, v, dy, {==}), own, kn, w, {==})

# the call of a def on some of its arguments (Dr.St.call.pap)
def part.ok(~limits: Cfg.Limits, stays: Bool, +cx: Dr.Ctx, +d: Bool, +e: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), +k: List<&2, Word(8n)>, +ws: Cd.Val, +v: Cd.Val,
  +gs: List<&2, Cd.Frame>, +s: At(d, f, y, fs, x, r, n, Cd.Val.pap{k, e, ws}, v, gs), +p: Dr.Sym, dp: R.Is(D.Sym.den(R.Cx.defs(x), r, p), ws), own: R.Ctx.own(cx, R.Cx.env(x)), +kn: Ca.Known(~limits, Dr.Ctx.info(cx, k), R.Cx.env(x), k), w: R.Fine(x, n)) ->
  R.Act.is(Dr.St.call.pap(~limits, stays, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y, k, e, p), x, env):
  match stays:
    case True{}: tail.ok(~limits, d, f, y, fs, t, o, x, env, r, n, h, Cd.Val.pap{k, e, ws}, v, gs, s)
    case False{}:
      (_, (_, (dy, _))) = s
      pap.when(~limits, Nt.Bool.is_eq(d, e), cx, d, e, f, y, fs, t, o, x, env, r, n, h, k, ws, v, gs, s, Dr.Args.snoc(p, d, y),
        args.snoc(p, d, y, t, x, env, r, St.tab.of(Dr.Run.app{d, f, y}, fs, t, o, x, env, r, n, h), ws, v, dp, dy), own, kn, w, {==})

# What the optimizer sees of the function
# ---------------------------------------

# the value u is no function
def no.ok(+d: Bool, -f: Dr.Sym, -y: Dr.Sym, -fs: List<&2, Dr.Fr>, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +n: Nat, +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, s: At(d, f, y, fs, x, r, n, u, v, gs), e: Fu.No(u)) -> R.Act.is(Dr.Act.stuck(), x, env):
  stuck.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.no.stuck(u, R.Cx.defs(x), d, v, gs, e))

def use.call(~limits: Cfg.Limits, so: Dr.Sort, +i: Nat, +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, +up: Maybe<&2, Nat>, +cx: Dr.Ctx, +st: Dr.St, +d: Bool, +f: Dr.Sym, +y: Dr.Sym, -a: Dr.Act, -x: R.Cx, -env: Fl.Val,
  e0: {Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.any{}, up}}, cx, st, d, f, y) == a : Dr.Act},
  e1: {Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.free{}, up}}, cx, st, d, f, y) == a : Dr.Act},
  e2: {Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.data{}, up}}, cx, st, d, f, y) == a : Dr.Act},
  e3: @+b: Nt.Num -> {Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{b}, up}}, cx, st, d, f, y) == a : Dr.Act},
  h: R.Act.is(a, x, env)) -> R.Act.is(Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, cx, st, d, f, y), x, env):
  match so:
    case Dr.Sort.any{}: (%Equal.sym(Dr.Act, Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.any{}, up}}, cx, st, d, f, y), a, e0) : R.Act.is(_, x, env); h)
    case Dr.Sort.free{}: (%Equal.sym(Dr.Act, Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.free{}, up}}, cx, st, d, f, y), a, e1) : R.Act.is(_, x, env); h)
    case Dr.Sort.data{}: (%Equal.sym(Dr.Act, Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.data{}, up}}, cx, st, d, f, y), a, e2) : R.Act.is(_, x, env); h)
    case Dr.Sort.num{+b}: (%Equal.sym(Dr.Act, Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{b}, up}}, cx, st, d, f, y), a, e3(b)) : R.Act.is(_, x, env); h)

def name.std(~limits: Cfg.Limits, so: Dr.Sort, +nd: Dr.Node, +at: Maybe<&2, Fl.Atom>, +up: Maybe<&2, Nat>, +i: Nat, +cx: Dr.Ctx, +d: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n),
  +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, +s: At(d, f, y, fs, x, r, n, u, v, gs), sd: R.Sorted(so, at, x, i, env, u),
  e1: {Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.free{}, up}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y) == Dr.St.tail(~limits, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, Dr.Mode.goes(o), [f, y], Dr.Fin.app{d}) : Dr.Act},
  e2: {Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.data{}, up}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y) == Dr.Act.stuck() : Dr.Act},
  e3: @+b: Nt.Num -> {Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{b}, up}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y) == Dr.Act.stuck() : Dr.Act},
  ha: R.Act.is(Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.any{}, up}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), x, env)) ->
  R.Act.is(Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), x, env):
  match so:
    case Dr.Sort.any{}: ha
    case Dr.Sort.free{}:
      %Equal.sym(Dr.Act, Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.free{}, up}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), Dr.St.tail(~limits, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, Dr.Mode.goes(o), [f, y], Dr.Fin.app{d}), e1) : R.Act.is(_, x, env)
      tail.ok(~limits, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s)
    case Dr.Sort.data{}:
      %Equal.sym(Dr.Act, Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.data{}, up}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), Dr.Act.stuck(), e2) : R.Act.is(_, x, env)
      no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.data.no(u, sd))
    case Dr.Sort.num{+b}:
      %Equal.sym(Dr.Act, Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{b}, up}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), Dr.Act.stuck(), e3(b)) : R.Act.is(_, x, env)
      no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.sort.no(Dr.Sort.num{b}, at, x, i, env, u, {==}, sd))

def name.rest(~limits: Cfg.Limits, so: Dr.Sort, +r0: Dr.Sym, +r1: Nat, +at: Maybe<&2, Fl.Atom>, +up: Maybe<&2, Nat>, +i: Nat, +cx: Dr.Ctx, +d: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n),
  +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, +s: At(d, f, y, fs, x, r, n, u, v, gs)) ->
  R.Act.is(Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, Dr.Node.rest{r0, r1}, so, up}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), x, env):
  match so:
    case Dr.Sort.free{}: tail.ok(~limits, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s)
    case Dr.Sort.any{}: Unit{}
    case Dr.Sort.data{}: Unit{}
    case Dr.Sort.num{_}: Unit{}

def name.ok(~limits: Cfg.Limits, nd: Dr.Node, +so: Dr.Sort, +at: Maybe<&2, Fl.Atom>, +up: Maybe<&2, Nat>, +i: Nat, +cx: Dr.Ctx, +d: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n),
  +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, +s: At(d, f, y, fs, x, r, n, u, v, gs), q: R.Is(D.Rho.at(r, i), u), kn: R.Known(nd, R.Cx.env(x), env, r, u), sd: R.Sorted(so, at, x, i, env, u), own: R.Ctx.own(cx, R.Cx.env(x)),
  kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), w: R.Fine(x, n)) -> R.Act.is(Dr.St.call.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), x, env):
  match nd:
    case Dr.Node.fun{+e, +c, +vs}:
      use.call(~limits, so, i, at, Dr.Node.fun{e, c, vs}, up, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y, Dr.Act.when(Nt.Bool.is_eq(d, e), _ => Dr.Act.step{Dr.St.enter(~limits, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, c, Dr.Syms.snoc(vs, y))}), x, env, {==}, {==}, {==}, _ => {==},
        Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{e, c, z}, z => @+s0: At(d, f, y, fs, x, r, n, z, v, gs) ->
            R.Act.is(Dr.Act.when(Nt.Bool.is_eq(d, e), _ => Dr.Act.step{Dr.St.enter(~limits, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, c, Dr.Syms.snoc(vs, y))}), x, env), u, kn,
          us => dv => s0 => fun.when(~limits, Nt.Bool.is_eq(d, e), d, e, c, vs, f, y, fs, t, o, x, env, r, n, h, us, v, gs, s0, dv, {==}))(s))
    case Dr.Node.pap{+k, +e, +p}:
      use.call(~limits, so, i, at, Dr.Node.pap{k, e, p}, up, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y, Dr.St.call.pap(~limits, Dr.Mode.calls(o), cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y, k, e, p), x, env, {==}, {==}, {==}, _ => {==},
        Vk.map.use(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{k, e, z}, z => @+s0: At(d, f, y, fs, x, r, n, z, v, gs) ->
            R.Act.is(Dr.St.call.pap(~limits, Dr.Mode.calls(o), cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y, k, e, p), x, env), u, kn,
          ws => dp => s0 => part.ok(~limits, Dr.Mode.calls(o), cx, d, e, f, y, fs, t, o, x, env, r, n, h, k, ws, v, gs, s0, p, dp, own, kc(k), w))(s))
    case Dr.Node.any{}: name.std(~limits, so, Dr.Node.any{}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, tail.ok(~limits, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s))
    case Dr.Node.tup{+n1, +n2, +n3}: name.std(~limits, so, Dr.Node.tup{n1, n2, n3}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.node.no(Dr.Node.tup{n1, n2, n3}, x, env, r, u, {==}, kn)))
    case Dr.Node.row{+n1}: name.std(~limits, so, Dr.Node.row{n1}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.node.no(Dr.Node.row{n1}, x, env, r, u, {==}, kn)))
    case Dr.Node.ctor{+n1, +n2}: name.std(~limits, so, Dr.Node.ctor{n1, n2}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.node.no(Dr.Node.ctor{n1, n2}, x, env, r, u, {==}, kn)))
    case Dr.Node.norm{+n1}: name.std(~limits, so, Dr.Node.norm{n1}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.node.no(Dr.Node.norm{n1}, x, env, r, u, {==}, kn)))
    case Dr.Node.view{+n1, +n2}: name.std(~limits, so, Dr.Node.view{n1, n2}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.node.no(Dr.Node.view{n1, n2}, x, env, r, u, {==}, kn)))
    case Dr.Node.two{+n1, +n2, +n3}: name.std(~limits, so, Dr.Node.two{n1, n2, n3}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.node.no(Dr.Node.two{n1, n2, n3}, x, env, r, u, {==}, kn)))
    case Dr.Node.exp{+n1, +n2}: name.std(~limits, so, Dr.Node.exp{n1, n2}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.node.no(Dr.Node.exp{n1, n2}, x, env, r, u, {==}, kn)))
    case Dr.Node.part{+n1, +n2, +n3}: name.std(~limits, so, Dr.Node.part{n1, n2, n3}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, Ac.task.act(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n, h, i, (u, q)))
    case Dr.Node.rest{+n1, +n2}: name.rest(~limits, so, n1, n2, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s)
    case Dr.Node.tail{+n1, +n2, +n3}: name.std(~limits, so, Dr.Node.tail{n1, n2, n3}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.node.no(Dr.Node.tail{n1, n2, n3}, x, env, r, u, {==}, kn)))
    case Dr.Node.open{+n1}: name.std(~limits, so, Dr.Node.open{n1}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.node.no(Dr.Node.open{n1}, x, env, r, u, {==}, kn)))
    case Dr.Node.prim{+n1, +n2, +n3}: name.std(~limits, so, Dr.Node.prim{n1, n2, n3}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.node.no(Dr.Node.prim{n1, n2, n3}, x, env, r, u, {==}, kn)))
    case Dr.Node.pick{+n1, +n2, +n3, +n4, +n5}: name.std(~limits, so, Dr.Node.pick{n1, n2, n3, n4, n5}, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, sd, {==}, {==}, _ => {==}, Unit{})

def imm.fun(~limits: Cfg.Limits, fn: Nt.Fn, vs: Fl.Val, +cx: Dr.Ctx, +d: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>,
  +s: At(d, f, y, fs, x, r, n, u, v, gs), li: R.Is(D.Imm.den(R.Cx.defs(x), Fl.Val.fun{fn, vs}), u), own: R.Ctx.own(cx, R.Cx.env(x)), kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), fine: R.Fine(x, n)) ->
  R.Act.is(Dr.St.call.of(~limits, Dr.Look.imm{Fl.Val.fun{fn, vs}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), x, env):
  match fn:
    case Nt.Fn.def{Nt.Side.value{}, +k, 0n}:
      Vf.val.at.f(11n, Dr.Act, vs, w0 => Dr.St.call.of(~limits, Dr.Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, k, 0n}, w0}}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y),
        _ => Dr.St.tail(~limits, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, Dr.Mode.goes(o), [f, y], Dr.Fin.app{d}),
        w0 => a0 => R.Is(D.Imm.den(R.Cx.defs(x), Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, k, 0n}, w0}), u) -> R.Act.is(a0, x, env),
        _ => _ => tail.ok(~limits, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s), {==},
        li0 => glo.use(Cd.Def.find(R.Cx.defs(x), k), z => @+s0: At(d, f, y, fs, x, r, n, z, v, gs) -> @+kn: Ca.Known(~limits, Dr.Ctx.info(cx, k), R.Cx.env(x), k) ->
            R.Act.is(Dr.St.call.glo(~limits, Fc.Info.args(Dr.Ctx.info(cx, k)), cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, k, y), x, env), u, li0,
          j => e => c => q => s0 => kn => Ki.p2.use({j == k : List<&2, Word(8n)>}, Df.Starts(D.Args.of(D.Env.book(R.Cx.env(x)), k), e),
            R.Act.is(Dr.St.call.glo(~limits, Fc.Info.args(Dr.Ctx.info(cx, k)), cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, k, y), x, env), Df.fun.flags(D.Env.book(R.Cx.env(x)), k, j, e, c, q),
            jk => fl => glo.ok(~limits, Fc.Info.args(Dr.Ctx.info(cx, k)), cx, d, e, f, y, fs, t, o, x, env, r, n, h, k, v, gs, (%jk : At(d, f, y, fs, x, r, n, Cd.Val.pap{_, e, Cd.Val.nil{}}, v, gs); s0),
              flags.of(~limits, Dr.Ctx.info(cx, k), R.Cx.env(x), k, e, kn, fl), own, kn, fine)))(s, kc(k)))(li)
    case Nt.Fn.rt{_}: tail.ok(~limits, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s)
    case Nt.Fn.def{Nt.Side.tree{}, _, _}: tail.ok(~limits, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s)
    case Nt.Fn.def{Nt.Side.call{}, _, _}: tail.ok(~limits, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s)
    case Nt.Fn.def{Nt.Side.value{}, _, 1n+_}: tail.ok(~limits, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s)

type ImmRes is Data:
  ImmRes{a: Dr.Act, b: Bool}

def ImmRes.act(r: ImmRes) -> Dr.Act:
  match r:
    case ImmRes{a, _}: a

def ImmRes.is(r: ImmRes) -> Bool:
  match r:
    case ImmRes{_, b}: b

def imm.ok(~limits: Cfg.Limits, w: Fl.Val, +cx: Dr.Ctx, +d: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>,
  +s: At(d, f, y, fs, x, r, n, u, v, gs), li: R.Is(D.Imm.den(R.Cx.defs(x), w), u), own: R.Ctx.own(cx, R.Cx.env(x)), kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), fine: R.Fine(x, n)) ->
  R.Act.is(Dr.St.call.of(~limits, Dr.Look.imm{w}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), x, env):
  Vf.val.at.f(9n, ImmRes, w, w0 => ImmRes{Dr.St.call.of(~limits, Dr.Look.imm{w0}, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), Fu.Imm.is_fun(w0)}, _ => ImmRes{Dr.Act.stuck(), False{}},
    w0 => ir => R.Is(D.Imm.den(R.Cx.defs(x), w0), u) -> {Fu.Imm.is_fun(w0) == ImmRes.is(ir) : Bool} -> R.Act.is(ImmRes.act(ir), x, env),
    w0 => li0 => nf => no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, Fu.imm.no(w0, R.Cx.defs(x), u, li0, nf)), {==},
    fn => vs => li0 => _ => imm.fun(~limits, fn, vs, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, li0, own, kc, fine))(li, {==})

def look.ok(~limits: Cfg.Limits, l: Dr.Look, +cx: Dr.Ctx, +d: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>,
  +s: At(d, f, y, fs, x, r, n, u, v, gs), li: T.Look.is(l, f, x, env, r, u), own: R.Ctx.own(cx, R.Cx.env(x)), kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), w: R.Fine(x, n)) ->
  R.Act.is(Dr.St.call.of(~limits, l, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), x, env):
  match l:
    case Dr.Look.imm{+a}: imm.ok(~limits, a, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, li, own, kc, w)
    case Dr.Look.con{_, _}:
      (+a, (+b, (e, _))) = li
      no.ok(d, f, y, fs, x, env, r, n, u, v, gs, s, (%Equal.sym(Cd.Val, u, Cd.Val.con{a, b}, e) : Fu.No(_); {==}))
    case Dr.Look.nam{+i, Dr.Ent{+at, +nd, +so, +up}}:
      (_, (q, (_, (_, (kn, (sd, _)))))) = li
      name.ok(~limits, nd, so, at, up, i, cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, s, q, kn, sd, own, kc, w)

def call.ok(~limits: Cfg.Limits, +cx: Dr.Ctx, +d: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), own: R.Ctx.own(cx, R.Cx.env(x)),
  kc: @+k: List<&2, Word(8n)> -> R.Name.known(~limits, cx, R.Cx.env(x), k), w: R.Fine(x, n)) -> R.Act.is(Dr.St.call(~limits, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), x, env):
  Cs.app.use(d, f, y, fs, t, o, x, env, r, n, R.Act.is(Dr.St.call(~limits, cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, d, f, y), x, env), h,
    u => v => gs => a => b => c => k0 => m => hd => look.ok(~limits, Dr.Tab.look(t, f), cx, d, f, y, fs, t, o, x, env, r, n, h, u, v, gs, (a, (b, (c, (k0, (m, hd))))),
      T.look.ok(t, x, env, r, St.tab.of(Dr.Run.app{d, f, y}, fs, t, o, x, env, r, n, h), f, u, b), own, kc, w))

# LAW: what the optimizer does with a call of the function f is right
def A.call.ok(limits, x, cx, hc, d, f, y, fs, t, o, env, r, n, h, hn):
  (own, kc) = hc
  (w, _) = hn
  call.ok(~limits, cx, d, f, y, fs, t, o, x, env, r, n, h, own, kc, w)
