# Calls: law call.ok
# ==================

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/lin.bend as Li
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
import ./tab_names.bend as Tn
import ./call_defs.bend as Df
import ./call_words.bend as Wo
import ./call_state.bend as Cs
import ./call_calc.bend as Cl
import ./call_args.bend as Ca
import ./call_fun.bend as Fu

# The call stays
# --------------

def app.end(as: List<&2, Fl.Atom>, +d: Bool, +x: R.Cx, +env: Fl.Val, +n: Nat, +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, i: Tl.Each(as, R.Cx.env(x), env, Sy.two(u, v)), +w: R.True(Ks.Val.are_terms(Sy.two(u, v))), l: Ki.Lt(R.Cx.start(x), n),
  k: {R.Cx.at(x, n) == Cd.Step.app(R.Cx.defs(x), d, u, v, gs) : Cd.Step}, m: R.Held(x, n, 0n, Nat.add(Wo.one(u), R.Hands(v, gs)))) -> R.End.is(Dr.Fin.end(Dr.Fin.app{d}, as), x, env, gs):
  match as:
    case Con{+a, Con{+b, _}}:
      (p, q) = i
      (p2, _) = q
      (u, (v, ((p, K.and.l(Ks.Val.is_term(u), Bool.and(Ks.Val.is_term(v), True{}), w)), ((p2, K.and.l(Ks.Val.is_term(v), True{}, K.and.r(Ks.Val.is_term(u), Bool.and(Ks.Val.is_term(v), True{}), w))), (n, (l, (k, m)))))))
    case Nil{}:
      Empty.absurd(R.End.is(Dr.Fin.end(Dr.Fin.app{d}, Nil{}), x, env, gs), i)
    case Con{+a, Nil{}}:
      (_, q) = i
      Empty.absurd(R.End.is(Dr.Fin.end(Dr.Fin.app{d}, [a]), x, env, gs), q)

# a state that calls the function u of f with the value v of y
def At(-d: Bool, -f: Dr.Sym, -y: Dr.Sym, -fs: List<&2, Dr.Fr>, -x: R.Cx, -r: D.Rho(), -n: Nat, -u: Cd.Val, -v: Cd.Val, -gs: List<&2, Cd.Frame>) -> Data:
  R.P5(St.Below(fs, x, r, gs), R.Is(D.Sym.den(R.Cx.defs(x), r, f), u), R.Is(D.Sym.den(R.Cx.defs(x), r, y), v), {R.Cx.at(x, n) == Cd.Step.app(R.Cx.defs(x), d, u, v, gs) : Cd.Step},
    R.Held(x, n, 0n, Nat.add(Nat.add(Wo.one(u), Wo.one(v)), Sp.Frames.words(gs))))

def tail.ok(+d: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, s: At(d, f, y, fs, x, r, n, u, v, gs)) ->
  R.Act.is(Dr.St.tail(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, Dr.Mode.goes(o), [f, y], Dr.Fin.app{d}), x, env):
  (+a, s1) = s
  (+b, s2) = s1
  (+c, s3) = s2
  (+k0, m) = s3
  +m2 = {(%Cc.add_assoc(Wo.one(u), Wo.one(v), Sp.Frames.words(gs)) : R.Held(x, n, 0n, _); m) : R.Held(x, n, 0n, Nat.add(Wo.one(u), R.Hands(v, gs)))}
  St.ok.use(Dr.Run.app{d, f, y}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, Dr.Mode.goes(o), [f, y], Dr.Fin.app{d}), x, env), h,
    _ => _ => went => _ => _ => _ => Tl.tail.ok(Dr.Run.app{d, f, y}, fs, t, o, Dr.Mode.goes(o), [f, y], Dr.Fin.app{d}, x, env, r, n, h, gs, a, Sy.two(u, v), Sy.syms.two(f, y, R.Cx.defs(x), r, u, v, b, c),
      as => ea => ws => go => app.end(as, d, x, env, n, u, v, gs, ea, ws, (%go : R.Went(_, x, n); went), k0, m2)))

# K is stuck
def stuck.ok(-d: Bool, -f: Dr.Sym, -y: Dr.Sym, -fs: List<&2, Dr.Fr>, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +n: Nat, +u: Cd.Val, +v: Cd.Val, +gs: List<&2, Cd.Frame>, s: At(d, f, y, fs, x, r, n, u, v, gs), e: {Cd.Step.app(R.Cx.defs(x), d, u, v, gs) == Cd.Step.stuck{} : Cd.Step}) -> R.Act.is(Dr.Act.stuck(), x, env):
  (_, s1) = s
  (_, s2) = s1
  (_, s3) = s2
  (k0, _) = s3
  Ac.stuck.act(x, env, n, Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.app(R.Cx.defs(x), d, u, v, gs), Cd.Step.stuck{}, k0, e))

# One argument more
# -----------------

def Arg(+d: Bool, +v: Cd.Val) -> Cd.Val:
  N.ar(d, v, Cd.Val.nil{})

def append.term(ws: Cd.Val, -zs: Cd.Val, h: R.True(Ks.Val.is_term(ws))) -> {Cd.Val.append(ws, zs) == zs : Cd.Val}:
  match ws:
    case Cd.Val.con{+a, +b}:
      K.ff({Cd.Val.append(Cd.Val.con{a, b}, zs) == zs : Cd.Val}, h)
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

# the argument is the first one: the list so far is no list, or empty
def snoc.first(+d: Bool, +y: Dr.Sym, +kd: List<&2, Cd.Def>, +r: D.Rho(), +ws: Cd.Val, +v: Cd.Val, dy: R.Is(D.Sym.den(kd, r, y), v), e: {Cd.Val.append(ws, Arg(d, v)) == Arg(d, v) : Cd.Val}) ->
  R.Is(D.Sym.den(kd, r, Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{y, Dr.Sym.nil()}}), Cd.Val.append(ws, Arg(d, v))):
  %Equal.sym(Cd.Val, Cd.Val.append(ws, Arg(d, v)), Arg(d, v), e) : R.Is(D.Sym.den(kd, r, Dr.Sym.con{Dr.Sym.quan(d), Dr.Sym.con{y, Dr.Sym.nil()}}), _)
  Sy.con.mk(Some{N.fl(d)}, D.Sym.den(kd, r, Dr.Sym.con{y, Dr.Sym.nil()}), N.fl(d), Cd.Val.con{v, Cd.Val.nil{}}, {==}, Sy.con.mk(D.Sym.den(kd, r, y), Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, dy, {==}))

def imm.first(w: Fl.Val, +E: D.Env, +ws: Cd.Val, +zs: Cd.Val, +h: R.Is(D.Imm.den(D.Env.defs(E), w), ws)) -> {Cd.Val.append(ws, zs) == zs : Cd.Val}:
  match w:
    case Fl.Val.nil{}:
      Sy.is.use(Cd.Val.nil{}, z => {Cd.Val.append(z, zs) == zs : Cd.Val}, ws, h, {==})
    case Fl.Val.con{_, _}:
      Sy.no.use({Cd.Val.append(ws, zs) == zs : Cd.Val}, ws, h)
    case Fl.Val.lab{+k}:
      append.term(ws, zs, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.lab{k}, ws, V.val.imm(E, Fl.Val.lab{k}, ws, h))))
    case Fl.Val.rfl{}:
      append.term(ws, zs, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.rfl{}, ws, V.val.imm(E, Fl.Val.rfl{}, ws, h))))
    case Fl.Val.opq{}:
      append.term(ws, zs, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.opq{}, ws, V.val.imm(E, Fl.Val.opq{}, ws, h))))
    case Fl.Val.tup{+q, +a, +b}:
      append.term(ws, zs, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.tup{q, a, b}, ws, V.val.imm(E, Fl.Val.tup{q, a, b}, ws, h))))
    case Fl.Val.ctor{+k, +us}:
      append.term(ws, zs, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.ctor{k, us}, ws, V.val.imm(E, Fl.Val.ctor{k, us}, ws, h))))
    case Fl.Val.nat{+i}:
      append.term(ws, zs, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.nat{i}, ws, V.val.imm(E, Fl.Val.nat{i}, ws, h))))
    case Fl.Val.u32{+i}:
      append.term(ws, zs, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.u32{i}, ws, V.val.imm(E, Fl.Val.u32{i}, ws, h))))
    case Fl.Val.word{+i, +j}:
      append.term(ws, zs, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.word{i, j}, ws, V.val.imm(E, Fl.Val.word{i, j}, ws, h))))
    case Fl.Val.odd{_}:
      Sy.no.use({Cd.Val.append(ws, zs) == zs : Cd.Val}, ws, h)
    case Fl.Val.fun{+g, +us}:
      append.term(ws, zs, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.fun{g, us}, ws, V.val.imm(E, Fl.Val.fun{g, us}, ws, h))))
    case Fl.Val.exp{+g, +us}:
      append.term(ws, zs, Equal.sym(Bool, True{}, Ks.Val.is_term(ws), V.val.term(E, Fl.Val.exp{g, us}, ws, V.val.imm(E, Fl.Val.exp{g, us}, ws, h))))

# the list p of arguments, then the argument y
def args.snoc(p: Dr.Sym, +d: Bool, +y: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +ws: Cd.Val, +v: Cd.Val, dp: R.Is(D.Sym.den(R.Cx.defs(x), r, p), ws), +dy: R.Is(D.Sym.den(R.Cx.defs(x), r, y), v)) ->
  R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Args.snoc(p, d, y)), Cd.Val.append(ws, Arg(d, v))):
  match p:
    case Dr.Sym.nam{+i}:
      snoc.first(d, y, R.Cx.defs(x), r, ws, v, dy, append.term(ws, Arg(d, v), Cl.ent.term(Dr.Tab.at(t, i), x, i, env, r, ws, T.tab.at(t, x, env, r, tb, i, ws, dp))))
    case Dr.Sym.imm{+w}:
      snoc.first(d, y, R.Cx.defs(x), r, ws, v, dy, imm.first(w, R.Cx.env(x), ws, Arg(d, v), dp))
    case Dr.Sym.con{+a, +b}:
      Sy.con.use(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Sym.con{a, Dr.Args.snoc(b, d, y)}), Cd.Val.append(z, Arg(d, v))), ws, dp,
        wa => wb => da => db => Sy.con.mk(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, Dr.Args.snoc(b, d, y)), wa, Cd.Val.append(wb, Arg(d, v)), da, args.snoc(b, d, y, t, x, env, r, tb, wb, v, db, dy)))

# A call of a def on a list of arguments
# --------------------------------------

def pap.not(d: Bool, e: Bool, -kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -ws: Cd.Val, -v: Cd.Val, -gs: List<&2, Cd.Frame>, h: {Nt.Bool.is_eq(d, e) == False{} : Bool}) -> {Cd.Step.app(kd, d, Cd.Val.pap{k, e, ws}, v, gs) == Cd.Step.stuck{} : Cd.Step}:
  match d e:
    case True{} True{}:
      K.ft({Cd.Step.app(kd, True{}, Cd.Val.pap{k, True{}, ws}, v, gs) == Cd.Step.stuck{} : Cd.Step}, h)
    case False{} False{}:
      K.ft({Cd.Step.app(kd, False{}, Cd.Val.pap{k, False{}, ws}, v, gs) == Cd.Step.stuck{} : Cd.Step}, h)
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}

def pap.yes(d: Bool, e: Bool, +kd: List<&2, Cd.Def>, -k: List<&2, Word(8n)>, -ws: Cd.Val, -v: Cd.Val, -gs: List<&2, Cd.Frame>, h: {Nt.Bool.is_eq(d, e) == True{} : Bool}) ->
  {Cd.Step.app(kd, d, Cd.Val.pap{k, e, ws}, v, gs) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ws, Arg(d, v)), gs) : Cd.Step}:
  match d e:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({Cd.Step.app(kd, True{}, Cd.Val.pap{k, False{}, ws}, v, gs) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ws, Arg(True{}, v)), gs) : Cd.Step}, h)
    case False{} True{}:
      K.ff({Cd.Step.app(kd, False{}, Cd.Val.pap{k, True{}, ws}, v, gs) == Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(ws, Arg(False{}, v)), gs) : Cd.Step}, h)

# f is the def k on the list ws of arguments, and p2 is this list with y
def pap.when(b: Bool, +cx: Dr.Ctx, +d: Bool, +e: Bool, +f: Dr.Sym, +y: Dr.Sym, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, r, n), +k: List<&2, Word(8n)>, +ws: Cd.Val, +v: Cd.Val,
  +gs: List<&2, Cd.Frame>, +s: At(d, f, y, fs, x, r, n, Cd.Val.pap{k, e, ws}, v, gs), +p2: Dr.Sym, +b2: R.Is(D.Sym.den(R.Cx.defs(x), r, p2), Cd.Val.append(ws, Arg(d, v))), own: R.Ctx.own(cx, R.Cx.env(x)), +kn: Ca.Known(Dr.Ctx.info(cx, k), R.Cx.env(x), k), w: R.Fine(x, n),
  +eb: {Nt.Bool.is_eq(d, e) == b : Bool}) -> R.Act.is(Dr.Act.when(b, u => Dr.St.args.as(cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, k, p2)), x, env):
  match b:
    case True{}:
      (+a, s1) = s
      (_, s2) = s1
      (_, s3) = s2
      (+k0, m) = s3
      +xs = Cd.Val.append(ws, Arg(d, v))
      +fw = Sp.Frames.words(gs)
      +m2 = {Wo.held.by(x, n, 0n, Nat.add(Nat.add(Wo.in(ws), Wo.one(v)), fw), 2n, R.Hands(xs, gs), m, Li.lin([Wo.one(xs), Wo.in(ws), Wo.one(v), fw], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Ex.k{2n}}, {==}, (Wo.snoc.le(ws, d, v), {==}))) : R.Held(x, n, 2n, R.Hands(xs, gs))}
      St.ok.use(Dr.Run.app{d, f, y}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.args.as(cx, Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, k, p2), x, env), h,
        tb => _ => went => _ => tk => pl => Ca.args.ok(cx, k, p2, fs, t, o, x, env, r, n, Cs.st.args(k, p2, fs, t, o, x, env, r, n, tb, gs, a, xs, b2,
          Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.app(R.Cx.defs(x), d, Cd.Val.pap{k, e, ws}, v, gs), Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, gs), k0, pap.yes(d, e, R.Cx.defs(x), k, ws, v, gs, eb)), went, m2, tk, pl), own, kn, w))
    case False{}:
      stuck.ok(d, f, y, fs, x, env, r, n, Cd.Val.pap{k, e, ws}, v, gs, s, pap.not(d, e, R.Cx.defs(x), k, ws, v, gs, eb))
