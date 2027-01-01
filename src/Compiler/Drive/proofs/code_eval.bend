# Drive, codes: eval
# ==================

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/proofs/view.bend as Vc
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./waits.bend as Wa
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_kit.bend as Vk
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_tail.bend as Ta
import ./code_pop.bend as Po
import ./code_end.bend as Ed
import ./code_data.bend as Da
import ./code_bind.bend as Bi
import ./code_imm.bend as Im
# the laws of other packages that the proofs use are filled in these files
import ./name_parts.bend as Nr

# The program evaluates it
# ------------------------

def eval.end(as: List<&2, Fl.Atom>, +x: R.Cx, +env: Fl.Val, +n: Nat, +v: Cd.Val, +gs: List<&2, Cd.Frame>, i: Ta.Each(as, R.Cx.env(x), env, Sy.one(v)), w: R.True(Ks.Val.are_terms(Sy.one(v))), l: Ki.Lt(R.Cx.start(x), n),
  k: {R.Cx.at(x, n) == Cd.Step.eval(v, gs) : Cd.Step}, m: R.Held(x, n, 0n, R.Hands(v, gs))) -> R.End.is(Dr.Fin.end(Dr.Fin.eval{}, as), x, env, gs):
  match as:
    case Nil{}:
      Empty.absurd(R.End.is(Dr.Fin.end(Dr.Fin.eval{}, Nil{}), x, env, gs), i)
    case Con{+a, rest}:
      (p, _) = i
      (v, ((p, K.and.l(Ks.Val.is_term(v), True{}, w)), (n, (l, (k, m)))))

def eval.words(-kd: List<&2, Cd.Def>, +a: Cd.Atom, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +v: Cd.Val, d: R.Is(Cd.Atom.val(kd, xs, a), v)) -> {Sp.State.words(kd, Cd.State{Cd.Code.eval{a}, xs, gs}) == Some{R.Hands(v, gs)} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, xs, a), Some{v}, d) : {Some{Nat.add(Sp.Maybe.words(_), Sp.Frames.words(gs))} == Some{R.Hands(v, gs)} : Maybe<&2, Nat>}
  {==}

def eval.tail(~limits: Cfg.Limits, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +tp: R.Plain(gs), +v: Cd.Val, +d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step}) ->
  R.Act.is(Dr.St.tail(~limits, Se.at(Cd.Code.eval{a}, e, fs, t, o), True{}, [Dr.Atom.sym(e, a)], Dr.Fin.eval{}), x, env):
  St.ok.use(Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(~limits, Se.at(Cd.Code.eval{a}, e, fs, t, o), True{}, [Dr.Atom.sym(e, a)], Dr.Fin.eval{}), x, env), h,
    _ => _ => g => _ => _ => _ => Ta.tail.ok(~limits, Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, True{}, [Dr.Atom.sym(e, a)], Dr.Fin.eval{}, x, env, r, n, h, gs, p, Sy.one(v), Sy.syms.one(Dr.Atom.sym(e, a), R.Cx.defs(x), r, v, s), tp,
      as => i => u => q => eval.end(as, x, env, 1n+n, v, gs, i, u, St.went.next(Dr.Mode.goes(o), x, n, g), k,
        Ru.held.now(x, n, Cd.State{Cd.Code.eval{a}, xs, gs}, k0, R.Hands(v, gs), eval.words(R.Cx.defs(x), a, xs, gs, v, d)))))

# The value is its own value
# --------------------------

def eval.ret(~limits: Cfg.Limits, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +tp: R.Plain(gs), +v: Cd.Val, +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  en: Ru.Ends(R.Cx.defs(x), Cd.State{Cd.Code.eval{a}, xs, gs}, v, gs)) -> R.Act.is(Dr.St.ret(~limits, Dr.St.moved(Se.at(Cd.Code.eval{a}, e, fs, t, o)), Dr.Atom.sym(e, a)), x, env):
  Ed.ret.next(~limits, Cd.Code.eval{a}, e, fs, t, o, x, env, r, n, h, gs, p, xs, k0, Dr.Atom.sym(e, a), v, s, en)

# a constant
def eval.imm(~limits: Cfg.Limits, u: Fl.Val, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +tp: R.Plain(gs), +v: Cd.Val, +d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step}, +w: R.True(Ks.Val.is_term(v)),
  b: R.Is(D.Imm.den(R.Cx.defs(x), u), v)) -> R.Act.is(Dr.Eval.imm(~limits, Dr.Val.is_thunk(u), Se.at(Cd.Code.eval{a}, e, fs, t, o), Dr.Atom.sym(e, a)), x, env):
  match u:
    case Fl.Val.lab{+j}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.lab{j}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.rfl{}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.rfl{}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.opq{}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.opq{}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.tup{+q, +y, +z}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.tup{q, y, z}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.ctor{+j, +vs}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.ctor{j, vs}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.nat{+j}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.nat{j}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.u32{+j}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.u32{j}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.word{+j, +w1}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.word{j, w1}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.odd{+j}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.odd{j}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.fun{+f, +vs}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.fun{f, vs}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.exp{_, _}:
      eval.tail(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k)
    case Fl.Val.nil{}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.nil{}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))
    case Fl.Val.con{+y, +z}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Im.imm.ends(Fl.Val.con{y, z}, R.Cx.defs(x), a, xs, gs, v, d, b, w, {==}))

# A pair runs its components
# --------------------------

def quan(v: Cd.Val) -> Bk.Quan:
  match v:
    case Cd.Val.tup{q, _, _}:
      q
    case _:
      Bk.Quan.Q1{}

# the row of one value or more is a pair of the quantity Q1
def row.quan(ys: Cd.Val) -> {Bk.Quan.Q1{} == quan(D.K.row(ys)) : Bk.Quan}:
  Vc.val.eq(Bk.Quan, ys, _ => Bk.Quan.Q1{}, x => quan(D.K.row(x)), {==})

# the quantity that the optimizer sees of a pair that it built
def node.quan(nd: Dr.Node, -i: Nat, -at: Maybe<&2, Fl.Atom>, -so: Dr.Sort, -up: Maybe<&2, Nat>, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: R.Known(nd, R.Cx.env(x), env, r, v), op: {Dr.Look.is_open(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}) == True{} : Bool}) ->
  {Dr.Look.quan(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}) == quan(v) : Bk.Quan}:
  match nd:
    case Dr.Node.tup{+q, +a, +b}:
      Vk.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => {q == quan(z) : Bk.Quan}, v, h, y => z => i => j => t => {==})
    case Dr.Node.row{Con{+a, +as}}:
      Da.row.use(D.Syms.den(R.Cx.defs(x), r, Con{a, as}), z => {Bk.Quan.Q1{} == quan(z) : Bk.Quan}, v, h, ys => i => row.quan(ys))
    case Dr.Node.row{Nil{}}:
      Sy.no.use({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, v, h)
    case Dr.Node.ctor{+j, +as}:
      Vk.ctor.use(j, D.Syms.den(R.Cx.defs(x), r, as), z => {Bk.Quan.Q1{} == quan(z) : Bk.Quan}, v, h, ys => i => t => {==})
    case Dr.Node.any{}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.norm{_}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.view{_, _}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.two{_, _, _}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.part{_, _, _}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.rest{_, _}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.tail{_, _, _}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.open{_}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.prim{_, _, _}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.pick{_, _, _, _, _}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.fun{_, _, _}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.pap{_, _, _}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)
    case Dr.Node.exp{_, _}:
      K.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op)

# the component that runs, and the frame that waits. dead: only the second one runs
def live.ok(dead: Bool, +q: Bk.Quan, +sy: Dr.Sym, +sz: Dr.Sym, +t2: Dr.Tab, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +p2: D.Rho(), +g: R.Grown(r, p2), +tb: R.TabOk(t2, x, env, p2), +y: Cd.Val, +z: Cd.Val, +i: R.Is(D.Sym.den(R.Cx.defs(x), p2, sy), y), +j: R.Is(D.Sym.den(R.Cx.defs(x), p2, sz), z),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval.tup(dead, q, y, z, gs) : Cd.Step}) -> R.Right(Dr.Eval.live(Se.at(Cd.Code.eval{a}, e, fs, t, o), dead, q, sy, sz, t2), x, env):
  match dead:
    case True{}:
      St.go.frame(Cd.Code.eval{a}, e, fs, t, o, x, env, r, n, h, Cd.Code.pair_b(q), [sy], Dr.Mark.one{}, Cd.Code.eval{Cd.Atom.loc{0n}}, [sz], t2, p2, g, tb, gs, p, Sy.one(y), Sy.syms.one(sy, R.Cx.defs(x), p2, y, i), Sy.one(z), Sy.syms.one(sz, R.Cx.defs(x), p2, z, j), k)
    case False{}:
      St.go.frame(Cd.Code.eval{a}, e, fs, t, o, x, env, r, n, h, Cd.Code.pair_a(q), [sz], Dr.Mark.one{}, Cd.Code.eval{Cd.Atom.loc{0n}}, [sy], t2, p2, g, tb, gs, p, Sy.one(z), Sy.syms.one(sz, R.Cx.defs(x), p2, z, j), Sy.one(y), Sy.syms.one(sy, R.Cx.defs(x), p2, y, i), k)

# pt: the components of the pair, which has the quantity q
def parts.ok(~limits: Cfg.Limits, pt: Dr.Parts, +q: Bk.Quan, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +tp: R.Plain(gs), +v: Cd.Val, +d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step},
  l: A.Parts.is(pt, Dr.Atom.sym(e, a), x, env, r, v), +qe: {q == quan(v) : Bk.Quan}) -> R.Act.is(Dr.Eval.parts(~limits, pt, Se.at(Cd.Code.eval{a}, e, fs, t, o), Dr.Atom.sym(e, a), q), x, env):
  match pt:
    case Dr.Parts.ok{+sl, +sy, +sz, +t2}:
      (+p2, l1) = l
      (+q0, l2) = l1
      (+y, l3) = l2
      (+z, l4) = l3
      (+g, l5) = l4
      (+tb, l6) = l5
      (+ev, l7) = l6
      (_, l8) = l7
      (i, j) = l8
      live.ok(Cd.Quan.is_dead(q), q, sy, sz, t2, a, e, fs, t, o, x, env, r, n, h, gs, p, p2, g, tb, y, z, i, j,
        (%Equal.sym(Bk.Quan, q, q0, Equal.trans(Bk.Quan, q, quan(v), q0, qe, Equal.cong(Cd.Val, Bk.Quan, u => quan(u), v, Cd.Val.tup{q0, y, z}, ev))) : {R.Cx.at(x, 1n+n) == Cd.Step.eval.tup(Cd.Quan.is_dead(_), _, y, z, gs) : Cd.Step};
          (%ev : {R.Cx.at(x, 1n+n) == Cd.Step.eval(_, gs) : Cd.Step}; k : {R.Cx.at(x, 1n+n) == Cd.Step.eval(Cd.Val.tup{q0, y, z}, gs) : Cd.Step})))
    case Dr.Parts.no{}:
      Unit{}
    case Dr.Parts.ask{_, _}:
      eval.tail(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k)

# A name
# ------

# open: the optimizer has built the pair itself
def pair.if(~limits: Cfg.Limits, open: Bool, +l: Dr.Look, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +tp: R.Plain(gs), +v: Cd.Val, +d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step},
  q: A.Parts.is(Dr.Look.parts(l, t), Dr.Atom.sym(e, a), x, env, r, v), qe: @c: {open == True{} : Bool} -> {Dr.Look.quan(l) == quan(v) : Bk.Quan}) -> R.Act.is(Dr.Eval.pair(~limits, open, l, Se.at(Cd.Code.eval{a}, e, fs, t, o), Dr.Atom.sym(e, a)), x, env):
  match open:
    case True{}:
      parts.ok(~limits, Dr.Look.parts(l, t), Dr.Look.quan(l), a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, q, qe({==}))
    case False{}:
      eval.tail(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k)

# c: whether the value is Data, as far as the optimizer sees
def data.if(~limits: Cfg.Limits, c: Dr.Dat, +l: Dr.Look, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +tp: R.Plain(gs), +v: Cd.Val, +d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step},
  i: Da.Dat.is(c, r, Da.all_data(Sy.one(v))), q: A.Parts.is(Dr.Look.parts(l, t), Dr.Atom.sym(e, a), x, env, r, v), qe: @c: {Dr.Look.is_open(l) == True{} : Bool} -> {Dr.Look.quan(l) == quan(v) : Bk.Quan}) -> R.Act.is(Dr.Eval.data(~limits, c, l, Se.at(Cd.Code.eval{a}, e, fs, t, o), Dr.Atom.sym(e, a)), x, env):
  match c:
    case Dr.Dat.yes{}:
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Ru.eval.run(v, R.Cx.defs(x), a, xs, gs, Equal.trans(Bool, Cd.Val.is_data(v), Da.all_data(Sy.one(v)), True{}, Equal.sym(Bool, Da.all_data(Sy.one(v)), Cd.Val.is_data(v), Da.one.data(v)), i), d))
    case Dr.Dat.no{}:
      pair.if(~limits, Dr.Look.is_open(l), l, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, q, qe)
    case Dr.Dat.ask{_}:
      pair.if(~limits, Dr.Look.is_open(l), l, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, q, qe)
    case Dr.Dat.far{}:
      pair.if(~limits, Dr.Look.is_open(l), l, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, q, qe)

# the name i of an entry that is no function and no thunk
def name.ok(~limits: Cfg.Limits, +i: Nat, +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +tp: R.Plain(gs), +v: Cd.Val, +d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step},
  +kn: R.Known(nd, R.Cx.env(x), env, r, v), +le: {Dr.Tab.look(t, Dr.Atom.sym(e, a)) == Dr.Look.nam{i, Dr.Ent{at, nd, so, up}} : Dr.Look}) ->
  R.Act.is(Dr.Eval.data(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), t, [Dr.Atom.sym(e, a)]), Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, Se.at(Cd.Code.eval{a}, e, fs, t, o), Dr.Atom.sym(e, a)), x, env):
  data.if(~limits, Dr.Tab.data(Cfg.limit(~Dr.Data.limit(limits)), t, [Dr.Atom.sym(e, a)]), Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k,
    Da.dat.all(Cfg.limit(~Dr.Data.limit(limits)), [Dr.Atom.sym(e, a)], t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, x, env, r, n, h), Sy.one(v), Sy.syms.one(Dr.Atom.sym(e, a), R.Cx.defs(x), r, v, s)),
    (%le : A.Parts.is(Dr.Look.parts(_, t), Dr.Atom.sym(e, a), x, env, r, v); A.parts.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s)),
    c => node.quan(nd, i, at, so, up, x, env, r, v, kn, c))

def cell.le(w: Nat) -> Ki.Le(w, Sp.Cell.words(w)):
  match w:
    case 0n:
      {==}
    case 1n+(+m):
      Ki.le.up(m, m, Ki.le.refl(m))

# a thunk goes on with its code
def exp.ok(~limits: Cfg.Limits, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +tp: R.Plain(gs), +v: Cd.Val, +d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step},
  kn: R.Is(D.Val.map(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}), v)) -> R.Right(Dr.St.enter(~limits, Dr.St.moved(Se.at(Cd.Code.eval{a}, e, fs, t, o)), f, vs), x, env):
  Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, u => @+d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), u) -> @+k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(u, gs) : Cd.Step} -> R.Right(Dr.St.enter(~limits, Dr.St.moved(Se.at(Cd.Code.eval{a}, e, fs, t, o)), f, vs), x, env), v, kn,
    ys => i => d => k => St.ok.use(Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, x, env, r, n, R.Right(Dr.St.enter(~limits, Dr.St.moved(Se.at(Cd.Code.eval{a}, e, fs, t, o)), f, vs), x, env), h,
      tb => _ => g => _ => tk => pl => St.right(Dr.St.enter(~limits, Dr.St.moved(Se.at(Cd.Code.eval{a}, e, fs, t, o)), f, vs), x, env, r, 1n+n,
        Po.st.enter(f, vs, fs, t, Dr.Mode.moved(o), Bool.or(Dr.Mode.is_shared(Dr.Mode.moved(o)), Bool.not(Dr.Code.is_small(~limits, f))), x, env, r, 1n+n, tb, gs, p, ys, i, k,
          St.went.moved(o, x, 1n+n, St.went.next(Dr.Mode.goes(o), x, n, g)),
          Ru.held.less(x, 1n+n, 4n, R.Hands(Cd.Val.exp{f, ys}, gs), Nat.add(Sp.Val.words(ys, True{}), Sp.Frames.words(gs)),
            Ru.held.more(x, 1n+n, 0n, 4n, R.Hands(Cd.Val.exp{f, ys}, gs), Ru.held.now(x, n, Cd.State{Cd.Code.eval{a}, xs, gs}, k0, R.Hands(Cd.Val.exp{f, ys}, gs), eval.words(R.Cx.defs(x), a, xs, gs, Cd.Val.exp{f, ys}, d))),
            Ki.le.plus(Sp.Val.words(ys, True{}), Sp.Cell.words(Sp.Val.words(ys, True{})), Sp.Frames.words(gs), Sp.Frames.words(gs), cell.le(Sp.Val.words(ys, True{})), Ki.le.refl(Sp.Frames.words(gs)))),
          St.tasks.moved(o, r, r, St.grown.refl(r), tk), St.plain.moved(o, x, pl)))))(d, k)

# what the optimizer sees of the value
def eval.of(~limits: Cfg.Limits, l: Dr.Look, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +tp: R.Plain(gs), +v: Cd.Val, +d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step}, +w: R.True(Ks.Val.is_term(v)),
  i: T.Look.is(l, Dr.Atom.sym(e, a), x, env, r, v), le: {Dr.Tab.look(t, Dr.Atom.sym(e, a)) == l : Dr.Look}) -> R.Act.is(Dr.St.eval.of(~limits, l, Se.at(Cd.Code.eval{a}, e, fs, t, o), Dr.Atom.sym(e, a)), x, env):
  match l:
    case Dr.Look.imm{+u}:
      eval.imm(~limits, u, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, w, i)
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{+j, Dr.Ent{+at, Dr.Node.exp{+f, +vs}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      exp.ok(~limits, f, vs, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, k, kn)
    case Dr.Look.nam{+j, Dr.Ent{+at, Dr.Node.fun{+c, +f, +vs}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{c, f, z}, u => @+d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), u) -> Ru.Ends(R.Cx.defs(x), Cd.State{Cd.Code.eval{a}, xs, gs}, u, gs), v, kn,
        ys => _ => d => Ru.eval.leaf(R.Cx.defs(x), a, xs, gs, Cd.Val.fun{c, f, ys}, d, {==}))(d))
    case Dr.Look.nam{+j, Dr.Ent{+at, Dr.Node.pap{+c, +f, +y}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      eval.ret(~limits, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, s, Vk.map.use(D.Sym.den(R.Cx.defs(x), r, y), z => Cd.Val.pap{c, f, z}, u => @+d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), u) -> Ru.Ends(R.Cx.defs(x), Cd.State{Cd.Code.eval{a}, xs, gs}, u, gs), v, kn,
        ys => _ => d => Ru.eval.leaf(R.Cx.defs(x), a, xs, gs, Cd.Val.pap{c, f, ys}, d, {==}))(d))
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.any{}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.any{}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.tup{+q, +y, +z}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.tup{q, y, z}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.row{+as}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.row{as}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.ctor{+j, +as}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.ctor{j, as}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.norm{+y}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.norm{y}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.view{+j, +as}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.view{j, as}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.two{+l, +y, +z}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.two{l, y, z}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.part{+y, +f, +j}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.part{y, f, j}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.rest{+y, +j}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.rest{y, j}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.tail{+y, +j, +as}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.tail{y, j, as}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.open{+j}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.open{j}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.prim{+q, +y, +z}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.prim{q, y, z}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.pick{+q, +y, +z, +y2, +z2}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(~limits, i0, at, Dr.Node.pick{q, y, z, y2, z2}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, tp, v, d, s, k, kn, le)

def code.eval(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n), +hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.eval{a}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.eval{a}, a, xs => gs => v => Cd.Step.eval(v, gs), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.eval{a}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => k => eval.of(~limits, Dr.Tab.look(t, Dr.Atom.sym(e, a)), a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, Wa.plain.of(Cd.Code.eval{a}, xs, gs, Se.waits.at(x, n, Cd.State{Cd.Code.eval{a}, xs, gs}, k0, hn), {==}), v, d, s, k,
      Bi.holds.use(Cd.Atom.val(R.Cx.defs(x), xs, a), z => Ks.Val.is_term(z), v, d, Se.takes.at(x, n, Cd.State{Cd.Code.eval{a}, xs, gs}, k0, hn)),
      T.look.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s), {==}))
