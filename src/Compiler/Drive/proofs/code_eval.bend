# Drive, codes: eval
# ==================

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L
import ./name_pair.bend as Sname_p
import ./run_kit.bend as Srun_ki

# The program evaluates it
# ------------------------

def eval.words(-kd: List<&2, Cd.Def>, +a: Cd.Atom, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +v: Cd.Val, d: R.Is(Cd.Atom.val(kd, xs, a), v)) -> {Sp.State.words(kd, Cd.State{Cd.Code.eval{a}, xs, gs}) == Some{R.Hands(v, gs)} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Cd.Val>, Cd.Atom.val(kd, xs, a), Some{v}, d) : {Some{Nat.add(Sp.Maybe.words(_), Sp.Frames.words(gs))} == Some{R.Hands(v, gs)} : Maybe<&2, Nat>}
  {==}

def eval.tail(+a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +v: Cd.Val, +d: R.Is(R.val.defs(x, xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step}, +w: K1.Yes(Ks.Val.is_term(v))) ->
  R.Act.is(Dr.St.tail(Se.at(Cd.Code.eval{a}, e, fs, t, o), True{}, [Dr.Atom.sym(e, a)], Dr.Fin.eval{}), x, env):
  St.ok.use(Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, x, env, r, n, R.Act.is(Dr.St.tail(Se.at(Cd.Code.eval{a}, e, fs, t, o), True{}, [Dr.Atom.sym(e, a)], Dr.Fin.eval{}), x, env), h,
    _ => _ => g => _ => _ => _ => Ta.tail.ok(Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, True{}, [Dr.Atom.sym(e, a)], Dr.Fin.eval{}, x, env, r, n, h, gs, p, Sy.one(v), Sy.syms.one(Dr.Atom.sym(e, a), R.Cx.defs(x), r, v, s),
      as => i => u => q => {\{Nil: i2 => Empty.absurd(R.End.is(Dr.Fin.end(Dr.Fin.eval{}, Nil{}), x, env, gs), i2); \{Con: _ => _ => \{Tuple: p2 => _ => (v, ((p2, K1.and.l(Ks.Val.is_term(v), True{}, u)), (1n+n, (St.went.next(Dr.Mode.goes(o), x, n, g), (k, Ru.held.now(x, n, Cd.State{Cd.Code.eval{a}, xs, gs}, k0, R.Hands(v, gs), eval.words(R.Cx.defs(x), a, xs, gs, v, d))))))); \{}}; \{}}} : @as2: List<&2, Fl.Atom> -> @i2: Ta.Each(as2, R.Cx.env(x), env, Sy.one(v)) -> R.End.is(Dr.Fin.end(Dr.Fin.eval{}, as2), x, env, gs)}(as, i)))

# The value is its own value
# --------------------------

def eval.ret(+a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +v: Cd.Val, +d: R.Is(R.val.defs(x, xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step}, +w: K1.Yes(Ks.Val.is_term(v)),
  en: Ru.Ends(R.Cx.defs(x), Cd.State{Cd.Code.eval{a}, xs, gs}, v, gs)) -> R.Act.is(Dr.St.ret(Dr.St.moved(Se.at(Cd.Code.eval{a}, e, fs, t, o)), Dr.Atom.sym(e, a)), x, env):
  Ed.ret.next(Cd.Code.eval{a}, e, fs, t, o, x, env, r, n, h, gs, p, xs, k0, Dr.Atom.sym(e, a), v, s, en)

# A pair runs its components
# --------------------------

def quan(v: Cd.Val) -> Bk.Quan:
  match v:
    case Cd.Val.tup{q, _, _}:
      q
    case _:
      Bk.Quan.Q1{}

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
def parts.ok(pt: Dr.Parts, +q: Bk.Quan, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +v: Cd.Val, +d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step}, +w: R.True(Ks.Val.is_term(v)),
  l: A.Parts.is(pt, Dr.Atom.sym(e, a), x, env, r, v), +qe: {q == quan(v) : Bk.Quan}) -> R.Act.is(Dr.Eval.parts(pt, Se.at(Cd.Code.eval{a}, e, fs, t, o), Dr.Atom.sym(e, a), q), x, env):
  match pt:
    case Dr.Parts.ok{_, +sy, +sz, +t2}:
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
      eval.tail(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w)

# A name
# ------

# open: the optimizer has built the pair itself
def pair.if(open: Bool, +l: Dr.Look, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +v: Cd.Val, +d: R.Is(Cd.Atom.val(R.Cx.defs(x), xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step}, +w: R.True(Ks.Val.is_term(v)),
  q: A.Parts.is(Dr.Look.parts(l, t), Dr.Atom.sym(e, a), x, env, r, v), qe: @c: {open == True{} : Bool} -> {Dr.Look.quan(l) == quan(v) : Bk.Quan}) -> R.Act.is(Dr.Eval.pair(open, l, Se.at(Cd.Code.eval{a}, e, fs, t, o), Dr.Atom.sym(e, a)), x, env):
  match open:
    case True{}:
      parts.ok(Dr.Look.parts(l, t), Dr.Look.quan(l), a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, q, qe({==}))
    case False{}:
      eval.tail(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w)

# the name i of an entry that is no function and no thunk
def name.ok(+i: Nat, +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +v: Cd.Val, +d: R.Is(R.val.defs(x, xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step}, +w: K1.Yes(Ks.Val.is_term(v)),
  +kn: R.Known(nd, R.Cx.env(x), env, r, v), +le: {Dr.Tab.look(t, Dr.Atom.sym(e, a)) == Dr.Look.nam{i, Dr.Ent{at, nd, so, up}} : Dr.Look}) ->
  R.Act.is(Dr.Eval.data(Dr.Tab.data(Dr.Data.limit(), t, [Dr.Atom.sym(e, a)]), Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, Se.at(Cd.Code.eval{a}, e, fs, t, o), Dr.Atom.sym(e, a)), x, env):
  +t4 = Dr.Atom.sym(e, a)
  +t3 = St.tab.of(Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, x, env, r, n, h)
  +t1: Dr.Look = Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}
  +t5 = Dr.Look.is_open(t1)
  {\{Dr.Dat.yes: i3 => qe2 => eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Ru.eval.run(v, R.Cx.defs(x), a, xs, gs, (%Da.one.data(v) : {_ == True{} : Bool}; i3), d)); \{Dr.Dat.no: i3 => qe2 => pair.if(t5, t1, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, (%le : A.Parts.is(Dr.Look.parts(_, t), t4, x, env, r, v); A.parts.ok(t, x, env, r, t3, t4, v, s)), qe2); \{Dr.Dat.ask: _ => i3 => qe2 => pair.if(t5, t1, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, (%le : A.Parts.is(Dr.Look.parts(_, t), t4, x, env, r, v); A.parts.ok(t, x, env, r, t3, t4, v, s)), qe2); \{Dr.Dat.far: i3 => qe2 => pair.if(t5, t1, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, (%le : A.Parts.is(Dr.Look.parts(_, t), t4, x, env, r, v); A.parts.ok(t, x, env, r, t3, t4, v, s)), qe2); \{}}}}} : @c2: Dr.Dat -> @i3: Da.Dat.is(c2, r, Da.all_data(Sy.one(v))) -> @qe2: (@c2: K1.Yes(t5) -> {Dr.Look.quan(t1) == quan(v) : Bk.Quan}) -> R.Act.is(Dr.Eval.data(c2, t1, Se.at(Cd.Code.eval{a}, e, fs, t, o), t4), x, env)}(Dr.Tab.data(Dr.Data.limit(), t, [t4]), Da.dat.all(Dr.Data.limit(), [t4], t, x, env, r, t3, Sy.one(v), Sy.syms.one(t4, R.Cx.defs(x), r, v, s)), c => {\{Dr.Node.tup: +q => a2 => b => h2 => op2 => Vk.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a2), D.Sym.den(R.Cx.defs(x), r, b), z => {q == quan(z) : Bk.Quan}, v, h2, y => z => i2 => j => t2 => {==}); \{Dr.Node.row: \{Con: a2 => as => h2 => op2 => Da.row.use(D.Syms.den(R.Cx.defs(x), r, Con{a2, as}), z => {Bk.Quan.Q1{} == quan(z) : Bk.Quan}, v, h2, ys => i2 => {\{Cd.Val.lab: _ => {==}; \{Cd.Val.rfl: {==}; \{Cd.Val.opq: {==}; \{Cd.Val.tup: _ => _ => _ => {==}; \{Cd.Val.fun: _ => _ => _ => {==}; \{Cd.Val.exp: _ => _ => {==}; \{Cd.Val.pap: _ => _ => _ => {==}; \{Cd.Val.nil: {==}; \{Cd.Val.con: _ => _ => {==}; \{}}}}}}}}}} : @ys2: Cd.Val -> {Bk.Quan.Q1{} == quan(D.K.row(ys2)) : Bk.Quan}}(ys)); \{Nil: h2 => op2 => Sy.no.use({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, v, h2); \{}}}; \{Dr.Node.ctor: j => as => h2 => op2 => Vk.ctor.use(j, R.den.defs(x, r, as), z => {Bk.Quan.Q1{} == quan(z) : Bk.Quan}, v, h2, ys => i2 => t2 => {==}); \{Dr.Node.any: h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.norm: _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.view: _ => _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.two: _ => _ => _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.part: _ => _ => _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.rest: _ => _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.tail: _ => _ => _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.open: _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.prim: _ => _ => _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.pick: _ => _ => _ => _ => _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.fun: _ => _ => _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.pap: _ => _ => _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{Dr.Node.exp: _ => _ => h2 => op2 => K1.ff({Bk.Quan.Q1{} == quan(v) : Bk.Quan}, op2); \{}}}}}}}}}}}}}}}}} : @nd2: Dr.Node -> @h2: R.Known(nd2, R.Cx.env(x), env, r, v) -> @op2: K1.Yes(Dr.Look.is_open(Dr.Look.nam{i, Dr.Ent{at, nd2, so, up}})) -> {Dr.Look.quan(Dr.Look.nam{i, Dr.Ent{at, nd2, so, up}}) == quan(v) : Bk.Quan}}(nd, kn, c))

# what the optimizer sees of the value
def eval.of(l: Dr.Look, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +k0: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, gs}} : Cd.Step}, +v: Cd.Val, +d: R.Is(R.val.defs(x, xs, a), v), +s: R.Is(D.Sym.den(R.Cx.defs(x), r, Dr.Atom.sym(e, a)), v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.eval(v, gs) : Cd.Step}, +w: K1.Yes(Ks.Val.is_term(v)),
  i: T.Look.is(l, Dr.Atom.sym(e, a), x, env, r, v), le: {Dr.Tab.look(t, Dr.Atom.sym(e, a)) == l : Dr.Look}) -> R.Act.is(Dr.St.eval.of(l, Se.at(Cd.Code.eval{a}, e, fs, t, o), Dr.Atom.sym(e, a)), x, env):
  match l:
    case Dr.Look.imm{+u}:
      match u:
        case Fl.Val.lab{+j2}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.rfl{}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.opq{}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.tup{+q2, +y3, +z3}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.ctor{+j2, +vs2}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.nat{+j2}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.u32{+j2}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.word{+j2, +w1}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.odd{+j2}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.fun{+f2, +vs2}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.exp{_, _}:
          eval.tail(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w)
        case Fl.Val.nil{}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
        case Fl.Val.con{+y3, +z3}:
          eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Im.imm.ends(u, R.Cx.defs(x), a, xs, gs, v, d, i, w, {==}))
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.exp{+f, +vs}, _, _}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      -t1 = Dr.St.enter(Dr.St.moved(Se.at(Cd.Code.eval{a}, e, fs, t, o)), f, vs)
      Vk.map.use(R.den.defs(x, r, vs), z4 => Cd.Val.exp{f, z4}, u2 => @+d2: R.Is(R.val.defs(x, xs, a), u2) -> @+k2: {R.Cx.at(x, 1n+n) == Cd.Step.eval(u2, gs) : Cd.Step} -> R.Right(t1, x, env), v, kn, ys2 => i5 => d2 => k2 => St.ok.use(Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, x, env, r, n, R.Right(t1, x, env), h, tb => _ => g => _ => tk => pl => St.right(t1, x, env, r, 1n+n, Po.st.enter(f, vs, fs, t, Dr.Mode.moved(o), Bool.or(Dr.Mode.is_shared(Dr.Mode.moved(o)), Bool.not(Dr.Code.is_small(f))), x, env, r, 1n+n, tb, gs, p, ys2, i5, k2, St.went.moved(o, x, 1n+n, St.went.next(Dr.Mode.goes(o), x, n, g)), Srun_ki.held.le(x, 1n+n, 4n, Nat.add(Sp.Val.words(ys2, True{}), Sp.Frames.words(gs)), R.Hands(Cd.Val.exp{f, ys2}, gs), L.le.sum(Sp.Val.words(ys2, True{}), Sp.Cell.words(Sp.Val.words(ys2, True{})), Sp.Frames.words(gs), Sp.Frames.words(gs), By.nat(Sp.Val.words(ys2, True{}), w2 => Ki.Le(w2, Sp.Cell.words(w2)), {==}, m => K1.succ.refl2(m)), K1.le.refl(Sp.Frames.words(gs))), Ru.held.more(x, 1n+n, 0n, 4n, R.Hands(Cd.Val.exp{f, ys2}, gs), Ru.held.now(x, n, Cd.State{Cd.Code.eval{a}, xs, gs}, k0, R.Hands(Cd.Val.exp{f, ys2}, gs), eval.words(R.Cx.defs(x), a, xs, gs, Cd.Val.exp{f, ys2}, d2)))), St.tasks.moved(o, r, r, Sname_p.grown.refl(r), tk), St.plain.moved(o, x, pl)))))(d, k)
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.fun{+c, +f, +vs}, _, _}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Vk.map.use(R.den.defs(x, r, vs), z => Cd.Val.fun{c, f, z}, u => @+d: R.Is(R.val.defs(x, xs, a), u) -> Ru.Ends(R.Cx.defs(x), Cd.State{Cd.Code.eval{a}, xs, gs}, u, gs), v, kn,
        ys => _ => d => Ru.eval.leaf(R.Cx.defs(x), a, xs, gs, Cd.Val.fun{c, f, ys}, d, {==}))(d))
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pap{+c, +f, +y}, _, _}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      eval.ret(a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, Vk.map.use(D.Sym.den(R.Cx.defs(x), r, y), z => Cd.Val.pap{c, f, z}, u => @+d: R.Is(R.val.defs(x, xs, a), u) -> Ru.Ends(R.Cx.defs(x), Cd.State{Cd.Code.eval{a}, xs, gs}, u, gs), v, kn,
        ys => _ => d => Ru.eval.leaf(R.Cx.defs(x), a, xs, gs, Cd.Val.pap{c, f, ys}, d, {==}))(d))
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.any{}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.any{}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.tup{+q, +y, +z}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.tup{q, y, z}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.row{+as}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.row{as}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.ctor{+j, +as}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.ctor{j, as}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.norm{+y}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.norm{y}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.view{+j, +as}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.view{j, as}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.two{+l, +y, +z}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.two{l, y, z}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.part{+y, +f, +j}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.part{y, f, j}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.rest{+y, +j}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.rest{y, j}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.tail{+y, +j, +as}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.tail{y, j, as}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.open{+j}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.open{j}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.prim{+q, +y, +z}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.prim{q, y, z}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)
    case Dr.Look.nam{+i0, Dr.Ent{+at, Dr.Node.pick{+q, +y, +z, +y2, +z2}, +so, +up}}:
      (_, i1) = i
      (_, i2) = i1
      (_, i3) = i2
      (_, i4) = i3
      (kn, _) = i4
      name.ok(i0, at, Dr.Node.pick{q, y, z, y2, z2}, so, up, a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k, w, kn, le)

def code.eval(+x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.eval{a}, e, fs, t, o), x, env, r, n), +hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.eval{a}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.eval{a}, a, xs => gs => v => Cd.Step.eval(v, gs), e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.eval{a}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => k => eval.of(Dr.Tab.look(t, Dr.Atom.sym(e, a)), a, e, fs, t, o, x, env, r, n, h, xs, gs, p, k0, v, d, s, k,
      Bi.holds.use(R.val.defs(x, xs, a), z => Ks.Val.is_term(z), v, d, Se.takes.at(x, n, Cd.State{Cd.Code.eval{a}, xs, gs}, k0, hn)),
      T.look.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.eval{a}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s), {==}))
