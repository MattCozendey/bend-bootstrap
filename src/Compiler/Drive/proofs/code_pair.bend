# Drive, codes: split and unpair
# ==============================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_act.bend as Ac
import ./code_look.bend as Lo
import ./code_two.bend as Tw
import ./test_ent.bend as En
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./run_kit.bend as Srun_ki
import ./terms.bend as Te

# Pairs
# -----

# only a pair can be taken apart
def split.off(v: Cd.Val, -d: Bool, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, h: K1.No(R.K.is_pair(v))) -> {Cd.Step.split(d, v, c, e, fs) == Cd.Step.stuck{} : Cd.Step}:
  match v:
    case Cd.Val.tup{_, _, _}:
      K1.ft({Cd.Step.split(d, v, c, e, fs) == Cd.Step.stuck{} : Cd.Step}, h)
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
    case Cd.Val.con{_, _}:
      {==}

def unpair.off(v: Cd.Val, -c: Cd.Code, -e: Cd.Val, -fs: List<&2, Cd.Frame>, h: K1.No(R.K.is_pair(v))) -> {Cd.Step.unpair(v, c, e, fs) == Cd.Step.stuck{} : Cd.Step}:
  match v:
    case Cd.Val.tup{_, _, _}:
      K1.ft({Cd.Step.unpair(v, c, e, fs) == Cd.Step.stuck{} : Cd.Step}, h)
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
    case Cd.Val.con{_, _}:
      {==}

# a pair is no function and no thunk
def pair.open(nd: Dr.Node, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), -q: Bk.Quan, -y: Cd.Val, -z: Cd.Val, h: R.Known(nd, R.Cx.env(x), env, r, Cd.Val.tup{q, y, z})) -> K1.No(R.Node.is_closure(nd)):
  match nd:
    case Dr.Node.fun{+d, +f, +vs}:
      Vk.map.use(R.den.defs(x, r, vs), z => Cd.Val.fun{d, f, z}, w => K1.No(R.K.is_pair(w)), Cd.Val.tup{q, y, z}, h, ys => p => {==})
    case Dr.Node.pap{+j, +d, +a}:
      Vk.map.use(D.Sym.den(R.Cx.defs(x), r, a), z => Cd.Val.pap{j, d, z}, w => K1.No(R.K.is_pair(w)), Cd.Val.tup{q, y, z}, h, ys => p => {==})
    case Dr.Node.exp{+f, +vs}:
      Vk.map.use(R.den.defs(x, r, vs), z => Cd.Val.exp{f, z}, w => K1.No(R.K.is_pair(w)), Cd.Val.tup{q, y, z}, h, ys => p => {==})
    case Dr.Node.any{}:
      {==}
    case Dr.Node.tup{_, _, _}:
      {==}
    case Dr.Node.row{_}:
      {==}
    case Dr.Node.ctor{_, _}:
      {==}
    case Dr.Node.norm{_}:
      {==}
    case Dr.Node.view{_, _}:
      {==}
    case Dr.Node.two{_, _, _}:
      {==}
    case Dr.Node.part{_, _, _}:
      {==}
    case Dr.Node.rest{_, _}:
      {==}
    case Dr.Node.tail{_, _, _}:
      {==}
    case Dr.Node.open{_}:
      {==}
    case Dr.Node.prim{_, _, _}:
      {==}
    case Dr.Node.pick{_, _, _, _, _}:
      {==}

# The label of a pair that the optimizer knows
# --------------------------------------------

def label.of(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -w: Cd.Val, h: T.Look.is(l, s, x, env, r, w), -q: List<&2, Word(8n)>, e: {Dr.Look.label(l) == Some{q} : Maybe<&2, List<&2, Word(8n)>>}) -> {Cd.Val.lab{q} == w : Cd.Val}:
  match l:
    case Dr.Look.imm{Fl.Val.lab{+k}}:
      %K1.some.inj(List<&2, Word(8n)>, k, q, e) : {Cd.Val.lab{_} == w : Cd.Val}
      K1.some.inj(Cd.Val, Cd.Val.lab{k}, w, h)
    case Dr.Look.imm{Fl.Val.rfl{}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.opq{}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.tup{_, _, _}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.ctor{_, _}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.nat{_}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.u32{_}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.word{_, _}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.odd{_}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.fun{_, _}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.exp{_, _}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.nil{}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.imm{Fl.Val.con{_, _}}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.nam{_, _}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)
    case Dr.Look.con{_, _}:
      K1.none.some(List<&2, Word(8n)>, {Cd.Val.lab{q} == w : Cd.Val}, q, e)

def lab.name(v: Cd.Val) -> List<&2, Word(8n)>:
  match v:
    case Cd.Val.lab{k}:
      k
    case _:
      Nil{}

# m: the label that the optimizer sees for the quantity of the first component
def split.label(m: Maybe<&2, List<&2, Word(8n)>>, +d: Bool, +a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(R.den.defs(x, r, e), xs), +t2: Dr.Tab, +p2: D.Rho(), +g: R.Grown(r, p2), +tb: R.TabOk(t2, x, env, p2), +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val,
  +sy: Dr.Sym, +sz: Dr.Sym, +i: R.is.defs(x, p2, sy, y), +j: R.is.defs(x, p2, sz, z), +k: {R.Cx.at(x, 1n+n) == Cd.Step.split(d, Cd.Val.tup{q, y, z}, c2, xs, gs) : Cd.Step},
  w: @+u: List<&2, Word(8n)> -> @v: {m == Some{u} : Maybe<&2, List<&2, Word(8n)>>} -> {Cd.Val.lab{u} == Te.lab.quan(q) : Cd.Val}) ->
  R.Act.is(Dr.St.split.label(m, Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), d, c2, e, sy, sz, t2), x, env):
  match m:
    case Some{+u}:
      -t4 = Cd.Step.split(d, Cd.Val.tup{q, y, z}, c2, xs, gs)
      +t3 = Sd.Name.is_eq(u, Cd.Name.quan(d))
      -t1: Cd.State = Cd.State{c2, Te.snoc.snoc(xs, y, z), gs}
      By.bool(t3, same => @+k2: {R.Cx.at(x, 1n+n) == Cd.Step.if(same, t1) : Cd.Step} -> R.Act.is(Dr.St.split.if(same, Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), c2, e, sy, sz, t2), x, env), +k2 => St.go.next(Cd.Code.split{d, a0, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.append(e, [sy, sz]), t2, env, p2, g, tb, gs, p, Te.snoc.snoc(xs, y, z), Sy.syms.more2(e, sy, sz, R.Cx.defs(x), p2, xs, y, z, T.syms.grow(R.Cx.defs(x), r, p2, g, e, xs, b), i, j), k2), k2 => Ac.stuck.act(x, env, 1n+n, k2))(Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), t4, Cd.Step.if(t3, t1), k, Equal.sym(Cd.Step, Cd.Step.if(t3, t1), t4, Equal.cong(Bool, Cd.Step, k3 => Cd.Step.if(k3, t1), t3, Te.is_eq.is_dead(d, q), (%Equal.sym(List<&2, Word(8n)>, u, Cd.Name.quan(Cd.Quan.is_dead(q)), (%w(u, {==}) : {lab.name(Cd.Val.lab{u}) == lab.name(_) : List<&2, Word(8n)>}; {==})) : {Sd.Name.is_eq(_, Cd.Name.quan(d)) == Te.is_eq.is_dead(d, q) : Bool}; {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {Sd.Name.is_eq(Cd.Name.quan(a2), Cd.Name.quan(b2)) == Sd.Bool.is_eq(b2, a2) : Bool}}(Cd.Quan.is_dead(q), d))))))
    case None{}:
      Unit{}

# Components that the program finds
# ---------------------------------

# the state at hand after the program has bound the components of the name i
def split.next(+d: Bool, +a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +i: Nat, +e0: Dr.Ent) -> Dr.St:
  Dr.St.go(Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), c2, Dr.Syms.append(e, [Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}]), Dr.Tab.two(t, i, e0, Dr.Sym.quan(d), Bool.not(d)))

def split.take(+d: Bool, +a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(R.den.defs(x, r, e), xs), +i: Nat, +e0: Dr.Ent, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, +m: R.Is(D.Rho.at(r, i), Cd.Val.tup{q, y, z}),
  +en: R.EntOk(e0, x, i, env, r, Cd.Val.tup{q, y, z}), +u: Fl.Val, +w: Fl.Val, +d1: V.Is(R.Cx.env(x), u, y), +d2: V.Is(R.Cx.env(x), w, z), +live: K1.No(Bool.and(Bool.not(d), Cd.Quan.is_dead(q))),
  +lb: R.Is(Some{Cd.Val.lab{Cd.Name.quan(d)}}, Te.lab.quan(q)), +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Te.snoc.snoc(xs, y, z), gs}} : Cd.Step}) ->
  R.Right(split.next(d, a0, c2, e, fs, t, o, i, e0), x, Tw.binds(env, u, w)):
  +tb = St.tab.of(Dr.Run.code{Cd.Code.split{d, a0, c2}, e}, fs, t, o, x, env, r, n, h)
  +r2 = Tw.more(r, y, z)
  +g = Tw.more.grown(r, y, z)
  St.go.next(Cd.Code.split{d, a0, c2}, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.append(e, [Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}]), Dr.Tab.two(t, i, e0, Dr.Sym.quan(d), Bool.not(d)), Tw.binds(env, u, w), r2, g,
    Tw.two.ok(t, x, env, r, tb, i, e0, q, y, z, m, en, pair.open(Dr.Ent.node(e0), x, env, r, q, y, z, En.ent.known(e0, x, i, env, r, Cd.Val.tup{q, y, z}, en)), Dr.Sym.quan(d), Bool.not(d), live, u, w, d1, d2, lb),
    gs, p, Te.snoc.snoc(xs, y, z),
    Sy.syms.more2(e, Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}, R.Cx.defs(x), r2, xs, y, z, T.syms.grow(R.Cx.defs(x), r, r2, g, e, xs, b), Tw.first.den(t, x, env, r, tb, y, z), Tw.second.den(t, x, env, r, tb, y, z)), k)

# the program takes the name i apart
def split.new(+d: Bool, +a0: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(R.den.defs(x, r, e), xs), +i: Nat, +e0: Dr.Ent, +v: Cd.Val, +m: R.Is(D.Rho.at(r, i), v), +en: R.EntOk(e0, x, i, env, r, v),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.split(d, v, c2, xs, gs) : Cd.Step}) -> R.Act.is(Dr.St.split.new(Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), d, c2, e, i, e0, t), x, env):
  -t3 = R.Cx.at(x, 1n+n)
  -t1 = split.next(d, a0, c2, e, fs, t, o, i, e0)
  Ac.use.ok(e0, Se.at(Cd.Code.split{d, a0, c2}, e, fs, t, o), i, a => Dr.Act.bind{Dr.Bind.split{d, a}, t1}, x, env, r, n, h, (v, m),
    a => q => Lo.place.use(e0, a, x, i, env, r, v, R.Act.is(Dr.Act.bind{Dr.Bind.split{d, a}, t1}, x, env), en, q,
      u => p1 => d0 => tt => ((%Lo.ran.split(d, a, env, u, p1, tt) : R.Ran.is(_, x, t1);
        {\{Some: \{Fl.Two: +q3 => +u2 => +w0 => \{Tuple: +y => \{Tuple: +z => (-t2: Cd.Val = Cd.Val.tup{q3, y, z}; \{Tuple: +d1 => l4 => K1.both(V.Is(R.Cx.env(x), w0, z), {v == t2 : Cd.Val}, R.Ran.is(R.Ran.step(Fl.Step.split(d, Some{Fl.Two{q3, u2, w0}}, Fl.Code.stuck{}, env, Nil{})), x, t1), l4, +d2 => +ev => {\{True: \{Bk.Quan.Q0: h2 => m2 => en2 => k2 => split.take(True{}, a0, c2, e, fs, t, o, x, env, r, n, h2, xs, gs, p, b, i, e0, Bk.Quan.Q0{}, y, z, m2, en2, u2, w0, d1, d2, {==}, {==}, k2); \{Bk.Quan.Q1: h2 => m2 => en2 => k2 => (1n+n, k2); \{Bk.Quan.Q2: h2 => m2 => en2 => k2 => (1n+n, k2); \{}}}}; \{False: \{Bk.Quan.Q1: h2 => m2 => en2 => k2 => split.take(False{}, a0, c2, e, fs, t, o, x, env, r, n, h2, xs, gs, p, b, i, e0, Bk.Quan.Q1{}, y, z, m2, en2, u2, w0, d1, d2, {==}, {==}, k2); \{Bk.Quan.Q2: h2 => m2 => en2 => k2 => split.take(False{}, a0, c2, e, fs, t, o, x, env, r, n, h2, xs, gs, p, b, i, e0, Bk.Quan.Q2{}, y, z, m2, en2, u2, w0, d1, d2, {==}, {==}, k2); \{Bk.Quan.Q0: h2 => m2 => en2 => k2 => (1n+n, k2); \{}}}}; \{}}} : @d3: Bool -> @q2: Bk.Quan -> @+h2: R.StOk(Se.at(Cd.Code.split{d3, a0, c2}, e, fs, t, o), x, env, r, n) -> @+m2: R.Is(D.Rho.at(r, i), Cd.Val.tup{q2, y, z}) -> @+en2: R.EntOk(e0, x, i, env, r, Cd.Val.tup{q2, y, z}) -> @+k2: {t3 == Cd.Step.split(d3, Cd.Val.tup{q2, y, z}, c2, xs, gs) : Cd.Step} -> R.Ran.is(R.Ran.step(Fl.Step.if(Te.is_eq.is_dead(d3, q2), Fl.State{Fl.Code.stuck{}, Tw.binds(env, u2, w0), Nil{}})), x, split.next(d3, a0, c2, e, fs, t, o, i, e0))}(d, q3, h, (%ev : R.Is(D.Rho.at(r, i), _); m : R.Is(D.Rho.at(r, i), t2)), (%ev : R.EntOk(e0, x, i, env, r, _); en : R.EntOk(e0, x, i, env, r, t2)), (%ev : {t3 == Cd.Step.split(d, _, c2, xs, gs) : Cd.Step}; k : {t3 == Cd.Step.split(d, t2, c2, xs, gs) : Cd.Step}))); \{}}); \{}}; \{}}; \{}}; \{None: l5 => (1n+n, (%split.off(v, d, c2, xs, gs, l5) : {t3 == _ : Cd.Step}; k)); \{}}} : @w2: Maybe<&2, Fl.Two> -> @l5: V.Two.is(w2, R.Cx.env(x), v) -> R.Ran.is(R.Ran.step(Fl.Step.split(d, w2, Fl.Code.stuck{}, env, Nil{})), x, t1)}(Fl.Val.two(u), V.val.two(R.Cx.env(x), u, v, d0))), Srun_ki.ever.zero(x))))
