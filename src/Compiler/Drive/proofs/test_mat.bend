# Drive, tests: the instruction mat
# =================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./val_norm.bend as No
import ./code_kit.bend as Ki
import ./code_st.bend as St
import ./code_step.bend as Sp
import ./code_act.bend as Ac
import ./code_look.bend as Lo
import ./code_rfl.bend as Rf
import ./test_fields.bend as Fd
import ./test_ent.bend as En
import ./test_mark.bend as Mk
import ./test_spot.bend as Pl
import ./test_step.bend as Ts
import ./test_known.bend as Kn
import ./test_shape.bend as Sh
import ../../../Shared/proofs/split.bend as By

# Values that are no labels
# -------------------------

# v is no label
def NoLab(-v: Cd.Val) -> Data:
  {No.Val.is_lab(v) == False{} : Bool}

def view.lab(+v: Cd.Val, c: R.Ctor, h: {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}) -> NoLab(v):
  match c:
    case R.Ctor{+j, +u}:
      Fd.view.use(v, j, u, w => NoLab(w), h, q => d => {==})

def num.lab(z: Nt.Number) -> NoLab(D.K.num(z)):
  match z:
    case Nt.Number.nat{n}:
      By.nat(n, n2 => NoLab(D.K.nat(n2)), {==}, _ => {==})
    case Nt.Number.u32{U32{_}}:
      {==}
    case Nt.Number.word{n, w}:
      match n w:
        case 0n _:
          {==}
        case 1n+_ WCon{_, _}:
          {==}

# a node of a value that can be a label
def Node.is_loose(nd: Dr.Node) -> Bool:
  match nd:
    case Dr.Node.any{}:
      True{}
    case Dr.Node.part{_, _, _}:
      True{}
    case Dr.Node.rest{_, _}:
      True{}
    case _:
      False{}

def node.lab(nd: Dr.Node, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, c: {Node.is_loose(nd) == False{} : Bool}, h: R.Known(nd, R.Cx.env(x), env, r, v)) -> NoLab(v):
  match nd:
    case Dr.Node.any{}:
      K.ft(NoLab(v), c)
    case Dr.Node.part{_, _, _}:
      K.ft(NoLab(v), c)
    case Dr.Node.rest{_, _}:
      K.ft(NoLab(v), c)
    case Dr.Node.tup{+q, +a, +b}:
      K.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => NoLab(z), v, h, y => z => i => j => u => {==})
    case Dr.Node.row{Con{+a, +as}}:
      Kn.row.use(D.Sym.den(R.Cx.defs(x), r, a), D.Syms.den(R.Cx.defs(x), r, as), z => NoLab(z), v, h, y => z => i => j => u => {==})
    case Dr.Node.row{Nil{}}:
      K.no.use(NoLab(v), v, h)
    case Dr.Node.ctor{+j, +as}:
      K.ctor.use(j, D.Syms.den(R.Cx.defs(x), r, as), z => NoLab(z), v, h, ys => i => u => {==})
    case Dr.Node.norm{Fl.Atom.loc{_}}:
      match h:
        case (+y, (_, ny)):
          Ki.sig.use(R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}, NoLab(v), Rf.norm.view(y, R.Cx.env(x), v, ny), c => e => view.lab(v, c, e))
    case Dr.Node.norm{Fl.Atom.imm{_}}:
      Empty.absurd(NoLab(v), h)
    case Dr.Node.view{+j, +as}:
      match h:
        case (+ys, (_, w)):
          Ki.sig.use(R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}, NoLab(v), Rf.view.of(v, j, List.length(&2, Dr.Sym, as), ys, w), c => e => view.lab(v, c, e))
    case Dr.Node.two{_, _, _}:
      match h:
        case (+q, (+y, (+z, (e, _)))):
          %Equal.sym(Cd.Val, v, Cd.Val.tup{q, y, z}, e) : NoLab(_)
          {==}
    case Dr.Node.fun{+d, +f, +vs}:
      K.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, z => NoLab(z), v, h, ys => p => {==})
    case Dr.Node.pap{+j, +d, +p}:
      K.map.use(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{j, d, z}, z => NoLab(z), v, h, ys => p => {==})
    case Dr.Node.exp{+f, +vs}:
      K.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, z => NoLab(z), v, h, ys => p => {==})
    case Dr.Node.tail{_, _, Con{_, +as}}:
      match h:
        case (_, (+ys, (_, f))):
          {\{Cd.Val.lab: +j2 => h2 => K.no.use(NoLab(Cd.Val.lab{j2}), ys, h2); \{Cd.Val.rfl: h2 => {==}; \{Cd.Val.opq: h2 => {==}; \{Cd.Val.tup: _ => _ => _ => h2 => {==}; \{Cd.Val.fun: _ => _ => _ => h2 => {==}; \{Cd.Val.exp: _ => _ => h2 => {==}; \{Cd.Val.pap: _ => _ => _ => h2 => {==}; \{Cd.Val.nil: h2 => {==}; \{Cd.Val.con: _ => _ => h2 => {==}; \{}}}}}}}}}} : @v2: Cd.Val -> @h2: R.Is(Cd.Val.fields(1n+List.length(&2, Dr.Sym, as), v2), ys) -> NoLab(v2)}(v, f)
    case Dr.Node.tail{_, _, Nil{}}:
      Empty.absurd(NoLab(v), h)
    case Dr.Node.open{_}:
      Empty.absurd(NoLab(v), h)
    case Dr.Node.prim{_, _, _}:
      match h:
        case (_, (_, (+z, (_, (_, (_, e)))))):
          %Equal.sym(Cd.Val, v, D.K.num(z), e) : NoLab(_)
          num.lab(z)
    case Dr.Node.pick{_, _, _, _, _}:
      match h:
        case (_, (_, (_, (_, (_, (_, (_, (e, _)))))))):
          {\{Cd.Val.lab: +w1610 => h3 => K.ff(NoLab(Cd.Val.lab{w1610}), h3); \{Cd.Val.rfl: h3 => {==}; \{Cd.Val.opq: h3 => {==}; \{Cd.Val.tup: _ => _ => _ => h3 => {==}; \{Cd.Val.fun: _ => _ => _ => h3 => {==}; \{Cd.Val.exp: _ => _ => h3 => {==}; \{Cd.Val.pap: _ => _ => _ => h3 => {==}; \{Cd.Val.nil: h3 => {==}; \{Cd.Val.con: _ => _ => h3 => {==}; \{}}}}}}}}}} : @v3: Cd.Val -> @h3: R.True(R.K.is_ctor(v3)) -> NoLab(v3)}(v, e)

# no label: K is stuck
def none.ok(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs), w: NoLab(v)) -> R.Act.is(Dr.Act.stuck(), x, env):
  Ac.stuck.act(x, env, 1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, w)))

# What the optimizer sees of the value
# ------------------------------------

def mat.of(lk: Dr.Look, -s: Dr.Sym, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +hl: T.Look.is(lk, s, x, env, r, v), +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs)) -> R.Act.is(Dr.St.mat(lk, Sp.at(c, e, fs, t, o), k, h1, m1, e), x, env):
  match lk:
    case Dr.Look.imm{Fl.Val.lab{+j}}:
      By.bool.of(Sd.Name.is_eq(j, k), same => R.Act.is(Dr.St.pick(same, Sp.at(c, e, fs, t, o), h1, m1, e), x, env), +es => Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, h1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{h1, xs, gs}}, kk, Ts.mat.hit(v, j, k, h1, m1, xs, gs, Equal.sym(Cd.Val, Cd.Val.lab{j}, v, K.some.inj(Cd.Val, Cd.Val.lab{j}, v, hl)), es))), +es => Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.mat.miss(v, j, k, h1, m1, xs, gs, Equal.sym(Cd.Val, Cd.Val.lab{j}, v, K.some.inj(Cd.Val, Cd.Val.lab{j}, v, hl)), es))))
    case Dr.Look.imm{Fl.Val.rfl{}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.rfl{}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.rfl{}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.opq{}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.opq{}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.opq{}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.tup{+q0, +a0, +b0}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.tup{q0, a0, b0}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.tup{q0, a0, b0}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.ctor{+j0, +vs0}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.ctor{j0, vs0}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.ctor{j0, vs0}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.nat{+n0}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.nat{n0}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.nat{n0}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.u32{+w0}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.u32{w0}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.u32{w0}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.word{+n0, +w0}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.word{n0, w0}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.word{n0, w0}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.odd{+j0}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.odd{j0}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.odd{j0}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.fun{+f0, +vs0}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.fun{f0, vs0}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.fun{f0, vs0}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.exp{+f0, +vs0}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.exp{f0, vs0}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.exp{f0, vs0}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.nil{}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.nil{}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.nil{}, v, hl), {==}))
    case Dr.Look.imm{Fl.Val.con{+a0, +b0}}:
      none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, No.lab.not(Fl.Val.con{a0, b0}, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), Fl.Val.con{a0, b0}, v, hl), {==}))
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{None{}, Dr.Node.any{}, _, _}}:
      match hl:
        case (_, (_, (_, (b0, _)))):
          Empty.absurd(R.Act.is(Dr.Act.stuck(), x, env), b0)
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.tup{+q0, +a1, +b0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.tup{q0, a1, b0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.tup{q0, a1, b0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.row{+as0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.row{as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.row{as0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.ctor{+j0, +as0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.ctor{j0, as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.ctor{j0, as0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.norm{+a1}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.norm{a1}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.norm{a1}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.view{+j0, +as0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.view{j0, as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.view{j0, as0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.two{+l0, +a1, +b0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.two{l0, a1, b0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.two{l0, a1, b0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.fun{+d0, +f0, +vs0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.fun{d0, f0, vs0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.fun{d0, f0, vs0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.pap{+k0, +d0, +p0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.pap{k0, d0, p0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.pap{k0, d0, p0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.exp{+f0, +vs0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.exp{f0, vs0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.exp{f0, vs0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.nam{+x0}, True{}, Some{+z0}}, +so, +up}}:
      match hl:
        case (_, (+g, ke)):
          {\{Tuple: +q3 => \{Tuple: +a2 => \{Tuple: +b => \{Tuple: +gx => \{Tuple: +dq => \{Tuple: +ev => gz => Sh.shape.ok(Dr.Tab.at(t, x0), Dr.Mode.has_plain(o), c, e, fs, t, o, x, env, r, n, xs, gs, sp, k, x0, i, z0, q3, a2, b, dq, gx, (%ev : R.Is(D.Rho.at(r, i), _); g), gz, T.tab.at(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), x0, Cd.Val.tup{q3, a2, b}, gx), h1, m1, (%ev : Sh.Matting(x, n, _, k, h1, m1, xs, gs); kk), St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), _ => _ => _ => _ => _ => q2 => q2)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: R.Known(Dr.Node.part{Dr.Sym.nam{x0}, True{}, Some{z0}}, R.Cx.env(x), env, r, v) -> R.Act.is(Dr.St.shape(Dr.Tab.at(t, x0), Dr.Mode.has_plain(o), Sp.at(c, e, fs, t, o), x0, i, z0, k, h1, m1, e), x, env)}(En.ent.known(Dr.Ent{None{}, Dr.Node.part{Dr.Sym.nam{x0}, True{}, Some{z0}}, so, up}, x, i, env, r, v, ke))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.nam{_}, True{}, None{}}, _, _}}:
      match hl:
        case (_, (g, _)):
          Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (v, g))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.nam{_}, False{}, _}, _, _}}:
      match hl:
        case (_, (g, _)):
          Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (v, g))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.imm{_}, _, _}, _, _}}:
      match hl:
        case (_, (g, _)):
          Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (v, g))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.part{Dr.Sym.con{_, _}, _, _}, _, _}}:
      match hl:
        case (_, (g, _)):
          Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (v, g))
    case Dr.Look.nam{_, Dr.Ent{None{}, Dr.Node.rest{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.tail{+s0, +n0, +as0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.tail{s0, n0, as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.tail{s0, n0, as0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{_, Dr.Ent{None{}, Dr.Node.open{+n0}, _, _}}:
      match hl:
        case (_, (_, (_, (_, (k0, _))))):
          Empty.absurd(R.Act.is(Dr.Open.fields(Sd.Name.is_eq(k, Pg.Program.name.unit()), n0), x, env), k0)
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.prim{+p0, +a1, +b0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.prim{p0, a1, b0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.prim{p0, a1, b0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{None{}, Dr.Node.pick{+r0, +a1, +b0, +x0, +y0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.pick{r0, a1, b0, x0, y0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{None{}, Dr.Node.pick{r0, a1, b0, x0, y0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.any{}, +so, +up}}:
      match hl:
        case (_, (+g, +ke)):
          Ac.emit.ok(Sp.at(c, e, fs, t, o), u => Dr.Act.test(Dr.Fork.mat{a, k}, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k}))), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), m1), x, env, Pl.right(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Lo.place.use(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, a, x, i, env, r, v, R.Way.is(R.Way.if(Fl.Atom.is_term(env, a), R.Way.mat(Fl.Atom.val(env, a), k, env)), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))), ke, {==}, +u => p => +d => q => (%Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Lo.atom.fine(env, a, u, p, q)) : R.Way.is(R.Way.if(_, R.Way.mat(Fl.Atom.val(env, a), k, env)), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))); (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, p) : R.Way.is(R.Way.mat(_, k, env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))); {\{Fl.Val.lab: +j2 => +d2 => By.bool.of(Sd.Name.is_eq(j2, k), same2 => R.Way.is(R.Way.pick(same2, env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))), +es2 => Mk.mark.ok(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k}))), x, env, Pl.go(c, e, fs, t, o, x, env, r, n, xs, gs, sp, h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})), env, r, St.grown.refl(r), T.tab.set(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k}), v, g, En.known.ok(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k}, x, i, env, r, v, ke, (%Equal.sym(Cd.Val, v, Cd.Val.lab{j2}, Equal.sym(Cd.Val, Cd.Val.lab{j2}, v, K.some.inj(Cd.Val, Cd.Val.lab{j2}, v, d2))) : R.Is(Some{Cd.Val.lab{k}}, _); (%K.name.eq(j2, k, es2) : R.Is(Some{Cd.Val.lab{_}}, Cd.Val.lab{j2}); {==})), (%Equal.sym(Cd.Val, v, Cd.Val.lab{j2}, Equal.sym(Cd.Val, Cd.Val.lab{j2}, v, K.some.inj(Cd.Val, Cd.Val.lab{j2}, v, d2))) : R.True(Cd.Val.is_data(_)); {==}))), xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{h1, xs, gs}}, kk, Ts.mat.hit(v, j2, k, h1, m1, xs, gs, Equal.sym(Cd.Val, Cd.Val.lab{j2}, v, K.some.inj(Cd.Val, Cd.Val.lab{j2}, v, d2)), es2)))), +es2 => Mk.mark.ok(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.mat.miss(v, j2, k, h1, m1, xs, gs, Equal.sym(Cd.Val, Cd.Val.lab{j2}, v, K.some.inj(Cd.Val, Cd.Val.lab{j2}, v, d2)), es2))))); \{Fl.Val.rfl: +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.rfl{}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.opq: +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.opq{}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.tup: +w1627 => +w1628 => +w1629 => +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.tup{w1627, w1628, w1629}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.ctor: +w1630 => +w1631 => +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.ctor{w1630, w1631}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.nat: +w1632 => +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.nat{w1632}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.u32: +w1633 => +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.u32{w1633}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.word: +w1634 => +w1635 => +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.word{w1634, w1635}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.odd: +w1636 => +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.odd{w1636}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.fun: +w1637 => +w1638 => +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.fun{w1637, w1638}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.exp: +w1639 => +w1640 => +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.exp{w1639, w1640}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.nil: +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.nil{}, R.Cx.env(x), v, d2, {==})))); \{Fl.Val.con: +w1641 => +w1642 => +d2 => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(Fl.Val.con{w1641, w1642}, R.Cx.env(x), v, d2, {==})))); \{}}}}}}}}}}}}}} : @+u2: Fl.Val -> @+d2: S.Is(R.Cx.env(x), u2, v) -> R.Way.is(R.Way.mat(Some{u2}, k, env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)))}(u, d)))))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.tup{+q0, +a1, +b0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.tup{q0, a1, b0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.tup{q0, a1, b0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.row{+as0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.row{as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.row{as0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.ctor{+j0, +as0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.ctor{j0, as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.ctor{j0, as0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.norm{+a1}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.norm{a1}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.norm{a1}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.view{+j0, +as0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.view{j0, as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.view{j0, as0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.two{+l0, +a1, +b0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.two{l0, a1, b0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.two{l0, a1, b0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.fun{+d0, +f0, +vs0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.fun{d0, f0, vs0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.fun{d0, f0, vs0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.pap{+k0, +d0, +p0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.pap{k0, d0, p0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.pap{k0, d0, p0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.exp{+f0, +vs0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.exp{f0, vs0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.exp{f0, vs0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{_}, Dr.Node.part{_, _, _}, _, _}}:
      match hl:
        case (_, (g, _)):
          Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (v, g))
    case Dr.Look.nam{_, Dr.Ent{Some{_}, Dr.Node.rest{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.tail{+s0, +n0, +as0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.tail{s0, n0, as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.tail{s0, n0, as0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{_, Dr.Ent{Some{_}, Dr.Node.open{+n0}, _, _}}:
      match hl:
        case (_, (_, (_, (_, (k0, _))))):
          Empty.absurd(R.Act.is(Dr.Open.fields(Sd.Name.is_eq(k, Pg.Program.name.unit()), n0), x, env), k0)
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.prim{+p0, +a1, +b0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.prim{p0, a1, b0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.prim{p0, a1, b0}, so, up}, x, i, env, r, v, ke)))
    case Dr.Look.nam{+i, Dr.Ent{Some{+a}, Dr.Node.pick{+r0, +a1, +b0, +x0, +y0}, +so, +up}}:
      match hl:
        case (_, (_, ke)):
          none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, h1, m1, kk, node.lab(Dr.Node.pick{r0, a1, b0, x0, y0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{Some{a}, Dr.Node.pick{r0, a1, b0, x0, y0}, so, up}, x, i, env, r, v, ke)))
