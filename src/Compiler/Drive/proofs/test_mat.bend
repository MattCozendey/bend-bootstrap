# Drive, tests: the instruction mat
# =================================

import Base
import ../../shared.bend as Cfg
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
import ../../Code/proofs/view.bend as Vc
import ../../Flow/proofs/view.bend as Vf

# Values that are no labels
# -------------------------

# v is no label
def NoLab(-v: Cd.Val) -> Data:
  {No.Val.is_lab(v) == False{} : Bool}

def view.lab(+v: Cd.Val, c: R.Ctor, h: {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}) -> NoLab(v):
  match c:
    case R.Ctor{+j, +u}: Fd.view.use(v, j, u, w => NoLab(w), h, _ => _ => {==})

def fields.lab(-l: Nat, v: Cd.Val, -xs: Cd.Val, h: R.Is(Cd.Val.fields(1n+l, v), xs)) -> NoLab(v):
  Vc.val.at.f(0n, Bool, v, u => No.Val.is_lab(u), _ => False{},
    u => b => R.Is(Cd.Val.fields(1n+l, u), xs) -> {b == False{} : Bool},
    _ => _ => {==}, {==}, j => h0 => K.no.use(NoLab(Cd.Val.lab{j}), xs, h0))(h)

def ctor.lab(v: Cd.Val, h: R.True(R.K.is_ctor(v))) -> NoLab(v):
  Vc.val.at.f(0n, Bool, v, u => No.Val.is_lab(u), _ => False{},
    u => b => R.True(R.K.is_ctor(u)) -> {b == False{} : Bool},
    _ => _ => {==}, {==}, j => h0 => K.ff(NoLab(Cd.Val.lab{j}), h0))(h)

def nat.lab(n: Nat) -> NoLab(D.K.nat(n)):
  match n:
    case 0n: {==}
    case 1n+_: {==}

def word.lab(n: Nat, w: Word(n)) -> NoLab(D.K.word(n, w)):
  match n w:
    case 0n _: {==}
    case 1n+_ WCon{_, _}: {==}

def num.lab(z: Nt.Number) -> NoLab(D.K.num(z)):
  match z:
    case Nt.Number.nat{n}: nat.lab(n)
    case Nt.Number.u32{U32{_}}: {==}
    case Nt.Number.word{n, w}: word.lab(n, w)

# a node of a value that can be a label
def Node.is_loose(nd: Dr.Node) -> Bool:
  match nd:
    case Dr.Node.any{}: True{}
    case Dr.Node.part{_, _, _}: True{}
    case Dr.Node.rest{_, _}: True{}
    case _: False{}

def node.lab(nd: Dr.Node, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, c: {Node.is_loose(nd) == False{} : Bool}, h: R.Known(nd, R.Cx.env(x), env, r, v)) -> NoLab(v):
  match nd:
    case Dr.Node.any{}: K.ft(NoLab(v), c)
    case Dr.Node.part{_, _, _}: K.ft(NoLab(v), c)
    case Dr.Node.rest{_, _}: K.ft(NoLab(v), c)
    case Dr.Node.tup{+q, +a, +b}: K.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => NoLab(z), v, h, _ => _ => _ => _ => _ => {==})
    case Dr.Node.row{Con{+a, +as}}: Kn.row.use(D.Sym.den(R.Cx.defs(x), r, a), D.Syms.den(R.Cx.defs(x), r, as), z => NoLab(z), v, h, _ => _ => _ => _ => _ => {==})
    case Dr.Node.row{Nil{}}: K.no.use(NoLab(v), v, h)
    case Dr.Node.ctor{+j, +as}: K.ctor.use(j, D.Syms.den(R.Cx.defs(x), r, as), z => NoLab(z), v, h, _ => _ => _ => {==})
    case Dr.Node.norm{Fl.Atom.loc{+j}}:
      (+y, (_, ny)) = h
      Ki.sig.use(R.Ctor, c0 => {R.K.view(v) == Some{c0} : Maybe<&2, R.Ctor>}, NoLab(v), Rf.norm.view(y, R.Cx.env(x), v, ny), c0 => e => view.lab(v, c0, e))
    case Dr.Node.norm{Fl.Atom.imm{_}}: Empty.absurd(NoLab(v), h)
    case Dr.Node.view{+j, +as}:
      (+ys, (_, w)) = h
      Ki.sig.use(R.Ctor, c0 => {R.K.view(v) == Some{c0} : Maybe<&2, R.Ctor>}, NoLab(v), Rf.view.of(v, j, List.length(&2, Dr.Sym, as), ys, w), c0 => e => view.lab(v, c0, e))
    case Dr.Node.two{+l, +a, +b}:
      (+q, (+y, (+z, (e, _)))) = h
      %Equal.sym(Cd.Val, v, Cd.Val.tup{q, y, z}, e) : NoLab(_)
      {==}
    case Dr.Node.fun{+d, +f, +vs}: K.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, z => NoLab(z), v, h, _ => _ => {==})
    case Dr.Node.pap{+j, +d, +p}: K.map.use(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{j, d, z}, z => NoLab(z), v, h, _ => _ => {==})
    case Dr.Node.exp{+f, +vs}: K.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, z => NoLab(z), v, h, _ => _ => {==})
    case Dr.Node.tail{_, _, Con{_, +as}}:
      (_, (+ys, (_, f))) = h
      fields.lab(List.length(&2, Dr.Sym, as), v, ys, f)
    case Dr.Node.tail{_, _, Nil{}}: Empty.absurd(NoLab(v), h)
    case Dr.Node.open{_}: Empty.absurd(NoLab(v), h)
    case Dr.Node.prim{_, _, _}:
      (_, (_, (+z, (_, (_, (_, e)))))) = h
      %Equal.sym(Cd.Val, v, D.K.num(z), e) : NoLab(_)
      num.lab(z)
    case Dr.Node.pick{_, _, _, _, _}:
      (_, (_, (_, (_, (_, (_, (_, (e, _)))))))) = h
      ctor.lab(v, e)

# no label: K is stuck
def none.ok(+x: R.Cx, +env: Fl.Val, +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +v: Cd.Val, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs), w: NoLab(v)) -> R.Act.is(Dr.Act.stuck(), x, env):
  Ac.stuck.act(x, env, 1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, w)))

# A value that the code has not looked into
# -----------------------------------------

# its label is j, which is k or not
def mat.pick(same: Bool, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +a: Fl.Atom, +so: Dr.Sort, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, x, i, env, r, v), +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ev: {v == Cd.Val.lab{j} : Cd.Val},
  +h1: Cd.Code, +m1: Cd.Code, +es: {Sd.Name.is_eq(j, k) == same : Bool}, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs)) -> R.Way.is(R.Way.pick(same, env), x, env, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  match same:
    case True{}:
      Mk.mark.ok(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k}))), x, env,
        Pl.go(c, e, fs, t, o, x, env, r, n, xs, gs, sp, h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})), env, r, St.grown.refl(r),
          T.tab.set(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k}), v, g,
            En.known.ok(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k}, x, i, env, r, v, ke, (%Equal.sym(Cd.Val, v, Cd.Val.lab{j}, ev) : R.Is(Some{Cd.Val.lab{k}}, _); (%K.name.eq(j, k, es) : R.Is(Some{Cd.Val.lab{_}}, Cd.Val.lab{j}); {==})),
              (%Equal.sym(Cd.Val, v, Cd.Val.lab{j}, ev) : R.True(Cd.Val.is_data(_)); {==}))), xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
          Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{h1, xs, gs}}, kk, Ts.mat.hit(v, j, k, h1, m1, xs, gs, ev, es))))
    case False{}:
      Mk.mark.ok(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), x, env, Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
        Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.mat.miss(v, j, k, h1, m1, xs, gs, ev, es))))

type WayRes is Data:
  WayRes{w: R.Way, b: Bool}

def WayRes.way(r: WayRes) -> R.Way:
  match r:
    case WayRes{w, _}: w

def WayRes.is(r: WayRes) -> Bool:
  match r:
    case WayRes{_, b}: b

# u: the value of Flow
def mat.way(+u: Fl.Val, +one: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +a: Fl.Atom, +so: Dr.Sort, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, x, i, env, r, v), +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code,
  +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs), +d: S.Is(R.Cx.env(x), u, v)) -> R.Way.is(R.Way.mat(Some{u}, k, env), x, env, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))):
  Vf.val.at.f(0n, WayRes, u, u0 => WayRes{R.Way.mat(Some{u0}, k, env), No.is_lab(u0)}, _ => WayRes{R.Way.stuck{}, False{}},
    u0 => wr => S.Is(R.Cx.env(x), u0, v) -> {No.is_lab(u0) == WayRes.is(wr) : Bool} -> R.Way.is(WayRes.way(wr), x, env, Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(one, Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))),
    u0 => d0 => nl => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.mat.none(v, k, h1, m1, xs, gs, No.lab.not(u0, R.Cx.env(x), v, d0, nl)))), {==},
    j => d0 => _ => mat.pick(Sd.Name.is_eq(j, k), one, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, a, so, up, ke, j, k, Equal.sym(Cd.Val, Cd.Val.lab{j}, v, K.some.inj(Cd.Val, Cd.Val.lab{j}, v, d0)), h1, m1, {==}, kk))(d, {==})

def mat.act(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +a: Fl.Atom, +so: Dr.Sort, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, x, i, env, r, v), +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.emit(~limits, Sp.at(c, e, fs, t, o), u => Dr.Act.test(Dr.Fork.mat{a, k}, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k}))), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), m1)), x, env):
  Ac.emit.ok(~limits, Sp.at(c, e, fs, t, o), u => Dr.Act.test(Dr.Fork.mat{a, k}, Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k}))), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), m1), x, env, Pl.right(c, e, fs, t, o, x, env, r, n, xs, gs, sp),
    Lo.place.use(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, a, x, i, env, r, v, R.Way.is(R.Way.if(Fl.Atom.is_term(env, a), R.Way.mat(Fl.Atom.val(env, a), k, env)), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))), ke, {==},
      u => p => d => q => (%Equal.sym(Bool, Fl.Atom.is_term(env, a), True{}, Lo.atom.fine(env, a, u, p, q)) : R.Way.is(R.Way.if(_, R.Way.mat(Fl.Atom.val(env, a), k, env)), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t)));
        (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, p) : R.Way.is(R.Way.mat(_, k, env), x, env, Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), h1, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{a}, Dr.Node.any{}, so, up}, Fl.Val.lab{k})))), Dr.St.mark.if(Dr.Code.is_stuck(m1), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t))); mat.way(u, Dr.Code.is_stuck(m1), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, a, so, up, ke, k, h1, m1, kk, d)))))

# The first component of a pair
# -----------------------------

# the mode knows whether the block has a plain version
def plain.of(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs)) -> {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}:
  St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, {Dr.Mode.has_plain(o) == R.Cx.plain(x) : Bool}, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), _ => _ => _ => _ => _ => q => q)

def part.of(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +x0: Nat, +z0: Nat, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs), +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val,
  +gx: R.Is(D.Rho.at(r, x0), Cd.Val.tup{q, a, b}), +dq: {Cd.Quan.is_dead(q) == False{} : Bool}, +ev: {v == a : Cd.Val}, +gz: R.Is(D.Rho.at(r, z0), b)) -> R.Act.is(Dr.St.shape(~limits, Dr.Tab.at(t, x0), Dr.Mode.has_plain(o), Sp.at(c, e, fs, t, o), x0, i, z0, k, h1, m1, e), x, env):
  Sh.shape.ok(~limits, Dr.Tab.at(t, x0), Dr.Mode.has_plain(o), c, e, fs, t, o, x, env, r, n, xs, gs, sp, k, x0, i, z0, q, a, b, dq, gx, (%ev : R.Is(D.Rho.at(r, i), _); g), gz, T.tab.at(t, x, env, r, Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), x0, Cd.Val.tup{q, a, b}, gx), h1, m1,
    (%ev : Sh.Matting(x, n, _, k, h1, m1, xs, gs); kk), plain.of(c, e, fs, t, o, x, env, r, n, xs, gs, sp))

# the name i is the first component of the pair of the name x0, and the name z0 is the other one
def part.ok(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +x0: Nat, +z0: Nat, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs), h: R.Known(Dr.Node.part{Dr.Sym.nam{x0}, True{}, Some{z0}}, R.Cx.env(x), env, r, v)) ->
  R.Act.is(Dr.St.shape(~limits, Dr.Tab.at(t, x0), Dr.Mode.has_plain(o), Sp.at(c, e, fs, t, o), x0, i, z0, k, h1, m1, e), x, env):
  (+q, (+a, (+b, (+gx, (+dq, (+ev, gz)))))) = h
  part.of(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, x0, z0, k, h1, m1, kk, q, a, b, gx, dq, ev, gz)

# Constants
# ---------

def const.pick(same: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ev: {v == Cd.Val.lab{j} : Cd.Val}, +h1: Cd.Code, +m1: Cd.Code, +es: {Sd.Name.is_eq(j, k) == same : Bool}, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.pick(same, Sp.at(c, e, fs, t, o), h1, m1, e), x, env):
  match same:
    case True{}:
      Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, h1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{h1, xs, gs}}, kk, Ts.mat.hit(v, j, k, h1, m1, xs, gs, ev, es)))
    case False{}:
      Pl.go.same(c, e, fs, t, o, x, env, r, n, xs, gs, sp, m1, e, xs, Pl.Spot.env(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.mat(v, k, h1, m1, xs, gs), Cd.Step.next{Cd.State{m1, xs, gs}}, kk, Ts.mat.miss(v, j, k, h1, m1, xs, gs, ev, es)))

# What the optimizer sees of the value
# ------------------------------------

type MatRes is Data:
  MatRes{a: Dr.Act, b: Bool}

def MatRes.act(r: MatRes) -> Dr.Act:
  match r:
    case MatRes{a, _}: a

def MatRes.is(r: MatRes) -> Bool:
  match r:
    case MatRes{_, b}: b

def mat.at(~limits: Cfg.Limits, at: Maybe<&2, Fl.Atom>, +i: Nat, +nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, -a0: Dr.Act,
  e0: {Dr.St.mat(~limits, Dr.Look.nam{i, Dr.Ent{None{}, nd, so, up}}, Sp.at(c, e, fs, t, o), k, h1, m1, e) == a0 : Dr.Act},
  e1: @+a: Fl.Atom -> {Dr.St.mat(~limits, Dr.Look.nam{i, Dr.Ent{Some{a}, nd, so, up}}, Sp.at(c, e, fs, t, o), k, h1, m1, e) == a0 : Dr.Act},
  h: R.Act.is(a0, x, env)) -> R.Act.is(Dr.St.mat(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, Sp.at(c, e, fs, t, o), k, h1, m1, e), x, env):
  match at:
    case None{}: (%Equal.sym(Dr.Act, Dr.St.mat(~limits, Dr.Look.nam{i, Dr.Ent{None{}, nd, so, up}}, Sp.at(c, e, fs, t, o), k, h1, m1, e), a0, e0) : R.Act.is(_, x, env); h)
    case Some{+a}: (%Equal.sym(Dr.Act, Dr.St.mat(~limits, Dr.Look.nam{i, Dr.Ent{Some{a}, nd, so, up}}, Sp.at(c, e, fs, t, o), k, h1, m1, e), a0, e1(a)) : R.Act.is(_, x, env); h)

def mat.part(~limits: Cfg.Limits, at: Maybe<&2, Fl.Atom>, sx: Dr.Sym, fst: Bool, j: Maybe<&2, Nat>, +i: Nat, +so: Dr.Sort, +up: Maybe<&2, Nat>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +ke: R.EntOk(Dr.Ent{at, Dr.Node.part{sx, fst, j}, so, up}, x, i, env, r, v), +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.mat(~limits, Dr.Look.nam{i, Dr.Ent{at, Dr.Node.part{sx, fst, j}, so, up}}, Sp.at(c, e, fs, t, o), k, h1, m1, e), x, env):
  match at sx fst j:
    case None{} Dr.Sym.nam{+x0} True{} Some{+z0}: part.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, x0, z0, k, h1, m1, kk, En.ent.known(Dr.Ent{None{}, Dr.Node.part{Dr.Sym.nam{x0}, True{}, Some{z0}}, so, up}, x, i, env, r, v, ke))
    case None{} Dr.Sym.nam{_} True{} None{}: Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (v, g))
    case None{} Dr.Sym.nam{_} False{} _: Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (v, g))
    case None{} Dr.Sym.imm{_} _ _: Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (v, g))
    case None{} Dr.Sym.con{_, _} _ _: Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (v, g))
    case Some{_} _ _ _: Ac.task.act(Sp.at(c, e, fs, t, o), x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), i, (v, g))

def mat.any(~limits: Cfg.Limits, at: Maybe<&2, Fl.Atom>, +i: Nat, +so: Dr.Sort, +up: Maybe<&2, Nat>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +ke: R.EntOk(Dr.Ent{at, Dr.Node.any{}, so, up}, x, i, env, r, v), +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.mat(~limits, Dr.Look.nam{i, Dr.Ent{at, Dr.Node.any{}, so, up}}, Sp.at(c, e, fs, t, o), k, h1, m1, e), x, env):
  match at:
    case None{}:
      (_, (b0, _)) = ke
      Empty.absurd(R.Act.is(Dr.Act.stuck(), x, env), b0)
    case Some{+a}: mat.act(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, a, so, up, ke, k, h1, m1, kk)

def mat.nam(~limits: Cfg.Limits, +i: Nat, +at: Maybe<&2, Fl.Atom>, nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +ke: R.EntOk(Dr.Ent{at, nd, so, up}, x, i, env, r, v), +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.mat(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, Sp.at(c, e, fs, t, o), k, h1, m1, e), x, env):
  match nd:
    case Dr.Node.any{}: mat.any(~limits, at, i, so, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, h1, m1, kk)
    case Dr.Node.part{+sx, +fst, +j}: mat.part(~limits, at, sx, fst, j, i, so, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, h1, m1, kk)
    case Dr.Node.rest{+s0, +n0}: mat.at(~limits, at, i, Dr.Node.rest{s0, n0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.fail{}, {==}, _ => {==}, Unit{})
    case Dr.Node.open{+n0}:
      (_, (_, (k0, _))) = ke
      Empty.absurd(R.Act.is(Dr.St.mat(~limits, Dr.Look.nam{i, Dr.Ent{at, Dr.Node.open{n0}, so, up}}, Sp.at(c, e, fs, t, o), k, h1, m1, e), x, env), k0)
    case Dr.Node.tup{+q0, +a1, +b0}: mat.at(~limits, at, i, Dr.Node.tup{q0, a1, b0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.tup{q0, a1, b0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.tup{q0, a1, b0}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.row{+as0}: mat.at(~limits, at, i, Dr.Node.row{as0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.row{as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.row{as0}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.ctor{+j0, +as0}: mat.at(~limits, at, i, Dr.Node.ctor{j0, as0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.ctor{j0, as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.ctor{j0, as0}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.norm{+a1}: mat.at(~limits, at, i, Dr.Node.norm{a1}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.norm{a1}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.norm{a1}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.view{+j0, +as0}: mat.at(~limits, at, i, Dr.Node.view{j0, as0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.view{j0, as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.view{j0, as0}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.two{+l0, +a1, +b0}: mat.at(~limits, at, i, Dr.Node.two{l0, a1, b0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.two{l0, a1, b0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.two{l0, a1, b0}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.fun{+d0, +f0, +vs0}: mat.at(~limits, at, i, Dr.Node.fun{d0, f0, vs0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.fun{d0, f0, vs0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.fun{d0, f0, vs0}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.pap{+k0, +d0, +p0}: mat.at(~limits, at, i, Dr.Node.pap{k0, d0, p0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.pap{k0, d0, p0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.pap{k0, d0, p0}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.exp{+f0, +vs0}: mat.at(~limits, at, i, Dr.Node.exp{f0, vs0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.exp{f0, vs0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.exp{f0, vs0}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.tail{+s0, +n0, +as0}: mat.at(~limits, at, i, Dr.Node.tail{s0, n0, as0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.tail{s0, n0, as0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.tail{s0, n0, as0}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.prim{+p0, +a1, +b0}: mat.at(~limits, at, i, Dr.Node.prim{p0, a1, b0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.prim{p0, a1, b0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.prim{p0, a1, b0}, so, up}, x, i, env, r, v, ke))))
    case Dr.Node.pick{+r0, +a1, +b0, +x0, +y0}: mat.at(~limits, at, i, Dr.Node.pick{r0, a1, b0, x0, y0}, so, up, c, e, fs, t, o, x, env, k, h1, m1, Dr.Act.stuck(), {==}, _ => {==}, none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, node.lab(Dr.Node.pick{r0, a1, b0, x0, y0}, x, env, r, v, {==}, En.ent.known(Dr.Ent{at, Dr.Node.pick{r0, a1, b0, x0, y0}, so, up}, x, i, env, r, v, ke))))

def mat.of(~limits: Cfg.Limits, lk: Dr.Look, -s: Dr.Sym, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, hl: T.Look.is(lk, s, x, env, r, v), +k: List<&2, Word(8n)>, +h1: Cd.Code, +m1: Cd.Code, +kk: Sh.Matting(x, n, v, k, h1, m1, xs, gs)) -> R.Act.is(Dr.St.mat(~limits, lk, Sp.at(c, e, fs, t, o), k, h1, m1, e), x, env):
  match lk:
    case Dr.Look.imm{u}:
      Vf.val.at.f(0n, MatRes, u, u0 => MatRes{Dr.St.mat(~limits, Dr.Look.imm{u0}, Sp.at(c, e, fs, t, o), k, h1, m1, e), No.is_lab(u0)}, _ => MatRes{Dr.Act.stuck(), False{}},
        u0 => mr => R.Is(D.Imm.den(R.Cx.defs(x), u0), v) -> {No.is_lab(u0) == MatRes.is(mr) : Bool} -> R.Act.is(MatRes.act(mr), x, env),
        u0 => hl0 => nl => none.ok(x, env, n, xs, gs, v, k, h1, m1, kk, No.lab.not(u0, R.Cx.env(x), v, S.val.imm(R.Cx.env(x), u0, v, hl0), nl)), {==},
        j => hl0 => _ => const.pick(Sd.Name.is_eq(j, k), c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, k, Equal.sym(Cd.Val, Cd.Val.lab{j}, v, K.some.inj(Cd.Val, Cd.Val.lab{j}, v, hl0)), h1, m1, {==}, kk))(hl, {==})
    case Dr.Look.con{_, _}: Unit{}
    case Dr.Look.nam{+i, Dr.Ent{+at, +nd, +so, +up}}:
      (_, (+g, ke)) = hl
      mat.nam(~limits, i, at, nd, so, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, h1, m1, kk)
