# Drive, codes: rfl
# =================

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Code/proofs/view.bend as Cv
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/view.bend as Fv
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./val_spec.bend as V
import ./val_kit.bend as Vk
import ./val_den.bend as Vd
import ./test_ent.bend as En
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ./code_step.bend as Se
import ./code_act.bend as Ac
import ./code_look.bend as Lo
import ./code_data.bend as Da

# Values that are Rfl
# -------------------

def is_rfl(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.rfl{}: True{}
    case _: False{}

def Val.is_rfl(u: Fl.Val) -> Bool:
  match u:
    case Fl.Val.rfl{}: True{}
    case _: False{}

def rfl.stuck(v: Cd.Val, -s: Cd.State, h: {is_rfl(v) == False{} : Bool}) -> {Cd.Step.rfl(v, s) == Cd.Step.stuck{} : Cd.Step}:
  Cv.val.at.f(1n, Cd.Step, v, u => Cd.Step.rfl(u, s), _ => Cd.Step.stuck{}, u => r => {is_rfl(u) == False{} : Bool} -> {r == Cd.Step.stuck{} : Cd.Step}, _ => _ => {==}, {==}, h0 => K.ft({Cd.Step.rfl(Cd.Val.rfl{}, s) == Cd.Step.stuck{} : Cd.Step}, h0))(h)

def nat.rfl(n: Nat) -> {is_rfl(D.K.nat(n)) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def word.rfl(n: Nat, w: Word(n)) -> {is_rfl(D.K.word(n, w)) == False{} : Bool}:
  match n w:
    case 0n _: {==}
    case 1n+_ WCon{_, _}: {==}

def num.rfl(z: Nt.Number) -> {is_rfl(D.K.num(z)) == False{} : Bool}:
  match z:
    case Nt.Number.nat{n}: nat.rfl(n)
    case Nt.Number.u32{U32{_}}: {==}
    case Nt.Number.word{n, w}: word.rfl(n, w)

def row.rfl(xs: Cd.Val) -> {is_rfl(D.K.row(xs)) == False{} : Bool}:
  Cv.val.at.f(9n, Bool, xs, u => is_rfl(D.K.row(u)), _ => False{}, _ => b => {b == False{} : Bool}, _ => {==}, {==}, Unit{})

# only Rfl stands for Rfl
def den.rfl(u: Fl.Val, +E: D.Env, -v: Cd.Val, d: V.Is(E, u, v)) -> {is_rfl(v) == Val.is_rfl(u) : Bool}:
  match u:
    case Fl.Val.lab{+k}: Sy.is.use(Cd.Val.lab{k}, z => {is_rfl(z) == False{} : Bool}, v, d, {==})
    case Fl.Val.rfl{}: Sy.is.use(Cd.Val.rfl{}, z => {is_rfl(z) == True{} : Bool}, v, d, {==})
    case Fl.Val.opq{}: Sy.is.use(Cd.Val.opq{}, z => {is_rfl(z) == False{} : Bool}, v, d, {==})
    case Fl.Val.tup{+q, +a, +b}: Vk.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => {is_rfl(z) == False{} : Bool}, v, d, y => z => i => j => t => {==})
    case Fl.Val.ctor{+k, +vs}: Vk.ctor.use(k, D.Val.den(E, vs), z => {is_rfl(z) == False{} : Bool}, v, d, ys => i => t => {==})
    case Fl.Val.nat{+n}: Sy.is.use(D.K.nat(n), z => {is_rfl(z) == False{} : Bool}, v, d, nat.rfl(n))
    case Fl.Val.u32{+w}: Sy.is.use(D.K.u32(w), z => {is_rfl(z) == False{} : Bool}, v, d, num.rfl(Nt.Number.u32{w}))
    case Fl.Val.word{+n, +w}: Sy.is.use(D.K.word(n, w), z => {is_rfl(z) == False{} : Bool}, v, d, word.rfl(n, w))
    case Fl.Val.odd{+k}: Sy.no.use({is_rfl(v) == False{} : Bool}, v, d)
    case Fl.Val.fun{+f, +vs}: Vd.fun.parts(E, f, vs, z => {is_rfl(z) == False{} : Bool}, v, d, ys => a => e => c => xs => z => {==}, ys => a => k => e => xs => z => {==})
    case Fl.Val.exp{+f, +vs}: Vd.exp.parts(E, f, vs, z => {is_rfl(z) == False{} : Bool}, v, d, ys => a => c => xs => z => {==})
    case Fl.Val.nil{}: Sy.is.use(Cd.Val.nil{}, z => {is_rfl(z) == False{} : Bool}, v, d, {==})
    case Fl.Val.con{+a, +b}: Sy.con.use(D.Val.den(E, a), D.Val.den(E, b), z => {is_rfl(z) == False{} : Bool}, v, d, y => z => i => j => {==})

# Names that are not Rfl
# ----------------------

def view.rfl(v: Cd.Val, -c: R.Ctor, h: {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}) -> {is_rfl(v) == False{} : Bool}:
  Cv.val.at.f(1n, Bool, v, u => is_rfl(u), _ => False{}, u => b => {R.K.view(u) == Some{c} : Maybe<&2, R.Ctor>} -> {b == False{} : Bool}, _ => _ => {==}, {==}, h0 => Ki.none.some(R.Ctor, {True{} == False{} : Bool}, c, h0))(h)

def ctor.rfl(v: Cd.Val, h: R.True(R.K.is_ctor(v))) -> {is_rfl(v) == False{} : Bool}:
  Cv.val.at.f(1n, Bool, v, u => is_rfl(u), _ => False{}, u => b => R.True(R.K.is_ctor(u)) -> {b == False{} : Bool}, _ => _ => {==}, {==}, h0 => Equal.sym(Bool, False{}, True{}, h0))(h)

def fields.rfl(-n: Nat, v: Cd.Val, -xs: Cd.Val, h: R.Is(Cd.Val.fields(1n+n, v), xs)) -> {is_rfl(v) == False{} : Bool}:
  Cv.val.at.f(1n, Bool, v, u => is_rfl(u), _ => False{}, u => b => R.Is(Cd.Val.fields(1n+n, u), xs) -> {b == False{} : Bool}, _ => _ => {==}, {==}, h0 => Sy.no.use({True{} == False{} : Bool}, xs, h0))(h)

def view.of(-v: Cd.Val, +k: List<&2, Word(8n)>, -n: Nat, -xs: Cd.Val, h: R.View(v, k, n, xs)) -> Sigma<&2, &2, R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}>:
  (+t, p) = h
  (e, _) = p
  (R.Ctor{k, t}, e)

def norm.any(-y: Fl.Val, -E: D.Env, -v: Cd.Val, h: Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, xs =>
    R.P3({Fl.Val.view(y) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}, R.Is(D.Val.den(E, vs), xs), R.View(v, k, Fl.Val.length(vs), xs))>>>) -> Sigma<&2, &2, R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}>:
  (+k, p) = h
  (vs, q) = p
  (xs, q2) = q
  (_, q3) = q2
  (_, q4) = q3
  (+t, q5) = q4
  (e, _) = q5
  (R.Ctor{k, t}, e)

def norm.odd(+j: List<&2, Word(8n)>, -E: D.Env, -v: Cd.Val, h: R.Norm(Fl.Val.odd{j}, E, v)) -> Sigma<&2, &2, R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}>:
  (+t, p) = h
  (e, _) = p
  (R.Ctor{j, t}, e)

# what Flow's norm gives is the constructor that the value is
def norm.view(y: Fl.Val, -E: D.Env, -v: Cd.Val, h: R.Norm(y, E, v)) -> Sigma<&2, &2, R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}>:
  Fv.val.at.f(8n, Data, y, u => R.Norm(u, E, v),
    u => Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, xs =>
      R.P3({Fl.Val.view(u) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}, R.Is(D.Val.den(E, vs), xs), R.View(v, k, Fl.Val.length(vs), xs))>>>,
    _ => H => H -> Sigma<&2, &2, R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}>,
    u => h0 => norm.any(u, E, v, h0), {==}, j => h0 => norm.odd(j, E, v, h0))(h)

# a node of a value that can be Rfl
def Node.is_loose(nd: Dr.Node) -> Bool:
  match nd:
    case Dr.Node.any{}: True{}
    case Dr.Node.part{_, _, _}: True{}
    case Dr.Node.rest{_, _}: True{}
    case _: False{}

def node.rfl(nd: Dr.Node, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, c: {Node.is_loose(nd) == False{} : Bool}, h: R.Known(nd, R.Cx.env(x), env, r, v)) -> {is_rfl(v) == False{} : Bool}:
  match nd:
    case Dr.Node.any{}: K.ft({is_rfl(v) == False{} : Bool}, c)
    case Dr.Node.part{_, _, _}: K.ft({is_rfl(v) == False{} : Bool}, c)
    case Dr.Node.rest{_, _}: K.ft({is_rfl(v) == False{} : Bool}, c)
    case Dr.Node.tup{+q, +a, +b}: Vk.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => {is_rfl(z) == False{} : Bool}, v, h, y => z => i => j => t => {==})
    case Dr.Node.row{Con{+a, +as}}: Da.row.use(D.Syms.den(R.Cx.defs(x), r, Con{a, as}), z => {is_rfl(z) == False{} : Bool}, v, h, ys => i => row.rfl(ys))
    case Dr.Node.row{Nil{}}: Sy.no.use({is_rfl(v) == False{} : Bool}, v, h)
    case Dr.Node.ctor{+k, +as}: Vk.ctor.use(k, D.Syms.den(R.Cx.defs(x), r, as), z => {is_rfl(z) == False{} : Bool}, v, h, ys => i => t => {==})
    case Dr.Node.norm{Fl.Atom.loc{+j}}:
      Ki.sig.use(Fl.Val, y => R.P2({Fl.Atom.val(env, Fl.Atom.loc{j}) == Some{y} : Maybe<&2, Fl.Val>}, R.Norm(y, R.Cx.env(x), v)), {is_rfl(v) == False{} : Bool}, h,
        y => p => Ki.p2.use({Fl.Atom.val(env, Fl.Atom.loc{j}) == Some{y} : Maybe<&2, Fl.Val>}, R.Norm(y, R.Cx.env(x), v), {is_rfl(v) == False{} : Bool}, p,
          _ => q => Ki.sig.use(R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}, {is_rfl(v) == False{} : Bool}, norm.view(y, R.Cx.env(x), v, q), c => e => view.rfl(v, c, e))))
    case Dr.Node.norm{Fl.Atom.imm{_}}: Empty.absurd({is_rfl(v) == False{} : Bool}, h)
    case Dr.Node.view{+k, +as}:
      Ki.sig.use(Cd.Val, xs => R.P2(R.Is(D.Syms.den(R.Cx.defs(x), r, as), xs), R.View(v, k, List.length(&2, Dr.Sym, as), xs)), {is_rfl(v) == False{} : Bool}, h,
        xs => p => Ki.p2.use(R.Is(D.Syms.den(R.Cx.defs(x), r, as), xs), R.View(v, k, List.length(&2, Dr.Sym, as), xs), {is_rfl(v) == False{} : Bool}, p,
          _ => q => Ki.sig.use(R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}, {is_rfl(v) == False{} : Bool}, view.of(v, k, List.length(&2, Dr.Sym, as), xs, q), c => e => view.rfl(v, c, e))))
    case Dr.Node.two{+l, +a, +b}:
      (+q, (+y, (+z, (e, _)))) = h
      %Equal.sym(Cd.Val, v, Cd.Val.tup{q, y, z}, e) : {is_rfl(_) == False{} : Bool}
      {==}
    case Dr.Node.fun{+d, +f, +vs}: Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, z => {is_rfl(z) == False{} : Bool}, v, h, ys => p => {==})
    case Dr.Node.pap{+j, +d, +p}: Vk.map.use(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{j, d, z}, z => {is_rfl(z) == False{} : Bool}, v, h, ys => p => {==})
    case Dr.Node.exp{+f, +vs}: Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, z => {is_rfl(z) == False{} : Bool}, v, h, ys => p => {==})
    case Dr.Node.tail{+s, +n, Con{+a, +as}}:
      (_, (+xs, (_, f))) = h
      fields.rfl(List.length(&2, Dr.Sym, as), v, xs, f)
    case Dr.Node.tail{+s, +n, Nil{}}: Empty.absurd({is_rfl(v) == False{} : Bool}, h)
    case Dr.Node.open{_}: Empty.absurd({is_rfl(v) == False{} : Bool}, h)
    case Dr.Node.prim{+p, +a, +b}:
      (_, (_, (+z, (_, (_, (_, e)))))) = h
      %Equal.sym(Cd.Val, v, D.K.num(z), e) : {is_rfl(_) == False{} : Bool}
      num.rfl(z)
    case Dr.Node.pick{+o, +a, +b, +s, +t}:
      (_, (_, (_, (_, (_, (_, (_, (e, _)))))))) = h
      ctor.rfl(v, e)

# The instruction
# ---------------

def off(+x: R.Cx, +m: Nat, +v: Cd.Val, -s: Cd.State, k: {R.Cx.at(x, m) == Cd.Step.rfl(v, s) : Cd.Step}, h: {is_rfl(v) == False{} : Bool}) -> R.Stuck(x):
  (m, Equal.trans(Cd.Step, R.Cx.at(x, m), Cd.Step.rfl(v, s), Cd.Step.stuck{}, k, rfl.stuck(v, s, h)))

def off.act(+x: R.Cx, +env: Fl.Val, +m: Nat, +v: Cd.Val, -s: Cd.State, k: {R.Cx.at(x, m) == Cd.Step.rfl(v, s) : Cd.Step}, h: {is_rfl(v) == False{} : Bool}) -> R.Act.is(Dr.Act.stuck(), x, env):
  (R.Cx.frames(x), ({==}, ({==}, (Unit{}, off(x, m, v, s, k, h)))))

def rfl.step.is(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.stuck{}: True{}
    case _: False{}

def Rfl.step(b: Bool, s: Fl.Step) -> Fl.Step:
  match b:
    case False{}: s
    case True{}: Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.nil{}, Nil{}}}

def rfl.step.false(b: Bool, -s: Fl.Step, e: {Rfl.step(b, s) == Fl.Step.stuck{} : Fl.Step}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: K.ff({True{} == False{} : Bool}, Equal.cong(Fl.Step, Bool, z => rfl.step.is(z), Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.nil{}, Nil{}}}, Fl.Step.stuck{}, e))

def rfl.act.is(a: Dr.Act) -> Bool:
  match a:
    case Dr.Act.fail{}: True{}
    case _: False{}

def Rfl.act(b: Bool, a: Dr.Act) -> Dr.Act:
  match b:
    case False{}: a
    case True{}: Dr.Act.fail{}

def rfl.act.false(b: Bool, -a: Dr.Act, e: {Rfl.act(b, a) == Dr.Act.stuck() : Dr.Act}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: K.ft({True{} == False{} : Bool}, Equal.cong(Dr.Act, Bool, z => rfl.act.is(z), Dr.Act.fail{}, Dr.Act.stuck(), e))

# the program looks at the name i, whose entry is e0 and whose value is u there
def rfl.if(u: Fl.Val, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(v, Cd.State{c2, xs, gs}) : Cd.Step},
  +i: Nat, +e0: Dr.Ent, +m: R.Is(D.Rho.at(r, i), v), +en: R.EntOk(e0, x, i, env, r, v), +d: V.Is(R.Cx.env(x), u, v)) ->
  R.Ran.is(R.Ran.step(Fl.Step.rfl(u, Fl.State{Fl.Code.stuck{}, env, Nil{}})), x, Dr.St.go(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e, Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.rfl{})))):
  Fv.val.at.f(1n, Fl.Step, u, z => Rfl.step(Val.is_rfl(z), Fl.Step.rfl(z, Fl.State{Fl.Code.stuck{}, env, Nil{}})), _ => Fl.Step.stuck{},
    z => st0 => @+d0: V.Is(R.Cx.env(x), z, v) -> {Rfl.step(Val.is_rfl(z), Fl.Step.rfl(z, Fl.State{Fl.Code.stuck{}, env, Nil{}})) == st0 : Fl.Step} -> R.Ran.is(R.Ran.step(Fl.Step.rfl(z, Fl.State{Fl.Code.stuck{}, env, Nil{}})), x, Dr.St.go(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e, Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.rfl{})))),
    z => d0 => +e0s =>
      +er = rfl.step.false(Val.is_rfl(z), Fl.Step.rfl(z, Fl.State{Fl.Code.stuck{}, env, Nil{}}), e0s)
      %Equal.sym(Fl.Step, Fl.Step.rfl(z, Fl.State{Fl.Code.stuck{}, env, Nil{}}), Fl.Step.stuck{}, (%er : {Rfl.step(_, Fl.Step.rfl(z, Fl.State{Fl.Code.stuck{}, env, Nil{}})) == Fl.Step.stuck{} : Fl.Step}; e0s)) : R.Ran.is(R.Ran.step(_), x, Dr.St.go(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e, Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.rfl{}))))
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, Equal.trans(Bool, is_rfl(v), Val.is_rfl(z), False{}, den.rfl(z, R.Cx.env(x), v, d0), er)),
    {==},
    d0 => _ => St.go.next(Cd.Code.rfl{a, c2}, e, fs, t, o, x, env, r, n, h, c2, e, Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.rfl{})), env, r, St.grown.refl(r),
      T.tab.set(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.rfl{a, c2}, e}, fs, t, o, x, env, r, n, h), i, Dr.Ent.known(e0, Fl.Val.rfl{}), v, m,
        En.known.ok(e0, Fl.Val.rfl{}, x, i, env, r, v, en, d0, Sy.is.use(Cd.Val.rfl{}, z => R.True(Cd.Val.is_data(z)), v, d0, {==}))),
      gs, p, xs, b, Sy.is.use(Cd.Val.rfl{}, z => @k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(z, Cd.State{c2, xs, gs}) : Cd.Step} -> {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, xs, gs}} : Cd.Step}, v, d0, k => k)(k)))(d, {==})

def rfl.name(~limits: Cfg.Limits, +at: Fl.Atom, +so: Dr.Sort, +up: Maybe<&2, Nat>, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(v, Cd.State{c2, xs, gs}) : Cd.Step},
  +i: Nat, +m: R.Is(D.Rho.at(r, i), v), +en: R.EntOk(Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, x, i, env, r, v)) ->
  R.Act.is(Dr.St.rfl(~limits, Dr.Look.nam{i, Dr.Ent{Some{at}, Dr.Node.any{}, so, up}}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), x, env):
  Ac.emit.ok(~limits, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), z => Dr.Act.bind{Dr.Bind.rfl{at}, Dr.St.go(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, Fl.Val.rfl{})))}, x, env, (r, (n, h)),
    Lo.place.use(Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, at, x, i, env, r, v, R.Act.is(Dr.Act.bind{Dr.Bind.rfl{at}, Dr.St.go(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, Fl.Val.rfl{})))}, x, env), en, {==},
      u => p1 => d => tt => ((%Lo.ran.rfl(at, env, u, p1, tt) : R.Ran.is(_, x, Dr.St.go(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, Fl.Val.rfl{}))));
        rfl.if(u, a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, k, i, Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, m, en, d)), Ru.ever.none(x))))

def rfl.imm(~limits: Cfg.Limits, u: Fl.Val, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(v, Cd.State{c2, xs, gs}) : Cd.Step},
  +y0: Dr.Sym, i: T.Look.is(Dr.Look.imm{u}, y0, x, env, r, v)) -> R.Act.is(Dr.St.rfl(~limits, Dr.Look.imm{u}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), x, env):
  Fv.val.at.f(1n, Dr.Act, u, z => Rfl.act(Val.is_rfl(z), Dr.St.rfl(~limits, Dr.Look.imm{z}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e)), _ => Dr.Act.stuck(),
    z => act0 => T.Look.is(Dr.Look.imm{z}, y0, x, env, r, v) -> {Rfl.act(Val.is_rfl(z), Dr.St.rfl(~limits, Dr.Look.imm{z}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e)) == act0 : Dr.Act} -> R.Act.is(Dr.St.rfl(~limits, Dr.Look.imm{z}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), x, env),
    z => i0 => +e0a =>
      +er = rfl.act.false(Val.is_rfl(z), Dr.St.rfl(~limits, Dr.Look.imm{z}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), e0a)
      %Equal.sym(Dr.Act, Dr.St.rfl(~limits, Dr.Look.imm{z}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), Dr.Act.stuck(), (%er : {Rfl.act(_, Dr.St.rfl(~limits, Dr.Look.imm{z}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e)) == Dr.Act.stuck() : Dr.Act}; e0a)) : R.Act.is(_, x, env)
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, Equal.trans(Bool, is_rfl(v), Val.is_rfl(z), False{}, den.rfl(z, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), z, v, i0)), er)),
    {==},
    i0 => _ => St.go.same(Cd.Code.rfl{a, c2}, e, fs, t, o, x, env, r, n, h, c2, e, gs, p, xs, b,
      Sy.is.use(Cd.Val.rfl{}, z => @k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(z, Cd.State{c2, xs, gs}) : Cd.Step} -> {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, xs, gs}} : Cd.Step}, v, i0, k => k)(k)))(i, {==})

def rfl.bad(~limits: Cfg.Limits, m: Maybe<&2, Fl.Atom>, +i0: Nat, +nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(v, Cd.State{c2, xs, gs}) : Cd.Step}, +y0: Dr.Sym,
  c: {Node.is_loose(nd) == False{} : Bool},
  es: @+at: Fl.Atom -> {Dr.St.rfl(~limits, Dr.Look.nam{i0, Dr.Ent{Some{at}, nd, so, up}}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e) == Dr.Act.stuck() : Dr.Act},
  en: {Dr.St.rfl(~limits, Dr.Look.nam{i0, Dr.Ent{None{}, nd, so, up}}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e) == Dr.Act.stuck() : Dr.Act},
  i: T.Look.is(Dr.Look.nam{i0, Dr.Ent{m, nd, so, up}}, y0, x, env, r, v)) -> R.Act.is(Dr.St.rfl(~limits, Dr.Look.nam{i0, Dr.Ent{m, nd, so, up}}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), x, env):
  match m:
    case Some{+at}:
      (_, (_, (_, (_, (kn, _))))) = i
      %Equal.sym(Dr.Act, Dr.St.rfl(~limits, Dr.Look.nam{i0, Dr.Ent{Some{at}, nd, so, up}}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), Dr.Act.stuck(), es(at)) : R.Act.is(_, x, env)
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(nd, x, env, r, v, c, kn))
    case None{}:
      (_, (_, (_, (_, (kn, _))))) = i
      %Equal.sym(Dr.Act, Dr.St.rfl(~limits, Dr.Look.nam{i0, Dr.Ent{None{}, nd, so, up}}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), Dr.Act.stuck(), en) : R.Act.is(_, x, env)
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(nd, x, env, r, v, c, kn))

def rfl.nam(~limits: Cfg.Limits, +j: Nat, nd: Dr.Node, m: Maybe<&2, Fl.Atom>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(v, Cd.State{c2, xs, gs}) : Cd.Step},
  +y0: Dr.Sym, i: T.Look.is(Dr.Look.nam{j, Dr.Ent{m, nd, so, up}}, y0, x, env, r, v)) -> R.Act.is(Dr.St.rfl(~limits, Dr.Look.nam{j, Dr.Ent{m, nd, so, up}}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), x, env):
  match nd:
    case Dr.Node.any{}:
      match m:
        case Some{+at}:
          (_, (m0, en)) = i
          rfl.name(~limits, at, so, up, a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, k, j, m0, en)
        case None{}:
          (_, (_, (_, (no, _)))) = i
          Empty.absurd(R.Act.is(Dr.Act.stuck(), x, env), no)
    case Dr.Node.part{+y, +f, +j2}:
      match m:
        case Some{_}:
          (_, (m0, _)) = i
          Ac.task.act(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n, h, j, (v, m0))
        case None{}:
          (_, (m0, _)) = i
          Ac.task.act(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n, h, j, (v, m0))
    case Dr.Node.rest{_, _}:
      match m:
        case Some{_}: Unit{}
        case None{}: Unit{}
    case Dr.Node.tup{+q, +y, +z}: rfl.bad(~limits, m, j, Dr.Node.tup{q, y, z}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.row{+as}: rfl.bad(~limits, m, j, Dr.Node.row{as}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.ctor{+j0, +as}: rfl.bad(~limits, m, j, Dr.Node.ctor{j0, as}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.norm{+y}: rfl.bad(~limits, m, j, Dr.Node.norm{y}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.view{+j0, +as}: rfl.bad(~limits, m, j, Dr.Node.view{j0, as}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.two{+l0, +y, +z}: rfl.bad(~limits, m, j, Dr.Node.two{l0, y, z}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.fun{+d, +f, +vs}: rfl.bad(~limits, m, j, Dr.Node.fun{d, f, vs}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.pap{+j0, +d, +y}: rfl.bad(~limits, m, j, Dr.Node.pap{j0, d, y}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.exp{+f, +vs}: rfl.bad(~limits, m, j, Dr.Node.exp{f, vs}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.tail{+y, +j0, +as}: rfl.bad(~limits, m, j, Dr.Node.tail{y, j0, as}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.open{+j0}: rfl.bad(~limits, m, j, Dr.Node.open{j0}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.prim{+q, +y, +z}: rfl.bad(~limits, m, j, Dr.Node.prim{q, y, z}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)
    case Dr.Node.pick{+q, +y, +z, +y2, +z2}: rfl.bad(~limits, m, j, Dr.Node.pick{q, y, z, y2, z2}, so, up, a, c2, e, fs, t, o, x, env, r, n, xs, gs, v, k, y0, {==}, _ => {==}, {==}, i)

def rfl.of(~limits: Cfg.Limits, l: Dr.Look, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(v, Cd.State{c2, xs, gs}) : Cd.Step},
  +y0: Dr.Sym, i: T.Look.is(l, y0, x, env, r, v)) -> R.Act.is(Dr.St.rfl(~limits, l, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), x, env):
  match l:
    case Dr.Look.imm{u}: rfl.imm(~limits, u, a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, k, y0, i)
    case Dr.Look.con{_, _}: Unit{}
    case Dr.Look.nam{+j, Dr.Ent{m, nd, +so, +up}}: rfl.nam(~limits, j, nd, m, so, up, a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, k, y0, i)

def code.rfl(~limits: Cfg.Limits, +x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(~limits, Cd.Code.rfl{a, c2}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.rfl{a, c2}, a, xs => gs => v => Cd.Step.rfl(v, Cd.State{c2, xs, gs}), e, fs, t, o, x, env, r, n, A.Code.right(~limits, Cd.Code.rfl{a, c2}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => k => rfl.of(~limits, Dr.Tab.look(t, Dr.Atom.sym(e, a)), a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, k, Dr.Atom.sym(e, a),
      T.look.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.rfl{a, c2}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s)))
