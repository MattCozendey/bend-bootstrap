# Drive, codes: rfl
# =================

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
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
    case Cd.Val.rfl{}:
      True{}
    case _:
      False{}

def Val.is_rfl(u: Fl.Val) -> Bool:
  match u:
    case Fl.Val.rfl{}:
      True{}
    case _:
      False{}

def rfl.stuck(v: Cd.Val, -s: Cd.State, h: {is_rfl(v) == False{} : Bool}) -> {Cd.Step.rfl(v, s) == Cd.Step.stuck{} : Cd.Step}:
  match v:
    case Cd.Val.rfl{}:
      K.ft({Cd.Step.rfl(Cd.Val.rfl{}, s) == Cd.Step.stuck{} : Cd.Step}, h)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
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

def nat.rfl(n: Nat) -> {is_rfl(D.K.nat(n)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def word.rfl(n: Nat, w: Word(n)) -> {is_rfl(D.K.word(n, w)) == False{} : Bool}:
  match n w:
    case 0n _:
      {==}
    case 1n+_ WCon{_, _}:
      {==}

def num.rfl(z: Nt.Number) -> {is_rfl(D.K.num(z)) == False{} : Bool}:
  match z:
    case Nt.Number.nat{n}:
      nat.rfl(n)
    case Nt.Number.u32{U32{_}}:
      {==}
    case Nt.Number.word{n, w}:
      word.rfl(n, w)

def row.rfl(xs: Cd.Val) -> {is_rfl(D.K.row(xs)) == False{} : Bool}:
  match xs:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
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

# only Rfl stands for Rfl
def den.rfl(u: Fl.Val, +E: D.Env, -v: Cd.Val, d: V.Is(E, u, v)) -> {is_rfl(v) == Val.is_rfl(u) : Bool}:
  match u:
    case Fl.Val.lab{+k}:
      Sy.is.use(Cd.Val.lab{k}, z => {is_rfl(z) == False{} : Bool}, v, d, {==})
    case Fl.Val.rfl{}:
      Sy.is.use(Cd.Val.rfl{}, z => {is_rfl(z) == True{} : Bool}, v, d, {==})
    case Fl.Val.opq{}:
      Sy.is.use(Cd.Val.opq{}, z => {is_rfl(z) == False{} : Bool}, v, d, {==})
    case Fl.Val.tup{+q, +a, +b}:
      Vk.pair.use(q, D.Val.den(E, a), D.Val.den(E, b), z => {is_rfl(z) == False{} : Bool}, v, d, y => z => i => j => t => {==})
    case Fl.Val.ctor{+k, +vs}:
      Vk.ctor.use(k, D.Val.den(E, vs), z => {is_rfl(z) == False{} : Bool}, v, d, ys => i => t => {==})
    case Fl.Val.nat{+n}:
      Sy.is.use(D.K.nat(n), z => {is_rfl(z) == False{} : Bool}, v, d, nat.rfl(n))
    case Fl.Val.u32{+w}:
      Sy.is.use(D.K.u32(w), z => {is_rfl(z) == False{} : Bool}, v, d, num.rfl(Nt.Number.u32{w}))
    case Fl.Val.word{+n, +w}:
      Sy.is.use(D.K.word(n, w), z => {is_rfl(z) == False{} : Bool}, v, d, word.rfl(n, w))
    case Fl.Val.odd{+k}:
      Sy.no.use({is_rfl(v) == False{} : Bool}, v, d)
    case Fl.Val.fun{+f, +vs}:
      Vd.fun.parts(E, f, vs, z => {is_rfl(z) == False{} : Bool}, v, d, ys => a => e => c => xs => z => {==}, ys => a => k => e => xs => z => {==})
    case Fl.Val.exp{+f, +vs}:
      Vd.exp.parts(E, f, vs, z => {is_rfl(z) == False{} : Bool}, v, d, ys => a => c => xs => z => {==})
    case Fl.Val.nil{}:
      Sy.is.use(Cd.Val.nil{}, z => {is_rfl(z) == False{} : Bool}, v, d, {==})
    case Fl.Val.con{+a, +b}:
      Sy.con.use(D.Val.den(E, a), D.Val.den(E, b), z => {is_rfl(z) == False{} : Bool}, v, d, y => z => i => j => {==})

# Names that are not Rfl
# ----------------------

def view.rfl(v: Cd.Val, -c: R.Ctor, h: {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}) -> {is_rfl(v) == False{} : Bool}:
  match v:
    case Cd.Val.rfl{}:
      Ki.none.some(R.Ctor, {True{} == False{} : Bool}, c, h)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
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

def ctor.rfl(v: Cd.Val, h: R.True(R.K.is_ctor(v))) -> {is_rfl(v) == False{} : Bool}:
  match v:
    case Cd.Val.rfl{}:
      Equal.sym(Bool, False{}, True{}, h)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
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

def fields.rfl(-n: Nat, v: Cd.Val, -xs: Cd.Val, h: R.Is(Cd.Val.fields(1n+n, v), xs)) -> {is_rfl(v) == False{} : Bool}:
  match v:
    case Cd.Val.rfl{}:
      Sy.no.use({True{} == False{} : Bool}, xs, h)
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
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

# what Flow's norm gives is the constructor that the value is
def norm.view(y: Fl.Val, -E: D.Env, -v: Cd.Val, h: R.Norm(y, E, v)) -> Sigma<&2, &2, R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}>:
  match y:
    case Fl.Val.odd{+j}:
      (+t, p) = h
      (e, _) = p
      (R.Ctor{j, t}, e)
    case Fl.Val.lab{k}:
      norm.any(Fl.Val.lab{k}, E, v, h)
    case Fl.Val.rfl{}:
      norm.any(Fl.Val.rfl{}, E, v, h)
    case Fl.Val.opq{}:
      norm.any(Fl.Val.opq{}, E, v, h)
    case Fl.Val.tup{q, a, b}:
      norm.any(Fl.Val.tup{q, a, b}, E, v, h)
    case Fl.Val.ctor{k, vs}:
      norm.any(Fl.Val.ctor{k, vs}, E, v, h)
    case Fl.Val.nat{n}:
      norm.any(Fl.Val.nat{n}, E, v, h)
    case Fl.Val.u32{w}:
      norm.any(Fl.Val.u32{w}, E, v, h)
    case Fl.Val.word{n, w}:
      norm.any(Fl.Val.word{n, w}, E, v, h)
    case Fl.Val.fun{f, vs}:
      norm.any(Fl.Val.fun{f, vs}, E, v, h)
    case Fl.Val.exp{f, vs}:
      norm.any(Fl.Val.exp{f, vs}, E, v, h)
    case Fl.Val.nil{}:
      norm.any(Fl.Val.nil{}, E, v, h)
    case Fl.Val.con{a, b}:
      norm.any(Fl.Val.con{a, b}, E, v, h)

# a node of a value that can be Rfl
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

def node.rfl(nd: Dr.Node, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +v: Cd.Val, c: {Node.is_loose(nd) == False{} : Bool}, h: R.Known(nd, R.Cx.env(x), env, r, v)) -> {is_rfl(v) == False{} : Bool}:
  match nd:
    case Dr.Node.any{}:
      K.ft({is_rfl(v) == False{} : Bool}, c)
    case Dr.Node.part{_, _, _}:
      K.ft({is_rfl(v) == False{} : Bool}, c)
    case Dr.Node.rest{_, _}:
      K.ft({is_rfl(v) == False{} : Bool}, c)
    case Dr.Node.tup{+q, +a, +b}:
      Vk.pair.use(q, D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), z => {is_rfl(z) == False{} : Bool}, v, h, y => z => i => j => t => {==})
    case Dr.Node.row{Con{+a, +as}}:
      Da.row.use(D.Syms.den(R.Cx.defs(x), r, Con{a, as}), z => {is_rfl(z) == False{} : Bool}, v, h, ys => i => row.rfl(ys))
    case Dr.Node.row{Nil{}}:
      Sy.no.use({is_rfl(v) == False{} : Bool}, v, h)
    case Dr.Node.ctor{+k, +as}:
      Vk.ctor.use(k, D.Syms.den(R.Cx.defs(x), r, as), z => {is_rfl(z) == False{} : Bool}, v, h, ys => i => t => {==})
    case Dr.Node.norm{Fl.Atom.loc{+j}}:
      Ki.sig.use(Fl.Val, y => R.P2({Fl.Atom.val(env, Fl.Atom.loc{j}) == Some{y} : Maybe<&2, Fl.Val>}, R.Norm(y, R.Cx.env(x), v)), {is_rfl(v) == False{} : Bool}, h,
        y => p => Ki.p2.use({Fl.Atom.val(env, Fl.Atom.loc{j}) == Some{y} : Maybe<&2, Fl.Val>}, R.Norm(y, R.Cx.env(x), v), {is_rfl(v) == False{} : Bool}, p,
          _ => q => Ki.sig.use(R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}, {is_rfl(v) == False{} : Bool}, norm.view(y, R.Cx.env(x), v, q), c => e => view.rfl(v, c, e))))
    case Dr.Node.norm{Fl.Atom.imm{_}}:
      Empty.absurd({is_rfl(v) == False{} : Bool}, h)
    case Dr.Node.view{+k, +as}:
      Ki.sig.use(Cd.Val, xs => R.P2(R.Is(D.Syms.den(R.Cx.defs(x), r, as), xs), R.View(v, k, List.length(&2, Dr.Sym, as), xs)), {is_rfl(v) == False{} : Bool}, h,
        xs => p => Ki.p2.use(R.Is(D.Syms.den(R.Cx.defs(x), r, as), xs), R.View(v, k, List.length(&2, Dr.Sym, as), xs), {is_rfl(v) == False{} : Bool}, p,
          _ => q => Ki.sig.use(R.Ctor, c => {R.K.view(v) == Some{c} : Maybe<&2, R.Ctor>}, {is_rfl(v) == False{} : Bool}, view.of(v, k, List.length(&2, Dr.Sym, as), xs, q), c => e => view.rfl(v, c, e))))
    case Dr.Node.two{+l, +a, +b}:
      (+q, p) = h
      (+y, p2) = p
      (+z, p3) = p2
      (e, _) = p3
      %Equal.sym(Cd.Val, v, Cd.Val.tup{q, y, z}, e) : {is_rfl(_) == False{} : Bool}
      {==}
    case Dr.Node.fun{+d, +f, +vs}:
      Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, z => {is_rfl(z) == False{} : Bool}, v, h, ys => p => {==})
    case Dr.Node.pap{+j, +d, +p}:
      Vk.map.use(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{j, d, z}, z => {is_rfl(z) == False{} : Bool}, v, h, ys => p => {==})
    case Dr.Node.exp{+f, +vs}:
      Vk.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, z => {is_rfl(z) == False{} : Bool}, v, h, ys => p => {==})
    case Dr.Node.tail{+s, +n, Con{+a, +as}}:
      (_, q) = h
      (+xs, q2) = q
      (_, f) = q2
      fields.rfl(List.length(&2, Dr.Sym, as), v, xs, f)
    case Dr.Node.tail{+s, +n, Nil{}}:
      Empty.absurd({is_rfl(v) == False{} : Bool}, h)
    case Dr.Node.open{_}:
      Empty.absurd({is_rfl(v) == False{} : Bool}, h)
    case Dr.Node.prim{+p, +a, +b}:
      (m1, q) = h
      (m2, q2) = q
      (+z, q3) = q2
      (_, q4) = q3
      (_, q5) = q4
      (_, e) = q5
      %Equal.sym(Cd.Val, v, D.K.num(z), e) : {is_rfl(_) == False{} : Bool}
      num.rfl(z)
    case Dr.Node.pick{+o, +a, +b, +s, +t}:
      (m1, q) = h
      (m2, q2) = q
      (m3, q3) = q2
      (_, q4) = q3
      (_, q5) = q4
      (_, q6) = q5
      (_, q7) = q6
      (e, _) = q7
      ctor.rfl(v, e)

# The instruction
# ---------------

def off(+x: R.Cx, +m: Nat, +v: Cd.Val, -s: Cd.State, k: {R.Cx.at(x, m) == Cd.Step.rfl(v, s) : Cd.Step}, h: {is_rfl(v) == False{} : Bool}) -> R.Stuck(x):
  (m, Equal.trans(Cd.Step, R.Cx.at(x, m), Cd.Step.rfl(v, s), Cd.Step.stuck{}, k, rfl.stuck(v, s, h)))

def off.act(+x: R.Cx, +env: Fl.Val, +m: Nat, +v: Cd.Val, -s: Cd.State, k: {R.Cx.at(x, m) == Cd.Step.rfl(v, s) : Cd.Step}, h: {is_rfl(v) == False{} : Bool}) -> R.Act.is(Dr.Act.stuck(), x, env):
  (R.Cx.frames(x), ({==}, off(x, m, v, s, k, h)))

# the program looks at the name i, whose entry is e0 and whose value is u there
def rfl.if(u: Fl.Val, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(v, Cd.State{c2, xs, gs}) : Cd.Step},
  +i: Nat, +e0: Dr.Ent, +m: R.Is(D.Rho.at(r, i), v), +en: R.EntOk(e0, x, i, env, r, v), +d: V.Is(R.Cx.env(x), u, v)) ->
  R.Ran.is(R.Ran.step(Fl.Step.rfl(u, Fl.State{Fl.Code.stuck{}, env, Nil{}})), x, Dr.St.go(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e, Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.rfl{})))):
  match u:
    case Fl.Val.rfl{}:
      St.go.next(Cd.Code.rfl{a, c2}, e, fs, t, o, x, env, r, n, h, c2, e, Dr.Tab.set(t, i, Dr.Ent.known(e0, Fl.Val.rfl{})), env, r, St.grown.refl(r),
        T.tab.set(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.rfl{a, c2}, e}, fs, t, o, x, env, r, n, h), i, Dr.Ent.known(e0, Fl.Val.rfl{}), v, m,
          En.known.ok(e0, Fl.Val.rfl{}, x, i, env, r, v, en, d, Sy.is.use(Cd.Val.rfl{}, z => R.True(Cd.Val.is_data(z)), v, d, {==}))),
        gs, p, xs, b, Sy.is.use(Cd.Val.rfl{}, z => @k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(z, Cd.State{c2, xs, gs}) : Cd.Step} -> {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, xs, gs}} : Cd.Step}, v, d, k => k)(k))
    case Fl.Val.lab{+j}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.lab{j}, R.Cx.env(x), v, d))
    case Fl.Val.opq{}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.opq{}, R.Cx.env(x), v, d))
    case Fl.Val.tup{+q, +y, +z}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.tup{q, y, z}, R.Cx.env(x), v, d))
    case Fl.Val.ctor{+j, +vs}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.ctor{j, vs}, R.Cx.env(x), v, d))
    case Fl.Val.nat{+j}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.nat{j}, R.Cx.env(x), v, d))
    case Fl.Val.u32{+w}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.u32{w}, R.Cx.env(x), v, d))
    case Fl.Val.word{+j, +w}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.word{j, w}, R.Cx.env(x), v, d))
    case Fl.Val.odd{+j}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.odd{j}, R.Cx.env(x), v, d))
    case Fl.Val.fun{+f, +vs}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.fun{f, vs}, R.Cx.env(x), v, d))
    case Fl.Val.exp{+f, +vs}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.exp{f, vs}, R.Cx.env(x), v, d))
    case Fl.Val.nil{}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.nil{}, R.Cx.env(x), v, d))
    case Fl.Val.con{+y, +z}:
      off(x, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.con{y, z}, R.Cx.env(x), v, d))

def rfl.name(+at: Fl.Atom, +so: Dr.Sort, +up: Maybe<&2, Nat>, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(v, Cd.State{c2, xs, gs}) : Cd.Step},
  +i: Nat, +m: R.Is(D.Rho.at(r, i), v), +en: R.EntOk(Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, x, i, env, r, v)) ->
  R.Act.is(Dr.St.rfl(Dr.Look.nam{i, Dr.Ent{Some{at}, Dr.Node.any{}, so, up}}, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), x, env):
  Ac.emit.ok(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), z => Dr.Act.bind{Dr.Bind.rfl{at}, Dr.St.go(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, Fl.Val.rfl{})))}, x, env, (r, (n, h)),
    Lo.place.use(Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, at, x, i, env, r, v, R.Act.is(Dr.Act.bind{Dr.Bind.rfl{at}, Dr.St.go(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, Fl.Val.rfl{})))}, x, env), en, {==},
      u => p1 => d => tt => ((%Lo.ran.rfl(at, env, u, p1, tt) : R.Ran.is(_, x, Dr.St.go(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e, Dr.Tab.set(t, i, Dr.Ent.known(Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, Fl.Val.rfl{}))));
        rfl.if(u, a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, k, i, Dr.Ent{Some{at}, Dr.Node.any{}, so, up}, m, en, d)), Ru.ever.none(x))))

def rfl.of(l: Dr.Look, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n),
  +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +p: St.Below(fs, x, r, gs), +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +v: Cd.Val, +k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(v, Cd.State{c2, xs, gs}) : Cd.Step},
  +y0: Dr.Sym, i: T.Look.is(l, y0, x, env, r, v)) -> R.Act.is(Dr.St.rfl(l, Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), c2, e), x, env):
  match l:
    case Dr.Look.imm{Fl.Val.rfl{}}:
      St.go.same(Cd.Code.rfl{a, c2}, e, fs, t, o, x, env, r, n, h, c2, e, gs, p, xs, b,
        Sy.is.use(Cd.Val.rfl{}, z => @k: {R.Cx.at(x, 1n+n) == Cd.Step.rfl(z, Cd.State{c2, xs, gs}) : Cd.Step} -> {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, xs, gs}} : Cd.Step}, v, i, k => k)(k))
    case Dr.Look.imm{Fl.Val.lab{+j}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.lab{j}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.lab{j}, v, i)))
    case Dr.Look.imm{Fl.Val.opq{}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.opq{}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.opq{}, v, i)))
    case Dr.Look.imm{Fl.Val.tup{+q, +y, +z}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.tup{q, y, z}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.tup{q, y, z}, v, i)))
    case Dr.Look.imm{Fl.Val.ctor{+j, +vs}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.ctor{j, vs}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.ctor{j, vs}, v, i)))
    case Dr.Look.imm{Fl.Val.nat{+j}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.nat{j}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.nat{j}, v, i)))
    case Dr.Look.imm{Fl.Val.u32{+w}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.u32{w}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.u32{w}, v, i)))
    case Dr.Look.imm{Fl.Val.word{+j, +w}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.word{j, w}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.word{j, w}, v, i)))
    case Dr.Look.imm{Fl.Val.odd{+j}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.odd{j}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.odd{j}, v, i)))
    case Dr.Look.imm{Fl.Val.fun{+f, +vs}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.fun{f, vs}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.fun{f, vs}, v, i)))
    case Dr.Look.imm{Fl.Val.exp{+f, +vs}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.exp{f, vs}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.exp{f, vs}, v, i)))
    case Dr.Look.imm{Fl.Val.nil{}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.nil{}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.nil{}, v, i)))
    case Dr.Look.imm{Fl.Val.con{+y, +z}}:
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, den.rfl(Fl.Val.con{y, z}, R.Cx.env(x), v, V.val.imm(R.Cx.env(x), Fl.Val.con{y, z}, v, i)))
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{+j, Dr.Ent{Some{+at}, Dr.Node.any{}, +so, +up}}:
      (_, q) = i
      (m, en) = q
      rfl.name(at, so, up, a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, k, j, m, en)
    case Dr.Look.nam{+j, Dr.Ent{None{}, Dr.Node.any{}, +so, +up}}:
      (_, q) = i
      (_, en) = q
      (_, en2) = en
      (no, _) = en2
      Empty.absurd(R.Act.is(Dr.Act.stuck(), x, env), no)
    case Dr.Look.nam{+j, Dr.Ent{Some{+at}, Dr.Node.part{+y, +f, +j2}, +so, +up}}:
      (_, q) = i
      (m, _) = q
      Ac.task.act(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n, h, j, (v, m))
    case Dr.Look.nam{+j, Dr.Ent{Some{+at}, Dr.Node.rest{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.tup{+q, +y, +z}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.tup{q, y, z}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.row{+as}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.row{as}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.ctor{+j, +as}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.ctor{j, as}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.norm{+y}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.norm{y}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.view{+j, +as}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.view{j, as}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.two{+l, +y, +z}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.two{l, y, z}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.fun{+d, +f, +vs}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.fun{d, f, vs}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.pap{+j, +d, +y}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.pap{j, d, y}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.exp{+f, +vs}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.exp{f, vs}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.tail{+y, +j, +as}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.tail{y, j, as}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.open{+j}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.open{j}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.prim{+q, +y, +z}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.prim{q, y, z}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{Some{_}, Dr.Node.pick{+q, +y, +z, +y2, +z2}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.pick{q, y, z, y2, z2}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+j, Dr.Ent{None{}, Dr.Node.part{+y, +f, +j2}, +so, +up}}:
      (_, q) = i
      (m, _) = q
      Ac.task.act(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n, h, j, (v, m))
    case Dr.Look.nam{+j, Dr.Ent{None{}, Dr.Node.rest{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.tup{+q, +y, +z}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.tup{q, y, z}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.row{+as}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.row{as}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.ctor{+j, +as}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.ctor{j, as}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.norm{+y}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.norm{y}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.view{+j, +as}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.view{j, as}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.two{+l, +y, +z}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.two{l, y, z}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.fun{+d, +f, +vs}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.fun{d, f, vs}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.pap{+j, +d, +y}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.pap{j, d, y}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.exp{+f, +vs}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.exp{f, vs}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.tail{+y, +j, +as}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.tail{y, j, as}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.open{+j}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.open{j}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.prim{+q, +y, +z}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.prim{q, y, z}, x, env, r, v, {==}, kn))
    case Dr.Look.nam{+i0, Dr.Ent{None{}, Dr.Node.pick{+q, +y, +z, +y2, +z2}, +so, +up}}:
      (_, w) = i
      (_, en) = w
      (_, en2) = en
      (_, en3) = en2
      (kn, _) = en3
      off.act(x, env, 1n+n, v, Cd.State{c2, xs, gs}, k, node.rfl(Dr.Node.pick{q, y, z, y2, z2}, x, env, r, v, {==}, kn))

def code.rfl(+x: R.Cx, +cx: Dr.Ctx, +a: Cd.Atom, +c2: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +env: Fl.Val, +r: D.Rho(), +n: Nat,
  +h: R.StOk(Se.at(Cd.Code.rfl{a, c2}, e, fs, t, o), x, env, r, n), hn: A.Sane(x, n)) -> A.Code.right(Cd.Code.rfl{a, c2}, e, fs, t, o, cx, x, env):
  Se.one.use(Cd.Code.rfl{a, c2}, a, xs => gs => v => Cd.Step.rfl(v, Cd.State{c2, xs, gs}), e, fs, t, o, x, env, r, n, A.Code.right(Cd.Code.rfl{a, c2}, e, fs, t, o, cx, x, env), h, Se.fine.next(x, n, hn), xs => gs => {==},
    xs => gs => v => p => b => k0 => d => s => k => rfl.of(Dr.Tab.look(t, Dr.Atom.sym(e, a)), a, c2, e, fs, t, o, x, env, r, n, h, xs, gs, p, b, v, k, Dr.Atom.sym(e, a),
      T.look.ok(t, x, env, r, St.tab.of(Dr.Run.code{Cd.Code.rfl{a, c2}, e}, fs, t, o, x, env, r, n, h), Dr.Atom.sym(e, a), v, s)))
