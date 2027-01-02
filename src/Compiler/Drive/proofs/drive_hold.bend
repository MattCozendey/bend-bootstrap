# Drive: a closure that the code builds stands for its name
# =========================================================
#
# The closure of a template is a function or a thunk of the block that got it. With no
# values it is a constant, else the code binds it.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_kit.bend as Tk
import ./run_spec.bend as W
import ./run_kit.bend as Kt
import ./val_kit.bend as Vk
import ./code_kit.bend as Ki
import ./name_op.bend as O
import ./name_pair.bend as Np
import ./name_hold.bend as Ho
import ./drive_does.bend as Do
import ./drive_long.bend as Lo

# The value
# ---------

# the function or the thunk of the block g, which has the template h, with the values vs
def Clo.val(h: Dr.Tpl, g: Nt.Fn, vs: Fl.Val) -> Fl.Val:
  match h:
    case Dr.Tpl{Fl.Way.fun{_}, _, _, _}:
      Fl.Val.fun{g, vs}
    case _:
      Fl.Val.exp{g, vs}

def exp.den(+h: Dr.Tpl, +g: Nt.Fn, +vs: Fl.Val, +xs: Cd.Val, +E: D.Env, +v: Cd.Val, own: W.Own(E, g, h), d: R.Is(D.Val.den(E, vs), xs), k: R.Is(D.Exp.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, vs, Some{xs}), v)) -> R.Is(D.Val.den(E, Fl.Val.exp{g, vs}), v):
  match own:
    case Tuple{o1, Tuple{o2, _}}:
      %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, g), Some{h}, o1) : R.Is(D.Exp.den(_, D.Env.defs(E), D.Fn.gets(E, g), vs, D.Val.den(E, vs)), v)
      %Equal.sym(D.Fit, D.Fn.gets(E, g), D.Fit.terms{}, o2) : R.Is(D.Exp.den(Some{h}, D.Env.defs(E), _, vs, D.Val.den(E, vs)), v)
      %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, vs), Some{xs}, d) : R.Is(D.Exp.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, vs, _), v)
      k

# it stands for what the template says
def clo.den(+h: Dr.Tpl, +g: Nt.Fn, +vs: Fl.Val, +xs: Cd.Val, +E: D.Env, +v: Cd.Val, own: W.Own(E, g, h), d: R.Is(D.Val.den(E, vs), xs), k: R.Is(R.Clo.den(h, D.Env.defs(E), vs, xs), v)) -> R.Is(D.Val.den(E, Clo.val(h, g, vs)), v):
  match h:
    case Dr.Tpl{Fl.Way.fun{+z}, +b, +t, +sl}:
      match own:
        case Tuple{o1, Tuple{o2, _}}:
          %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, g), Some{h}, o1) : R.Is(D.Fun.den(_, D.Env.defs(E), D.Fn.gets(E, g), vs, D.Val.den(E, vs)), v)
          %Equal.sym(D.Fit, D.Fn.gets(E, g), D.Fit.terms{}, o2) : R.Is(D.Fun.den(Some{h}, D.Env.defs(E), _, vs, D.Val.den(E, vs)), v)
          %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, vs), Some{xs}, d) : R.Is(D.Fun.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, vs, _), v)
          k
    case Dr.Tpl{Fl.Way.exp{}, +b, +t, +sl}:
      exp.den(h, g, vs, xs, E, v, own, d, k)
    case Dr.Tpl{Fl.Way.run{}, +b, +t, +sl}:
      exp.den(h, g, vs, xs, E, v, own, d, k)
    case Dr.Tpl{Fl.Way.frame{}, +b, +t, +sl}:
      exp.den(h, g, vs, xs, E, v, own, d, k)

# The name
# --------

def Clo(-v: Cd.Val) -> Data:
  R.P2(R.True(Ks.Val.is_clean(v)), {R.K.is_pair(v) == False{} : Bool})

# the node of a closure stands for one
def node.clo(nd: Dr.Node, +kd: List<&2, Cd.Def>, +r: D.Rho(), -v: Cd.Val, c: R.True(R.Node.is_closure(nd)), d: R.Is(D.Node.den(kd, r, nd), v)) -> Clo(v):
  match nd:
    case Dr.Node.fun{+z, +f, +vs}:
      Vk.map.use(D.Syms.den(kd, r, vs), xs => Cd.Val.fun{z, f, xs}, y => Clo(y), v, d, xs => a => ({==}, {==}))
    case Dr.Node.pap{+k, +z, +l}:
      Vk.map.use(D.Sym.den(kd, r, l), xs => Cd.Val.pap{k, z, xs}, y => Clo(y), v, d, xs => a => ({==}, {==}))
    case Dr.Node.exp{+f, +vs}:
      Vk.map.use(D.Syms.den(kd, r, vs), xs => Cd.Val.exp{f, xs}, y => Clo(y), v, d, xs => a => ({==}, {==}))
    case Dr.Node.any{}:
      Tk.ff(Clo(v), c)
    case Dr.Node.tup{_, _, _}:
      Tk.ff(Clo(v), c)
    case Dr.Node.row{_}:
      Tk.ff(Clo(v), c)
    case Dr.Node.ctor{_, _}:
      Tk.ff(Clo(v), c)
    case Dr.Node.norm{_}:
      Tk.ff(Clo(v), c)
    case Dr.Node.view{_, _}:
      Tk.ff(Clo(v), c)
    case Dr.Node.two{_, _, _}:
      Tk.ff(Clo(v), c)
    case Dr.Node.part{_, _, _}:
      Tk.ff(Clo(v), c)
    case Dr.Node.rest{_, _}:
      Tk.ff(Clo(v), c)
    case Dr.Node.tail{_, _, _}:
      Tk.ff(Clo(v), c)
    case Dr.Node.open{_}:
      Tk.ff(Clo(v), c)
    case Dr.Node.prim{_, _, _}:
      Tk.ff(Clo(v), c)
    case Dr.Node.pick{_, _, _, _, _}:
      Tk.ff(Clo(v), c)

# what else an entry says of it
def Says(-nd: Dr.Node, -E: D.Env, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, -w: Fl.Val, -a: Fl.Atom, -env2: Fl.Val) -> Data:
  R.P3(R.Known(nd, E, env, r, v), O.Picks(nd, w), R.Picked(Some{a}, nd, env2))

def node.says(nd: Dr.Node, -E: D.Env, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, -w: Fl.Val, -a: Fl.Atom, -env2: Fl.Val, c: R.True(R.Node.is_closure(nd)), d: R.Is(D.Node.den(D.Env.defs(E), r, nd), v)) -> Says(nd, E, env, r, v, w, a, env2):
  match nd:
    case Dr.Node.fun{_, _, _}:
      (d, (Unit{}, Unit{}))
    case Dr.Node.pap{_, _, _}:
      (d, (Unit{}, Unit{}))
    case Dr.Node.exp{_, _}:
      (d, (Unit{}, Unit{}))
    case Dr.Node.any{}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.tup{_, _, _}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.row{_}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.ctor{_, _}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.norm{_}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.view{_, _}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.two{_, _, _}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.part{_, _, _}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.rest{_, _}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.tail{_, _, _}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.open{_}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.prim{_, _, _}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)
    case Dr.Node.pick{_, _, _, _, _}:
      Tk.ff(Says(nd, E, env, r, v, w, a, env2), c)

# e: the entry of the name so far. Its sort is not that of a number
def Sorts(-e: Dr.Ent, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env2: Fl.Val, -v: Cd.Val, -w: Fl.Val) -> Data:
  R.P2(R.Sorted(Dr.Ent.sort(e), at, x, i, env2, v), O.Stores(Dr.Ent.sort(e), v, w))

def ent.sorts(e: Dr.Ent, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, -env2: Fl.Val, -r: D.Rho(), -v: Cd.Val, -w: Fl.Val, p: {R.K.is_pair(v) == False{} : Bool}, h: R.EntOk(e, x, i, env, r, v)) -> Sorts(e, at, x, i, env2, v, w):
  match e:
    case Dr.Ent{+a, +nd, +so, +up}:
      match so h:
        case Dr.Sort.num{+t} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+z, Tuple{q, _}}, _}}}}:
          Ho.pair.no(Sorts(e, at, x, i, env2, v, w), z, v, p, q, Np.num.ctor(z))
        case Dr.Sort.data{} Tuple{_, Tuple{_, Tuple{_, Tuple{s, _}}}}:
          (s, Unit{})
        case Dr.Sort.any{} _:
          (Unit{}, Unit{})
        case Dr.Sort.free{} _:
          (Unit{}, Unit{})

# next: the run goes on with the state after the closure
def held.of(+as: List<&2, Fl.Atom>, +h: Dr.Tpl, +g: Nt.Fn, +i: Nat, +nd: Dr.Node, +s: Dr.St, +w: Dr.World, next: Dr.St -> Dr.World -> Dr.Driven, +cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  own: W.Own(R.Cx.env(x), g, h), k: R.Hold.is(h, as, i, nd, s, x, env), m: T.Longer(env0, env),
  j: @+s2: Dr.St -> @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+r: R.Right(s2, x, env2) -> Do.Does(next(s2, w), cx, x, q, p, env2, fs)) ->
  Do.Does(Dr.Held.then(Dr.Held.of(as, h, g, i, nd, s, w), b => s2 => w2 => Dr.Driven.held(b, next(s2, w2))), cx, x, q, p, env, fs):
  match as:
    case Nil{}:
      j(Dr.St.done(s, Dr.Tab.put(Dr.St.tab(s), i, Fl.Atom.imm{Dr.Hold.val(h, g)}, nd)))(env)(m)({\{Tuple: +r2 => \{Tuple: +n => \{Tuple: +vs => \{Tuple: +xs => \{Tuple: +v => \{Tuple: +ok => \{Tuple: \{Tuple: +e => d => \{Tuple: cl => \{Tuple: +hi => cn => Ki.p2.use(R.True(R.Node.is_closure(nd)), R.Is(D.Node.den(R.Cx.defs(x), r2, nd), v), R.Right(Dr.St.done(s, Dr.Tab.put(Dr.St.tab(s), i, Fl.Atom.imm{Dr.Hold.val(h, g)}, nd)), x, env), cn, +c => +dn => (+t = {Dr.St.tab(s) : Dr.Tab}; +ht = {O.tab.of(s, x, env, r2, n, ok) : R.TabOk(t, x, env, r2)}; +old = {Dr.Tab.at(t, i) : Dr.Ent}; +u = {Dr.Hold.val(h, g) : Fl.Val}; +dw = {(%{\{Dr.Tpl: \{Fl.Way.fun: _ => _ => _ => _ => {==}; \{Fl.Way.exp: _ => _ => _ => {==}; \{Fl.Way.run: _ => _ => _ => {==}; \{Fl.Way.frame: _ => _ => _ => {==}; \{}}}}}; \{}} : @h2: Dr.Tpl -> {Clo.val(h2, g, Fl.Val.nil{}) == Dr.Hold.val(h2, g) : Fl.Val}}(h) : R.Is(D.Val.den(R.Cx.env(x), _), v); clo.den(h, g, Fl.Val.nil{}, xs, R.Cx.env(x), v, own, (%Equal.sym(Fl.Val, Fl.Val.nil{}, vs, Ki.some.inj(Fl.Val, Fl.Val.nil{}, vs, e)) : R.Is(D.Val.den(R.Cx.env(x), _), xs); d), (%Equal.sym(Fl.Val, Fl.Val.nil{}, vs, Ki.some.inj(Fl.Val, Fl.Val.nil{}, vs, e)) : R.Is(R.Clo.den(h, R.Cx.defs(x), _, xs), v); cl))) : R.Is(D.Val.den(R.Cx.env(x), u), v)}; (r2, (n, O.done.ok(s, x, env, r2, n, ok, Dr.Tab.set(t, i, Dr.Ent{Some{Fl.Atom.imm{u}}, nd, Dr.Ent.sort(old), None{}}), env, r2, Np.grown.refl(r2), T.tab.set(t, x, env, r2, ht, i, Dr.Ent{Some{Fl.Atom.imm{u}}, nd, Dr.Ent.sort(old), None{}}, v, hi, (+a2 = {node.clo(nd, R.Cx.defs(x), r2, v, c, dn) : Clo(v)}; +b2 = {node.says(nd, R.Cx.env(x), env, r2, v, u, Fl.Atom.imm{u}, env, c, dn) : Says(nd, R.Cx.env(x), env, r2, v, u, Fl.Atom.imm{u}, env)}; +s22 = {ent.sorts(old, Some{Fl.Atom.imm{u}}, x, i, env, env, r2, v, u, Tk.snd(R.True(Ks.Val.is_clean(v)), {R.K.is_pair(v) == False{} : Bool}, a2), T.tab.at(t, x, env, r2, ht, i, v, hi)) : Sorts(old, Some{Fl.Atom.imm{u}}, x, i, env, v, u)}; (Tk.fst(R.True(Ks.Val.is_clean(v)), {R.K.is_pair(v) == False{} : Bool}, a2), ((%Equal.sym(Bool, R.Node.is_closure(nd), True{}, c) : R.Imm.is(_, R.Cx.env(x), u, v); dw), (Tk.fst(R.Known(nd, R.Cx.env(x), env, r2, v), R.P2(O.Picks(nd, u), R.Picked(Some{Fl.Atom.imm{u}}, nd, env)), b2), (Tk.fst(R.Sorted(Dr.Ent.sort(old), Some{Fl.Atom.imm{u}}, x, i, env, v), O.Stores(Dr.Ent.sort(old), v, u), s22), (Unit{}, Tk.snd(O.Picks(nd, u), R.Picked(Some{Fl.Atom.imm{u}}, nd, env), Tk.snd(R.Known(nd, R.Cx.env(x), env, r2, v), R.P2(O.Picks(nd, u), R.Picked(Some{Fl.Atom.imm{u}}, nd, env)), b2)))))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @k2: R.Hold.is(h, Nil{}, i, nd, s, x, env) -> R.Right(Dr.St.done(s, Dr.Tab.put(Dr.St.tab(s), i, Fl.Atom.imm{Dr.Hold.val(h, g)}, nd)), x, env)}(k))
    case Con{+a, +rest}:
      {\{Tuple: +u5 => \{Tuple: +e3 => +r4 => Do.bind.next(Dr.Bind.op{Dr.Hold.op(h, g, as)}, next(Dr.St.held(s, i, nd), w), cx, x, q, p, env, Fl.Val.snoc(env, u5), fs, O.op.ran(Dr.Hold.op(h, g, as), env, u5, {\{Dr.Tpl: \{Fl.Way.fun: _ => _ => _ => _ => {==}; \{Fl.Way.exp: _ => _ => _ => {==}; \{Fl.Way.run: _ => _ => _ => {==}; \{Fl.Way.frame: _ => _ => _ => {==}; \{}}}}}; \{}} : @h23: Dr.Tpl -> R.True(Fl.Op.is_fine(Dr.Hold.op(h23, g, as), env))}(h), e3), (%{\{Dr.Tpl: \{Fl.Way.fun: _ => _ => _ => _ => {==}; \{Fl.Way.exp: _ => _ => _ => {==}; \{Fl.Way.run: _ => _ => _ => {==}; \{Fl.Way.frame: _ => _ => _ => {==}; \{}}}}}; \{}} : @h3: Dr.Tpl -> {0n == Fs.State.words(Fl.State{Dr.Bind.code(Dr.Bind.op{Dr.Hold.op(h3, g, as)}, Fl.Code.stuck{}), env, Nil{}}) : Nat}}(h) : R.Ever(x, _); Kt.ever.zero(x)), j(Dr.St.held(s, i, nd))(Fl.Val.snoc(env, u5))(Lo.longer.snoc(env0, env, u5, m))(r4)); \{}}; \{}} : @k4: Sigma<&2, &2, Fl.Val, u6 => R.P2({Fl.Op.run(Dr.Hold.op(h, g, as), env) == Some{u6} : Maybe<&2, Fl.Val>}, R.Right(Dr.St.held(s, i, nd), x, Fl.Val.snoc(env, u6)))> -> Do.Does(Dr.Driven.bind(Dr.Bind.op{Dr.Hold.op(h, g, as)}, next(Dr.St.held(s, i, nd), w)), cx, x, q, p, env, fs)}({\{Tuple: +r3 => \{Tuple: +n2 => \{Tuple: +vs2 => \{Tuple: +xs2 => \{Tuple: +v2 => \{Tuple: +ok2 => \{Tuple: \{Tuple: e2 => d2 => \{Tuple: cl2 => \{Tuple: +hi2 => cn2 => Ki.p2.use(R.True(R.Node.is_closure(nd)), R.Is(D.Node.den(R.Cx.defs(x), r3, nd), v2), Sigma<&2, &2, Fl.Val, u3 => R.P2({Fl.Op.run(Dr.Hold.op(h, g, as), env) == Some{u3} : Maybe<&2, Fl.Val>}, R.Right(Dr.St.held(s, i, nd), x, Fl.Val.snoc(env, u3)))>, cn2, +c2 => +dn2 => (Clo.val(h, g, vs2), ({\{Dr.Tpl: \{Fl.Way.fun: _ => _ => _ => _ => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs2}, e2) : {Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.fun{g, ws}, _) == Some{Fl.Val.fun{g, vs2}} : Maybe<&2, Fl.Val>}; {==}); \{Fl.Way.exp: _ => _ => _ => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs2}, e2) : {Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.exp{g, ws}, _) == Some{Fl.Val.exp{g, vs2}} : Maybe<&2, Fl.Val>}; {==}); \{Fl.Way.run: _ => _ => _ => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs2}, e2) : {Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.exp{g, ws}, _) == Some{Fl.Val.exp{g, vs2}} : Maybe<&2, Fl.Val>}; {==}); \{Fl.Way.frame: _ => _ => _ => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs2}, e2) : {Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.exp{g, ws}, _) == Some{Fl.Val.exp{g, vs2}} : Maybe<&2, Fl.Val>}; {==}); \{}}}}}; \{}} : @h22: Dr.Tpl -> {Fl.Op.run(Dr.Hold.op(h22, g, as), env) == Some{Clo.val(h22, g, vs2)} : Maybe<&2, Fl.Val>}}(h), (+t2 = {Dr.St.tab(s) : Dr.Tab}; +ht2 = {O.tab.of(s, x, env, r3, n2, ok2) : R.TabOk(t2, x, env, r3)}; +old2 = {Dr.Tab.at(t2, i) : Dr.Ent}; +u2 = {Clo.val(h, g, vs2) : Fl.Val}; (r3, (n2, O.done.ok(s, x, env, r3, n2, ok2, Dr.Tab.bind(Dr.Tab.set(t2, i, Dr.Ent{Some{Fl.Atom.loc{Dr.Tab.vals(t2)}}, nd, Dr.Ent.sort(old2), None{}})), Fl.Val.snoc(env, u2), r3, Np.grown.refl(r3), O.put.ok(t2, x, env, r3, ht2, i, u2, nd, Dr.Ent.sort(old2), v2, hi2, (+a3 = {node.clo(nd, R.Cx.defs(x), r3, v2, c2, dn2) : Clo(v2)}; +b3 = {node.says(nd, R.Cx.env(x), env, r3, v2, u2, Fl.Atom.imm{u2}, env, c2, dn2) : Says(nd, R.Cx.env(x), env, r3, v2, u2, Fl.Atom.imm{u2}, env)}; +s23 = {ent.sorts(old2, None{}, x, i, env, env, r3, v2, u2, Tk.snd(R.True(Ks.Val.is_clean(v2)), {R.K.is_pair(v2) == False{} : Bool}, a3), T.tab.at(t2, x, env, r3, ht2, i, v2, hi2)) : Sorts(old2, None{}, x, i, env, v2, u2)}; O.entry.new(nd, Dr.Ent.sort(old2), x, i, env, r3, v2, u2, Tk.fst(R.True(Ks.Val.is_clean(v2)), {R.K.is_pair(v2) == False{} : Bool}, a3), clo.den(h, g, vs2, xs2, R.Cx.env(x), v2, own, d2, cl2), Tk.fst(R.Known(nd, R.Cx.env(x), env, r3, v2), R.P2(O.Picks(nd, u2), R.Picked(Some{Fl.Atom.imm{u2}}, nd, env)), b3), Tk.fst(R.Sorted(Dr.Ent.sort(old2), None{}, x, i, env, v2), O.Stores(Dr.Ent.sort(old2), v2, u2), s23), Tk.snd(R.Sorted(Dr.Ent.sort(old2), None{}, x, i, env, v2), O.Stores(Dr.Ent.sort(old2), v2, u2), s23), Tk.fst(O.Picks(nd, u2), R.Picked(Some{Fl.Atom.imm{u2}}, nd, env), Tk.snd(R.Known(nd, R.Cx.env(x), env, r3, v2), R.P2(O.Picks(nd, u2), R.Picked(Some{Fl.Atom.imm{u2}}, nd, env)), b3)))))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @k3: R.Hold.is(h, as, i, nd, s, x, env) -> Sigma<&2, &2, Fl.Val, u4 => R.P2({Fl.Op.run(Dr.Hold.op(h, g, as), env) == Some{u4} : Maybe<&2, Fl.Val>}, R.Right(Dr.St.held(s, i, nd), x, Fl.Val.snoc(env, u4)))>}(k))
