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
import ./run.bend as N
import ./run_spec.bend as W
import ./run_kit.bend as Kt
import ./val_kit.bend as Vk
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_fits.bend as F
import ./world_run.bend as Ru
import ./name_op.bend as O
import ./name_pair.bend as Np
import ./name_hold.bend as Ho
import ./drive_ops.bend as Op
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

def op.run(h: Dr.Tpl, +g: Nt.Fn, +as: List<&2, Fl.Atom>, +env: Fl.Val, +vs: Fl.Val, e: {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}) -> {Fl.Op.run(Dr.Hold.op(h, g, as), env) == Some{Clo.val(h, g, vs)} : Maybe<&2, Fl.Val>}:
  match h:
    case Dr.Tpl{Fl.Way.fun{_}, _, _, _}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, e) : {Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.fun{g, ws}, _) == Some{Fl.Val.fun{g, vs}} : Maybe<&2, Fl.Val>}
      {==}
    case Dr.Tpl{Fl.Way.exp{}, _, _, _}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, e) : {Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.exp{g, ws}, _) == Some{Fl.Val.exp{g, vs}} : Maybe<&2, Fl.Val>}
      {==}
    case Dr.Tpl{Fl.Way.run{}, _, _, _}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, e) : {Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.exp{g, ws}, _) == Some{Fl.Val.exp{g, vs}} : Maybe<&2, Fl.Val>}
      {==}
    case Dr.Tpl{Fl.Way.frame{}, _, _, _}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, e) : {Maybe.map(&2, Fl.Val, Fl.Val, ws => Fl.Val.exp{g, ws}, _) == Some{Fl.Val.exp{g, vs}} : Maybe<&2, Fl.Val>}
      {==}

def op.fine(h: Dr.Tpl, -g: Nt.Fn, -as: List<&2, Fl.Atom>, -env: Fl.Val) -> R.True(Fl.Op.is_fine(Dr.Hold.op(h, g, as), env)):
  match h:
    case Dr.Tpl{Fl.Way.fun{_}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.exp{}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.run{}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.frame{}, _, _, _}:
      {==}

def op.words(h: Dr.Tpl, -g: Nt.Fn, -as: List<&2, Fl.Atom>, -env: Fl.Val) -> {0n == Fs.State.words(Fl.State{Dr.Bind.code(Dr.Bind.op{Dr.Hold.op(h, g, as)}, Fl.Code.stuck{}), env, Nil{}}) : Nat}:
  match h:
    case Dr.Tpl{Fl.Way.fun{_}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.exp{}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.run{}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.frame{}, _, _, _}:
      {==}

def nil.val(h: Dr.Tpl, -g: Nt.Fn) -> {Clo.val(h, g, Fl.Val.nil{}) == Dr.Hold.val(h, g) : Fl.Val}:
  match h:
    case Dr.Tpl{Fl.Way.fun{_}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.exp{}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.run{}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.frame{}, _, _, _}:
      {==}

def fun.den(+h: Dr.Tpl, +g: Nt.Fn, +vs: Fl.Val, +xs: Cd.Val, +E: D.Env, +v: Cd.Val, own: W.Own(E, g, h), d: R.Is(D.Val.den(E, vs), xs), k: R.Is(D.Fun.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, vs, Some{xs}), v)) -> R.Is(D.Val.den(E, Fl.Val.fun{g, vs}), v):
  match own:
    case Tuple{o1, Tuple{o2, _}}:
      %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, g), Some{h}, o1) : R.Is(D.Fun.den(_, D.Env.defs(E), D.Fn.gets(E, g), vs, D.Val.den(E, vs)), v)
      %Equal.sym(D.Fit, D.Fn.gets(E, g), D.Fit.terms{}, o2) : R.Is(D.Fun.den(Some{h}, D.Env.defs(E), _, vs, D.Val.den(E, vs)), v)
      %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, vs), Some{xs}, d) : R.Is(D.Fun.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, vs, _), v)
      k

def exp.den(+h: Dr.Tpl, +g: Nt.Fn, +vs: Fl.Val, +xs: Cd.Val, +E: D.Env, +v: Cd.Val, own: W.Own(E, g, h), d: R.Is(D.Val.den(E, vs), xs), k: R.Is(D.Exp.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, vs, Some{xs}), v)) -> R.Is(D.Val.den(E, Fl.Val.exp{g, vs}), v):
  match own:
    case Tuple{o1, Tuple{o2, _}}:
      %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, g), Some{h}, o1) : R.Is(D.Exp.den(_, D.Env.defs(E), D.Fn.gets(E, g), vs, D.Val.den(E, vs)), v)
      %Equal.sym(D.Fit, D.Fn.gets(E, g), D.Fit.terms{}, o2) : R.Is(D.Exp.den(Some{h}, D.Env.defs(E), _, vs, D.Val.den(E, vs)), v)
      %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, vs), Some{xs}, d) : R.Is(D.Exp.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, vs, _), v)
      k

# it stands for what the template says
def clo.den(h: Dr.Tpl, +g: Nt.Fn, +vs: Fl.Val, +xs: Cd.Val, +E: D.Env, +v: Cd.Val, own: W.Own(E, g, h), d: R.Is(D.Val.den(E, vs), xs), k: R.Is(R.Clo.den(h, D.Env.defs(E), vs, xs), v)) -> R.Is(D.Val.den(E, Clo.val(h, g, vs)), v):
  match h:
    case Dr.Tpl{Fl.Way.fun{+z}, +b, +t, +sl}:
      fun.den(Dr.Tpl{Fl.Way.fun{z}, b, t, sl}, g, vs, xs, E, v, own, d, k)
    case Dr.Tpl{Fl.Way.exp{}, +b, +t, +sl}:
      exp.den(Dr.Tpl{Fl.Way.exp{}, b, t, sl}, g, vs, xs, E, v, own, d, k)
    case Dr.Tpl{Fl.Way.run{}, +b, +t, +sl}:
      exp.den(Dr.Tpl{Fl.Way.run{}, b, t, sl}, g, vs, xs, E, v, own, d, k)
    case Dr.Tpl{Fl.Way.frame{}, +b, +t, +sl}:
      exp.den(Dr.Tpl{Fl.Way.frame{}, b, t, sl}, g, vs, xs, E, v, own, d, k)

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
      Tk.ff(Says(Dr.Node.any{}, E, env, r, v, w, a, env2), c)
    case Dr.Node.tup{+x1, +x2, +x3}:
      Tk.ff(Says(Dr.Node.tup{x1, x2, x3}, E, env, r, v, w, a, env2), c)
    case Dr.Node.row{+x1}:
      Tk.ff(Says(Dr.Node.row{x1}, E, env, r, v, w, a, env2), c)
    case Dr.Node.ctor{+x1, +x2}:
      Tk.ff(Says(Dr.Node.ctor{x1, x2}, E, env, r, v, w, a, env2), c)
    case Dr.Node.norm{+x1}:
      Tk.ff(Says(Dr.Node.norm{x1}, E, env, r, v, w, a, env2), c)
    case Dr.Node.view{+x1, +x2}:
      Tk.ff(Says(Dr.Node.view{x1, x2}, E, env, r, v, w, a, env2), c)
    case Dr.Node.two{+x1, +x2, +x3}:
      Tk.ff(Says(Dr.Node.two{x1, x2, x3}, E, env, r, v, w, a, env2), c)
    case Dr.Node.part{+x1, +x2, +x3}:
      Tk.ff(Says(Dr.Node.part{x1, x2, x3}, E, env, r, v, w, a, env2), c)
    case Dr.Node.rest{+x1, +x2}:
      Tk.ff(Says(Dr.Node.rest{x1, x2}, E, env, r, v, w, a, env2), c)
    case Dr.Node.tail{+x1, +x2, +x3}:
      Tk.ff(Says(Dr.Node.tail{x1, x2, x3}, E, env, r, v, w, a, env2), c)
    case Dr.Node.open{+x1}:
      Tk.ff(Says(Dr.Node.open{x1}, E, env, r, v, w, a, env2), c)
    case Dr.Node.prim{+x1, +x2, +x3}:
      Tk.ff(Says(Dr.Node.prim{x1, x2, x3}, E, env, r, v, w, a, env2), c)
    case Dr.Node.pick{+x1, +x2, +x3, +x4, +x5}:
      Tk.ff(Says(Dr.Node.pick{x1, x2, x3, x4, x5}, E, env, r, v, w, a, env2), c)

# e: the entry of the name so far. Its sort is not that of a number
def Sorts(-e: Dr.Ent, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env2: Fl.Val, -v: Cd.Val, -w: Fl.Val) -> Data:
  R.P2(R.Sorted(Dr.Ent.sort(e), at, x, i, env2, v), O.Stores(Dr.Ent.sort(e), v, w))

def ent.sorts(e: Dr.Ent, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, -env2: Fl.Val, -r: D.Rho(), -v: Cd.Val, -w: Fl.Val, p: {R.K.is_pair(v) == False{} : Bool}, h: R.EntOk(e, x, i, env, r, v)) -> Sorts(e, at, x, i, env2, v, w):
  match e:
    case Dr.Ent{+a, +nd, +so, +up}:
      match so h:
        case Dr.Sort.num{+t} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+z, Tuple{q, _}}, _}}}}:
          Ho.pair.no(Sorts(Dr.Ent{a, nd, Dr.Sort.num{t}, up}, at, x, i, env2, v, w), z, v, p, q, Np.num.ctor(z))
        case Dr.Sort.data{} Tuple{_, Tuple{_, Tuple{_, Tuple{s, _}}}}:
          (s, Unit{})
        case Dr.Sort.any{} _:
          (Unit{}, Unit{})
        case Dr.Sort.free{} _:
          (Unit{}, Unit{})

# The state after it
# ------------------

# e: the entry of the name i so far; u: the closure, a constant
def ent.imm(+e: Dr.Ent, +nd: Dr.Node, +x: R.Cx, +i: Nat, +env: Fl.Val, +r: D.Rho(), +v: Cd.Val, +u: Fl.Val, +c: R.True(R.Node.is_closure(nd)), +d: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v), dw: R.Is(D.Val.den(R.Cx.env(x), u), v), h: R.EntOk(e, x, i, env, r, v)) ->
  R.EntOk(Dr.Ent{Some{Fl.Atom.imm{u}}, nd, Dr.Ent.sort(e), None{}}, x, i, env, r, v):
  +a = {node.clo(nd, R.Cx.defs(x), r, v, c, d) : Clo(v)}
  +b = {node.says(nd, R.Cx.env(x), env, r, v, u, Fl.Atom.imm{u}, env, c, d) : Says(nd, R.Cx.env(x), env, r, v, u, Fl.Atom.imm{u}, env)}
  +s = {ent.sorts(e, Some{Fl.Atom.imm{u}}, x, i, env, env, r, v, u, Tk.snd(R.True(Ks.Val.is_clean(v)), {R.K.is_pair(v) == False{} : Bool}, a), h) : Sorts(e, Some{Fl.Atom.imm{u}}, x, i, env, v, u)}
  (Tk.fst(R.True(Ks.Val.is_clean(v)), {R.K.is_pair(v) == False{} : Bool}, a),
    ((%Equal.sym(Bool, R.Node.is_closure(nd), True{}, c) : R.Imm.is(_, R.Cx.env(x), u, v); dw),
      (Tk.fst(R.Known(nd, R.Cx.env(x), env, r, v), R.P2(O.Picks(nd, u), R.Picked(Some{Fl.Atom.imm{u}}, nd, env)), b),
        (Tk.fst(R.Sorted(Dr.Ent.sort(e), Some{Fl.Atom.imm{u}}, x, i, env, v), O.Stores(Dr.Ent.sort(e), v, u), s),
          (Unit{}, Tk.snd(O.Picks(nd, u), R.Picked(Some{Fl.Atom.imm{u}}, nd, env), Tk.snd(R.Known(nd, R.Cx.env(x), env, r, v), R.P2(O.Picks(nd, u), R.Picked(Some{Fl.Atom.imm{u}}, nd, env)), b)))))))

# the same, for a closure u that the code binds
def ent.loc(+e: Dr.Ent, +nd: Dr.Node, +x: R.Cx, +i: Nat, +env: Fl.Val, +r: D.Rho(), +v: Cd.Val, +u: Fl.Val, +c: R.True(R.Node.is_closure(nd)), +d: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v), dw: R.Is(D.Val.den(R.Cx.env(x), u), v), h: R.EntOk(e, x, i, env, r, v)) ->
  R.EntOk(Dr.Ent{Some{Fl.Atom.loc{Fl.Val.length(env)}}, nd, Dr.Ent.sort(e), None{}}, x, i, Fl.Val.snoc(env, u), r, v):
  +a = {node.clo(nd, R.Cx.defs(x), r, v, c, d) : Clo(v)}
  +b = {node.says(nd, R.Cx.env(x), env, r, v, u, Fl.Atom.imm{u}, env, c, d) : Says(nd, R.Cx.env(x), env, r, v, u, Fl.Atom.imm{u}, env)}
  +s = {ent.sorts(e, None{}, x, i, env, env, r, v, u, Tk.snd(R.True(Ks.Val.is_clean(v)), {R.K.is_pair(v) == False{} : Bool}, a), h) : Sorts(e, None{}, x, i, env, v, u)}
  O.entry.new(nd, Dr.Ent.sort(e), x, i, env, r, v, u, Tk.fst(R.True(Ks.Val.is_clean(v)), {R.K.is_pair(v) == False{} : Bool}, a), dw,
    Tk.fst(R.Known(nd, R.Cx.env(x), env, r, v), R.P2(O.Picks(nd, u), R.Picked(Some{Fl.Atom.imm{u}}, nd, env)), b),
    Tk.fst(R.Sorted(Dr.Ent.sort(e), None{}, x, i, env, v), O.Stores(Dr.Ent.sort(e), v, u), s), Tk.snd(R.Sorted(Dr.Ent.sort(e), None{}, x, i, env, v), O.Stores(Dr.Ent.sort(e), v, u), s),
    Tk.fst(O.Picks(nd, u), R.Picked(Some{Fl.Atom.imm{u}}, nd, env), Tk.snd(R.Known(nd, R.Cx.env(x), env, r, v), R.P2(O.Picks(nd, u), R.Picked(Some{Fl.Atom.imm{u}}, nd, env)), b)))

# the facts of R.Hold.is, one by one; u: the closure, with the values vs
def imm.right(+h: Dr.Tpl, +g: Nt.Fn, +i: Nat, +nd: Dr.Node, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +v: Cd.Val, own: W.Own(R.Cx.env(x), g, h), +ok: R.StOk(s, x, env, r, n), +xs: Cd.Val, d: R.Is(D.Val.den(R.Cx.env(x), Fl.Val.nil{}), xs),
  cl: R.Is(R.Clo.den(h, R.Cx.defs(x), Fl.Val.nil{}, xs), v), +hi: R.Is(D.Rho.at(r, i), v), +c: R.True(R.Node.is_closure(nd)), +dn: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v)) ->
  R.Right(Dr.St.done(s, Dr.Tab.put(Dr.St.tab(s), i, Fl.Atom.imm{Dr.Hold.val(h, g)}, nd)), x, env):
  +t = {Dr.St.tab(s) : Dr.Tab}
  +ht = {O.tab.of(s, x, env, r, n, ok) : R.TabOk(t, x, env, r)}
  +old = {Dr.Tab.at(t, i) : Dr.Ent}
  +u = {Dr.Hold.val(h, g) : Fl.Val}
  +dw = {(%nil.val(h, g) : R.Is(D.Val.den(R.Cx.env(x), _), v); clo.den(h, g, Fl.Val.nil{}, xs, R.Cx.env(x), v, own, d, cl)) : R.Is(D.Val.den(R.Cx.env(x), u), v)}
  (r, (n, O.done.ok(s, x, env, r, n, ok, Dr.Tab.set(t, i, Dr.Ent{Some{Fl.Atom.imm{u}}, nd, Dr.Ent.sort(old), None{}}), env, r, Np.grown.refl(r),
    T.tab.set(t, x, env, r, ht, i, Dr.Ent{Some{Fl.Atom.imm{u}}, nd, Dr.Ent.sort(old), None{}}, v, hi, ent.imm(old, nd, x, i, env, r, v, u, c, dn, dw, T.tab.at(t, x, env, r, ht, i, v, hi))))))

def loc.right(+h: Dr.Tpl, +g: Nt.Fn, +i: Nat, +nd: Dr.Node, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +v: Cd.Val, own: W.Own(R.Cx.env(x), g, h), +ok: R.StOk(s, x, env, r, n), +vs: Fl.Val, +xs: Cd.Val, d: R.Is(D.Val.den(R.Cx.env(x), vs), xs),
  cl: R.Is(R.Clo.den(h, R.Cx.defs(x), vs, xs), v), +hi: R.Is(D.Rho.at(r, i), v), +c: R.True(R.Node.is_closure(nd)), +dn: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v)) ->
  R.Right(Dr.St.held(s, i, nd), x, Fl.Val.snoc(env, Clo.val(h, g, vs))):
  +t = {Dr.St.tab(s) : Dr.Tab}
  +ht = {O.tab.of(s, x, env, r, n, ok) : R.TabOk(t, x, env, r)}
  +old = {Dr.Tab.at(t, i) : Dr.Ent}
  +u = {Clo.val(h, g, vs) : Fl.Val}
  (r, (n, O.done.ok(s, x, env, r, n, ok, Dr.Tab.bind(Dr.Tab.set(t, i, Dr.Ent{Some{Fl.Atom.loc{Dr.Tab.vals(t)}}, nd, Dr.Ent.sort(old), None{}})), Fl.Val.snoc(env, u), r, Np.grown.refl(r),
    O.put.ok(t, x, env, r, ht, i, u, nd, Dr.Ent.sort(old), v, hi, ent.loc(old, nd, x, i, env, r, v, u, c, dn, clo.den(h, g, vs, xs, R.Cx.env(x), v, own, d, cl), T.tab.at(t, x, env, r, ht, i, v, hi))))))

# a closure with no values: the state has it as a constant
def hold.imm(+h: Dr.Tpl, +g: Nt.Fn, +i: Nat, +nd: Dr.Node, +s: Dr.St, +x: R.Cx, +env: Fl.Val, own: W.Own(R.Cx.env(x), g, h), k: R.Hold.is(h, Nil{}, i, nd, s, x, env)) ->
  R.Right(Dr.St.done(s, Dr.Tab.put(Dr.St.tab(s), i, Fl.Atom.imm{Dr.Hold.val(h, g)}, nd)), x, env):
  match k:
    case Tuple{+r, Tuple{+n, Tuple{+vs, Tuple{+xs, Tuple{+v, Tuple{ok, Tuple{Tuple{+e, d}, Tuple{cl, Tuple{hi, cn}}}}}}}}}:
      Ki.p2.use(R.True(R.Node.is_closure(nd)), R.Is(D.Node.den(R.Cx.defs(x), r, nd), v), R.Right(Dr.St.done(s, Dr.Tab.put(Dr.St.tab(s), i, Fl.Atom.imm{Dr.Hold.val(h, g)}, nd)), x, env), cn,
        c => dn => imm.right(h, g, i, nd, s, x, env, r, n, v, own, ok, xs, (%Equal.sym(Fl.Val, Fl.Val.nil{}, vs, Ki.some.inj(Fl.Val, Fl.Val.nil{}, vs, e)) : R.Is(D.Val.den(R.Cx.env(x), _), xs); d),
          (%Equal.sym(Fl.Val, Fl.Val.nil{}, vs, Ki.some.inj(Fl.Val, Fl.Val.nil{}, vs, e)) : R.Is(R.Clo.den(h, R.Cx.defs(x), _, xs), v); cl), hi, c, dn))

# a closure that the code binds, with the operation Dr.Hold.op
def hold.loc(+h: Dr.Tpl, +as: List<&2, Fl.Atom>, +g: Nt.Fn, +i: Nat, +nd: Dr.Node, +s: Dr.St, +x: R.Cx, +env: Fl.Val, own: W.Own(R.Cx.env(x), g, h), k: R.Hold.is(h, as, i, nd, s, x, env)) ->
  Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Op.run(Dr.Hold.op(h, g, as), env) == Some{u} : Maybe<&2, Fl.Val>}, R.Right(Dr.St.held(s, i, nd), x, Fl.Val.snoc(env, u)))>:
  match k:
    case Tuple{+r, Tuple{+n, Tuple{+vs, Tuple{+xs, Tuple{+v, Tuple{ok, Tuple{Tuple{e, d}, Tuple{cl, Tuple{hi, cn}}}}}}}}}:
      Ki.p2.use(R.True(R.Node.is_closure(nd)), R.Is(D.Node.den(R.Cx.defs(x), r, nd), v), Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Op.run(Dr.Hold.op(h, g, as), env) == Some{u} : Maybe<&2, Fl.Val>}, R.Right(Dr.St.held(s, i, nd), x, Fl.Val.snoc(env, u)))>, cn,
        c => dn => (Clo.val(h, g, vs), (op.run(h, g, as, env, vs, e), loc.right(h, g, i, nd, s, x, env, r, n, v, own, ok, vs, xs, d, cl, hi, c, dn))))

# The step of a run
# -----------------

# u: the closure that the code binds
def held.bind(+h: Dr.Tpl, +as: List<&2, Fl.Atom>, +g: Nt.Fn, -s2: Dr.St, dd: Dr.Driven, -cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  k: Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Op.run(Dr.Hold.op(h, g, as), env) == Some{u} : Maybe<&2, Fl.Val>}, R.Right(s2, x, Fl.Val.snoc(env, u)))>, m: T.Longer(env0, env),
  j: @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+r: R.Right(s2, x, env2) -> Do.Does(dd, cx, x, q, p, env2, fs)) -> Do.Does(Dr.Driven.bind(Dr.Bind.op{Dr.Hold.op(h, g, as)}, dd), cx, x, q, p, env, fs):
  match k:
    case Tuple{+u, Tuple{+e, +r}}:
      Do.bind.next(Dr.Bind.op{Dr.Hold.op(h, g, as)}, dd, cx, x, q, p, env, Fl.Val.snoc(env, u), fs, O.op.ran(Dr.Hold.op(h, g, as), env, u, op.fine(h, g, as, env), e),
        (%op.words(h, g, as, env) : R.Ever(x, _); Kt.ever.zero(x)), j(Fl.Val.snoc(env, u))(Lo.longer.snoc(env0, env, u, m))(r))

# next: the run goes on with the state after the closure
def held.of(as: List<&2, Fl.Atom>, +h: Dr.Tpl, +g: Nt.Fn, +i: Nat, +nd: Dr.Node, +s: Dr.St, +w: Dr.World, next: Dr.St -> Dr.World -> Dr.Driven, +cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  own: W.Own(R.Cx.env(x), g, h), k: R.Hold.is(h, as, i, nd, s, x, env), m: T.Longer(env0, env),
  j: @+s2: Dr.St -> @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+r: R.Right(s2, x, env2) -> Do.Does(next(s2, w), cx, x, q, p, env2, fs)) ->
  Do.Does(Dr.Held.then(Dr.Held.of(as, h, g, i, nd, s, w), b => s2 => w2 => Dr.Driven.held(b, next(s2, w2))), cx, x, q, p, env, fs):
  match as:
    case Nil{}:
      j(Dr.St.done(s, Dr.Tab.put(Dr.St.tab(s), i, Fl.Atom.imm{Dr.Hold.val(h, g)}, nd)))(env)(m)(hold.imm(h, g, i, nd, s, x, env, own, k))
    case Con{+a, +rest}:
      held.bind(h, Con{a, rest}, g, Dr.St.held(s, i, nd), next(Dr.St.held(s, i, nd), w), cx, x, q, p, env0, env, fs, hold.loc(h, Con{a, rest}, g, i, nd, s, x, env, own, k), m, j(Dr.St.held(s, i, nd)))
