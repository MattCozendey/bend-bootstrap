# Drive: what the optimizer's blocks need of the program
# ======================================================
#
# The premises of calls.ok and values.ok (run_spec.bend) for a program with the home of the
# blocks: the templates of the last world, the first block, and the calls of the defs.

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Face/impl.bend as Fc
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_find.bend as F
import ./run_lists.bend as Li
import ./run_sides.bend as Sx
import ./run_homes.bend as H
import ./run_known.bend as Kn
import ./made_values.bend as Mv
import ./made_calls.bend as Mc

# The templates of the last world
# -------------------------------

def owns.call(td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +c: Cd.Def, +ns: Dr.Infos, a: Li.All(B.Todos.specs(td, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, c, ns}), ts)) ->
  S.Todos.own(td, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, c, ns}, D.Env{ds, ts}):
  match td:
    case Nil{}:
      Unit{}
    case Con{Dr.Todo{+u, +t}, +rest}:
      (h, a2) = a
      (Sx.own.call(ds, ts, k, u, t, h), owns.call(rest, ds, ts, k, c, ns, a2))

# past the last argument there is none
def get.past(xs: List<&2, Bool>, u: Nat, l: T.Le(List.length(&2, Bool, xs), u)) -> {List.get(&2, Bool, xs, u) == None{} : Maybe<&2, Bool>}:
  match xs u:
    case Nil{} _:
      {==}
    case Con{+x, +rest} 0n:
      K.ff({List.get(&2, Bool, Con{x, rest}, 0n) == None{} : Maybe<&2, Bool>}, l)
    case Con{_, +rest} 1n+(+v):
      get.past(rest, v, l)

def value.past(+xs: List<&2, Bool>, +k: List<&2, Word(8n)>, +u: Nat, l: T.Le(List.length(&2, Bool, xs), u)) -> {D.Value.tpl(xs, k, u) == None{} : Maybe<&2, Dr.Tpl>}:
  %Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, xs, u), None{}, get.past(xs, u, l)) : {D.Value.tpl.of(_, k, u, xs) == None{} : Maybe<&2, Dr.Tpl>}
  {==}

# lo: how many arguments the def k has
def owns.value(~limits: Cfg.Limits, td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +c: Cd.Def, +ns: Dr.Infos, +u: Nat, +lo: Nat, +l: {List.length(&2, Bool, Fc.Info.args(D.Info.of(~limits, ds, k))) == lo : Nat}, +g: R.True(S.Todos.go_down(td, u, lo)),
  a: Li.All(B.Todos.specs(td, Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, c, ns}), ts)) -> S.Todos.own(td, Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, c, ns}, D.Env{ds, ts}):
  match td:
    case Nil{}:
      Unit{}
    case Con{Dr.Todo{+v, +t}, +rest}:
      (h, a2) = a
      +g2 = {K.and.r(Nat.is_eq(u, 1n+v), S.Todos.go_down(rest, v, lo), g) : R.True(S.Todos.go_down(rest, v, lo))}
      (Sx.own.value(~limits, ds, ts, k, v, t, value.past(Fc.Info.args(D.Info.of(~limits, ds, k)), k, v, (%Equal.sym(Nat, List.length(&2, Bool, Fc.Info.args(D.Info.of(~limits, ds, k))), lo, l) : T.Le(_, v); Sx.down.le(rest, v, lo, g2))), h),
        owns.value(~limits, rest, ds, ts, k, c, ns, v, lo, l, g2, a2))

# The first blocks
# ----------------

def own.entry(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, h: R.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(E, f) == False{} : Bool}, {D.Fn.gets(E, f) == D.Fit.terms{} : D.Fit})) -> S.Own(E, f, t):
  (a, (b, c0)) = h
  +c = {c0 : {D.Fn.gets(E, f) == D.Fit.terms{} : D.Fit}}
  (a, (c, ((%Equal.sym(D.Fit, D.Fn.gets(E, f), D.Fit.terms{}, c) : {D.Fit.waits(_) == False{} : Bool}; {==}), b)))

# the block 0 of the calls has the template of a call
def first.call(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), en: S.Entries(D.Env{ds, ts})) -> S.Own(D.Env{ds, ts}, Nt.Fn.def{Nt.Side.call{}, k, 0n}, S.Call.entry(~limits, ds, d)):
  own.entry(D.Env{ds, ts}, Nt.Fn.call(k), S.Call.entry(~limits, ds, d), (%Kn.args(~limits, ds, k, d, at) :
    R.P3({D.Spec.at(D.Env{ds, ts}, Nt.Fn.call(k)) == Some{Dr.Def.entry(_, Dr.Def.code(S.Def.code(ds, d)))} : Maybe<&2, Dr.Tpl>}, {N.Fn.gives(D.Env{ds, ts}, Nt.Fn.call(k)) == False{} : Bool}, {D.Fn.gets(D.Env{ds, ts}, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}); en(k, S.Def.code(ds, d), Kn.code(~limits, ds, k, d, at))))

def part.fun(m: Maybe<&2, Bool>, -k: List<&2, Word(8n)>, -u: Nat, -xs: List<&2, Bool>, -t: Dr.Tpl, -b: Unit -> Bool, e: {D.Value.tpl.of(m, k, u, xs) == Some{t} : Maybe<&2, Dr.Tpl>}) -> {N.Tpl.gives(Some{t}, b) == False{} : Bool}:
  match m:
    case Some{x}:
      %K.some.inj(Dr.Tpl, Dr.Def.part(k, x, u, xs), t, e) : {N.Tpl.gives(Some{_}, b) == False{} : Bool}
      {==}
    case None{}:
      K.none.some(Dr.Tpl, {N.Tpl.gives(Some{t}, b) == False{} : Bool}, t, e)

# a function that waits for an argument
def own.part(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, +e: {D.Value.tpl(Fc.Info.args(D.Info.of(~limits, ds, k)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}) -> S.Own(D.Env{ds, ts}, Nt.Fn.def{Nt.Side.value{}, k, u}, t):
  +f = {Nt.Fn.def{Nt.Side.value{}, k, u} : Nt.Fn}
  +xs = Fc.Info.args(D.Info.of(~limits, ds, k))
  +a = {(%Equal.sym(Maybe<&2, Dr.Tpl>, D.Value.tpl(xs, k, u), Some{t}, e) : {D.Tpl.or(_, z => D.Spec.find(ts, f)) == Some{t} : Maybe<&2, Dr.Tpl>}; {==}) : {D.Spec.at(D.Env{ds, ts}, f) == Some{t} : Maybe<&2, Dr.Tpl>}}
  (a, ({==}, ({==}, (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(D.Env{ds, ts}, f), Some{t}, a) : {N.Tpl.gives(_, z => N.Specs.gives(ts, f)) == False{} : Bool}; part.fun(List.get(&2, Bool, xs, u), k, u, xs, t, z => N.Specs.gives(ts, f), e)))))

def first.values(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d)) -> S.Values.own(~limits, ds, k, d, D.Env{ds, ts}):
  u => t => e => own.part(~limits, ds, ts, k, u, t, (%Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(~limits, ds, k)), Dr.Info.ds(S.Def.info(~limits, ds, d)), Kn.args(~limits, ds, k, d, at)) : {D.Value.tpl(_, k, u) == Some{t} : Maybe<&2, Dr.Tpl>}; e))

# The optimizer's blocks are right
# --------------------------------

# the name of the def d
def Name(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Word(8n)>:
  Cd.Def.name(S.Def.code(ds, d))

def calls.done(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Name(ds, d), d), +or: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +q: {Dr.Def.calls(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.call{}, d), or, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, a: Li.All(B.Todos.specs(S.World.todos(w), S.Def.ctx(~limits, ds, Nt.Side.call{}, d)), H.Tpls(~limits, n, ds, hs)),
  +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: S.Block.at(bs, u, b)) -> S.Block.done(p, B.Book.env(~limits, n, ds, hs), Nt.Fn.def{Nt.Side.call{}, Name(ds, d), u}, b):
  S.calls.ok(~limits, ds, Name(ds, d), d, at, or, z, bs, w, h, q, B.Book.env(~limits, n, ds, hs), {==}, owns.call(S.World.todos(w), ds, H.Tpls(~limits, n, ds, hs), Name(ds, d), S.Def.code(ds, d), B.Def.infos(~limits, ds, d), a),
    first.call(~limits, ds, H.Tpls(~limits, n, ds, hs), Name(ds, d), d, at, B.book.entries(~limits, n, ds, hs)), B.book.entries(~limits, n, ds, hs), p, u, b, has)

def values.done(~limits: Cfg.Limits, +n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Name(ds, d), d), +or: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +q: {Dr.Def.values(~limits, S.Def.code(ds, d), S.Def.info(~limits, ds, d), S.Def.ctx(~limits, ds, Nt.Side.value{}, d), or, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +g: R.True(S.Todos.go_down(S.World.todos(w), Dr.World.count(w), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d))))),
  a: Li.All(B.Todos.specs(S.World.todos(w), S.Def.ctx(~limits, ds, Nt.Side.value{}, d)), H.Tpls(~limits, n, ds, hs)),
  +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: S.Block.at(bs, u, b)) -> S.Block.done(p, B.Book.env(~limits, n, ds, hs), Nt.Fn.def{Nt.Side.value{}, Name(ds, d), u}, b):
  S.values.ok(~limits, ds, Name(ds, d), d, at, or, z, bs, w, h, q, B.Book.env(~limits, n, ds, hs), {==},
    owns.value(~limits, S.World.todos(w), ds, H.Tpls(~limits, n, ds, hs), Name(ds, d), S.Def.code(ds, d), B.Def.infos(~limits, ds, d), Dr.World.count(w), List.length(&2, Bool, Dr.Info.ds(S.Def.info(~limits, ds, d))),
      Equal.cong(List<&2, Bool>, Nat, xs => List.length(&2, Bool, xs), Fc.Info.args(D.Info.of(~limits, ds, Name(ds, d))), Dr.Info.ds(S.Def.info(~limits, ds, d)), Kn.args(~limits, ds, Name(ds, d), d, at)), g, a),
    first.values(~limits, ds, H.Tpls(~limits, n, ds, hs), Name(ds, d), d, at), B.book.entries(~limits, n, ds, hs), p, u, b, has)
