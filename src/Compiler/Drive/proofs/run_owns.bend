# Drive: what the optimizer's blocks need of the program
# ======================================================
#
# The premises of calls.ok and values.ok (run_spec.bend) for a program with the home of the
# blocks: the templates of the last world, the first block, and the calls of the defs.

import Base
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te
import ../../Flat/proofs/terms.bend as Te2

# The templates of the last world
# -------------------------------

def owns.call(td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +c: Cd.Def, +ns: Dr.Infos, a: Li.All(B.Todos.specs(td, Dr.Ctx{Te2.def.call(k), c, ns}), ts)) ->
  S.Todos.own(td, Dr.Ctx{Te2.def.call(k), c, ns}, D.Env{ds, ts}):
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
    case Con{_, _} 0n:
      K1.ff({List.get(&2, Bool, xs, 0n) == None{} : Maybe<&2, Bool>}, l)
    case Con{_, +rest} 1n+(+v):
      get.past(rest, v, l)

# lo: how many arguments the def k has
def owns.value(td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +c: Cd.Def, +ns: Dr.Infos, +u: Nat, +lo: Nat, +l: {List.length(&2, Bool, D.args.of(ds, k)) == lo : Nat}, +g: K1.Yes(S.Todos.go_down(td, u, lo)),
  a: Li.All(B.Todos.specs(td, Dr.Ctx{Te.def.value(k), c, ns}), ts)) -> S.Todos.own(td, Dr.Ctx{Te.def.value(k), c, ns}, D.Env{ds, ts}):
  match td:
    case Nil{}:
      Unit{}
    case Con{Dr.Todo{+v, +t}, +rest}:
      (h, a2) = a
      +t1 = D.args.of(ds, k)
      +g2 = {K1.and.r(Nat.is_eq(u, 1n+v), S.Todos.go_down(rest, v, lo), g) : K1.Yes(S.Todos.go_down(rest, v, lo))}
      (Sx.own.value(ds, ts, k, v, t, (%Equal.sym(Maybe<&2, Bool>, List.get(&2, Bool, t1, v), None{}, get.past(t1, v, (%Equal.sym(Nat, List.length(&2, Bool, t1), lo, l) : T.Le(_, v); Sx.down.le(rest, v, lo, g2)))) : {D.Value.tpl.of(_, k, v, t1) == None{} : Maybe<&2, Dr.Tpl>}; {==}), h),
        owns.value(rest, ds, ts, k, c, ns, v, lo, l, g2, a2))

# The first blocks
# ----------------

def own.entry(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, h: K1.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.gives(E, f)), {D.Fn.gets(E, f) == D.Fit.terms{} : D.Fit})) -> S.Own(E, f, t):
  (a, (b, c0)) = h
  +c = {c0 : {D.Fn.gets(E, f) == D.Fit.terms{} : D.Fit}}
  (a, (c, ((%Equal.sym(D.Fit, D.Fn.gets(E, f), D.Fit.terms{}, c) : K1.No(D.Fit.waits(_)); {==}), b)))

# the block 0 of the calls has the template of a call
def first.call(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +d: Bk.Def, +at: S.Def.at(ds, k, d), en: S.Entries(D.Env{ds, ts})) -> S.Own(D.Env{ds, ts}, Te.def.call(k), S.Call.entry(ds, d)):
  own.entry(D.Env{ds, ts}, Nt.Fn.call(k), S.Call.entry(ds, d), (%Kn.args(ds, k, d, at) :
    K1.P3({D.Spec.at(D.Env{ds, ts}, Nt.Fn.call(k)) == Some{Dr.Def.entry(_, Dr.Def.code(S.Def.code(ds, d)))} : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.gives(D.Env{ds, ts}, Nt.Fn.call(k))), {D.Fn.gets(D.Env{ds, ts}, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit}); en(k, S.Def.code(ds, d), Kn.code(ds, k, d, at))))

# a function that waits for an argument
def own.part(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, +e: {D.Value.tpl(D.args.of(ds, k), k, u) == Some{t} : Maybe<&2, Dr.Tpl>}) -> S.Own(D.Env{ds, ts}, Nt.Fn.def{Nt.Side.value{}, k, u}, t):
  +f = {Nt.Fn.def{Nt.Side.value{}, k, u} : Nt.Fn}
  -t1 = N.Specs.gives(ts, f)
  +xs = D.args.of(ds, k)
  +a = {(%Equal.sym(Maybe<&2, Dr.Tpl>, D.Value.tpl(xs, k, u), Some{t}, e) : {D.Tpl.or(_, z => D.Spec.find(ts, f)) == Some{t} : Maybe<&2, Dr.Tpl>}; {==}) : {D.Spec.at(D.Env{ds, ts}, f) == Some{t} : Maybe<&2, Dr.Tpl>}}
  (a, ({==}, ({==}, (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(D.Env{ds, ts}, f), Some{t}, a) : {N.Tpl.gives(_, z => t1) == False{} : Bool}; By.maybe(Bool, List.get(&2, Bool, xs, u), m => @e2: {D.Value.tpl.of(m, k, u, xs) == Some{t} : Maybe<&2, Dr.Tpl>} -> {N.Tpl.gives(Some{t}, z => t1) == False{} : Bool}, e2 => K1.none.some(Dr.Tpl, {N.Tpl.gives(Some{t}, z => t1) == False{} : Bool}, t, e2), x => e2 => (%K1.some.inj(Dr.Tpl, Dr.Def.part(k, x, u, xs), t, e2) : {N.Tpl.gives(Some{_}, z => t1) == False{} : Bool}; {==}))(e)))))

# The optimizer's blocks are right
# --------------------------------

# the name of the def d
def Name(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Word(8n)>:
  S.name.code(ds, d)

def values.done(+n: Nat, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +d: Bk.Def, +at: S.Def.at(ds, Name(ds, d), d), +or: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +q: {Dr.Def.values(S.Def.code(ds, d), S.Def.info(ds, d), S.ctx.value(ds, d), or, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +g: K1.Yes(S.Todos.go_down(S.World.todos(w), Dr.World.count(w), S.length.info(ds, d))),
  a: Li.All(B.Todos.specs(S.World.todos(w), S.ctx.value(ds, d)), H.Tpls(n, ds, hs)),
  +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: S.Block.at(bs, u, b)) -> S.Block.done(p, B.Book.env(n, ds, hs), Nt.Fn.def{Nt.Side.value{}, Name(ds, d), u}, b):
  -t1 = Fc.Info.args(D.Info.of(ds, Name(ds, d)))
  S.values.ok(ds, Name(ds, d), d, at, or, z, bs, w, h, q, B.Book.env(n, ds, hs), {==},
    owns.value(S.World.todos(w), ds, H.Tpls(n, ds, hs), Name(ds, d), S.Def.code(ds, d), B.Def.infos(ds, d), Dr.World.count(w), S.length.info(ds, d),
      (%Kn.args(ds, Name(ds, d), d, at) : {List.length(&2, Bool, t1) == List.length(&2, Bool, _) : Nat}; {==}), g, a),
    u2 => t => e => own.part(ds, H.Tpls(n, ds, hs), Name(ds, d), u2, t, (%Equal.sym(List<&2, Bool>, t1, Dr.Info.ds(S.Def.info(ds, d)), Kn.args(ds, Name(ds, d), d, at)) : {D.Value.tpl(_, Name(ds, d), u2) == Some{t} : Maybe<&2, Dr.Tpl>}; e)), B.book.entries(n, ds, hs), p, u, b, has)
