# Drive: the two sides of a def that the optimizer writes
# =======================================================
#
# What Def.calls and Def.values leave: the numbers of the last world go down to the first
# blocks, each template has its block, and the names are those of the home.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Face/impl.bend as Fc
import ../../Names/impl.bend as Nm
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flat/impl.bend as Fa
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./code_kit.bend as Ki
import ./world_rounds.bend as Wr
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_find.bend as F
import ./run_lists.bend as Li
import ./val_num.bend as Nu
import ./prog_list.bend as L
import ./prog_opt.bend as O

# The blocks that are kept
# ------------------------

# the blocks and the world of r, when no block failed: lo blocks came first
def Kept(r: Dr.Blocks, -o: Nt.Home, -d: Cd.Def, -ns: Nm.Trie<Fc.Info>, -lo: Nat) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, +w, _}:
      R.P2(R.True(S.Todos.go_down(S.World.todos(w), Dr.World.count(w), lo)), Sigma<&2, &2, List<&2, Fl.Block>, bs0 => O.Known.blocks(bs, S.World.todos(w), o, d, ns, lo, w, bs0, Dr.World.count(w))>)
    case Dr.Blocks{None{}, _, _}:
      Unit

def kept.of(r: Dr.Blocks, +o: Nt.Home, -d: Cd.Def, -ns: Nm.Trie<Fc.Info>, +lo: Nat, +t0: Dr.Tpl, -w0: Dr.World, +bs0: List<&2, Fl.Block>, a: Wr.All.fits(r, Dr.Ctx{o, d, ns}, lo, t0, w0, bs0), h: L.Down(bs0, o, lo)) -> Kept(r, o, d, ns, lo):
  match r:
    case Dr.Blocks{Some{+bs}, +w, _}:
      match a:
        case (f, (_, (+new, (+q, m0)))):
          +m = {m0 : S.Blocks.made(new, S.World.todos(w), Dr.Ctx{o, d, ns}, lo, w)}
          +u = {Wr.good.down(w, t0, lo, f) : R.True(S.Todos.go_down(S.World.todos(w), Dr.World.count(w), lo))}
          (u, (bs0, ((new, (q, m)), (%Equal.sym(List<&2, Fl.Block>, bs, List.append(&2, Fl.Block, new, bs0), q) : L.Down(_, o, Dr.World.count(w)); O.made.down(new, S.World.todos(w), bs0, o, d, ns, lo, w, Dr.World.count(w), m, u, h)))))
    case Dr.Blocks{None{}, _, _}:
      Unit{}

# the rounds after the first blocks r
def rounds.kept(n: Nat, r: Dr.Blocks, +o: Nt.Home, +d: Cd.Def, +ns: Nm.Trie<Fc.Info>, +lo: Nat, +t0: Dr.Tpl, a: O.First.good(r, Dr.Ctx{o, d, ns}, t0, lo, o)) -> Kept(Dr.Rounds.run(n, Dr.Ctx{o, d, ns}, lo, r), o, d, ns, lo):
  match n r:
    case 0n Dr.Blocks{None{}, _, _}:
      Unit{}
    case 1n+_ Dr.Blocks{None{}, _, _}:
      Unit{}
    case 0n Dr.Blocks{Some{_}, _, _}:
      Unit{}
    case 1n+(+p) Dr.Blocks{Some{+bs0}, +w0, +h0}:
      match a:
        case (f, (h, _)):
          kept.of(Dr.Rounds.run(1n+p, Dr.Ctx{o, d, ns}, lo, Dr.Blocks{Some{bs0}, w0, h0}), o, d, ns, lo, t0, w0, bs0, Wr.rounds.all(1n+p, Dr.Ctx{o, d, ns}, lo, bs0, w0, h0, t0, f), h)

def calls.kept(+i: Fc.Info, +d: Cd.Def, +ns: Nm.Trie<Fc.Info>, +or: Dr.Oracle, +z: Nat) -> Kept(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, or, z), Dr.Def.home(d), d, ns, 1n):
  +t = Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d))
  rounds.kept(Dr.Drive.depth(z), Dr.Worker.run(i, t, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}), Dr.Def.home(d), d, ns, 1n, t,
    O.worker.good(i, O.Call.body(d, i), Dr.Tab.args(List.length(&2, Bool, Dr.Info.ds(i))), False{}, Dr.Def.home(d), d, ns, z, Dr.Chooser{or, Nil{}}, t))

def values.kept(+i: Fc.Info, +d: Cd.Def, +ns: Nm.Trie<Fc.Info>, +or: Dr.Oracle, +z: Nat, a: {Dr.Ctx.info(Dr.Ctx{Dr.Val.home(d), d, ns}, Cd.Def.name(d)) == Some{i} : Maybe<&2, Fc.Info>}) ->
  Kept(Dr.Def.values(d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, or, z), Dr.Val.home(d), d, ns, List.length(&2, Bool, Dr.Info.ds(i))):
  +lo = List.length(&2, Bool, Dr.Info.ds(i))
  rounds.kept(Dr.Drive.depth(z), Dr.Vals.run(Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(lo, z), Dr.Chooser{or, Nil{}}), Dr.Val.home(d), d, ns, lo, O.none.tpl(),
    O.vals.good(Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), d, ns, Nil{}, Dr.Def.world(lo, z), Dr.Chooser{or, Nil{}}, O.none.tpl(), lo, i, T.add.zero(lo), a, {==}, O.world.fits(lo, z, O.none.tpl()), Unit{}, Unit{}))

# Their names
# -----------

def down.eq(+u: Nat, +v: Nat, h: R.True(Nat.is_eq(u, v))) -> T.Le(v, u):
  T.le.eq(v, u, Equal.sym(Nat, u, v, Nu.eq.nat(u, v, h)))

def down.le(td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, g: R.True(S.Todos.go_down(td, u, lo))) -> T.Le(lo, u):
  match td:
    case Nil{}:
      down.eq(u, lo, g)
    case Con{Dr.Todo{+v, _}, +rest}:
      +h = {g : R.True(Bool.and(Nat.is_eq(u, 1n+v), S.Todos.go_down(rest, v, lo)))}
      T.le.trans(lo, v, u, down.le(rest, v, lo, K.and.r(Nat.is_eq(u, 1n+v), S.Todos.go_down(rest, v, lo), h)),
        T.le.trans(v, 1n+v, u, T.le.s(v, v, T.le.refl(v)), down.eq(u, 1n+v, K.and.l(Nat.is_eq(u, 1n+v), S.Todos.go_down(rest, v, lo), h))))

def todos.falls(td: List<&2, Dr.Todo>, +o: Nt.Home, +d: Cd.Def, +ns: Nm.Trie<Fc.Info>, +u: Nat, +lo: Nat, g: R.True(S.Todos.go_down(td, u, lo))) -> Li.Falls(B.Todos.specs(td, Dr.Ctx{o, d, ns}), o, u):
  match td:
    case Nil{}:
      Unit{}
    case Con{Dr.Todo{+v, t}, +rest}:
      +h = {g : R.True(Bool.and(Nat.is_eq(u, 1n+v), S.Todos.go_down(rest, v, lo)))}
      (v, ({==}, (down.eq(u, 1n+v, K.and.l(Nat.is_eq(u, 1n+v), S.Todos.go_down(rest, v, lo), h)), todos.falls(rest, o, d, ns, v, lo, K.and.r(Nat.is_eq(u, 1n+v), S.Todos.go_down(rest, v, lo), h)))))

def todos.named(td: List<&2, Dr.Todo>, +o: Nt.Home, +d: Cd.Def, +ns: Nm.Trie<Fc.Info>, +u: Nat, +lo: Nat, g: R.True(S.Todos.go_down(td, u, lo))) -> Li.Named(B.Todos.specs(td, Dr.Ctx{o, d, ns}), o, lo):
  match td:
    case Nil{}:
      Unit{}
    case Con{Dr.Todo{+v, t}, +rest}:
      +h = {K.and.r(Nat.is_eq(u, 1n+v), S.Todos.go_down(rest, v, lo), g) : R.True(S.Todos.go_down(rest, v, lo))}
      ((v, ({==}, down.le(rest, v, lo, h))), todos.named(rest, o, d, ns, v, lo, h))

# What the program says of them
# -----------------------------

def gives.of(t: Dr.Tpl, -b: Unit -> Bool, e: {b(Unit{}) == False{} : Bool}) -> {N.Tpl.gives(Some{t}, b) == False{} : Bool}:
  match t:
    case Dr.Tpl{Fl.Way.fun{_}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.exp{}, _, _, _}:
      {==}
    case Dr.Tpl{Fl.Way.run{}, _, _, _}:
      e
    case Dr.Tpl{Fl.Way.frame{}, _, _, _}:
      e

def own.call(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, h: F.At(ts, Nt.Fn.def{Nt.Side.call{}, k, u}, t, D.Fit.terms{}, False{})) -> S.Own(D.Env{ds, ts}, Nt.Fn.def{Nt.Side.call{}, k, u}, t):
  (+a, (+b, c)) = h
  +f = {Nt.Fn.def{Nt.Side.call{}, k, u} : Nt.Fn}
  (a, (b, ((%Equal.sym(D.Fit, D.Specs.gets(ts, f), D.Fit.terms{}, b) : {D.Fit.waits(_) == False{} : Bool}; {==}),
    (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.find(ts, f), Some{t}, a) : {N.Tpl.gives(_, z => N.Specs.gives(ts, f)) == False{} : Bool}; gives.of(t, z => N.Specs.gives(ts, f), c)))))

# a def that waits for more than u arguments has the template of value(k,u) itself
def own.value(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, +v: {D.Value.tpl(Fc.Info.args(D.Info.of(ds, k)), k, u) == None{} : Maybe<&2, Dr.Tpl>}, h: F.At(ts, Nt.Fn.def{Nt.Side.value{}, k, u}, t, D.Fit.terms{}, False{})) ->
  S.Own(D.Env{ds, ts}, Nt.Fn.def{Nt.Side.value{}, k, u}, t):
  (a, (_, c)) = h
  +f = {Nt.Fn.def{Nt.Side.value{}, k, u} : Nt.Fn}
  +a2 = {(%Equal.sym(Maybe<&2, Dr.Tpl>, D.Value.tpl(Fc.Info.args(D.Info.of(ds, k)), k, u), None{}, v) : {D.Tpl.or(_, z => D.Spec.find(ts, f)) == Some{t} : Maybe<&2, Dr.Tpl>}; a) : {D.Spec.at(D.Env{ds, ts}, f) == Some{t} : Maybe<&2, Dr.Tpl>}}
  (a2, ({==}, ({==}, (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(D.Env{ds, ts}, f), Some{t}, a2) : {N.Tpl.gives(_, z => N.Specs.gives(ts, f)) == False{} : Bool}; gives.of(t, z => N.Specs.gives(ts, f), c)))))
