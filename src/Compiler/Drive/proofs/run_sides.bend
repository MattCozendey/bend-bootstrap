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
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_nat.bend as T
import ./world_rounds.bend as Wr
import ./run.bend as N
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_find.bend as F
import ./run_lists.bend as Li
import ./prog_list.bend as L
import ./prog_opt.bend as O
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/lin.bend as L1
import ./terms.bend as Te

# The blocks that are kept
# ------------------------

# the blocks and the world of r, when no block failed: lo blocks came first. t: what is known of
# the defs; l: of this one as a loop
def Kept(r: Dr.Blocks, -o: Nt.Home, -d: Cd.Def, -t: Nm.Trie<Fc.Info>, -lo: Nat) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, +w, _}:
      K1.P2(S.Yes.go_down(w, lo), Sigma<&2, &2, Dr.Loop, l => Sigma<&2, &2, List<&2, Fl.Block>, bs0 => O.Known.blocks(bs, S.World.todos(w), o, d, Dr.Infos{t, l}, lo, w, bs0, Dr.World.count(w))>>)
    case Dr.Blocks{None{}, _, _}:
      Unit

# the rounds after the first blocks r
def rounds.kept(n: Nat, r: Dr.Blocks, +o: Nt.Home, +d: Cd.Def, +t: Nm.Trie<Fc.Info>, +l: Dr.Loop, +lo: Nat, +t0: Dr.Tpl, a: O.First.good(r, Dr.Ctx{o, d, Dr.Infos{t, l}}, t0, lo, o)) -> Kept(Dr.Rounds.run(n, Dr.Ctx{o, d, Dr.Infos{t, l}}, lo, r), o, d, t, lo):
  match n r:
    case _ Dr.Blocks{None{}, _, _}:
      Unit{}
    case 0n Dr.Blocks{Some{_}, _, _}:
      Unit{}
    case 1n+(+p) Dr.Blocks{Some{+bs0}, +w0, +h0}:
      match a:
        case (f, (h, _)):
          +t1: Dr.Ctx = Dr.Ctx{o, d, Dr.Infos{t, l}}
          {\{Dr.Blocks: \{Some: bs => +w => _ => \{Tuple: f2 => \{Tuple: _ => \{Tuple: +new => \{Tuple: +q => m0 => (+m = {m0 : S.Blocks.made(new, S.World.todos(w), t1, lo, w)}; +u = {Wr.good.down(w, t0, lo, f2) : S.Yes.go_down(w, lo)}; (u, (l, (bs0, ((new, (q, m)), (%Equal.sym(List<&2, Fl.Block>, bs, Te.append.of2(new, bs0), q) : L.Down(_, o, Dr.World.count(w)); O.made.down(new, S.World.todos(w), bs0, o, d, Dr.Infos{t, l}, lo, w, Dr.World.count(w), m, u, h))))))); \{}}; \{}}; \{}}; \{}}; \{None: _ => _ => a2 => Unit{}; \{}}}; \{}} : @r2: Dr.Blocks -> @a2: Wr.All.fits(r2, t1, lo, t0, w0, bs0) -> Kept(r2, o, d, t, lo)}(Dr.Rounds.run(1n+p, t1, lo, r), Wr.rounds.all(1n+p, t1, lo, bs0, w0, h0, t0, f))

def plain.kept(+i: Fc.Info, +d: Cd.Def, +t: Nm.Trie<Fc.Info>, +l: Dr.Loop, +or: Dr.Oracle, +z: Nat) ->
  Kept(Dr.Rounds.run(Dr.Drive.depth(z), Dr.Ctx{Dr.Def.home(d), d, Dr.Infos{t, l}}, 1n, Dr.Worker.run(i, Te.entry.ds(i, d), Dr.Ctx{Dr.Def.home(d), d, Dr.Infos{t, l}}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}})), Dr.Def.home(d), d, t, 1n):
  +t0 = Te.entry.ds(i, d)
  rounds.kept(Dr.Drive.depth(z), Dr.Worker.run(i, t0, Dr.Ctx{Dr.Def.home(d), d, Dr.Infos{t, l}}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}), Dr.Def.home(d), d, t, l, 1n, t0,
    O.worker.good(i, O.Call.body(d, i), Dr.Tab.args(Te.length.of3(i)), False{}, Dr.Def.home(d), d, Dr.Infos{t, l}, z, Dr.Chooser{or, Nil{}}, t0))

def calls.kept(+i: Fc.Info, +d: Cd.Def, +t: Nm.Trie<Fc.Info>, +l: Dr.Loop, +or: Dr.Oracle, +z: Nat) -> Kept(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Infos{t, l}}, or, z), Dr.Def.home(d), d, t, 1n):
  +t1 = Dr.Def.home(d)
  +ks = Dr.Loop.find(d, i, Dr.Ctx{t1, d, Dr.Infos{t, l}})
  {\{True: \{Some: +js => q2 => (+t0 = Te.entry.ds(i, d); rounds.kept(Dr.Drive.depth(z), Dr.Loop.first(Cd.Def.name(d), Dr.Info.ds(i), js, Dr.Ctx{t1, d, Dr.Infos{t, Dr.Loop.at{js}}}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}), t1, d, t, Dr.Loop.at{js}, 1n, t0, O.loop.good(Cd.Def.name(d), Dr.Info.ds(i), js, t1, d, Dr.Infos{t, Dr.Loop.at{js}}, z, Dr.Chooser{or, Nil{}}, t0, O.fits.length(Dr.Info.ds(i), js, q2)))); \{None: q2 => plain.kept(i, d, t, l, or, z); \{}}}; \{False: _ => q2 => plain.kept(i, d, t, l, or, z); \{}}} : @fits2: Bool -> @ks2: Maybe<&2, Dr.Kinds()> -> @q2: {Dr.Loop.fits(ks2, Dr.Info.ds(i)) == fits2 : Bool} -> Kept(Dr.Loop.calls(fits2, ks2, d, i, Dr.Ctx{t1, d, Dr.Infos{t, l}}, or, z), t1, d, t, 1n)}(Dr.Loop.fits(ks, Dr.Info.ds(i)), ks, {==})

# Their names
# -----------

def down.eq(+u: Nat, +v: Nat, h: K1.Yes(Nat.is_eq(u, v))) -> T.Le(v, u):
  L1.eq.le(v, u, Equal.sym(Nat, u, v, K1.eq.nat(u, v, h)))

def down.le(td: List<&2, Dr.Todo>, +u: Nat, +lo: Nat, g: K1.Yes(S.Todos.go_down(td, u, lo))) -> T.Le(lo, u):
  match td:
    case Nil{}:
      down.eq(u, lo, g)
    case Con{Dr.Todo{+v, _}, +rest}:
      -t1 = S.Todos.go_down(rest, v, lo)
      +h = {g : K1.Yes(Bool.and(Nat.is_eq(u, 1n+v), t1))}
      K1.le.trans(lo, v, u, down.le(rest, v, lo, K1.and.r(Nat.is_eq(u, 1n+v), t1, h)), K1.le.trans(v, 1n+v, u, K1.succ.refl2(v), down.eq(u, 1n+v, K1.and.l(Nat.is_eq(u, 1n+v), t1, h))))

def todos.falls(td: List<&2, Dr.Todo>, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +u: Nat, +lo: Nat, g: K1.Yes(S.Todos.go_down(td, u, lo))) -> Li.Falls(B.Todos.specs(td, Dr.Ctx{o, d, ns}), o, u):
  match td:
    case Nil{}:
      Unit{}
    case Con{Dr.Todo{+v, _}, +rest}:
      -t1 = S.Todos.go_down(rest, v, lo)
      +h = {g : K1.Yes(Bool.and(Nat.is_eq(u, 1n+v), t1))}
      (v, ({==}, (down.eq(u, 1n+v, K1.and.l(Nat.is_eq(u, 1n+v), t1, h)), todos.falls(rest, o, d, ns, v, lo, K1.and.r(Nat.is_eq(u, 1n+v), t1, h)))))

def todos.named(td: List<&2, Dr.Todo>, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +u: Nat, +lo: Nat, g: K1.Yes(S.Todos.go_down(td, u, lo))) -> Li.Named(B.Todos.specs(td, Dr.Ctx{o, d, ns}), o, lo):
  match td:
    case Nil{}:
      Unit{}
    case Con{Dr.Todo{+v, _}, +rest}:
      +h = {K1.and.r(Nat.is_eq(u, 1n+v), S.Todos.go_down(rest, v, lo), g) : K1.Yes(S.Todos.go_down(rest, v, lo))}
      ((v, ({==}, down.le(rest, v, lo, h))), todos.named(rest, o, d, ns, v, lo, h))

# What the program says of them
# -----------------------------

def gives.of(t: Dr.Tpl, -b: Unit -> Bool, e: K1.No(b(Unit{}))) -> K1.No(N.Tpl.gives(Some{t}, b)):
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
  (a, (b, ((%Equal.sym(D.Fit, D.Specs.gets(ts, f), D.Fit.terms{}, b) : K1.No(D.Fit.waits(_)); {==}),
    (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.find(ts, f), Some{t}, a) : {N.Tpl.gives(_, z => N.Specs.gives(ts, f)) == False{} : Bool}; gives.of(t, z => N.Specs.gives(ts, f), c)))))

# a def that waits for more than u arguments has the template of value(k,u) itself
def own.value(+ds: List<&2, Bk.Def>, +ts: List<&2, D.Spec>, +k: List<&2, Word(8n)>, +u: Nat, +t: Dr.Tpl, +v: {D.Value.tpl(D.args.of(ds, k), k, u) == None{} : Maybe<&2, Dr.Tpl>}, h: F.At(ts, Nt.Fn.def{Nt.Side.value{}, k, u}, t, D.Fit.terms{}, False{})) ->
  S.Own(D.Env{ds, ts}, Nt.Fn.def{Nt.Side.value{}, k, u}, t):
  (a, (_, c)) = h
  +f = {Nt.Fn.def{Nt.Side.value{}, k, u} : Nt.Fn}
  +a2 = {(%Equal.sym(Maybe<&2, Dr.Tpl>, D.Value.tpl(D.args.of(ds, k), k, u), None{}, v) : {D.Tpl.or(_, z => D.Spec.find(ts, f)) == Some{t} : Maybe<&2, Dr.Tpl>}; a) : {D.Spec.at(D.Env{ds, ts}, f) == Some{t} : Maybe<&2, Dr.Tpl>}}
  (a2, ({==}, ({==}, (%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(D.Env{ds, ts}, f), Some{t}, a2) : {N.Tpl.gives(_, z => N.Specs.gives(ts, f)) == False{} : Bool}; gives.of(t, z => N.Specs.gives(ts, f), c)))))
