# names for the terms that the proofs of this area write again and again

import Base
import ../../../Book/impl.bend as Im
import ../../Names/impl.bend as Im2
import ../../Build/impl.bend as Im3
import ../../Code/impl.bend as Im4
import ../../Flow/impl.bend as Im5
import ../impl.bend as Im6
import ../../Native/impl.bend as Im7
import ../../Build/program.bend as Pr
import ../../../Program/impl.bend as Im8
import ../../Face/impl.bend as Im9
import ../../Flow/spec.bend as Sp
import ../../Naive/impl.bend as Im10
import ../../Naive/turns.bend as Tu
import ../../Levels/impl.bend as Im11
import ../../Flat/impl.bend as Im12
import ../../Prims/impl.bend as Im13
import ../../../Shared/shared.bend as Sh
import ../../Naive/spec.bend as Sp2

def kinds.Tab(ks: Im6.Kinds()) -> Im6.Tab:
  Im6.Tab.kinds(ks, Im6.Tab{Im6.Ix.tip{}, 0n, 0n})

def value.ds(i: Im9.Info, d: Im4.Def) -> List<&2, Im5.Block>:
  Im12.Def.value(Im6.Info.ds(i), d)

def length.of5(i: Nat) -> Nat:
  List.length(&2, Im5.Atom, Im12.Vals.atoms(i))

def ret.imm() -> Im5.Code:
  Im5.Code.ret{Im5.Atom.imm{Im5.Val.rfl{}}}

def next.mat(a: Im4.Atom, k: List<&2, Word(8n)>, h1: Im4.Code, m1: Im4.Code, xs: Im4.Val, kf: List<&2, Im4.Frame>) -> Im4.Step:
  Im4.Step.next{Im4.State{Im4.Code.mat{a, k, h1, m1}, xs, kf}}

def find.fn(rest: List<&2, Im5.Block>, h: Im7.Home, v: Nat) -> Maybe<&2, Im5.Block>:
  Im5.Block.find(rest, Im7.Home.fn(h, v))

def run.shaped(n0: Nat, +cx: Im6.Ctx, t: Im6.Tpl, s: Im6.St, a: Im5.Atom, k: List<&2, Word(8n)>, v: Nat, y: Nat, z: Nat, j: Nat, w1: Im6.World, c: Im6.Chooser) -> Im6.Driven:
  Im6.Drive.run(n0, cx, t, Im6.World.next(cx, Im6.St.shaped(s, a, k, v, y, z, j), w1), c)

def next.snoc(f: Im4.Code, X: Im4.Val, y: Im4.Val, kf: List<&2, Im4.Frame>) -> Im4.Step:
  Im4.Step.next{Im4.State{f, Im4.Val.snoc(X, y), kf}}

def vals.args(ds: List<&2, Bool>) -> Nat:
  Im6.Tab.vals(Im6.Tab.args(List.length(&2, Bool, ds)))

def append.of4(as: List<&2, Im5.Atom>, bs: List<&2, Im5.Atom>) -> List<&2,  Im5.Atom>:
  List.append(&2, Im5.Atom, as, bs)

def length.of4(bs0: List<&2, Im5.Block>) -> Nat:
  List.length(&2, Im5.Block, bs0)

def State.stuck(env: Im5.Val) -> Im5.State:
  Im5.State{Im5.Code.stuck{}, env, Nil{}}

def snoc.con(X: Im4.Val, v: Im4.Val, w: Im4.Val) -> Im4.Val:
  Im4.Val.snoc(X, Im4.Val.con{v, w})

def is_num.look(t: Im6.Tab, p: Im6.Sym) -> Bool:
  Im6.Look.is_num(Im6.Tab.look(t, p))

def con.val(j: Im7.Number) -> Im5.Val:
  Im5.Val.con{Im5.Number.val(j), Im5.Val.nil{}}

def lab.quan(q: Im.Quan) -> Im4.Val:
  Im4.Val.lab{Im4.Name.quan(Im4.Quan.is_dead(q))}

def snoc.nam(l: Im6.Sym, d: Bool) -> Im6.Sym:
  Im6.Args.snoc(l, d, Im6.Sym.nam{0n})

def of.bytes(i: List<&2, Word(8n)>) -> Im4.Val:
  Sp2.Val.of(Im8.Program.bytes(i))

def append.of3(new: List<&2, Im6.Todo>, td: List<&2, Im6.Todo>) -> List<&2,  Im6.Todo>:
  List.append(&2, Im6.Todo, new, td)

def call.defs(ns: Im6.Infos, i: Im9.Info, d: Im4.Def) -> List<&2, Im5.Block>:
  Im12.Def.call(Im6.Infos.defs(ns), Im6.Info.ds(i), d)

def of.size(p: Nat, d: Im4.Def) -> Im6.Oracle:
  Im6.Oracle.of(1n+p, Im9.Def.size(d))

def values.Ctx(+d: Im4.Def, i: Im9.Info, ns: Im6.Infos, p: Nat) -> Im6.Blocks:
  Im6.Def.values(d, i, Im6.Ctx{Im6.Val.home(d), d, ns}, of.size(p, d), Im6.Acts.of(Im9.Def.size(d)))

def step.blocks(p: Sp.Prog, k: Maybe<&2, Im5.Val>, i: List<&2, Word(8n)>) -> Im5.Step:
  Im5.State.step(Sp.Prog.blocks(p), Sp.Turn.start(k, i))

def is_eq.is_dead(q0: Bool, q: Im.Quan) -> Bool:
  Sh.Bool.is_eq(q0, Im4.Quan.is_dead(q))

def name.ren(+k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Im13.Ren.name(Im13.Px.ren(Im13.Px.of(k)), k)

def def.call(j: List<&2, Word(8n)>) -> Im7.Fn:
  Im7.Fn.def{Im7.Side.call{}, j, 0n}

def entry.ds(i: Im9.Info, d: Im4.Def) -> Im6.Tpl:
  Im6.Def.entry(Im6.Info.ds(i), Im6.Def.code(d))

def snoc.snoc(X: Im4.Val, v: Im4.Val, vs: Im4.Val) -> Im4.Val:
  Im4.Val.snoc(Im4.Val.snoc(X, v), vs)

def Ent.loc(j: Nat, so: Im6.Sort) -> Im6.Ent:
  Im6.Ent{Some{Im5.Atom.loc{j}}, Im6.Node.any{}, so, None{}}

def opt.calls(+d: Im4.Def, +i: Im9.Info, +ns: Im6.Infos, p: Nat) -> Im6.Opt:
  Im6.Blocks.opt(Im6.Def.calls(d, i, Im6.Ctx{Im6.Def.home(d), d, ns}, Im6.Oracle.of(1n+p, Im9.Def.size(d)), Im6.Acts.of(Im9.Def.size(d))), u => Im12.Def.call(Im6.Infos.defs(ns), Im6.Info.ds(i), d))

def list.of2(e: Im11.Levels<(Im6.Sym)>) -> List<&2, (Im6.Sym)>:
  Im11.Levels.list(Im6.Sym, e, Nil{})

def st.val(y: Im6.Sym, f: Im4.Code, vs: List<&2, Im6.Sym>, mk: Im6.Mark, fs: List<&2, Im6.Fr>, t: Im6.Tab, o: Im6.Mode) -> Im6.St:
  Im6.St{Im6.Run.val{y}, Con{Im6.Fr{f, vs, mk}, fs}, t, o}

def lab.unit() -> Im4.Val:
  Im4.Val.lab{Im8.Program.name.unit()}

def run.code(n: Nat, +ds: List<&2, Im.Def>, k: Maybe<&2, Im4.Val>, i: List<&2, Word(8n)>) -> Im4.Step:
  Im4.State.run(n, Im10.Book.code(ds), Tu.Turn.start(k, ds, i))

def tup.lab(rq: Im.Quan, j: List<&2, Word(8n)>, b: Im4.Val) -> Im4.Val:
  Im4.Val.tup{rq, Im4.Val.lab{j}, b}

def turn.blocks(m: Nat, p: Sp.Prog, k: Maybe<&2, Im5.Val>, i: List<&2, Word(8n)>) -> Sp.Turn:
  Sp.Flow.turn(m, Sp.Prog.blocks(p), k, i)

def st.code(c: Im4.Code, e: List<&2, Im6.Sym>, fs: List<&2, Im6.Fr>, t: Im6.Tab, o: Im6.Mode) -> Im6.St:
  Im6.St{Im6.Run.code{c, e}, fs, t, o}

def bind.set(+t: Im6.Tab, i: Nat, e0: Im6.Ent) -> Im6.Tab:
  Im6.Tab.bind(Im6.Tab.set(t, i, Im6.Ent.with(e0, Im6.Node.norm{Im5.Atom.loc{Im6.Tab.vals(t)}})))

def def.value(j: List<&2, Word(8n)>) -> Im7.Home:
  Im7.Home.def{Im7.Side.value{}, j}

def length.of3(i: Im9.Info) -> Nat:
  List.length(&2, Bool, Im6.Info.ds(i))

def is_at.fn(b: Im5.Block, h: Im7.Home, v: Nat) -> Bool:
  Im5.Block.is_at(b, Im7.Home.fn(h, v))

def add.of2(ds: List<&2, Im.Def>) -> Nat:
  Nat.add(U32.to_nat(262144), Nat.mul(4n, Im8.Form.size.defs(ds)))

def length.of2(ks: List<&2, Maybe<&2, Im7.Num>>) -> Nat:
  List.length(&2, Maybe<&2, Im7.Num>, ks)

def homes.homes(h: Im5.Code, m: Im5.Code, r: List<&2, Im7.Home>) -> List<&2, Im7.Home>:
  Pr.Code.homes(h, Pr.Code.homes(m, r))

def homes.homes2(a: Im5.Atom, h: Im5.Code, m: Im5.Code, r: List<&2, Im7.Home>) -> List<&2, Im7.Home>:
  Pr.Atom.homes(a, homes.homes(h, m, r))

def con.lab(d: Bool, x: Im4.Val) -> Im4.Val:
  Im4.Val.con{Im4.Val.lab{Im4.Name.quan(d)}, Im4.Val.con{x, Im4.Val.nil{}}}

def tup.Q1(a: Im4.Val, b: Im4.Val) -> Im4.Val:
  Im4.Val.tup{Im.Quan.Q1{}, a, b}

def ask.Q1(j: List<&2, Word(8n)>, c: Im4.Val, k: Im4.Val, v: Im4.Val) -> Tu.Turn:
  Tu.Val.ask(Im4.Val.tup{Im.Quan.Q1{}, Im4.Val.lab{j}, Im4.Val.tup{Im.Quan.Q1{}, c, tup.Q1(k, v)}})

def ask.tup(j: List<&2, Word(8n)>, c: Im4.Val, v: Im4.Val) -> Tu.Turn:
  Tu.Val.ask(Im4.Val.tup{Im.Quan.Q1{}, Im4.Val.lab{j}, tup.Q1(c, v)})

def run.next(p: Nat, +cx: Im6.Ctx, t: Im6.Tpl, s: Im6.St, w: Im6.World, c: Im6.Chooser) -> Im6.Driven:
  Im6.Drive.run(p, cx, t, Im6.World.next(cx, s, w), c)

def fork.arm(+a: Im5.Atom, +k: List<&2, Word(8n)>, +q: Nat, o: Im5.Code, +p: Nat, +cx: Im6.Ctx, +t: Im6.Tpl, s: Im6.St, x: Nat, y: Nat, z: Nat, w1: Im6.World, h: Im6.Chooser, m: Im6.St) -> Im6.Driven:
  Im6.Driven.fork(Im6.Fork.arm{a, k, q}, o, run.shaped(p, cx, t, s, a, k, x, y, z, q, w1, h), w2 => h2 => run.next(p, cx, t, m, w2, h2))

def next.State(c: Im4.Code, Y: Im4.Val, fs: List<&2, Im4.Frame>) -> Im4.Step:
  Im4.Step.next{Im4.State{c, Y, fs}}

def append.of2(xs: List<&2, Im5.Block>, ys: List<&2, Im5.Block>) -> List<&2,  Im5.Block>:
  List.append(&2, Im5.Block, xs, ys)

def con.con(x: Im4.Val, r: Im4.Val) -> Im4.Val:
  Im4.Val.con{x, Im4.Val.con{r, Im4.Val.nil{}}}

def get.of(k: List<&2, Word(8n)>, ds: List<&2, Im.Def>) -> Maybe<&2, (Im.Def)>:
  Im2.Trie.get(Im.Def, k, Im3.Defs.of(ds))

