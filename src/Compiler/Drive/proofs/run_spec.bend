# Drive: from acts that are right to a program that is right
# ===========================================================
#
# The laws of the package "runs": the code that Drive.run writes does what its acts say;
# so each block that the optimizer makes of a def is right (run.bend); and where a block
# ends, the next one starts right.

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../../Build/proofs/whole.bend as Bw
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./run.bend as N
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te
import ../../Flat/proofs/terms.bend as Te2

# LAW: K is never wrong in a turn of a session, and takes each value for what it is
law run.sane:
  for +x: R.Cx
  for r: N.Real(x)
  for +n: Nat
  A.Sane(x, n)

# What the optimizer knows
# ------------------------
#
# What Build gives it for the side s of the def d, a def of the book ds.

def Def.code(+ds: List<&2, Bk.Def>, d: Bk.Def) -> Cd.Def:
  Bd.Def.code(Bw.Book.found(ds), Nv.Sigs.of(ds), d)

def name.code(ds: List<&2, Bk.Def>, d: Bk.Def) -> List<&2, Word(8n)>:
  Cd.Def.name(Def.code(ds, d))

def def.call(ds: List<&2, Bk.Def>, d: Bk.Def) -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, name.code(ds, d)}

def def.value(ds: List<&2, Bk.Def>, d: Bk.Def) -> Nt.Home:
  Nt.Home.def{Nt.Side.value{}, name.code(ds, d)}


def size.code(ds: List<&2, Bk.Def>, d: Bk.Def) -> Nat:
  Fc.Def.size(Def.code(ds, d))


def of.size(p: Nat, ds: List<&2, Bk.Def>, d: Bk.Def) -> Dr.Oracle:
  Dr.Oracle.of(1n+p, Fc.Def.size(Def.code(ds, d)))


def Defs.ifaces(+ds: List<&2, Bk.Def>) -> Nm.Trie<Bd.Iface>:
  Bd.Defs.ifaces(ds, Bw.Book.found(ds), Nv.Sigs.of(ds), Bd.Defs.of(ds))

def Def.info(+ds: List<&2, Bk.Def>, d: Bk.Def) -> Fc.Info:
  Bd.Iface.info(Nm.Trie.get(Bd.Iface, Bd.Def.name(d), Defs.ifaces(ds)))

def length.info(ds: List<&2, Bk.Def>, d: Bk.Def) -> Nat:
  List.length(&2, Bool, Dr.Info.ds(Def.info(ds, d)))


def Def.ctx(+ds: List<&2, Bk.Def>, s: Nt.Side, +d: Bk.Def) -> Dr.Ctx:
  Dr.Ctx{Nt.Home.def{s, Cd.Def.name(Def.code(ds, d))}, Def.code(ds, d),
    Dr.Info.own(Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d), Defs.ifaces(ds))), Def.info(ds, d), Def.code(ds, d))}

def ctx.call(ds: List<&2, Bk.Def>, d: Bk.Def) -> Dr.Ctx:
  Def.ctx(ds, Nt.Side.call{}, d)

def calls.code(+ds: List<&2, Bk.Def>, +d: Bk.Def, p: Nat) -> Dr.Blocks:
  Dr.Def.calls(Def.code(ds, d), Def.info(ds, d), ctx.call(ds, d), of.size(p, ds, d), Dr.Acts.of(size.code(ds, d)))


def ctx.value(ds: List<&2, Bk.Def>, d: Bk.Def) -> Dr.Ctx:
  Def.ctx(ds, Nt.Side.value{}, d)


def values.code(+ds: List<&2, Bk.Def>, +d: Bk.Def, p: Nat) -> Dr.Blocks:
  Dr.Def.values(Def.code(ds, d), Def.info(ds, d), Def.ctx(ds, Nt.Side.value{}, d), Dr.Oracle.of(1n+p, Fc.Def.size(Def.code(ds, d))), Dr.Acts.of(Fc.Def.size(Def.code(ds, d))))


# d is the def k of the book ds
def Def.at(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -d: Bk.Def) -> Data:
  {Te.get.of(k, ds) == Some{d} : Maybe<&2, Bk.Def>}

# cx is what Build gives the optimizer for a def of the book of E, or the same for a loop
def Ctx.made(-cx: Dr.Ctx, +E: D.Env) -> Data:
  Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Bk.Def, d => Sigma<&2, &2, Nt.Side, s => Sigma<&2, &2, Dr.Loop, l =>
    K1.P2(Def.at(D.Env.book(E), k, d), {cx == Dr.Ctx.with(Def.ctx(D.Env.book(E), s, d), l) : Dr.Ctx})>>>>

# LAW: what Build gives is true
law ctx.made:
  for +cx: Dr.Ctx
  for +E: D.Env
  for h: Ctx.made(cx, E)
  R.Ctx.fits(cx, E)

# Templates and their blocks
# --------------------------

# the block f is one of the optimizer's, and has the template t: it gets values of terms,
# and gives one
def Own(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl) -> Data:
  K1.P4({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, f) == D.Fit.terms{} : D.Fit}, K1.No(N.Fn.waits(E, f)), K1.No(N.Fn.gives(E, f)))

# E has the blocks td, which the optimizer made with cx
def Todos.own(td: List<&2, Dr.Todo>, -cx: Dr.Ctx, -E: D.Env) -> Data:
  match td:
    case Nil{}:
      Unit
    case Con{Dr.Todo{u, t}, rest}:
      K1.P2(Own(E, Dr.Ctx.fn(cx, u), t), Todos.own(rest, cx, E))

# E has the block where the calls of each def go, the optimizer's or the plain one. It gets
# values of terms
def Entries(-E: D.Env) -> Type:
  @+k: List<&2, Word(8n)> -> @+d: Cd.Def -> @e: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>} ->
    K1.P3({D.Spec.at(E, Nt.Fn.call(k)) == Some{R.Call.tpl(d, E, k)} : Maybe<&2, Dr.Tpl>}, K1.No(N.Fn.gives(E, Nt.Fn.call(k))), {D.Fn.gets(E, Nt.Fn.call(k)) == D.Fit.terms{} : D.Fit})

def Todos.find.if(hit: Bool, t: Dr.Tpl, rest: Unit -> Maybe<&2, Dr.Tpl>) -> Maybe<&2, Dr.Tpl>:
  match hit:
    case True{}:
      Some{t}
    case False{}:
      rest(Unit{})

# the template of the block u
def Todos.find(td: List<&2, Dr.Todo>, +u: Nat) -> Maybe<&2, Dr.Tpl>:
  match td:
    case Nil{}:
      None{}
    case Con{Dr.Todo{v, t}, rest}:
      Todos.find.if(Nat.is_eq(v, u), t, z => Todos.find(rest, u))

# the numbers of td go down from u, without u, to lo
def Todos.go_down(td: List<&2, Dr.Todo>, u: Nat, +lo: Nat) -> Bool:
  match td:
    case Nil{}:
      Nat.is_eq(u, lo)
    case Con{Dr.Todo{+v, _}, rest}:
      Bool.and(Nat.is_eq(u, 1n+v), Todos.go_down(rest, v, lo))

def Memo.fits(m: Dr.Memo, -td: List<&2, Dr.Todo>) -> Data:
  match m:
    case Dr.Memo.tpl{t, Some{u}}:
      {Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>}
    case _:
      Unit

def Memo.fit(ms: List<&2, Dr.Memo>, -td: List<&2, Dr.Todo>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{m, rest}:
      K1.P2(Memo.fits(m, td), Memo.fit(rest, td))

def Memos.fit(ms: Dr.Memos, -td: List<&2, Dr.Todo>) -> Data:
  match ms:
    case Dr.Memos.none{}:
      Unit
    case Dr.Memos.node{_, ms0, lo, hi}:
      K1.P3(Memo.fit(ms0, td), Memos.fit(lo, td), Memos.fit(hi, td))
    case Dr.Memos.more{_, eq, lo, hi}:
      K1.P3(Memos.fit(eq, td), Memos.fit(lo, td), Memos.fit(hi, td))

def Plain.fits(pl: Maybe<&2, Nat>, -td: List<&2, Dr.Todo>, -t: Dr.Tpl) -> Data:
  match pl:
    case Some{u}:
      {Todos.find(td, u) == Some{Dr.Tpl.plain(t)} : Maybe<&2, Dr.Tpl>}
    case None{}:
      Unit

def World.todos(w: Dr.World) -> List<&2, Dr.Todo>:
  match w:
    case Dr.World{_, _, td, _, _}:
      td

def find.todos(w: Dr.World, u: Nat) -> Maybe<&2, Dr.Tpl>:
  Todos.find(World.todos(w), u)


def Yes.go_down(-w: Dr.World, -lo: Nat) -> Data:
  K1.Yes(Todos.go_down(World.todos(w), Dr.World.count(w), lo))


# what w says of the blocks is true: their numbers, from lo on, the templates that have
# one, and the plain version of the block of the template t
def World.fits(w: Dr.World, -t: Dr.Tpl, -lo: Nat) -> Data:
  match w:
    case Dr.World{u, ms, td, _, pl}:
      K1.P3(K1.Yes(Todos.go_down(td, u, lo)), Memos.fit(ms, td), Plain.fits(pl, td, t))

# w2 has the blocks of w, and perhaps more
def World.grows(-w: Dr.World, -w2: Dr.World) -> Data:
  Sigma<&2, &2, List<&2, Dr.Todo>, td => {World.todos(w2) == List.append(&2, Dr.Todo, td, World.todos(w)) : List<&2, Dr.Todo>}>

# LAW: equal templates are the same
law tpl.same:
  for +a: Dr.Tpl
  for +b: Dr.Tpl
  for h: K1.Yes(Dr.Tpl.is_eq(a, b))
  {a == b : Dr.Tpl}

# LAW: the number that a template gets is that of its block
law place.fits:
  for +w: Dr.World
  for +h: Dr.Tpl
  for +t: Dr.Tpl
  for +lo: Nat
  for f: World.fits(w, t, lo)
  for +u: Nat
  for +w2: Dr.World
  for e: {Dr.World.place(w, h) == Dr.Placed{u, w2} : Dr.Placed}
  K1.P3(World.fits(w2, t, lo), World.grows(w, w2), {Todos.find(World.todos(w2), u) == Some{h} : Maybe<&2, Dr.Tpl>})

# Shared states
# -------------

# LAW: a look into the memos only makes some memos
law recall.fits:
  for +s: Dr.St
  for +w: Dr.World
  for +t: Dr.Tpl
  for +lo: Nat
  for f: World.fits(w, t, lo)
  for +a: Dr.Act
  for +w2: Dr.World
  for e: {Dr.World.recall(s, w) == Dr.Acted{a, w2} : Dr.Acted}
  K1.P2(World.fits(w2, t, lo), {World.todos(w2) == World.todos(w) : List<&2, Dr.Todo>})

# LAW: what a second path does with a shared state is right
law recall.ok:
  for +x: R.Cx
  for +s: Dr.St
  for +env: Fl.Val
  for h: R.Right(s, x, env)
  for +w: Dr.World
  for +a: Dr.Act
  for +w2: Dr.World
  for e: {Dr.World.recall(s, w) == Dr.Acted{a, w2} : Dr.Acted}
  R.Act.is(a, x, env)

# Runs
# ----

def Driven.is(-r: Dr.Driven, -c: Fl.Code, -w: Dr.World, -h: Dr.Chooser) -> Data:
  {r == Dr.Driven{Some{c}, w, h} : Dr.Driven}

# LAW: what Drive.run says of the blocks is true
law run.fits:
  for +n: Nat
  for +cx: Dr.Ctx
  for +t: Dr.Tpl
  for +a: Dr.Act
  for +w: Dr.World
  for +h: Dr.Chooser
  for +lo: Nat
  for f: World.fits(w, t, lo)
  for +c: Fl.Code
  for +w2: Dr.World
  for +h2: Dr.Chooser
  for e: Driven.is(Dr.Drive.run(n, cx, t, Dr.Acted{a, w}, h), c, w2, h2)
  K1.P2(World.fits(w2, t, lo), World.grows(w, w2))

# Rounds
# ------
#
# The code of a block can ask for more templates. The rounds end when each one has its
# block, so the blocks after the first ones are those of World.todos, in their order.

# b is the block u of the template t: the optimizer wrote its code on the way to the
# world w. lo: how many blocks came first
def Block.made(-b: Fl.Block, -u: Nat, -t: Dr.Tpl, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World) -> Data:
  Sigma<&2, &2, Fl.Code, c => Sigma<&2, &2, Dr.World, w1 => Sigma<&2, &2, Dr.Chooser, h1 => Sigma<&2, &2, Dr.World, w2 => Sigma<&2, &2, Dr.Chooser, h2 =>
    K1.P4({b == Dr.Tpl.block(t, Dr.Ctx.fn(cx, u), c) : Fl.Block}, World.fits(Dr.World.plain(w1, None{}), t, lo), Driven.is(Dr.Tpl.drive(t, cx, w1, h1), c, w2, h2), World.grows(w2, w))>>>>>

# the blocks bs are those of the templates td
def Blocks.made(bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World) -> Data:
  match bs td:
    case Nil{} Nil{}:
      Unit
    case Con{b, bs2} Con{Dr.Todo{u, t}, td2}:
      K1.P2(Block.made(b, u, t, cx, lo, w), Blocks.made(bs2, td2, cx, lo, w))
    case _ _:
      Empty

# LAW: at the end of the rounds, each template has its block after the first blocks bs0
law rounds.made:
  for +n: Nat
  for +cx: Dr.Ctx
  for +lo: Nat
  for +bs0: List<&2, Fl.Block>
  for +w0: Dr.World
  for +h0: Dr.Chooser
  for +t: Dr.Tpl
  for f: World.fits(Dr.World.plain(w0, None{}), t, lo)
  for +bs: List<&2, Fl.Block>
  for +w: Dr.World
  for +h: Dr.Chooser
  for e: {Dr.Rounds.run(n, cx, lo, Dr.Blocks{Some{bs0}, w0, h0}) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}
  exs new: List<&2, Fl.Block>
  K1.P3({bs == List.append(&2, Fl.Block, new, bs0) : List<&2, Fl.Block>}, World.grows(w0, w), Blocks.made(new, World.todos(w), cx, lo, w))

# lo: how many blocks came first. The block 0 of the calls of a def is one of them: it
# starts only where K has the arguments in one list too (N.Called)
def Ctx.after(cx: Dr.Ctx, lo: Nat) -> Bool:
  match cx:
    case Dr.Ctx{Nt.Home.def{Nt.Side.call{}, _}, _, _}:
      Nat.is_lt(0n, lo)
    case _:
      True{}

# LAW: in the block f of the template t, which started with the values env0, the code of an
# act that is right does what K does
law run.ok:
  for +n: Nat
  for +cx: Dr.Ctx
  for +t: Dr.Tpl
  for +a: Dr.Act
  for +w: Dr.World
  for +h: Dr.Chooser
  for +lo: Nat
  for after: K1.Yes(Ctx.after(cx, lo))
  for f: World.fits(w, t, lo)
  for +c: Fl.Code
  for +w2: Dr.World
  for +h2: Dr.Chooser
  for e: Driven.is(Dr.Drive.run(n, cx, t, Dr.Acted{a, w}, h), c, w2, h2)
  for +x: R.Cx
  for +real: N.Real(x)
  for +made: Ctx.made(cx, R.Cx.env(x))
  for own: Todos.own(World.todos(w2), cx, R.Cx.env(x))
  for calls: Entries(R.Cx.env(x))
  for pl: {R.Cx.plain(x) == T.Tpl.has_plain(t) : Bool}
  for +env0: Fl.Val
  for +fs: List<&2, Fl.Frame>
  for start: R.Starts(t, x, env0, fs)
  for takes: K1.Yes(N.Stack.takes(R.Cx.env(x), fs, False{}))
  for +env: Fl.Val
  for more: T.Longer(env0, env)
  for right: R.Act.is(a, x, env)
  for +g: Nt.Fn
  for +p: Fs.Prog
  N.Runs(p, x, R.Cx.start(x), N.Rank.of(g, t), Fl.State{c, env, fs})

# Blocks
# ------

# LAW: the code that the optimizer writes for a template does what K does
law tpl.ok:
  for +t: Dr.Tpl
  for +cx: Dr.Ctx
  for +w: Dr.World
  for +h: Dr.Chooser
  for +lo: Nat
  for after: K1.Yes(Ctx.after(cx, lo))
  for f: World.fits(Dr.World.plain(w, None{}), t, lo)
  for +c: Fl.Code
  for +w2: Dr.World
  for +h2: Dr.Chooser
  for e: Driven.is(Dr.Tpl.drive(t, cx, w, h), c, w2, h2)
  for +E: D.Env
  for made: Ctx.made(cx, E)
  for own: Todos.own(World.todos(w2), cx, E)
  for calls: Entries(E)
  for +g: Nt.Fn
  for mine: Own(E, g, t)
  for +p: Fs.Prog
  N.Block.right(p, E, g, t, c)

# b is the block u of the list bs, which has the last one first
def Block.at(-bs: List<&2, Fl.Block>, -u: Nat, -b: Fl.Block) -> Data:
  {List.get(&2, Fl.Block, Fa.Blocks.rev(bs, Nil{}), u) == Some{b} : Maybe<&2, Fl.Block>}

# b is the block f of the program p, and does what K does
def Block.done(-p: Fs.Prog, -E: D.Env, -f: Nt.Fn, -b: Fl.Block) -> Type:
  Sigma<&1, &1, Dr.Tpl, t => Sigma<&1, &1, Fl.Code, c =>
    Sigma<&1, &1, K1.P2(Own(E, f, t), {b == Dr.Tpl.block(t, f, c) : Fl.Block}), _ => N.Block.right(p, E, f, t, c)>>>

# the first block of the calls of the def d
def Call.entry(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> Dr.Tpl:
  Dr.Def.entry(Dr.Info.ds(Def.info(ds, d)), Dr.Def.code(Def.code(ds, d)))

# LAW: each block that the optimizer makes for the calls of a def does what K does
law calls.ok:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +d: Bk.Def
  for at: Def.at(ds, k, d)
  for +o: Dr.Oracle
  for +z: Nat
  for +bs: List<&2, Fl.Block>
  for +w: Dr.World
  for +h: Dr.Chooser
  for e: {Dr.Def.calls(Def.code(ds, d), Def.info(ds, d), Def.ctx(ds, Nt.Side.call{}, d), o, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}
  for +E: D.Env
  for book: {D.Env.book(E) == ds : List<&2, Bk.Def>}
  for own: Todos.own(World.todos(w), Def.ctx(ds, Nt.Side.call{}, d), E)
  for first: Own(E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, Call.entry(ds, d))
  for calls: Entries(E)
  for +p: Fs.Prog
  for +u: Nat
  for +b: Fl.Block
  for has: Block.at(bs, u, b)
  Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, k, u}, b)

# the function that the def d is on its first u arguments is a block of the optimizer
def Values.own(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -d: Bk.Def, -E: D.Env) -> Type:
  @+u: Nat -> @+t: Dr.Tpl -> @e: {D.Value.tpl(Dr.Info.ds(Def.info(ds, d)), k, u) == Some{t} : Maybe<&2, Dr.Tpl>} -> Own(E, Nt.Fn.def{Nt.Side.value{}, k, u}, t)

# LAW: the same for the value of a def
law values.ok:
  for +ds: List<&2, Bk.Def>
  for +k: List<&2, Word(8n)>
  for +d: Bk.Def
  for at: Def.at(ds, k, d)
  for +o: Dr.Oracle
  for +z: Nat
  for +bs: List<&2, Fl.Block>
  for +w: Dr.World
  for +h: Dr.Chooser
  for e: {Dr.Def.values(Def.code(ds, d), Def.info(ds, d), Def.ctx(ds, Nt.Side.value{}, d), o, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}
  for +E: D.Env
  for book: {D.Env.book(E) == ds : List<&2, Bk.Def>}
  for own: Todos.own(World.todos(w), Def.ctx(ds, Nt.Side.value{}, d), E)
  for first: Values.own(ds, k, d, E)
  for calls: Entries(E)
  for +p: Fs.Prog
  for +u: Nat
  for +b: Fl.Block
  for has: Block.at(bs, u, b)
  Block.done(p, E, Nt.Fn.def{Nt.Side.value{}, k, u}, b)

# From block to block
# -------------------

def Frames.homes(fs: List<&2, Fl.Frame>) -> List<&2, Nt.Home>:
  match fs:
    case Nil{}:
      fs
    case Con{Fl.Frame{f, vs}, rest}:
      Con{Bp.Fn.home(f), Bp.Val.homes(vs, Frames.homes(rest))}

# the homes of the functions that a state names
def State.homes(s: Fl.State) -> List<&2, Nt.Home>:
  match s:
    case Fl.State{c, e, fs}:
      Bp.Code.homes(c, Bp.Val.homes(e, Frames.homes(fs)))

def Prog.parts(p: Fs.Prog) -> List<&2, Fs.Part>:
  match p:
    case Fs.Prog{_, ps}:
      ps

def Yes.has(-p: Fs.Prog, -k: List<&2, Word(8n)>) -> Data:
  K1.Yes(Fs.Parts.has(Prog.parts(p), Te2.def.tree2(k)))


# the program p has each home that s names and that has a def in bk
def Within(-s: Fl.State, -bk: Nm.Trie<Bk.Def>, -p: Fs.Prog) -> Data:
  K1.Yes(Bp.Homes.within(State.homes(s), bk, Prog.parts(p)))

def Step.within(s: Fl.Step, -bk: Nm.Trie<Bk.Def>, -p: Fs.Prog) -> Data:
  match s:
    case Fl.Step.next{t}:
      Within(t, bk, p)
    case _:
      Unit

# LAW: a run of a closed program only names what the program has
law step.within:
  for +p: Fs.Prog
  for +bk: Nm.Trie<Bk.Def>
  for closed: K1.Yes(Bp.Prog.is_closed(p, bk))
  for +s: Fl.State
  for h: Within(s, bk, p)
  Step.within(Fl.State.step(Fs.Prog.blocks(p), s), bk, p)

# the defs of the book of E, by their names
def Env.names(E: D.Env) -> Nm.Trie<Bk.Def>:
  Bd.Defs.of(D.Env.book(E))

# the program has the block of each template of E, when it has its home
def Has(-p: Fs.Prog, -E: D.Env) -> Type:
  @+f: Nt.Fn -> @+t: Dr.Tpl -> @h: K1.Yes(Bp.Homes.within([Bp.Fn.home(f)], Env.names(E), Prog.parts(p))) -> @e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>} ->
    Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}>

# s is the start of a block of the rank q, and K is there after m steps
def Starts.at(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -m: Nat, -q: Nat) -> Data:
  Sigma<&2, &2, Nt.Fn, f => Sigma<&2, &2, Dr.Tpl, t => Sigma<&2, &2, Fl.Code, c => Sigma<&2, &2, Fl.Val, env => Sigma<&2, &2, List<&2, Fl.Frame>, fs => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
    K1.P4({s == Fl.State{c, env, fs} : Fl.State}, {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}, {q == N.Rank.of(f, t) : Nat}, N.Begins(f, t, x, m, env, fs, kf))>>>>>>

# s runs an unevaluated value, as Fl.Step.eval and Fl.Step.apply make it, and so does K
# after m steps
def Evals.at(-s: Fl.State, -x: R.Cx, -m: Nat) -> Data:
  Sigma<&2, &2, Fl.Val, v => Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, List<&2, Fl.Frame>, fs => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
    R.P5({s == Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, fs} : Fl.State}, R.is.den(x, v, u), K1.Yes(Ks.Val.is_term(u)),
      N.Below.env(x, fs, kf), {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{u, Cd.Val.nil{}}, kf}} : Cd.Step})>>>>

# the step s of the program is right, and later than a block of the rank q that started
# where K is after n steps
def Step.right(s: Fl.Step, -p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat) -> Data:
  match s:
    case Fl.Step.next{t}:
      Sigma<&2, &2, Nat, m => Sigma<&2, &2, Nat, r => K1.P2(K1.Yes(N.Later(n, m, q, r)), K1.Alt(Starts.at(t, p, x, m, r), Evals.at(t, x, m)))>>
    case Fl.Step.done{v}:
      Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.Val, u => K1.P3(R.is.den(x, v, u), K1.Yes(Ks.Val.is_term(u)), {R.Cx.at(x, m) == Cd.Step.done{u} : Cd.Step})>>
    case Fl.Step.stuck{}:
      R.Stuck(x)
    case Fl.Step.wrong{}:
      Empty

# LAW: where a block ends right, the next step is right
law end.step:
  for +p: Fs.Prog
  for +x: R.Cx
  for has: Has(p, R.Cx.env(x))
  for real: N.Real(x)
  for +e: Fl.State
  for h: Within(e, Env.names(R.Cx.env(x)), p)
  for +n: Nat
  for +q: Nat
  for r: N.End.right(e, x, n, q)
  Step.right(Fl.State.step(Fs.Prog.blocks(p), e), p, x, n, q)

# LAW: there it holds at most 8 words more than K did
law end.words:
  for +x: R.Cx
  for +e: Fl.State
  for +n: Nat
  for +q: Nat
  for r: N.End.right(e, x, n, q)
  R.Ever(x, Fs.State.words(e))

# LAW: an unevaluated value goes on right
law eval.step:
  for +p: Fs.Prog
  for +x: R.Cx
  for has: Has(p, R.Cx.env(x))
  for real: N.Real(x)
  for +s: Fl.State
  for h: Within(s, Env.names(R.Cx.env(x)), p)
  for +m: Nat
  for r: Evals.at(s, x, m)
  Step.right(Fl.State.step(Fs.Prog.blocks(p), s), p, x, m, 0n)

# after a step or more from the state s, the program is at a step that is right, later than
# a block of the rank q that started where K is after n steps. On the way it holds at most
# 8 words more than K did
def Reaches(-p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, -s: Fl.State) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Fl.Step, r =>
    K1.P3({Fl.State.run(1n+j, Fs.Prog.blocks(p), Fl.Step.next{s}) == r : Fl.Step}, R.Ever(x, Fs.Run.words(1n+j, Fs.Prog.blocks(p), Fl.Step.next{s})), Step.right(r, p, x, n, q))>>

# LAW: from the start of a block that is right, the program goes on to the next one
law block.next:
  for +p: Fs.Prog
  for +x: R.Cx
  for closed: K1.Yes(Bp.Prog.is_closed(p, Env.names(R.Cx.env(x))))
  for has: Has(p, R.Cx.env(x))
  for +real: N.Real(x)
  for +f: Nt.Fn
  for +t: Dr.Tpl
  for +c: Fl.Code
  for b: N.Block.right(p, R.Cx.env(x), f, t, c)
  for +n: Nat
  for +env: Fl.Val
  for +fs: List<&2, Fl.Frame>
  for +kf: List<&2, Cd.Frame>
  for start: N.Begins(f, t, x, n, env, fs, kf)
  for h: Within(Fl.State{c, env, fs}, Env.names(R.Cx.env(x)), p)
  Reaches(p, x, n, N.Rank.of(f, t), Fl.State{c, env, fs})

# The runtime's own frames
# ------------------------

# LAW: the blocks of the runtime that have a template do what K does
law rt.ok:
  for +p: Fs.Prog
  for +E: D.Env
  for +u: Nat
  for +t: Dr.Tpl
  for e: {D.Rt.tpl(u) == Some{t} : Maybe<&2, Dr.Tpl>}
  exs c: Fl.Code
  {Fl.Block.find(Fs.Prog.blocks(p), Nt.Fn.rt{u}) == Some{Dr.Tpl.block(t, Nt.Fn.rt{u}, c)} : Maybe<&2, Fl.Block>} & N.Block.right(p, E, Nt.Fn.rt{u}, t, c)
