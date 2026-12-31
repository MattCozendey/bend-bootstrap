# selection: a call of a function does what Flow does
# ===================================================
#
# The two runs meet where a function is called. There, the low language has a function and
# its words, and Flow is about to do what this function does (Call). A block that is called
# runs in both until it calls the next function, or stops (law block). The rest of the file
# says the same for what the runtime does between two blocks.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./find.bend as F
import ./rel.bend as Re

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# Programs and heaps
# ------------------

# what does not change in a run: the layout of the memory, what is known of it, the most
# pages that it may have, and the program
type Fix is Data:
  Fix{y: Rt.Layout, q: Gc.Lim, max: Nat, st: List<&2, Fl.Block>, ps: List<&2, Fs.Part>}

# the blocks, and their functions
def Fix.bs(x: Fix) -> List<&2, Fl.Block>:
  match x:
    case Fix{_, _, _, st, ps}:
      Fs.Prog.blocks(Fs.Prog{st, ps})

def Fix.fs(x: Fix) -> List<&2, Nt.Fun>:
  match x:
    case Fix{+y, _, _, +st, +ps}:
      F.Prog.funs(y, st, ps)

def Fix.max(x: Fix) -> Nat:
  match x:
    case Fix{_, _, max, _, _}:
      max

def Fix.q(x: Fix) -> Gc.Lim:
  match x:
    case Fix{_, q, _, _, _}:
      q

# the program is well formed, and the layout is one that a collector can use
def Fix.fine(x: Fix) -> Data:
  match x:
    case Fix{+y, _, _, +st, +ps}:
      Gc.And(Gc.Layout.fine(y), Gc.And(F.Named(st, ps), T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})))))

# the words of the memory, the registers and the engine, and the cells of the nursery and of
# the old space
type Here is Data:
  Here{m: List<&2, Nt.Wd>, r: Gc.Regs, g: Hp.Eng, new: List<&2, Gc.Spot>, old: List<&2, Gc.Spot>}

def Here.state(h: Here) -> Nt.State:
  match h:
    case Here{m, r, +g, _, _}:
      Hp.State.of(m, r, g)

def Here.live(x: Fix, h: Here) -> Data:
  match x h:
    case Fix{+y, +q, +max, _, _} Here{+m, +r, +g, +new, +old}:
      Gc.And(Hp.Live(y, q, max, r, g, new, old), Ah.Flats(m, max))

# the word w holds the tree z
def Here.holds(h: Here, z: Gc.Tree, w: Nt.Wd) -> Data:
  match h:
    case Here{+m, _, _, +new, +old}:
      Ah.Holds(z, m, new, old, w)

# the words ws hold the trees of the list zs
def Here.all(h: Here, zs: Gc.Tree, ws: List<&2, Nt.Wd>) -> Data:
  match h:
    case Here{+m, _, _, +new, +old}:
      Ah.Holds.all(zs, m, new, old, ws)

# there is room for a words
def Here.room(h: Here, a: Nat) -> Data:
  match h:
    case Here{_, r, _, _, _}:
      Gc.Regs.room(r, a)

# the heap of a call: hp is not past lim, so the spare words are free. Rt.strict, at the end of
# a turn, takes some of them with no question
def Here.tight(x: Fix, +h: Here) -> Data:
  Gc.And(Here.live(x, h), Here.room(h, 0n))

# what a word holds in h, it holds in k, whose new cells take at most a words
def Here.after(+a: Nat, h: Here, k: Here) -> Data:
  match h k:
    case Here{+m, +r, +g, +new, +old} Here{+n, +s, +i, +new2, +old2}:
      Gc.And(Ah.Keeps(m, new, old, n, new2, old2), Gc.And(Ah.Asked(g, i), Hp.Ex(Nat, b => Gc.And({s == Hp.Regs.at(r, b) : Gc.Regs}, Gc.Le(b, Nat.add(a, Gc.Regs.hp(r)))))))

# Calls
# -----

type Call is Data:
  # the turn ends with the value v
  Call.done{v: Fl.Val}
  # the block f gets the values vs in the way w, on the frames fs
  Call.block{f: Nt.Fn, w: Fl.Way, vs: Fl.Val, fs: List<&2, Fl.Frame>}
  # Rt.eval: evaluate v
  Call.eval{v: Fl.Val, fs: List<&2, Fl.Frame>}
  # Rt.apply: call f with the list p of its arguments
  Call.apply{t: Bool, f: Fl.Val, p: Fl.Val, fs: List<&2, Fl.Frame>}
  # Rt.call: call f with x, whose label is q
  Call.call{t: Bool, q: List<&2, Word(8n)>, f: Fl.Val, x: Fl.Val, fs: List<&2, Fl.Frame>}

# the function that is called, and the trees of its words
def Call.fn(c: Call) -> Nt.Fn:
  match c:
    case Call.done{_}:
      Nt.Fn.rt{Sl.Rt.done()}
    case Call.block{f, _, _, _}:
      f
    case Call.eval{_, _}:
      Nt.Fn.rt{Sl.Rt.eval()}
    case Call.apply{t, _, _, _}:
      Nt.Fn.rt{Sl.Rt.apply(t)}
    case Call.call{t, _, _, _, _}:
      Nt.Fn.rt{Rt.Rt.call(t)}

def Call.trees(c: Call) -> Gc.Tree:
  match c:
    case Call.done{v}:
      Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{}))
    case Call.block{+f, w, vs, +fs}:
      Re.Block.trees(w, f, vs, fs)
    case Call.eval{v, fs}:
      Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(fs))
    case Call.apply{_, f, p, fs}:
      Gc.Tree.con{Re.Tree.of(f), Re.Pair.trees(Re.Tree.of(p), Re.Frames.tree(fs))}
    case Call.call{_, q, f, x, fs}:
      Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.lab{q}}, Gc.Tree.con{Re.Tree.of(f), Re.Pair.trees(Re.Tree.of(x), Re.Frames.tree(fs))}}

# a function gets its values only from a call that says whether its argument is dead
def Block.step(w: Fl.Way, b: Maybe<&2, Fl.Block>, +vs: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.Step:
  match w:
    case Fl.Way.fun{d}:
      Fl.Step.app.enter(b, d, vs, fs)
    case w0:
      Fl.Step.enter(b, w0, vs, fs)

# what Flow does there
def Call.step(+bs: List<&2, Fl.Block>, c: Call) -> Fl.Step:
  match c:
    case Call.done{v}:
      Fl.Step.done{v}
    case Call.block{f, w, +vs, fs}:
      Block.step(w, Fl.Block.find(bs, f), vs, fs)
    case Call.eval{+v, fs}:
      Fl.Step.eval(bs, v, fs)
    case Call.apply{+t, f, p, fs}:
      Fl.Step.apply(bs, t, f, p, fs)
    case Call.call{t, q, f, x, fs}:
      Fl.Step.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, fs)

def Val.is_con(vs: Fl.Val) -> Bool:
  match vs:
    case Fl.Val.con{_, _}:
      True{}
    case _:
      False{}

# a function comes with its argument, and a frame with the value that it waited for
def Way.suits(w: Fl.Way, vs: Fl.Val) -> Bool:
  match w:
    case Fl.Way.run{}:
      True{}
    case Fl.Way.exp{}:
      True{}
    case _:
      Val.is_con(vs)

# its values are what the checked steps of Flow make
def Call.is_good(c: Call) -> Bool:
  match c:
    case Call.done{+v}:
      Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})
    case Call.block{_, w, +vs, fs}:
      Way.suits(w, vs) && Re.Val.is_good(vs, Re.Place.held{}) && Re.Frames.are_good(fs)
    case Call.eval{+v, fs}:
      Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}) && Re.Frames.are_good(fs)
    case Call.apply{_, +f, p, fs}:
      Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}) && Re.Frames.are_good(fs)
    case Call.call{_, _, +f, x, fs}:
      Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(x, Re.Place.value{}) && Re.Frames.are_good(fs)

# the value v goes to the frames fs
def Give.call(v: Fl.Val, fs: List<&2, Fl.Frame>) -> Call:
  match fs:
    case Nil{}:
      Call.done{v}
    case Con{Fl.Frame{f, vs}, rest}:
      Call.block{f, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest}

def Eval.call(data: Bool, v: Fl.Val, fs: List<&2, Fl.Frame>) -> Call:
  match data v:
    case True{} v0:
      Give.call(v0, fs)
    case False{} Fl.Val.exp{f, vs}:
      Call.block{f, Fl.Way.exp{}, vs, fs}
    case False{} v0:
      Call.eval{v0, fs}

def App.call(d: Bool, f: Fl.Val, x: Fl.Val, fs: List<&2, Fl.Frame>) -> Maybe<&2, Call>:
  match f:
    case Fl.Val.fun{g, vs}:
      Some{Call.block{g, Fl.Way.fun{d}, Fl.Val.con{x, vs}, fs}}
    case _:
      None{}

def Min.call(s: Fl.Step, fs: List<&2, Fl.Frame>) -> Maybe<&2, Call>:
  match s:
    case Fl.Step.done{v}:
      Some{Give.call(v, fs)}
    case _:
      None{}

# the call that ends a block, where s is about to run its last code
def Tail.call(s: Fl.State) -> Maybe<&2, Call>:
  match s:
    case Fl.State{c, +e, fs}:
      match c:
        case Fl.Code.ret{a}:
          Maybe.map(&2, Fl.Val, Call, v => Give.call(v, fs), Fl.Atom.val(e, a))
        case Fl.Code.eval{a}:
          Maybe.map(&2, Fl.Val, Call, +v => Eval.call(Fl.Val.is_data(v), v, fs), Fl.Atom.val(e, a))
        case Fl.Code.app{d, f, x}:
          Maybe.bind(&2, Fl.Val, Call, Fl.Atom.val(e, f), g => Maybe.bind(&2, Fl.Val, Call, Fl.Atom.val(e, x), z => App.call(d, g, z, fs)))
        case Fl.Code.apply{t, f, p}:
          Maybe.bind(&2, Fl.Val, Call, Fl.Atom.val(e, f), g => Maybe.map(&2, Fl.Val, Call, xs => Call.apply{t, g, xs, fs}, Fl.Atom.val(e, p)))
        case Fl.Code.jump{f, as}:
          Maybe.map(&2, Fl.Val, Call, vs => Call.block{f, Fl.Way.run{}, vs, fs}, Fl.Atom.vals(e, as))
        case Fl.Code.min{a, b}:
          Maybe.bind(&2, Fl.Val, Call, Fl.Atom.val(e, a), x => Maybe.bind(&2, Fl.Val, Call, Fl.Atom.val(e, b), z => Min.call(Fl.Step.min(x, z, Nil{}, Nil{}), fs)))
        case _:
          None{}

# how the low language makes a call: by the name of the function, or by a word that names it
type Go is Data:
  Go.jump{f: Nt.Fn}
  Go.goto{w: Nt.Wd}

def Go.fn(o: Go) -> Maybe<&2, Nt.Fn>:
  match o:
    case Go.jump{f}:
      Some{f}
    case Go.goto{w}:
      Nt.Wd.fn(w)

# a function is called by a word: its name alone does not say whether its argument is dead
def Go.suits(o: Go, c: Call) -> Bool:
  match o c:
    case Go.jump{_} Call.block{_, Fl.Way.fun{_}, _, _}:
      False{}
    case _ _:
      True{}

def Go.run(+n: Nat, o: Go, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match o:
    case Go.jump{f}:
      Gc.Fn.run(n, f, ws, s, fs)
    case Go.goto{w}:
      Gc.Wd.run(n, w, ws, s, fs)

# Ends
# ----
#
# How a call or a code ends that has n steps and gives r, where Flow is at t.

# Flow does what no code of the compiler does
def Ends.wrong(x: Fix, t: Fl.Step) -> Data:
  Hp.Ex(Nat, i => {Fl.State.run(i, Fix.bs(x), t) == Fl.Step.wrong{} : Fl.Step})

# both have no result
def Ends.stuck(x: Fix, t: Fl.Step, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nat, i => {Fl.State.run(i, Fix.bs(x), t) == Fl.Step.stuck{} : Fl.Step}),
    Gc.Alt(Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res}), {r == Nt.Res.trap{} : Nt.Res}))

# n is too small; b steps would do
def Ends.more(b: Nat, n: Nat, r: Nt.Res) -> Data:
  Gc.And({r == Nt.Res.more{} : Nt.Res}, Gc.Lt(n, b))

# the state s of Flow makes a Nat that no word holds
def Is.large(+s: Fl.State) -> Data:
  Hp.Ex(Nat, k => Gc.And({Nt.Nat.fits(k) == False{} : Bool}, Gc.Le(k, Fs.State.words(s))))

# there is no more memory: nothing is known of it, or Flow makes a number that is too large
def Ends.memory(x: Fix, t: Fl.Step, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}),
    Gc.Alt({Hp.Lim.is_none(Fix.q(x)) == True{} : Bool},
      Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Is.large(u))))))

# the low language makes the call c with the words ws in the heap h: it has p steps left
def Is.call(+x: Fix, +c: Call, +p: Nat, r: Nt.Res) -> Data:
  Hp.Ex(Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Here, h => Gc.And({r == Go.run(p, o, ws, Here.state(h), Fix.fs(x)) : Nt.Res},
    Gc.And(Gc.And({Go.fn(o) == Some{Call.fn(c)} : Maybe<&2, Nt.Fn>}, T(Go.suits(o, c))), Gc.And(Here.tight(x, h), Gc.And(Here.all(h, Call.trees(c), ws), T(Call.is_good(c)))))))))

def Step.frames(t: Fl.Step) -> List<&2, Fl.Frame>:
  match t:
    case Fl.Step.next{Fl.State{_, _, fs}}:
      fs
    case _:
      Nil{}

# Flow runs i steps from t on, and never takes one of the frames fs
def Above(i: Nat, +bs: List<&2, Fl.Block>, t: Fl.Step, +fs: List<&2, Fl.Frame>) -> Data:
  match i t:
    case 0n Fl.Step.next{Fl.State{_, _, +gs}}:
      Hp.Ex(List<&2, Fl.Frame>, js => {gs == List.append(&2, Fl.Frame, js, fs) : List<&2, Fl.Frame>})
    case 1n+m Fl.Step.next{Fl.State{+c, +e, +gs}}:
      Gc.And(Hp.Ex(List<&2, Fl.Frame>, js => {gs == List.append(&2, Fl.Frame, js, fs) : List<&2, Fl.Frame>}), Above(m, bs, Fl.State.step(bs, Fl.State{c, e, gs}), fs))
    case _ _:
      Empty

# Flow gets from t to the state s in i steps, and leaves the frames that wait at t alone
def Path(+i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State) -> Data:
  Gc.And({Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}, Above(i, bs, t, Step.frames(t)))

# Flow gets to the end of a block, where s calls c, and the low language makes this call, after
# at least one step and at most k
def Ends.call(+x: Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Call, c => Hp.Ex(Nat, p => Gc.And(Path(i, Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Fix.bs(x), s) == Call.step(Fix.bs(x), c) : Fl.Step}, Gc.And({Tail.call(s) == Some{c} : Maybe<&2, Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Is.call(x, c, p, r)))))))))

def Ends(+x: Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Ends.wrong(x, t), Gc.Alt(Ends.stuck(x, t, r), Gc.Alt(Ends.more(b, n, r), Gc.Alt(Ends.memory(x, t, r), Ends.call(x, k, n, t, r)))))

# The words that a call asks for
# ------------------------------

def Find.room(b: Maybe<&2, Fl.Block>) -> Nat:
  match b:
    case Some{b0}:
      Fs.Block.room(b0)
    case None{}:
      0n

def Call.room(+bs: List<&2, Fl.Block>, c: Call) -> Nat:
  match c:
    case Call.done{_}:
      0n
    case Call.block{f, _, _, _}:
      Find.room(Fl.Block.find(bs, f))
    case Call.eval{_, _}:
      Nat.add(3n, Fl.Split.room())
    case Call.apply{_, _, _, _}:
      3n
    case Call.call{_, _, _, _, _}:
      3n

# a collection at the start of c is one that is allowed for
def Call.asks(x: Fix, +c: Call) -> Data:
  match x:
    case Fix{_, q, _, +st, +ps}:
      Gc.Lim.asks(q, Call.trees(c), Call.room(Fs.Prog.blocks(Fs.Prog{st, ps}), c))

# The runtime's helpers
# ---------------------
#
# What the code of a block calls and gets a word from.

# the function u of the runtime with the words ws, in the heap h
def Helper.run(x: Fix, +n: Nat, u: Nat, +ws: List<&2, Nt.Wd>, h: Here) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Here.state(h), Fix.fs(x))

# the steps that a walk to an old version of a flat array can take
def Far(+x: Fix) -> Nat:
  Nat.double(Nat.double(Nat.mul(Fix.max(x), Nt.Page.words())))

# enough steps for each of them
def Helper.steps(+x: Fix) -> Nat:
  Nat.add(64n, Far(x))

# r gives a word that holds the tree z, after at most a new words
def Gives(+x: Fix, +a: Nat, +h: Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Here, k => Gc.And({r == Nt.Res.ret{w, Here.state(k)} : Nt.Res}, Gc.And(Here.live(x, k), Gc.And(Here.after(a, h, k), Here.holds(k, z, w))))))

# r gives none
def Fails(r: Nt.Res) -> Data:
  Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Wd.none{}, s} : Nt.Res})

# r gives the value v, when there is one
def Gives.maybe(+x: Fix, +a: Nat, +h: Here, v: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  match v:
    case Some{v0}:
      Gives(x, a, h, Re.Tree.of(v0), r)
    case None{}:
      Fails(r)

def Two.val(t: Maybe<&2, Fl.Two>) -> Maybe<&2, Fl.Val>:
  match t:
    case Some{Fl.Two{q, a, b}}:
      Some{Fl.Val.tup{q, a, b}}
    case None{}:
      None{}

def Min.val(s: Fl.Step) -> Maybe<&2, Fl.Val>:
  match s:
    case Fl.Step.done{v}:
      Some{v}
    case _:
      None{}

def Is.pair(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.tup{_, _, _}:
      True{}
    case _:
      False{}

# how many fields the constructor s has, when Select writes it with Rt.box
def Box.takes(s: Nt.Special) -> Nat:
  match s:
    case Nt.Special.wcon{}:
      2n
    case _:
      1n

def Box.is(s: Nt.Special) -> Bool:
  match s:
    case Nt.Special.succ{}:
      True{}
    case Nt.Special.wcon{}:
      True{}
    case Nt.Special.u32{}:
      True{}
    case _:
      False{}

# LAWS: the head and the tail of a list
law head:
  for +x: Fix
  for +fine: Fix.fine(x)
  for +h: Here
  for +live: Here.live(x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +term: T(Fl.Val.is_term(a))
  for +w: Nt.Wd
  for +holds: Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), w)
  for +n: Nat
  exs v: Nt.Wd
  Gc.And({Helper.run(x, n, Sl.Rt.head(), [w], h) == Nt.Res.ret{v, Here.state(h)} : Nt.Res}, Here.holds(h, Re.Tree.of(a), v))

law tail:
  for +x: Fix
  for +fine: Fix.fine(x)
  for +h: Here
  for +live: Here.live(x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +term: T(Fl.Val.is_term(a))
  for +w: Nt.Wd
  for +holds: Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), w)
  for +n: Nat
  exs v: Nt.Wd
  Gc.And({Helper.run(x, n, Sl.Rt.tail(), [w], h) == Nt.Res.ret{v, Here.state(h)} : Nt.Res}, Here.holds(h, Re.Tree.of(b), v))

# LAW: the list of a and the list b
law cons:
  for +x: Fix
  for +fine: Fix.fine(x)
  for +h: Here
  for +live: Here.live(x, h)
  for +room: Here.room(h, 2n)
  for +a: Fl.Val
  for +b: Fl.Val
  for +good: T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.value{}))
  for +v: Nt.Wd
  for +w: Nt.Wd
  for +one: Here.holds(h, Re.Tree.of(a), v)
  for +two: Here.holds(h, Re.Tree.of(b), w)
  for +n: Nat
  Gives(x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), Helper.run(x, n, Sl.Rt.cons(), [v, w], h))

# LAW: the cell of a constructor that can be a number
law box:
  for +x: Fix
  for +fine: Fix.fine(x)
  for +h: Here
  for +live: Here.live(x, h)
  for +k: List<&2, Word(8n)>
  for +vs: Fl.Val
  for +boxed: T(Box.is(Nt.Special.of(k)))
  for +all: {Fl.Val.length(vs) == Box.takes(Nt.Special.of(k)) : Nat}
  for +room: Here.room(h, Fl.Val.length(vs))
  for +good: T(Re.Val.is_good(vs, Re.Place.fields{}))
  for +ws: List<&2, Nt.Wd>
  for +holds: Here.all(h, Re.Val.tree(vs, True{}), ws)
  for +n: Nat
  Gives(x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k, vs}), Helper.run(x, n, Sl.Rt.box(Nt.Special.of(k)), ws, h))

# LAW: the label that two labels meet at
law min:
  for +x: Fix
  for +fine: Fix.fine(x)
  for +h: Here
  for +live: Here.live(x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +one: T(Fl.Val.is_term(a))
  for +two: T(Fl.Val.is_term(b))
  for +v: Nt.Wd
  for +w: Nt.Wd
  for +ha: Here.holds(h, Re.Tree.of(a), v)
  for +hb: Here.holds(h, Re.Tree.of(b), w)
  for +n: Nat
  Gives.maybe(x, 0n, h, Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Helper.run(x, n, Sl.Rt.min(), [v, w], h))

# LAWS: the pair that a value is, and a pair as a constructor. The first one is not called
# for a pair, and the second one not for a constructor
law split:
  for +x: Fix
  for +fine: Fix.fine(x)
  for +h: Here
  for +live: Here.live(x, h)
  for +room: Here.room(h, Fl.Split.room())
  for +v: Fl.Val
  for +term: T(Fl.Val.is_term(v))
  for +good: T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Is.pair(v) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: Here.holds(h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Ends.more(Helper.steps(x), n, Helper.run(x, n, Sl.Rt.split(), [w], h)), Gives.maybe(x, Fl.Split.room(), h, Two.val(Fl.Val.two(v)), Helper.run(x, n, Sl.Rt.split(), [w], h)))

law norm:
  for +x: Fix
  for +fine: Fix.fine(x)
  for +h: Here
  for +live: Here.live(x, h)
  for +room: Here.room(h, Fl.Norm.room())
  for +v: Fl.Val
  for +term: T(Fl.Val.is_term(v))
  for +good: T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: Here.holds(h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Ends.more(Helper.steps(x), n, Helper.run(x, n, Sl.Rt.norm(), [w], h)), Gives.maybe(x, Fl.Norm.room(), h, Fl.Val.norm(v), Helper.run(x, n, Sl.Rt.norm(), [w], h)))

# Blocks
# ------

# LAW: a block that is called runs until it calls the next function, or stops, as Flow does.
# A collection at its start takes 2 steps and those of the collector, and the call one step
law block:
  for +x: Fix
  for +fine: Fix.fine(x)
  for +f: Nt.Fn
  for +w: Fl.Way
  for +vs: Fl.Val
  for +fs: List<&2, Fl.Frame>
  for +good: T(Call.is_good(Call.block{f, w, vs, fs}))
  for +h: Here
  for +live: Here.tight(x, h)
  for +ws: List<&2, Nt.Wd>
  for +holds: Here.all(h, Call.trees(Call.block{f, w, vs, fs}), ws)
  for +asks: Call.asks(x, Call.block{f, w, vs, fs})
  for +o: Go
  for +names: {Go.fn(o) == Some{f} : Maybe<&2, Nt.Fn>}
  for +suits: T(Go.suits(o, Call.block{f, w, vs, fs}))
  for +n: Nat
  Ends(x, Nat.add(3n, Gc.Steps(Fix.max(x))), 3n, n, Call.step(Fix.bs(x), Call.block{f, w, vs, fs}), Go.run(n, o, ws, Here.state(h), Fix.fs(x)))
