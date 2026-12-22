import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl
import ../Face/impl.bend as Fc
import ../Flat/impl.bend as Fa
import ../Prims/impl.bend as Pm

# Driver
# ======
#
# The optimizer: it runs the naive code (Code) of a def on values that it does
# not know, and writes a program (Flow) of what is left to do. A state is a
# state of the machine of Code whose values are symbols. A step of that machine
# that the symbols decide costs nothing at run time. A value is built only when
# the program needs it, so a pair, a closure or a call that a later step undoes
# leaves no trace.
#
# A block of the program comes from a template: the state it starts with. A
# frame, a function, a thunk and a point where paths meet give a template each,
# and equal templates give one block.

# Symbols
# -------

type Sym is Data:
  # the value of the name i
  Sym.nam{i: Nat}
  # a value that has no cell
  Sym.imm{v: Fl.Val}
  # a list of values, as Code.con makes it
  Sym.con{a: Sym, b: Sym}

# what is known of the value of a name
type Node is Data:
  Node.any{}
  Node.tup{q: Bk.Quan, a: Sym, b: Sym}
  # the pairs of the quantity Q1 of the values as, which end with the label ()
  Node.row{as: List<&2, Sym>}
  # the same, with the label k first
  Node.ctor{k: List<&2, Word(8n)>, as: List<&2, Sym>}
  # Flow's Code.norm of the value: it is at the atom a; it is the constructor k
  Node.norm{a: Fl.Atom}
  Node.view{k: List<&2, Word(8n)>, as: List<&2, Sym>}
  # a pair: the name of its first component's quantity, and its components
  Node.two{l: Sym, a: Sym, b: Sym}
  Node.fun{d: Bool, f: Cd.Code, vs: List<&2, Sym>}
  Node.exp{f: Cd.Code, vs: List<&2, Sym>}
  # the first component (fst) or the second one of x, a pair with a live first
  # component; j: the name of the other one
  Node.part{x: Sym, fst: Bool, j: Nat}
  # what follows the first i fields of the constructor x: pairs of the values
  # as, then the label ()
  Node.tail{x: Sym, i: Nat, as: List<&2, Sym>}
  # the same when how many fields follow is what Drive.guess looks for
  Node.open{i: Nat}
  # the number that p gives
  Node.prim{p: Nt.Prim, a: Sym, b: Sym}
  # x when the numbers a and b are so, else y
  Node.pick{r: Nt.Rel, a: Sym, b: Sym, x: Sym, y: Sym}

# what else is known of a value
type Sort is Data:
  Sort.any{}
  Sort.data{}
  # a number of the kind t: Data too
  Sort.num{t: Nt.Num}

# a name. at: where its value is, when it is built; up: the name of the
# constructor that it is a field of
type Ent is Data:
  Ent{at: Maybe<&2, Fl.Atom>, nd: Node, so: Sort, up: Maybe<&2, Nat>}

# the m names, the last one first, and how many values the code has bound
type Tab is Data:
  Tab{es: List<&2, Ent>, m: Nat, n: Nat}

# States
# ------

# which paths come to a frame
type Mark is Data:
  # only this one
  Mark.one{}
  # one of another block too, when that block has the same frame
  Mark.some{}
  # more than one of this block
  Mark.two{}

type Fr is Data:
  Fr{f: Cd.Code, vs: List<&2, Sym>, mk: Mark}

# what a block does with its last value
type End is Data:
  End.ret{}
  # the block i of a def, which gives the closure of the next one: a function
  # whose argument is dead or not (d), with the arguments as so far
  End.pap{i: Nat, d: Bool, as: List<&2, Fl.Atom>}

# tk: the names to build first; sh: another path can come to this state too;
# wk: the def does not have all its arguments yet; no: the call at hand stays;
# sl: the plain version of a block, which has no arithmetic of its own
type Mode is Data:
  Mode{tk: List<&2, Nat>, sh: Bool, wk: Bool, no: Bool, sl: Bool, en: End}

type St is Data:
  St{c: Cd.Code, e: List<&2, Sym>, fs: List<&2, Fr>, t: Tab, o: Mode}

# a block that gets its values in the way w and starts with the state s
type Tpl is Data:
  Tpl{w: Fl.Way, s: St}

# The program so far
# ------------------

# what the optimizer decided for a call of the def k: to put its code here (u),
# or to leave the call
type Choice is Data:
  Choice{k: List<&2, Word(8n)>, u: Bool}

# where the decisions come from: how many defs it may still put in place, and
# how much code; or the choices of an earlier run
type Oracle is Data:
  Oracle.fuel{n: Nat, g: Nat}
  Oracle.log{cs: List<&2, Choice>}

# a state that has code
type Memo is Data:
  # inside a block; the template was never needed
  Memo.raw{s: St}
  # the template, and the number of its block when it has one
  Memo.tpl{t: Tpl, u: Maybe<&2, Nat>}

# memos by their hashes: each bit of the hash h, the lowest one first, says
# where to go on
type Memos is Data:
  Memos.none{}
  Memos.node{h: U32, m: Memo, lo: Memos, hi: Memos}

type Todo is Data:
  Todo{u: Nat, t: Tpl}

# the plain version of the block at hand, where a number that is none goes on
# from the start
type Plain is Data:
  # the block has none
  Plain.none{}
  # its template; or its number, once it has one, and how many values it gets
  Plain.tpl{t: Tpl}
  Plain.at{u: Nat, n: Nat}

# u: the next number of a block; td: the blocks to write, the last one first;
# lg: the choices, the last one first; z: how many acts it may still do
type World is Data:
  World{u: Nat, ms: Memos, td: List<&2, Todo>, or: Oracle, lg: List<&2, Choice>, z: Nat, pl: Plain}

# a def that can go in place of its calls
type Body is Data:
  # its code, and how much that is
  Body{z: Nat, d: Cd.Def}
  # a constant that has no cell
  Body.val{v: Fl.Val}

# what a def of Base does with numbers
type Does is Data:
  Does.prim{p: Nt.Prim}
  # the Bool that says whether the numbers x and y are so. flip: y and x; neg:
  # whether they are not
  Does.rel{r: Nt.Rel, flip: Bool, neg: Bool}
  # LT{}, EQ{} or GT{}
  Does.cmp{}
  # whether x, a U32, is 0
  Does.zero{}
  # the larger of x and y; the smaller one
  Does.max{}
  Does.min{}

# such a def, whose arguments are numbers of the kinds ts; or a constant Nat n,
# then two Words of n bits, or the Word whose Nat it gives
type Arith is Data:
  Arith{ts: List<&2, Nt.Num>, d: Does}
  Arith.word{d: Does}
  Arith.nat{}

# what is known of the defs: what their calls look like, the small ones, and
# the ones that are arithmetic
type Ctx is Data:
  # o: what the blocks are named after
  Ctx{o: Fa.Home, fs: Nm.Trie<Fc.Face>, bs: Nm.Trie<Body>, ps: Nm.Trie<Pm.Prim>}

def Ctx.of(fs: Nm.Trie<Fc.Face>, bs: Nm.Trie<Body>, ps: Nm.Trie<Pm.Prim>) -> Ctx:
  Ctx{Fa.Home.rt{0n}, fs, bs, ps}

# Acts
# ----

# an instruction with one next state; it binds values
type Bind is Data:
  Bind.op{o: Fl.Op}
  Bind.split{d: Bool, a: Fl.Atom}
  Bind.unpair{a: Fl.Atom}
  Bind.data{a: Fl.Atom}
  Bind.rfl{a: Fl.Atom}
  Bind.norm{a: Fl.Atom}

type Fork is Data:
  # whether the numbers a and b are so
  Fork.test{r: Nt.Rel, a: Fl.Atom, b: Fl.Atom}
  Fork.mat{a: Fl.Atom, k: List<&2, Word(8n)>}
  # o: the code for a constructor k that has not n fields
  Fork.arm{a: Fl.Atom, k: List<&2, Word(8n)>, n: Nat, o: Fl.Code}

# what to do in a state
type Act is Data:
  # nothing: go on with the state s
  Act.step{s: St}
  Act.bind{b: Bind, s: St}
  Act.fork{f: Fork, h: St, m: St}
  # go on with s when a is a number of the kind t; else end with the code c
  Act.guard{t: Nt.Num, a: Fl.Atom, c: Fl.Code, s: St}
  # end with the code c
  Act.tail{c: Fl.Code}
  # is the value at a, which the code has as a constructor, the constructor k?
  # The names x, y and z are that value, its label and its other fields, and s
  # and m the states for yes and no. o: the code that knows nothing of its
  # fields; g: the state that takes the pair apart
  Act.shape{a: Fl.Atom, k: List<&2, Word(8n)>, x: Nat, y: Nat, z: Nat, o: Fl.Code, s: St, m: St, g: St}
  # so many fields has the constructor that Drive.guess asks for
  Act.fields{n: Nat}
  # give up
  Act.fail{}

type Acted is Data:
  Acted{a: Act, w: World}

def Bind.code(b: Bind, c: Fl.Code) -> Fl.Code:
  match b:
    case Bind.op{o}:
      Fl.Code.op{o, c}
    case Bind.split{d, a}:
      Fl.Code.split{d, a, c}
    case Bind.unpair{a}:
      Fl.Code.unpair{a, c}
    case Bind.data{a}:
      Fl.Code.data{a, c}
    case Bind.rfl{a}:
      Fl.Code.rfl{a, c}
    case Bind.norm{a}:
      Fl.Code.norm{a, c}

def Fork.code(f: Fork, h: Fl.Code, m: Fl.Code) -> Fl.Code:
  match f:
    case Fork.test{r, a, b}:
      Fl.Code.test{r, a, b, h, m}
    case Fork.mat{a, k}:
      Fl.Code.mat{a, k, h, m}
    case Fork.arm{a, k, n, o}:
      Fl.Code.arm{a, k, n, h, o, m}

# Symbols and names
# -----------------

def Sym.nil() -> Sym:
  Sym.imm{Fl.Val.nil{}}

def Sym.lab(k: List<&2, Word(8n)>) -> Sym:
  Sym.imm{Fl.Val.lab{k}}

def Sym.unit() -> Sym:
  Sym.lab(Pg.Program.name.unit())

def Sym.bool(b: Bool) -> Sym:
  Sym.imm{Fl.Val.bool(b)}

def Sym.quan(d: Bool) -> Sym:
  Sym.lab(Cd.Name.quan(d))

def Syms.at(e: List<&2, Sym>, i: Nat) -> Sym:
  match e i:
    case Nil{} _:
      Sym.nil()
    case Con{s, _} 0n:
      s
    case Con{_, rest} 1n+p:
      Syms.at(rest, p)

def Syms.snoc(e: List<&2, Sym>, s: Sym) -> List<&2, Sym>:
  match e:
    case Nil{}:
      [s]
    case Con{x, rest}:
      Con{x, Syms.snoc(rest, s)}

def Syms.append(e: List<&2, Sym>, ss: List<&2, Sym>) -> List<&2, Sym>:
  List.append(&2, Sym, e, ss)

def Atom.sym(e: List<&2, Sym>, a: Cd.Atom) -> Sym:
  match a:
    case Cd.Atom.loc{i}:
      Syms.at(e, i)
    case Cd.Atom.lab{k}:
      Sym.lab(k)
    case Cd.Atom.rfl{}:
      Sym.imm{Fl.Val.rfl{}}
    case Cd.Atom.opq{}:
      Sym.imm{Fl.Val.opq{}}
    case Cd.Atom.nil{}:
      Sym.nil()
    case Cd.Atom.glo{k}:
      Sym.imm{Fa.Val.glo(k)}
    case Cd.Atom.bad{}:
      Sym.imm{Fl.Val.exp{Fl.Rt.stuck(), Fl.Val.nil{}}}

def Atom.syms(+e: List<&2, Sym>, as: List<&2, Cd.Atom>) -> List<&2, Sym>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Atom.sym(e, a), Atom.syms(e, rest)}

def Ent.none() -> Ent:
  Ent{None{}, Node.any{}, Sort.any{}, None{}}

# the name i
def Tab.at(t: Tab, i: Nat) -> Ent:
  match t:
    case Tab{es, m, _}:
      Maybe.default(&2, Ent, List.get(&2, Ent, es, Nat.sub(m, 1n+i)), Ent.none())

def Tab.set(t: Tab, i: Nat, e: Ent) -> Tab:
  match t:
    case Tab{es, +m, n}:
      Tab{List.set(&2, Ent, es, Nat.sub(m, 1n+i), e), m, n}

def Tab.names(t: Tab) -> Nat:
  match t:
    case Tab{_, m, _}:
      m

def Tab.vals(t: Tab) -> Nat:
  match t:
    case Tab{_, _, n}:
      n

# the next name
def Tab.next(t: Tab) -> Sym:
  Sym.nam{Tab.names(t)}

def Tab.add(t: Tab, e: Ent) -> Tab:
  match t:
    case Tab{es, m, n}:
      Tab{Con{e, es}, 1n+m, n}

# the code binds one value more
def Tab.bind(t: Tab) -> Tab:
  match t:
    case Tab{es, m, n}:
      Tab{es, m, 1n+n}

# a new name for the next value that the code binds
def Tab.new(t: Tab, nd: Node, so: Sort, up: Maybe<&2, Nat>) -> Tab:
  match t:
    case Tab{es, m, +n}:
      Tab{Con{Ent{Some{Fl.Atom.loc{n}}, nd, so, up}, es}, 1n+m, 1n+n}

# r new names for the next r values
def Tab.news(r: Nat, t: Tab, +so: Sort, +up: Maybe<&2, Nat>) -> Tab:
  match r:
    case 0n:
      t
    case 1n+p:
      Tab.news(p, Tab.new(t, Node.any{}, so, up), so, up)

# the r names from i on
def Sym.nams(r: Nat, +i: Nat) -> List<&2, Sym>:
  match r:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Sym.nam{i}, Sym.nams(p, 1n+i)}

# What is known of a symbol
# -------------------------

type Look is Data:
  Look.imm{v: Fl.Val}
  Look.nam{i: Nat, e: Ent}
  Look.con{a: Sym, b: Sym}

def Look.of(i: Nat, e: Ent) -> Look:
  match e:
    case Ent{Some{Fl.Atom.imm{v}}, Node.any{}, _, _}:
      Look.imm{v}
    case e0:
      Look.nam{i, e0}

def Tab.look(t: Tab, s: Sym) -> Look:
  match s:
    case Sym.nam{+i}:
      Look.of(i, Tab.at(t, i))
    case Sym.imm{v}:
      Look.imm{v}
    case Sym.con{a, b}:
      Look.con{a, b}

# values as symbols: those of the list vs
def Val.syms(vs: Fl.Val) -> List<&2, Sym>:
  match vs:
    case Fl.Val.con{a, b}:
      Con{Sym.imm{a}, Val.syms(b)}
    case _:
      Nil{}

# whether the values of some symbols are Data
type Dat is Data:
  Dat.yes{}
  Dat.no{}
  # when the value of the name i, which is built, is
  Dat.ask{i: Nat}
  # it takes too long to say
  Dat.far{}

# the same for one symbol, or when the values ss are
type Dig is Data:
  Dig.more{ss: List<&2, Sym>}
  Dig.no{}
  Dig.ask{i: Nat}

def Dig.if(b: Bool) -> Dig:
  match b:
    case True{}:
      Dig.more{Nil{}}
    case False{}:
      Dig.no{}

def Dig.pair(dead: Bool, a: Sym, b: Sym) -> Dig:
  match dead:
    case True{}:
      Dig.more{[b]}
    case False{}:
      Dig.more{[a, b]}

def Dig.then(d: Dig, next: List<&2, Sym> -> Dat) -> Dat:
  match d:
    case Dig.more{ss}:
      next(ss)
    case Dig.no{}:
      Dat.no{}
    case Dig.ask{i}:
      Dat.ask{i}

def Ent.dig(i: Nat, e: Ent) -> Dig:
  match e:
    case Ent{_, _, Sort.data{}, _}:
      Dig.more{Nil{}}
    case Ent{_, _, Sort.num{_}, _}:
      Dig.more{Nil{}}
    case Ent{_, Node.tup{q, a, b}, _, _}:
      Dig.pair(Cd.Quan.is_dead(q), a, b)
    case Ent{_, Node.row{as}, _, _}:
      Dig.more{as}
    case Ent{_, Node.ctor{_, as}, _, _}:
      Dig.more{as}
    case Ent{_, Node.tail{_, _, as}, _, _}:
      Dig.more{as}
    case Ent{_, Node.fun{_, _, _}, _, _}:
      Dig.no{}
    case Ent{_, Node.exp{_, _}, _, _}:
      Dig.no{}
    case _:
      Dig.ask{i}

def Look.dig(l: Look) -> Dig:
  match l:
    case Look.imm{v}:
      Dig.if(Fl.Val.is_data(v))
    case Look.nam{i, e}:
      Ent.dig(i, e)
    case Look.con{_, _}:
      Dig.no{}

# whether the values of ss are Data; n: how many symbols to look at
def Tab.data(n: Nat, +t: Tab, ss: List<&2, Sym>) -> Dat:
  match n ss:
    case _ Nil{}:
      Dat.yes{}
    case 1n+(+p) Con{s, +rest}:
      Dig.then(Look.dig(Tab.look(t, s)), more => Tab.data(p, t, Syms.append(more, rest)))
    case 0n _:
      Dat.far{}

# the atoms of some symbols
type Got is Data:
  Got.ok{as: List<&2, Fl.Atom>}
  # once the name i is built
  Got.miss{i: Nat}
  # one is a list
  Got.no{}

def Got.append(as: List<&2, Fl.Atom>, g: Got) -> Got:
  match g:
    case Got.ok{bs}:
      Got.ok{List.append(&2, Fl.Atom, as, bs)}
    case g0:
      g0

def Got.then(g: Got, next: Unit -> Got) -> Got:
  match g:
    case Got.ok{as}:
      Got.append(as, next(Unit{}))
    case g0:
      g0

def Look.atom(l: Look) -> Got:
  match l:
    case Look.imm{v}:
      Got.ok{[Fl.Atom.imm{v}]}
    case Look.nam{_, Ent{Some{a}, _, _, _}}:
      Got.ok{[a]}
    case Look.nam{i, _}:
      Got.miss{i}
    case Look.con{_, _}:
      Got.no{}

def Tab.atoms(+t: Tab, ss: List<&2, Sym>) -> Got:
  match ss:
    case Nil{}:
      Got.ok{Nil{}}
    case Con{s, rest}:
      Got.then(Look.atom(Tab.look(t, s)), u => Tab.atoms(t, rest))

# Equality
# --------

def Bool.any(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      True{}
    case False{}:
      b(Unit{})

def Bool.all(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      b(Unit{})
    case False{}:
      False{}

def Nat.maybe_eq(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      Nat.is_eq(x, y)
    case None{} None{}:
      True{}
    case _ _:
      False{}

def Atom.is_eq(a: Cd.Atom, b: Cd.Atom) -> Bool:
  match a b:
    case Cd.Atom.loc{i} Cd.Atom.loc{j}:
      Nat.is_eq(i, j)
    case Cd.Atom.lab{k} Cd.Atom.lab{l}:
      Sd.Name.is_eq(k, l)
    case Cd.Atom.rfl{} Cd.Atom.rfl{}:
      True{}
    case Cd.Atom.opq{} Cd.Atom.opq{}:
      True{}
    case Cd.Atom.nil{} Cd.Atom.nil{}:
      True{}
    case Cd.Atom.glo{k} Cd.Atom.glo{l}:
      Sd.Name.is_eq(k, l)
    case Cd.Atom.bad{} Cd.Atom.bad{}:
      True{}
    case _ _:
      False{}

def Atoms.is_eq(as: List<&2, Cd.Atom>, bs: List<&2, Cd.Atom>) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{a, r} Con{b, s}:
      Bool.all(Atom.is_eq(a, b), u => Atoms.is_eq(r, s))
    case _ _:
      False{}

def Code.is_eq(a: Cd.Code, b: Cd.Code) -> Bool:
  match a b:
    case Cd.Code.ret{x} Cd.Code.ret{y}:
      Atom.is_eq(x, y)
    case Cd.Code.eval{x} Cd.Code.eval{y}:
      Atom.is_eq(x, y)
    case Cd.Code.app{d, f, x} Cd.Code.app{e, g, y}:
      Bool.all(Nt.Bool.is_eq(d, e), u => Bool.all(Atom.is_eq(f, g), u => Atom.is_eq(x, y)))
    case Cd.Code.apply{d, f, x} Cd.Code.apply{e, g, y}:
      Bool.all(Nt.Bool.is_eq(d, e), u => Bool.all(Atom.is_eq(f, g), u => Atom.is_eq(x, y)))
    case Cd.Code.jump{k, i, as} Cd.Code.jump{l, j, bs}:
      Bool.all(Sd.Name.is_eq(k, l), u => Bool.all(Nat.is_eq(i, j), u => Atoms.is_eq(as, bs)))
    case Cd.Code.push{f, as, c} Cd.Code.push{g, bs, d}:
      Bool.all(Atoms.is_eq(as, bs), u => Bool.all(Code.is_eq(f, g), u => Code.is_eq(c, d)))
    case Cd.Code.tup{q, x, y, c} Cd.Code.tup{r, z, w, d}:
      Bool.all(Nt.Quan.is_eq(q, r), u => Bool.all(Atom.is_eq(x, z), u => Bool.all(Atom.is_eq(y, w), u => Code.is_eq(c, d))))
    case Cd.Code.con{x, y, c} Cd.Code.con{z, w, d}:
      Bool.all(Atom.is_eq(x, z), u => Bool.all(Atom.is_eq(y, w), u => Code.is_eq(c, d)))
    case Cd.Code.clo{q, f, as, c} Cd.Code.clo{r, g, bs, d}:
      Bool.all(Nt.Bool.is_eq(q, r), u => Bool.all(Atoms.is_eq(as, bs), u => Bool.all(Code.is_eq(f, g), u => Code.is_eq(c, d))))
    case Cd.Code.exp{f, as, c} Cd.Code.exp{g, bs, d}:
      Bool.all(Atoms.is_eq(as, bs), u => Bool.all(Code.is_eq(f, g), u => Code.is_eq(c, d)))
    case Cd.Code.open{x, c} Cd.Code.open{y, d}:
      Bool.all(Atom.is_eq(x, y), u => Code.is_eq(c, d))
    case Cd.Code.split{q, x, c} Cd.Code.split{r, y, d}:
      Bool.all(Nt.Bool.is_eq(q, r), u => Bool.all(Atom.is_eq(x, y), u => Code.is_eq(c, d)))
    case Cd.Code.unpair{x, c} Cd.Code.unpair{y, d}:
      Bool.all(Atom.is_eq(x, y), u => Code.is_eq(c, d))
    case Cd.Code.data{x, c} Cd.Code.data{y, d}:
      Bool.all(Atom.is_eq(x, y), u => Code.is_eq(c, d))
    case Cd.Code.mat{x, k, h, m} Cd.Code.mat{y, l, i, n}:
      Bool.all(Atom.is_eq(x, y), u => Bool.all(Sd.Name.is_eq(k, l), u => Bool.all(Code.is_eq(h, i), u => Code.is_eq(m, n))))
    case Cd.Code.case{x, k, r, h, m} Cd.Code.case{y, l, s, i, n}:
      Bool.all(Atom.is_eq(x, y), u => Bool.all(Sd.Name.is_eq(k, l), u => Bool.all(Nat.is_eq(r, s), u => Bool.all(Code.is_eq(h, i), u => Code.is_eq(m, n)))))
    case Cd.Code.rfl{x, c} Cd.Code.rfl{y, d}:
      Bool.all(Atom.is_eq(x, y), u => Code.is_eq(c, d))
    case Cd.Code.min{x, y} Cd.Code.min{z, w}:
      Bool.all(Atom.is_eq(x, z), u => Atom.is_eq(y, w))
    case Cd.Code.cut{as, c} Cd.Code.cut{bs, d}:
      Bool.all(Atoms.is_eq(as, bs), u => Code.is_eq(c, d))
    case Cd.Code.mark{k, r, c} Cd.Code.mark{l, s, d}:
      Bool.all(Sd.Name.is_eq(k, l), u => Bool.all(Nat.is_eq(r, s), u => Code.is_eq(c, d)))
    case Cd.Code.stuck{} Cd.Code.stuck{}:
      True{}
    case _ _:
      False{}

def Num.is_eq(a: U32, b: U32) -> Bool:
  U32.is_eq(a, b)

# two values that have no cell
def Val.is_eq(a: Fl.Val, b: Fl.Val) -> Bool:
  match a b:
    case Fl.Val.lab{k} Fl.Val.lab{l}:
      Sd.Name.is_eq(k, l)
    case Fl.Val.rfl{} Fl.Val.rfl{}:
      True{}
    case Fl.Val.opq{} Fl.Val.opq{}:
      True{}
    case Fl.Val.nil{} Fl.Val.nil{}:
      True{}
    case Fl.Val.ctor{k, Fl.Val.nil{}} Fl.Val.ctor{l, Fl.Val.nil{}}:
      Sd.Name.is_eq(k, l)
    case Fl.Val.nat{m} Fl.Val.nat{n}:
      Nat.is_eq(m, n)
    case Fl.Val.u32{x} Fl.Val.u32{y}:
      U32.is_eq(x, y)
    case Fl.Val.word{+m, v} Fl.Val.word{+n, w}:
      Bool.all(Nat.is_eq(m, n), u => Nat.is_eq(Word.to_nat(m, v), Word.to_nat(n, w)))
    case Fl.Val.fun{f, Fl.Val.nil{}} Fl.Val.fun{g, Fl.Val.nil{}}:
      Nt.Fn.is_eq(f, g)
    case Fl.Val.exp{f, Fl.Val.nil{}} Fl.Val.exp{g, Fl.Val.nil{}}:
      Nt.Fn.is_eq(f, g)
    case _ _:
      False{}

def Sym.is_eq(a: Sym, b: Sym) -> Bool:
  match a b:
    case Sym.nam{i} Sym.nam{j}:
      Nat.is_eq(i, j)
    case Sym.imm{v} Sym.imm{w}:
      Val.is_eq(v, w)
    case Sym.con{x, y} Sym.con{z, w}:
      Bool.all(Sym.is_eq(x, z), u => Sym.is_eq(y, w))
    case _ _:
      False{}

def Syms.is_eq(as: List<&2, Sym>, bs: List<&2, Sym>) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{a, r} Con{b, s}:
      Bool.all(Sym.is_eq(a, b), u => Syms.is_eq(r, s))
    case _ _:
      False{}

# two nodes of a template: it has no other ones
def Node.is_eq(a: Node, b: Node) -> Bool:
  match a b:
    case Node.any{} Node.any{}:
      True{}
    case Node.tup{q, x, y} Node.tup{r, z, w}:
      Bool.all(Nt.Quan.is_eq(q, r), u => Bool.all(Sym.is_eq(x, z), u => Sym.is_eq(y, w)))
    case Node.row{as} Node.row{bs}:
      Syms.is_eq(as, bs)
    case Node.ctor{k, as} Node.ctor{l, bs}:
      Bool.all(Sd.Name.is_eq(k, l), u => Syms.is_eq(as, bs))
    case Node.fun{d, f, vs} Node.fun{e, g, ws}:
      Bool.all(Nt.Bool.is_eq(d, e), u => Bool.all(Syms.is_eq(vs, ws), u => Code.is_eq(f, g)))
    case Node.exp{f, vs} Node.exp{g, ws}:
      Bool.all(Syms.is_eq(vs, ws), u => Code.is_eq(f, g))
    case _ _:
      False{}

def Atom.at_eq(a: Maybe<&2, Fl.Atom>, b: Maybe<&2, Fl.Atom>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{Fl.Atom.loc{i}} Some{Fl.Atom.loc{j}}:
      Nat.is_eq(i, j)
    case Some{Fl.Atom.imm{v}} Some{Fl.Atom.imm{w}}:
      Val.is_eq(v, w)
    case _ _:
      False{}

# what is known of a constant
def Val.sort(x: Maybe<&2, Nt.Number>) -> Sort:
  match x:
    case Some{x0}:
      Sort.num{Nt.Num.of(x0)}
    case None{}:
      Sort.any{}

# what is known of a part of a value: only Data has Data parts for sure
def Sort.part(so: Sort) -> Sort:
  match so:
    case Sort.any{}:
      Sort.any{}
    case _:
      Sort.data{}

def Sort.when(b: Bool, so: Sort) -> Sort:
  match b:
    case True{}:
      so
    case False{}:
      Sort.any{}

def Sort.sure(so: Sort) -> Sort:
  match so:
    case Sort.any{}:
      Sort.data{}
    case so0:
      so0

def Sort.is_eq(a: Sort, b: Sort) -> Bool:
  match a b:
    case Sort.any{} Sort.any{}:
      True{}
    case Sort.data{} Sort.data{}:
      True{}
    case Sort.num{t} Sort.num{u}:
      Nt.Num.is_eq(t, u)
    case _ _:
      False{}

def Ent.is_eq(a: Ent, b: Ent) -> Bool:
  match a b:
    case Ent{x, nd, so, up} Ent{y, ne, sp, uq}:
      Bool.all(Sort.is_eq(so, sp), u => Bool.all(Atom.at_eq(x, y), u => Bool.all(Nat.maybe_eq(up, uq), u => Node.is_eq(nd, ne))))

def Ents.is_eq(as: List<&2, Ent>, bs: List<&2, Ent>) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{a, r} Con{b, s}:
      Bool.all(Ent.is_eq(a, b), u => Ents.is_eq(r, s))
    case _ _:
      False{}

def Tab.is_eq(a: Tab, b: Tab) -> Bool:
  match a b:
    case Tab{es, m, n} Tab{fs, o, p}:
      Bool.all(Nat.is_eq(m, o), u => Bool.all(Nat.is_eq(n, p), u => Ents.is_eq(es, fs)))

def Mark.is_eq(a: Mark, b: Mark) -> Bool:
  match a b:
    case Mark.one{} Mark.one{}:
      True{}
    case Mark.some{} Mark.some{}:
      True{}
    case Mark.two{} Mark.two{}:
      True{}
    case _ _:
      False{}

def Frs.is_eq(as: List<&2, Fr>, bs: List<&2, Fr>) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{Fr{f, vs, mk}, r} Con{Fr{g, ws, ml}, s}:
      Bool.all(Mark.is_eq(mk, ml), u => Bool.all(Syms.is_eq(vs, ws), u => Bool.all(Frs.is_eq(r, s), u => Code.is_eq(f, g))))
    case _ _:
      False{}

# what a template says of the mode: it has no tasks, and ends with a value
def Mode.is_eq(a: Mode, b: Mode) -> Bool:
  match a b:
    case Mode{_, _, v, _, s, End.ret{}} Mode{_, _, w, _, r, End.ret{}}:
      Bool.and(Nt.Bool.is_eq(v, w), Nt.Bool.is_eq(s, r))
    case _ _:
      False{}

def Tpl.is_eq(a: Tpl, b: Tpl) -> Bool:
  match a b:
    case Tpl{v, St{c, e, fs, t, o}} Tpl{w, St{d, g, gs, u, q}}:
      Bool.all(Bool.and(Mode.is_eq(o, q), Fl.Way.is_eq(v, w)), x => Bool.all(Syms.is_eq(e, g), x => Bool.all(Tab.is_eq(t, u), x => Bool.all(Code.is_eq(c, d), x => Frs.is_eq(fs, gs)))))

# Hashes
# ------

def Hash.mix(+h: U32, x: U32) -> U32:
  U32.add(U32.add(U32.shln(h, 5n), h), x)

def Hash.nat(h: U32, n: Nat) -> U32:
  Hash.mix(h, U32.from_nat(n))

def Hash.name(k: List<&2, Word(8n)>, h: U32) -> U32:
  match k:
    case Nil{}:
      h
    case Con{b, rest}:
      Hash.name(rest, Hash.mix(h, Sd.Byte.to_u32(b)))

def Hash.atom(a: Cd.Atom, h: U32) -> U32:
  match a:
    case Cd.Atom.loc{i}:
      Hash.nat(h, i)
    case Cd.Atom.lab{k}:
      Hash.name(k, h)
    case Cd.Atom.glo{k}:
      Hash.name(k, h)
    case _:
      Hash.mix(h, 77)

# the first n levels of the code c
def Hash.code(n: Nat, c: Cd.Code, h: U32) -> U32:
  match n c:
    case 0n _:
      h
    case 1n+_ Cd.Code.ret{a}:
      Hash.atom(a, Hash.mix(h, 1))
    case 1n+_ Cd.Code.eval{a}:
      Hash.atom(a, Hash.mix(h, 2))
    case 1n+_ Cd.Code.app{_, f, x}:
      Hash.atom(f, Hash.atom(x, Hash.mix(h, 3)))
    case 1n+_ Cd.Code.apply{_, f, x}:
      Hash.atom(f, Hash.atom(x, Hash.mix(h, 4)))
    case 1n+_ Cd.Code.jump{k, _, _}:
      Hash.name(k, Hash.mix(h, 5))
    case 1n+(+p) Cd.Code.push{f, _, d}:
      Hash.code(p, f, Hash.code(p, d, Hash.mix(h, 6)))
    case 1n+p Cd.Code.tup{_, a, b, d}:
      Hash.code(p, d, Hash.atom(a, Hash.atom(b, Hash.mix(h, 7))))
    case 1n+p Cd.Code.con{a, b, d}:
      Hash.code(p, d, Hash.atom(a, Hash.atom(b, Hash.mix(h, 8))))
    case 1n+(+p) Cd.Code.clo{_, f, _, d}:
      Hash.code(p, f, Hash.code(p, d, Hash.mix(h, 9)))
    case 1n+(+p) Cd.Code.exp{f, _, d}:
      Hash.code(p, f, Hash.code(p, d, Hash.mix(h, 10)))
    case 1n+p Cd.Code.open{a, d}:
      Hash.code(p, d, Hash.atom(a, Hash.mix(h, 11)))
    case 1n+p Cd.Code.split{_, a, d}:
      Hash.code(p, d, Hash.atom(a, Hash.mix(h, 12)))
    case 1n+p Cd.Code.unpair{a, d}:
      Hash.code(p, d, Hash.atom(a, Hash.mix(h, 13)))
    case 1n+p Cd.Code.data{a, d}:
      Hash.code(p, d, Hash.atom(a, Hash.mix(h, 14)))
    case 1n+(+p) Cd.Code.mat{a, k, d, e}:
      Hash.code(p, d, Hash.code(p, e, Hash.name(k, Hash.atom(a, Hash.mix(h, 15)))))
    case 1n+(+p) Cd.Code.case{a, k, _, d, e}:
      Hash.code(p, d, Hash.code(p, e, Hash.name(k, Hash.atom(a, Hash.mix(h, 16)))))
    case 1n+p Cd.Code.rfl{_, d}:
      Hash.code(p, d, Hash.mix(h, 17))
    case 1n+_ Cd.Code.min{_, _}:
      Hash.mix(h, 18)
    case 1n+p Cd.Code.cut{as, d}:
      Hash.code(p, d, Hash.nat(Hash.mix(h, 19), List.length(&2, Cd.Atom, as)))
    case 1n+p Cd.Code.mark{k, _, d}:
      Hash.code(p, d, Hash.name(k, Hash.mix(h, 20)))
    case 1n+_ Cd.Code.stuck{}:
      Hash.mix(h, 21)

def Hash.frs(fs: List<&2, Fr>, h: U32) -> U32:
  match fs:
    case Nil{}:
      h
    case Con{Fr{f, vs, _}, rest}:
      Hash.frs(rest, Hash.code(4n, f, Hash.nat(h, List.length(&2, Sym, vs))))

# the same for a state and for its template
def St.hash(s: St) -> U32:
  match s:
    case St{c, e, fs, _, _}:
      Hash.frs(fs, Hash.code(6n, c, Hash.nat(5, List.length(&2, Sym, e))))

def Tpl.hash(t: Tpl) -> U32:
  match t:
    case Tpl{_, s}:
      St.hash(s)

# Templates
# ---------
#
# The template of a state has its own names: those that the state needs, in the
# order in which it needs them. A name that is built is a value that the block
# captures, and what else is known of it is lost; the node of a name that is not
# built goes into the template.

# the name i of the state is the symbol s of the template
type Seen is Data:
  Seen{i: Nat, s: Sym}

# as: what the block captures, the last one first; ms: a name that must be built
# first; ok: no name was missing
type Abs is Data:
  Abs{sn: List<&2, Seen>, as: List<&2, Fl.Atom>, t: Tab, ms: Maybe<&2, Nat>, ok: Bool}

type AbsSyms is Data:
  AbsSyms{ss: List<&2, Sym>, b: Abs}

# what to do for a symbol
type Visit is Data:
  Visit.done{s: Sym, b: Abs}
  Visit.con{x: Sym, y: Sym}
  # a new name for the name i, after the symbols of its node
  Visit.node{i: Nat, at: Maybe<&2, Fl.Atom>, nd: Node, so: Sort}

def Seen.find.if(same: Bool, s: Sym, rest: Unit -> Maybe<&2, Sym>) -> Maybe<&2, Sym>:
  match same:
    case True{}:
      Some{s}
    case False{}:
      rest(Unit{})

def Seen.find(sn: List<&2, Seen>, +i: Nat) -> Maybe<&2, Sym>:
  match sn:
    case Nil{}:
      None{}
    case Con{Seen{j, s}, rest}:
      Seen.find.if(Nat.is_eq(j, i), s, u => Seen.find(rest, i))

def Abs.seen(b: Abs, i: Nat) -> Maybe<&2, Sym>:
  match b:
    case Abs{sn, _, _, _, _}:
      Seen.find(sn, i)

# a new name with the entry e, for the name i
def Abs.add(b: Abs, i: Nat, e: Ent) -> Visit:
  match b:
    case Abs{sn, as, +t, ms, ok}:
      +s = Tab.next(t)
      Visit.done{s, Abs{Con{Seen{i, s}, sn}, as, Tab.add(t, e), ms, ok}}

# a new name for the name i, whose value is at a
def Abs.capture(b: Abs, i: Nat, a: Fl.Atom, so: Sort) -> Visit:
  match b:
    case Abs{sn, as, +t, ms, ok}:
      +s = Tab.next(t)
      Visit.done{s, Abs{Con{Seen{i, s}, sn}, Con{a, as}, Tab.new(t, Node.any{}, so, None{}), ms, ok}}

def Miss.or(ms: Maybe<&2, Nat>, i: Nat) -> Maybe<&2, Nat>:
  match ms:
    case Some{j}:
      Some{j}
    case None{}:
      Some{i}

# the same for a value that must be built first
def Abs.miss(b: Abs, +i: Nat, so: Sort) -> Visit:
  match b:
    case Abs{sn, as, +t, ms, ok}:
      +s = Tab.next(t)
      Visit.done{s, Abs{Con{Seen{i, s}, sn}, as, Tab.new(t, Node.any{}, so, None{}), Miss.or(ms, i), ok}}

def Abs.fail(b: Abs) -> Visit:
  match b:
    case Abs{sn, as, t, ms, _}:
      Visit.done{Sym.nil(), Abs{sn, as, t, ms, False{}}}

def Abs.data(bd: Bool, b: Abs, i: Nat, nd: Node, so: Sort) -> Visit:
  match bd:
    case True{}:
      Abs.miss(b, i, so)
    case False{}:
      Visit.node{i, None{}, nd, so}

def Abs.ent(e: Ent, bd: Bool, b: Abs, i: Nat) -> Visit:
  match e:
    case Ent{Some{Fl.Atom.imm{v}}, Node.fun{d, f, vs}, so, _}:
      Visit.node{i, Some{Fl.Atom.imm{v}}, Node.fun{d, f, vs}, so}
    case Ent{Some{Fl.Atom.imm{v}}, Node.exp{f, vs}, so, _}:
      Visit.node{i, Some{Fl.Atom.imm{v}}, Node.exp{f, vs}, so}
    case Ent{Some{Fl.Atom.imm{v}}, _, _, _}:
      Visit.done{Sym.imm{v}, b}
    case Ent{Some{a}, _, so, _}:
      Abs.capture(b, i, a, so)
    case Ent{None{}, Node.fun{d, f, vs}, so, _}:
      Visit.node{i, None{}, Node.fun{d, f, vs}, so}
    case Ent{None{}, Node.exp{f, vs}, so, _}:
      Visit.node{i, None{}, Node.exp{f, vs}, so}
    case Ent{None{}, Node.tup{q, x, y}, so, _}:
      Abs.data(bd, b, i, Node.tup{q, x, y}, so)
    case Ent{None{}, Node.row{as}, so, _}:
      Abs.data(bd, b, i, Node.row{as}, so)
    case Ent{None{}, Node.ctor{k, as}, so, _}:
      Abs.data(bd, b, i, Node.ctor{k, as}, so)
    case Ent{None{}, Node.part{_, _, _}, so, _}:
      Abs.miss(b, i, so)
    case Ent{None{}, Node.tail{_, _, _}, so, _}:
      Abs.miss(b, i, so)
    case Ent{None{}, Node.prim{_, _, _}, so, _}:
      Abs.miss(b, i, so)
    case Ent{None{}, Node.pick{_, _, _, _, _}, so, _}:
      Abs.miss(b, i, so)
    case _:
      Abs.fail(b)

def Abs.nam(hit: Maybe<&2, Sym>, t: Tab, bd: Bool, b: Abs, +i: Nat) -> Visit:
  match hit:
    case Some{s}:
      Visit.done{s, b}
    case None{}:
      Abs.ent(Tab.at(t, i), bd, b, i)

# bd: a pair must be built before the block captures it
def Abs.visit(s: Sym, t: Tab, bd: Bool, +b: Abs) -> Visit:
  match s:
    case Sym.imm{v}:
      Visit.done{Sym.imm{v}, b}
    case Sym.con{x, y}:
      Visit.con{x, y}
    case Sym.nam{+i}:
      Abs.nam(Abs.seen(b, i), t, bd, b, i)

def Node.kids(nd: Node) -> List<&2, Sym>:
  match nd:
    case Node.tup{_, x, y}:
      [x, y]
    case Node.row{as}:
      as
    case Node.ctor{_, as}:
      as
    case Node.fun{_, _, vs}:
      vs
    case Node.exp{_, vs}:
      vs
    case Node.part{x, _, _}:
      [x]
    case Node.tail{x, _, as}:
      Con{x, as}
    case Node.prim{_, a, b}:
      [a, b]
    case Node.pick{_, a, b, x, y}:
      [a, b, x, y]
    case _:
      Nil{}

# nd with the symbols ss in place of its own
def Node.with(nd: Node, ss: List<&2, Sym>) -> Node:
  match nd ss:
    case Node.tup{q, _, _} Con{x, Con{y, Nil{}}}:
      Node.tup{q, x, y}
    case Node.row{_} ss0:
      Node.row{ss0}
    case Node.ctor{k, _} ss0:
      Node.ctor{k, ss0}
    case Node.fun{d, f, _} ss0:
      Node.fun{d, f, ss0}
    case Node.exp{f, _} ss0:
      Node.exp{f, ss0}
    case _ _:
      Node.any{}

def AbsSyms.con(s: Sym, r: AbsSyms) -> AbsSyms:
  match r:
    case AbsSyms{ss, b}:
      AbsSyms{Con{s, ss}, b}

def Visit.end(v: Visit, next: Abs -> AbsSyms) -> AbsSyms:
  match v:
    case Visit.done{s, b}:
      AbsSyms.con(s, next(b))
    case _:
      next(Abs{Nil{}, Nil{}, Tab{Nil{}, 0n, 0n}, None{}, False{}})

def Visit.con.end(r: AbsSyms, next: Abs -> AbsSyms) -> AbsSyms:
  match r:
    case AbsSyms{Con{x, Con{y, Nil{}}}, b}:
      AbsSyms.con(Sym.con{x, y}, next(b))
    case AbsSyms{_, b}:
      next(b)

def Visit.node.end(r: AbsSyms, i: Nat, at: Maybe<&2, Fl.Atom>, nd: Node, so: Sort, next: Abs -> AbsSyms) -> AbsSyms:
  match r:
    case AbsSyms{ss, b}:
      Visit.end(Abs.add(b, i, Ent{at, Node.with(nd, ss), so, None{}}), next)

def Visit.then(v: Visit, b: Abs, kids: List<&2, Sym> -> Abs -> AbsSyms, next: Abs -> AbsSyms) -> AbsSyms:
  match v:
    case Visit.done{s, b2}:
      AbsSyms.con(s, next(b2))
    case Visit.con{x, y}:
      Visit.con.end(kids([x, y], b), next)
    case Visit.node{i, at, +nd, so}:
      Visit.node.end(kids(Node.kids(nd), b), i, at, nd, so, next)

# the symbols of the template for ss; n: at most how many to visit on a path
def Abs.syms(n: Nat, +t: Tab, +bd: Bool, ss: List<&2, Sym>, +b: Abs) -> AbsSyms:
  match n ss:
    case _ Nil{}:
      AbsSyms{Nil{}, b}
    case 1n+(+p) Con{s, rest}:
      Visit.then(Abs.visit(s, t, bd, b), b, ks => b2 => Abs.syms(p, t, bd, ks, b2), b2 => Abs.syms(p, t, bd, rest, b2))
    case 0n _:
      Visit.end(Abs.fail(b), b2 => AbsSyms{Nil{}, b2})

def Abs.fuel() -> Nat:
  U32.to_nat(100000)

type AbsFrs is Data:
  AbsFrs{fs: List<&2, Fr>, b: Abs}

def AbsFrs.con(f: Fr, r: AbsFrs) -> AbsFrs:
  match r:
    case AbsFrs{fs, b}:
      AbsFrs{Con{f, fs}, b}

def AbsFrs.then(r: AbsSyms, f: Cd.Code, mk: Mark, next: Abs -> AbsFrs) -> AbsFrs:
  match r:
    case AbsSyms{vs, b}:
      AbsFrs.con(Fr{f, vs, mk}, next(b))

# the frames of the template for fs; mk: the mark of the first one
def Abs.frs(+t: Tab, fs: List<&2, Fr>, mk: Mark, b: Abs) -> AbsFrs:
  match fs:
    case Nil{}:
      AbsFrs{Nil{}, b}
    case Con{Fr{f, vs, _}, rest}:
      AbsFrs.then(Abs.syms(Abs.fuel(), t, False{}, vs, b), f, mk, b2 => Abs.frs(t, rest, Mark.some{}, b2))

# a template with no names; with one for the value that the block gets
def Abs.start() -> Abs:
  Abs{Nil{}, Nil{}, Tab{Nil{}, 0n, 0n}, None{}, True{}}

def Abs.hole() -> Abs:
  Abs{Nil{}, Nil{}, Tab.new(Tab{Nil{}, 0n, 0n}, Node.any{}, Sort.any{}, None{}), None{}, True{}}

def Mode.new(wk: Bool, sl: Bool, en: End) -> Mode:
  Mode{Nil{}, False{}, wk, False{}, sl, en}

def Mode.is_slow(o: Mode) -> Bool:
  match o:
    case Mode{_, _, _, _, sl, _}:
      sl

def Mode.plain(sl: Bool) -> Mode:
  Mode.new(False{}, sl, End.ret{})

# a template, and what its block captures
type Made is Data:
  Made.ok{t: Tpl, as: List<&2, Fl.Atom>}
  # once the name i is built; t: the template then
  Made.miss{i: Nat, t: Tpl}
  Made.no{}

def Abs.made(b: Abs, tpl: Tab -> Tpl) -> Made:
  match b:
    case Abs{_, as, t, None{}, True{}}:
      Made.ok{tpl(t), List.reverse(&2, Fl.Atom, as)}
    case Abs{_, _, t, Some{i}, True{}}:
      Made.miss{i, tpl(t)}
    case _:
      Made.no{}

def Fun.made(r: AbsSyms, d: Bool, f: Cd.Code) -> Made:
  match r:
    case AbsSyms{vs, b}:
      Abs.made(b, t => Tpl{Fl.Way.fun{d}, St{f, Syms.snoc(vs, Sym.nam{0n}), Nil{}, t, Mode.plain(False{})}})

# the block of a function that has the code f and the values vs
def Fun.tpl(t: Tab, d: Bool, f: Cd.Code, vs: List<&2, Sym>) -> Made:
  Fun.made(Abs.syms(Abs.fuel(), t, True{}, vs, Abs.hole()), d, f)

def Exp.made(r: AbsSyms, f: Cd.Code) -> Made:
  match r:
    case AbsSyms{vs, b}:
      Abs.made(b, t => Tpl{Fl.Way.exp{}, St{f, vs, Nil{}, t, Mode.plain(False{})}})

def Exp.tpl(t: Tab, f: Cd.Code, vs: List<&2, Sym>) -> Made:
  Exp.made(Abs.syms(Abs.fuel(), t, True{}, vs, Abs.start()), f)

def Frs.made(r: AbsFrs, w: Fl.Way, sl: Bool) -> Made:
  match r:
    case AbsFrs{fs, b}:
      Abs.made(b, t => Tpl{w, St{Cd.Code.ret{Cd.Atom.loc{0n}}, [Sym.nam{0n}], fs, t, Mode.plain(sl)}})

# the block that gives a value to the frames fs
def Frs.tpl(t: Tab, w: Fl.Way, fs: List<&2, Fr>, sl: Bool) -> Made:
  Frs.made(Abs.frs(t, fs, Mark.one{}, Abs.hole()), w, sl)

def St.made.frs(r: AbsFrs, c: Cd.Code, e: List<&2, Sym>, sl: Bool) -> Made:
  match r:
    case AbsFrs{fs, b}:
      Abs.made(b, t => Tpl{Fl.Way.run{}, St{c, e, fs, t, Mode.plain(sl)}})

def St.made.env(r: AbsSyms, t: Tab, c: Cd.Code, fs: List<&2, Fr>, sl: Bool) -> Made:
  match r:
    case AbsSyms{e, b}:
      St.made.frs(Abs.frs(t, fs, Mark.some{}, b), c, e, sl)

# the block that goes on with the state s
def St.made(s: St) -> Made:
  match s:
    case St{c, e, fs, +t, o}:
      St.made.env(Abs.syms(Abs.fuel(), t, False{}, e, Abs.start()), t, c, fs, Mode.is_slow(o))

# The blocks of the program
# -------------------------

type Hit is Data:
  Hit.none{}
  # the template is there, without a block
  Hit.open{}
  Hit.at{u: Nat}

def Hit.or(h: Hit) -> Hit:
  match h:
    case Hit.at{u}:
      Hit.at{u}
    case _:
      Hit.open{}

# the number of the block when the memo is the template; else what rest says
def Hit.pick(same: Bool, u: Maybe<&2, Nat>, rest: Unit -> Hit) -> Hit:
  match same u:
    case True{} Some{n}:
      Hit.at{n}
    case True{} None{}:
      Hit.or(rest(Unit{}))
    case False{} _:
      rest(Unit{})

def Made.is(m: Made, t: Tpl) -> Bool:
  match m:
    case Made.ok{t2, _}:
      Tpl.is_eq(t2, t)
    case Made.miss{_, t2}:
      Tpl.is_eq(t2, t)
    case _:
      False{}

def Memo.is(m: Memo, t: Tpl) -> Bool:
  match m:
    case Memo.raw{s}:
      Made.is(St.made(s), t)
    case Memo.tpl{t2, _}:
      Tpl.is_eq(t2, t)

def Memo.num(m: Memo) -> Maybe<&2, Nat>:
  match m:
    case Memo.raw{_}:
      None{}
    case Memo.tpl{_, u}:
      u

def Bit.pick(~A: Type, zero: Bool, lo: Unit -> A, hi: Unit -> A) -> A:
  match zero:
    case True{}:
      lo(Unit{})
    case False{}:
      hi(Unit{})

def Bit.is_zero(b: U32) -> Bool:
  U32.is_zero(U32.and(b, 1))

# b: the bits of h that are left
def Memos.find(ms: Memos, +b: U32, +h: U32, +t: Tpl) -> Hit:
  match ms:
    case Memos.none{}:
      Hit.none{}
    case Memos.node{i, +m, +lo, +hi}:
      Hit.pick(Bool.all(U32.is_eq(i, h), x => Memo.is(m, t)), Memo.num(m),
        x => Bit.pick(~Hit, Bit.is_zero(b), y => Memos.find(lo, U32.shr(b), h, t), y => Memos.find(hi, U32.shr(b), h, t)))

# whether there is a memo with the hash h
def Memos.has(ms: Memos, +b: U32, +h: U32) -> Bool:
  match ms:
    case Memos.none{}:
      False{}
    case Memos.node{i, _, +lo, +hi}:
      Bool.any(U32.is_eq(i, h), x => Bit.pick(~Bool, Bit.is_zero(b), y => Memos.has(lo, U32.shr(b), h), y => Memos.has(hi, U32.shr(b), h)))

def Memos.add(ms: Memos, +b: U32, +h: U32, +m: Memo) -> Memos:
  match ms:
    case Memos.none{}:
      Memos.node{h, m, Memos.none{}, Memos.none{}}
    case Memos.node{+i, +n, +lo, +hi}:
      Bit.pick(~Memos, Bit.is_zero(b), y => Memos.node{i, n, Memos.add(lo, U32.shr(b), h, m), hi}, y => Memos.node{i, n, lo, Memos.add(hi, U32.shr(b), h, m)})

def World.find(w: World, +t: Tpl) -> Hit:
  match w:
    case World{_, ms, _, _, _, _, _}:
      +h = Tpl.hash(t)
      Memos.find(ms, h, h, t)

def World.has(w: World, +h: U32) -> Bool:
  match w:
    case World{_, ms, _, _, _, _, _}:
      Memos.has(ms, h, h)

# w with a memo of the hash h
def World.memo(w: World, +h: U32, m: Memo) -> World:
  match w:
    case World{u, ms, td, or, lg, z, pl}:
      World{u, Memos.add(ms, h, h, m), td, or, lg, z, pl}

# the number of the block of a template
type Placed is Data:
  Placed{u: Nat, w: World}

def World.new(w: World, +t: Tpl) -> Placed:
  match w:
    case World{+u, ms, td, or, lg, z, pl}:
      +h = Tpl.hash(t)
      Placed{u, World{1n+u, Memos.add(ms, h, h, Memo.tpl{t, Some{u}}), Con{Todo{u, t}, td}, or, lg, z, pl}}

def World.place.of(h: Hit, w: World, t: Tpl) -> Placed:
  match h:
    case Hit.at{u}:
      Placed{u, w}
    case _:
      World.new(w, t)

def World.place(+w: World, +t: Tpl) -> Placed:
  World.place.of(World.find(w, t), w, t)

type Asked is Data:
  Asked{yes: Bool, w: World}

def World.told(w: World, or: Oracle, k: List<&2, Word(8n)>, +yes: Bool) -> Asked:
  match w:
    case World{u, ms, td, _, lg, z, pl}:
      Asked{yes, World{u, ms, td, or, Con{Choice{k, yes}, lg}, z, pl}}

def World.ask.if(ok: Bool, w: World, n: Nat, g: Nat, z: Nat, k: List<&2, Word(8n)>) -> Asked:
  match ok:
    case True{}:
      World.told(w, Oracle.fuel{Nat.sub(n, 1n), Nat.sub(g, z)}, k, True{})
    case False{}:
      World.told(w, Oracle.fuel{n, g}, k, False{})

def World.ask.of(or: Oracle, w: World, +z: Nat, k: List<&2, Word(8n)>) -> Asked:
  match or:
    case Oracle.fuel{+n, +g}:
      World.ask.if(Bool.and(Nat.is_lt(0n, n), Nat.is_le(z, g)), w, n, g, z, k)
    case Oracle.log{Con{Choice{_, u}, rest}}:
      World.told(w, Oracle.log{rest}, k, u)
    case Oracle.log{Nil{}}:
      World.told(w, Oracle.log{Nil{}}, k, False{})

# whether to put the code of the def k, of the size z, in place of a call
def World.ask(+w: World, z: Nat, k: List<&2, Word(8n)>) -> Asked:
  match w:
    case World{_, _, _, or, _, _, _}:
      World.ask.of(or, w, z, k)

# Sizes
# -----

# n less the size of c, a code with no case; 0 when it has one
def Code.left(c: Cd.Code, n: Nat) -> Nat:
  match c n:
    case _ 0n:
      0n
    case Cd.Code.push{f, _, d} 1n+p:
      Code.left(f, Code.left(d, p))
    case Cd.Code.tup{_, _, _, d} 1n+p:
      Code.left(d, p)
    case Cd.Code.con{_, _, d} n0:
      Code.left(d, n0)
    case Cd.Code.clo{_, _, _, d} 1n+p:
      Code.left(d, p)
    case Cd.Code.exp{_, _, d} 1n+p:
      Code.left(d, p)
    case Cd.Code.open{_, d} n0:
      Code.left(d, n0)
    case Cd.Code.split{_, _, d} 1n+p:
      Code.left(d, p)
    case Cd.Code.unpair{_, d} 1n+p:
      Code.left(d, p)
    case Cd.Code.data{_, d} 1n+p:
      Code.left(d, p)
    case Cd.Code.mat{_, _, _, _} _:
      0n
    case Cd.Code.case{_, _, _, _, _} _:
      0n
    case Cd.Code.rfl{_, d} 1n+p:
      Code.left(d, p)
    case Cd.Code.cut{_, d} n0:
      Code.left(d, n0)
    case Cd.Code.mark{_, _, d} n0:
      Code.left(d, n0)
    case _ 1n+p:
      1n+p

# a copy of c costs no more than a jump to it
def Code.is_small(c: Cd.Code) -> Bool:
  Nat.is_lt(0n, Code.left(c, 8n))

# how many instructions c has
def Code.size(c: Cd.Code) -> Nat:
  match c:
    case Cd.Code.push{f, _, d}:
      Nat.add(1n, Nat.add(Code.size(f), Code.size(d)))
    case Cd.Code.tup{_, _, _, d}:
      1n+Code.size(d)
    case Cd.Code.con{_, _, d}:
      Code.size(d)
    case Cd.Code.clo{_, f, _, d}:
      Nat.add(1n, Nat.add(Code.size(f), Code.size(d)))
    case Cd.Code.exp{_, _, d}:
      1n+Code.size(d)
    case Cd.Code.open{_, d}:
      Code.size(d)
    case Cd.Code.split{_, _, d}:
      1n+Code.size(d)
    case Cd.Code.unpair{_, d}:
      1n+Code.size(d)
    case Cd.Code.data{_, d}:
      1n+Code.size(d)
    case Cd.Code.mat{_, _, h, m}:
      Nat.add(1n, Nat.add(Code.size(h), Code.size(m)))
    case Cd.Code.case{_, _, _, h, m}:
      Nat.add(1n, Nat.add(Code.size(h), Code.size(m)))
    case Cd.Code.rfl{_, d}:
      1n+Code.size(d)
    case Cd.Code.cut{_, d}:
      Code.size(d)
    case Cd.Code.mark{_, _, d}:
      Code.size(d)
    case Cd.Code.stuck{}:
      0n
    case _:
      1n

def Atom.is_loc(a: Cd.Atom, l: Nat) -> Bool:
  match a:
    case Cd.Atom.loc{i}:
      Nat.is_eq(i, l)
    case _:
      False{}

def Atoms.find.if(hit: Bool, rest: Unit -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match hit:
    case True{}:
      Some{0n}
    case False{}:
      Maybe.map(&2, Nat, Nat, n => 1n+n, rest(Unit{}))

# where the level l is in as
def Atoms.find(as: List<&2, Cd.Atom>, +l: Nat) -> Maybe<&2, Nat>:
  match as:
    case Nil{}:
      None{}
    case Con{a, rest}:
      Atoms.find.if(Atom.is_loc(a, l), u => Atoms.find(rest, l))

def Hole.cut(l: Maybe<&2, Nat>, next: Nat -> Bool) -> Bool:
  match l:
    case Some{i}:
      next(i)
    case None{}:
      True{}

def Hole.if(ok: Bool, next: Unit -> Bool) -> Bool:
  match ok:
    case True{}:
      False{}
    case False{}:
      next(Unit{})

# whether c first looks into the value at the level l, or never needs it
def Hole.is_used(c: Cd.Code, +l: Nat) -> Bool:
  match c:
    case Cd.Code.ret{_}:
      True{}
    case Cd.Code.eval{a}:
      Atom.is_loc(a, l)
    case Cd.Code.app{_, f, _}:
      Atom.is_loc(f, l)
    case Cd.Code.apply{_, f, _}:
      Atom.is_loc(f, l)
    case Cd.Code.con{a, b, d}:
      Hole.if(Bool.or(Atom.is_loc(a, l), Atom.is_loc(b, l)), u => Hole.is_used(d, l))
    case Cd.Code.open{_, d}:
      Hole.is_used(d, l)
    case Cd.Code.split{_, a, _}:
      Atom.is_loc(a, l)
    case Cd.Code.unpair{a, _}:
      Atom.is_loc(a, l)
    case Cd.Code.data{a, _}:
      Atom.is_loc(a, l)
    case Cd.Code.mat{a, _, _, _}:
      Atom.is_loc(a, l)
    case Cd.Code.case{a, _, _, _, _}:
      Atom.is_loc(a, l)
    case Cd.Code.rfl{a, _}:
      Atom.is_loc(a, l)
    case Cd.Code.cut{as, d}:
      Hole.cut(Atoms.find(as, l), i => Hole.is_used(d, i))
    case Cd.Code.mark{_, _, d}:
      Hole.is_used(d, l)
    case _:
      False{}

# Moves
# -----

def Acted.step(s: St, w: World) -> Acted:
  Acted{Act.step{s}, w}

def Acted.end(c: Fl.Code, w: World) -> Acted:
  Acted{Act.tail{c}, w}

def Acted.stuck(w: World) -> Acted:
  Acted.end(Fl.Code.stuck{}, w)

def Acted.fail(w: World) -> Acted:
  Acted{Act.fail{}, w}

def St.tab(s: St) -> Tab:
  match s:
    case St{_, _, _, t, _}:
      t

def St.frames(s: St) -> List<&2, Fr>:
  match s:
    case St{_, _, fs, _, _}:
      fs

# s with the code c, the environment e and the names t
def St.go(s: St, c: Cd.Code, e: List<&2, Sym>, t: Tab) -> St:
  match s:
    case St{_, _, fs, _, o}:
      St{c, e, fs, t, o}

def St.names(s: St, t: Tab) -> St:
  match s:
    case St{c, e, fs, _, o}:
      St{c, e, fs, t, o}

# s, once the name i is built
def St.task(s: St, i: Nat) -> St:
  match s:
    case St{c, e, fs, t, Mode{tk, sh, wk, no, sl, en}}:
      St{c, e, fs, t, Mode{Con{i, tk}, sh, wk, no, sl, en}}

# s with the names t, in which the first task is done
def St.done(s: St, t: Tab) -> St:
  match s:
    case St{c, e, fs, _, Mode{Con{_, tk}, sh, wk, no, sl, en}}:
      St{c, e, fs, t, Mode{tk, sh, wk, no, sl, en}}
    case s0:
      s0

def Mode.shared(o: Mode, b: Bool) -> Mode:
  match o:
    case Mode{tk, _, wk, no, sl, en}:
      Mode{tk, b, wk, no, sl, en}

def Mode.is_shared(o: Mode) -> Bool:
  match o:
    case Mode{_, sh, _, _, _, _}:
      sh

def Mode.is_walk(o: Mode) -> Bool:
  match o:
    case Mode{_, _, wk, _, _, _}:
      wk

# a jump cannot end the block: it still has to do what only it can
def Mode.is_held(o: Mode) -> Bool:
  match o:
    case Mode{_, _, _, _, _, End.pap{_, _, _}}:
      True{}
    case Mode{_, _, wk, _, _, _}:
      wk

def St.mode(s: St) -> Mode:
  match s:
    case St{_, _, _, _, o}:
      o

def St.is_slow(s: St) -> Bool:
  Mode.is_slow(St.mode(s))

def St.shared(s: St, b: Bool) -> St:
  match s:
    case St{c, e, fs, t, o}:
      St{c, e, fs, t, Mode.shared(o, b)}

def Frs.mark(fs: List<&2, Fr>) -> List<&2, Fr>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fr{f, vs, _}, rest}:
      Con{Fr{f, vs, Mark.two{}}, Frs.mark(rest)}

def St.mark.if(one: Bool, s: St) -> St:
  match one s:
    case False{} St{c, e, fs, t, o}:
      St{c, e, Frs.mark(fs), t, o}
    case _ s0:
      s0

def Code.is_stuck(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.stuck{}:
      True{}
    case _:
      False{}

# a test: h, or the code m in the state s2
def Acted.fork(f: Fork, h: St, s2: St, +m: Cd.Code, w: World) -> Acted:
  +one = Code.is_stuck(m)
  Acted{Act.fork{f, St.mark.if(one, h), St.mark.if(one, s2)}, w}

# Ends
# ----

type Pushed is Data:
  Pushed.ok{c: Fl.Code, w: World}
  # once the name i is built
  Pushed.miss{i: Nat, w: World}
  Pushed.no{w: World}

def Pushed.act(r: Pushed, s: St) -> Acted:
  match r:
    case Pushed.ok{c, w}:
      Acted.end(c, w)
    case Pushed.miss{i, w}:
      Acted.step(St.task(s, i), w)
    case Pushed.no{w}:
      Acted.fail(w)

def Ctx.fn(cx: Ctx, u: Nat) -> Nt.Fn:
  match cx:
    case Ctx{o, _, _, _}:
      Fa.Home.fn(o, u)

def Placed.push(r: Placed, cx: Ctx, next: Nt.Fn -> World -> Pushed) -> Pushed:
  match r:
    case Placed{u, w}:
      next(Ctx.fn(cx, u), w)

def Made.push(m: Made, cx: Ctx, w: World, next: Nt.Fn -> List<&2, Fl.Atom> -> World -> Pushed) -> Pushed:
  match m:
    case Made.ok{t, as}:
      Placed.push(World.place(w, t), cx, f => w2 => next(f, as, w2))
    case Made.miss{i, _}:
      Pushed.miss{i, w}
    case Made.no{}:
      Pushed.no{w}

# how many names s has
def Sym.weight(s: Sym) -> Nat:
  match s:
    case Sym.nam{_}:
      1n
    case Sym.imm{_}:
      0n
    case Sym.con{a, b}:
      Nat.add(Sym.weight(a), Sym.weight(b))

def Syms.weight(ss: List<&2, Sym>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{s, rest}:
      Nat.add(Sym.weight(s), Syms.weight(rest))

def List.waits.cut(i: Maybe<&2, Nat>, next: Nat -> Bool) -> Bool:
  match i:
    case Some{j}:
      next(j)
    case None{}:
      False{}

# whether the value at the level l is a list to the code c
def List.waits(c: Cd.Code, +l: Nat) -> Bool:
  match c:
    case Cd.Code.apply{_, _, p}:
      Atom.is_loc(p, l)
    case Cd.Code.open{a, d}:
      Bool.any(Atom.is_loc(a, l), u => List.waits(d, l))
    case Cd.Code.con{_, b, d}:
      Bool.any(Atom.is_loc(b, l), u => List.waits(d, l))
    case Cd.Code.push{f, as, d}:
      Bool.any(List.waits.cut(Atoms.find(as, l), i => List.waits(f, i)), u => List.waits(d, l))
    case Cd.Code.cut{as, d}:
      List.waits.cut(Atoms.find(as, l), i => List.waits(d, i))
    case Cd.Code.tup{_, _, _, d}:
      List.waits(d, l)
    case Cd.Code.clo{_, _, _, d}:
      List.waits(d, l)
    case Cd.Code.exp{_, _, d}:
      List.waits(d, l)
    case Cd.Code.split{_, _, d}:
      List.waits(d, l)
    case Cd.Code.unpair{_, d}:
      List.waits(d, l)
    case Cd.Code.data{_, d}:
      List.waits(d, l)
    case Cd.Code.rfl{_, d}:
      List.waits(d, l)
    case Cd.Code.mark{_, _, d}:
      List.waits(d, l)
    case _:
      False{}

def Frs.count.if(take: Bool, next: Unit -> Nat) -> Nat:
  match take:
    case True{}:
      1n+next(Unit{})
    case False{}:
      0n

# how many of the frames fs become one block: a block holds about as many names
# as room says, and no list goes from one block to the next
def Frs.count(fs: List<&2, Fr>, first: Bool, +room: Nat) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{Fr{f, +vs, _}, +rest}:
      +n = Syms.weight(vs)
      Frs.count.if(Bool.or(Bool.or(first, Nat.is_le(n, room)), List.waits(f, List.length(&2, Sym, vs))), u => Frs.count(rest, False{}, Nat.sub(room, n)))

def Frs.room() -> Nat:
  12n

def Frs.top(+fs: List<&2, Fr>) -> List<&2, Fr>:
  List.take(&2, Fr, fs, Frs.count(fs, True{}, Frs.room()))

def Frs.older(+fs: List<&2, Fr>) -> List<&2, Fr>:
  List.drop(&2, Fr, fs, Frs.count(fs, True{}, Frs.room()))

# s with the frames that go into its template
def St.topped(s: St) -> St:
  match s:
    case St{c, e, fs, t, o}:
      St{c, e, Frs.top(fs), t, o}

# c, with the frames fs pushed before it; n: at most how many there are
def Frs.push(n: Nat, +cx: Ctx, +t: Tab, +sl: Bool, fs: List<&2, Fr>, w: World, c: Fl.Code) -> Pushed:
  match n fs:
    case _ Nil{}:
      Pushed.ok{c, w}
    case 1n+p Con{+f, +rest}:
      Made.push(Frs.tpl(t, Fl.Way.frame{}, Frs.top(Con{f, rest}), sl), cx, w,
        g => as => w2 => Frs.push(p, cx, t, sl, Frs.older(Con{f, rest}), w2, Fl.Code.push{g, as, c}))
    case 0n _:
      Pushed.no{w}

def St.push(cx: Ctx, +s: St, fs: List<&2, Fr>, w: World, c: Fl.Code) -> Acted:
  Pushed.act(Frs.push(Abs.fuel(), cx, St.tab(s), St.is_slow(s), fs, w, c), s)

# Shared states
# -------------

# how many values a jump may give
def Jump.limit() -> Nat:
  22n

# the first path goes on; the next ones jump to its block
def St.memo.hit(h: Hit, +cx: Ctx, +s: St, w: World, +t: Tpl, +as: List<&2, Fl.Atom>) -> Acted:
  match h:
    case Hit.none{}:
      Acted.step(St.shared(s, False{}), World.memo(w, Tpl.hash(t), Memo.tpl{t, None{}}))
    case _:
      Pushed.act(Placed.push(World.place(w, t), cx,
        f => w2 => Frs.push(Abs.fuel(), cx, St.tab(s), St.is_slow(s), Frs.older(St.frames(s)), w2, Fl.Code.jump{f, as})), s)

def St.memo.if(few: Bool, cx: Ctx, +s: St, +w: World, +t: Tpl, as: List<&2, Fl.Atom>) -> Acted:
  match few:
    case True{}:
      St.memo.hit(World.find(w, t), cx, s, w, t, as)
    case False{}:
      Acted.step(St.shared(s, False{}), w)

def St.memo.made(m: Made, cx: Ctx, +s: St, w: World) -> Acted:
  match m:
    case Made.ok{t, +as}:
      St.memo.if(Nat.is_le(List.length(&2, Fl.Atom, as), Jump.limit()), cx, s, w, t, as)
    case Made.miss{i, _}:
      Acted.step(St.task(s, i), w)
    case _:
      Acted.step(St.shared(s, False{}), w)

# r: s with the frames that its template has
def St.memo.of(there: Bool, cx: Ctx, +s: St, +r: St, w: World) -> Acted:
  match there:
    case False{}:
      Acted.step(St.shared(s, False{}), World.memo(w, St.hash(r), Memo.raw{r}))
    case True{}:
      St.memo.made(St.made(r), cx, s, w)

def St.memo.try(skip: Bool, cx: Ctx, +s: St, +w: World) -> Acted:
  match skip:
    case True{}:
      Acted.step(St.shared(s, False{}), w)
    case False{}:
      +r = St.topped(s)
      St.memo.of(World.has(w, St.hash(r)), cx, s, r, w)

def St.is_alone(s: St) -> Bool:
  match s:
    case St{c, _, _, _, o}:
      Bool.or(Mode.is_held(o), Code.is_small(c))

# go on with the shared state s
def St.memo(cx: Ctx, +s: St, w: World) -> Acted:
  St.memo.try(St.is_alone(s), cx, s, w)

def St.emit.if(sh: Bool, cx: Ctx, s: St, w: World, act: Unit -> Acted) -> Acted:
  match sh:
    case True{}:
      St.memo(cx, s, w)
    case False{}:
      act(Unit{})

# do act in the state s; it writes code
def St.emit(cx: Ctx, +s: St, w: World, act: Unit -> Acted) -> Acted:
  St.emit.if(Mode.is_shared(St.mode(s)), cx, s, w, act)

# Tails
# -----

def St.tail.got(g: Got, cx: Ctx, +s: St, fs: List<&2, Fr>, w: World, mk: List<&2, Fl.Atom> -> Fl.Code) -> Acted:
  match g:
    case Got.ok{as}:
      St.push(cx, s, fs, w, mk(as))
    case Got.miss{i}:
      Acted.step(St.task(s, i), w)
    case Got.no{}:
      Acted.fail(w)

def St.tail.if(walk: Bool, cx: Ctx, +s: St, fs: List<&2, Fr>, w: World, ss: List<&2, Sym>, mk: List<&2, Fl.Atom> -> Fl.Code) -> Acted:
  match walk:
    case True{}:
      Acted.fail(w)
    case False{}:
      St.tail.got(Tab.atoms(St.tab(s), ss), cx, s, fs, w, mk)

# end the state s with the code that mk makes of the values ss; the frames of r
# wait
def St.tail(+cx: Ctx, +s: St, +r: St, +w: World, ss: List<&2, Sym>, mk: List<&2, Fl.Atom> -> Fl.Code) -> Acted:
  St.emit(cx, s, w, u => St.tail.if(Mode.is_walk(St.mode(r)), cx, s, St.frames(r), w, ss, mk))

def Ret.code(as: List<&2, Fl.Atom>) -> Fl.Code:
  match as:
    case Con{a, _}:
      Fl.Code.ret{a}
    case _:
      Fl.Code.stuck{}

def Eval.code(as: List<&2, Fl.Atom>) -> Fl.Code:
  match as:
    case Con{a, _}:
      Fl.Code.eval{a}
    case _:
      Fl.Code.stuck{}

def App.code(d: Bool, as: List<&2, Fl.Atom>) -> Fl.Code:
  match as:
    case Con{f, Con{x, _}}:
      Fl.Code.app{d, f, x}
    case _:
      Fl.Code.stuck{}

def Min.code(as: List<&2, Fl.Atom>) -> Fl.Code:
  match as:
    case Con{a, Con{b, _}}:
      Fl.Code.min{a, b}
    case _:
      Fl.Code.stuck{}

# Building
# --------

def Ent.sort(e: Ent) -> Sort:
  match e:
    case Ent{_, _, so, _}:
      so

def Tab.put(+t: Tab, +i: Nat, a: Fl.Atom, nd: Node) -> Tab:
  Tab.set(t, i, Ent{Some{a}, nd, Ent.sort(Tab.at(t, i)), None{}})

# the operation o builds the name i, whose node is nd
def St.built(+s: St, +t: Tab, i: Nat, nd: Node, o: Fl.Op, w: World) -> Acted:
  Acted{Act.bind{Bind.op{o}, St.done(s, Tab.bind(Tab.put(t, i, Fl.Atom.loc{Tab.vals(t)}, nd)))}, w}

def St.build.got(g: Got, +s: St, i: Nat, nd: Node, w: World, mk: List<&2, Fl.Atom> -> Fl.Op) -> Acted:
  match g:
    case Got.ok{as}:
      St.built(s, St.tab(s), i, nd, mk(as), w)
    case Got.miss{j}:
      Acted.step(St.task(s, j), w)
    case Got.no{}:
      Acted.fail(w)

def Tup.op(q: Bk.Quan, as: List<&2, Fl.Atom>) -> Fl.Op:
  match as:
    case Con{a, Con{b, _}}:
      Fl.Op.tup{q, a, b}
    case _:
      Fl.Op.exp{Fl.Rt.stuck(), Nil{}}

def Prim.op(p: Nt.Prim, as: List<&2, Fl.Atom>) -> Fl.Op:
  match as:
    case Con{a, Con{b, _}}:
      Fl.Op.prim{p, a, b}
    case _:
      Fl.Op.exp{Fl.Rt.stuck(), Nil{}}

def Pick.op(r: Nt.Rel, as: List<&2, Fl.Atom>) -> Fl.Op:
  match as:
    case Con{a, Con{b, Con{x, Con{y, _}}}}:
      Fl.Op.pick{r, a, b, x, y}
    case _:
      Fl.Op.exp{Fl.Rt.stuck(), Nil{}}

def Hold.of(as: List<&2, Fl.Atom>, +s: St, i: Nat, nd: Node, v: Fl.Val, o: List<&2, Fl.Atom> -> Fl.Op, w: World) -> Acted:
  match as:
    case Nil{}:
      Acted.step(St.done(s, Tab.put(St.tab(s), i, Fl.Atom.imm{v}, nd)), w)
    case Con{a, rest}:
      St.built(s, St.tab(s), i, nd, o(Con{a, rest}), w)

def Placed.act(r: Placed, cx: Ctx, next: Nt.Fn -> World -> Acted) -> Acted:
  match r:
    case Placed{u, w}:
      next(Ctx.fn(cx, u), w)

def Made.act(m: Made, cx: Ctx, +s: St, w: World, next: Nt.Fn -> List<&2, Fl.Atom> -> World -> Acted) -> Acted:
  match m:
    case Made.ok{t, as}:
      Placed.act(World.place(w, t), cx, f => w2 => next(f, as, w2))
    case Made.miss{i, _}:
      Acted.step(St.task(s, i), w)
    case Made.no{}:
      Acted.fail(w)

# the pair of a and of the row as, for the name i
def Row.split(as: List<&2, Sym>, +t: Tab, i: Nat, a: Sym) -> Tab:
  match as:
    case Nil{}:
      Tab.set(t, i, Ent{None{}, Node.tup{Bk.Quan.Q1{}, a, Sym.unit()}, Sort.any{}, None{}})
    case Con{b, rest}:
      Tab.set(Tab.add(t, Ent{None{}, Node.row{Con{b, rest}}, Sort.any{}, None{}}), i, Ent{None{}, Node.tup{Bk.Quan.Q1{}, a, Tab.next(t)}, Sort.any{}, None{}})

def Tab.halves(t: Tab, x: Sym, fst: Bool, +i: Nat, +j: Nat, +n: Nat) -> Tab:
  match fst:
    case True{}:
      Tab.put(Tab.put(t, i, Fl.Atom.loc{n}, Node.any{}), j, Fl.Atom.loc{1n+n}, Node.any{})
    case False{}:
      Tab.put(Tab.put(t, j, Fl.Atom.loc{n}, Node.any{}), i, Fl.Atom.loc{1n+n}, Node.any{})

# take the pair x apart: its components are the names i and j
def St.build.part(g: Got, +s: St, i: Nat, x: Sym, fst: Bool, j: Nat, w: World) -> Acted:
  match g:
    case Got.ok{Con{a, _}}:
      +t = St.tab(s)
      Acted{Act.bind{Bind.split{False{}, a}, St.done(s, Tab.bind(Tab.bind(Tab.halves(t, x, fst, i, j, Tab.vals(t)))))}, w}
    case Got.miss{h}:
      Acted.step(St.task(s, h), w)
    case _:
      Acted.fail(w)

# build the name i, whose entry is e
def St.build(e: Ent, cx: Ctx, +s: St, +i: Nat, w: World) -> Acted:
  match e:
    case Ent{Some{_}, _, _, _}:
      Acted.step(St.done(s, St.tab(s)), w)
    case Ent{None{}, Node.tup{+q, +a, +b}, _, _}:
      St.build.got(Tab.atoms(St.tab(s), [a, b]), s, i, Node.tup{q, a, b}, w, as => Tup.op(q, as))
    case Ent{None{}, Node.ctor{+k, Con{+p, Nil{}}}, Sort.num{Nt.Num.nat{}}, _}:
      St.build.got(Tab.atoms(St.tab(s), [p]), s, i, Node.ctor{k, [p]}, w, bs => Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, bs}))
    case Ent{None{}, Node.part{+x, +fst, +j}, _, _}:
      St.build.part(Tab.atoms(St.tab(s), [x]), s, i, x, fst, j, w)
    case Ent{None{}, Node.tail{+x, 0n, _}, +so, _}:
      Acted.step(St.names(s, Tab.set(St.tab(s), i, Ent{None{}, Node.part{x, False{}, i}, so, None{}})), w)
    case Ent{None{}, Node.tail{+x, 1n+(+p), +as}, +so, _}:
      +t = St.tab(s)
      Acted.step(St.names(s, Tab.set(Tab.add(t, Ent{None{}, Node.tail{x, p, Con{Sym.nil(), as}}, Sort.any{}, None{}}), i, Ent{None{}, Node.part{Tab.next(t), False{}, i}, so, None{}})), w)
    case Ent{None{}, Node.prim{+p, +a, +b}, _, _}:
      St.build.got(Tab.atoms(St.tab(s), [a, b]), s, i, Node.prim{p, a, b}, w, bs => Prim.op(p, bs))
    case Ent{None{}, Node.pick{+r, +a, +b, +x, +y}, _, _}:
      St.build.got(Tab.atoms(St.tab(s), [a, b, x, y]), s, i, Node.pick{r, a, b, x, y}, w, bs => Pick.op(r, bs))
    case Ent{None{}, Node.ctor{+k, +as}, _, _}:
      St.build.got(Tab.atoms(St.tab(s), as), s, i, Node.ctor{k, as}, w, bs => Fl.Op.ctor{k, bs})
    case Ent{None{}, Node.row{Con{a, as}}, _, _}:
      Acted.step(St.names(s, Row.split(as, St.tab(s), i, a)), w)
    case Ent{None{}, Node.fun{+d, +f, +vs}, _, _}:
      Made.act(Fun.tpl(St.tab(s), d, f, vs), cx, s, w,
        +g => as => w2 => Hold.of(as, s, i, Node.fun{d, f, vs}, Fl.Val.fun{g, Fl.Val.nil{}}, bs => Fl.Op.fun{g, bs}, w2))
    case Ent{None{}, Node.exp{+f, +vs}, _, _}:
      Made.act(Exp.tpl(St.tab(s), f, vs), cx, s, w,
        +g => as => w2 => Hold.of(as, s, i, Node.exp{f, vs}, Fl.Val.exp{g, Fl.Val.nil{}}, bs => Fl.Op.exp{g, bs}, w2))
    case _:
      Acted.fail(w)

# Values
# ------

def Mark.is_shared(mk: Mark) -> Bool:
  match mk:
    case Mark.one{}:
      False{}
    case _:
      True{}

def Mark.is_two(mk: Mark) -> Bool:
  match mk:
    case Mark.two{}:
      True{}
    case _:
      False{}

# go on with the first frame, which gets the value x
def St.pop(s: St, x: Sym) -> St:
  match s:
    case St{_, _, Con{Fr{f, vs, mk}, fs}, t, +o}:
      St{f, Syms.snoc(vs, x), fs, t, Mode.shared(o, Bool.or(Mark.is_shared(mk), Mode.is_shared(o)))}
    case s0:
      s0

def Look.is_list(l: Look) -> Bool:
  match l:
    case Look.con{_, _}:
      True{}
    case _:
      False{}

# only the program knows more of the value
def Look.is_plain(l: Look) -> Bool:
  match l:
    case Look.nam{_, Ent{_, Node.any{}, _, _}}:
      True{}
    case Look.nam{_, Ent{_, Node.norm{_}, _, _}}:
      True{}
    case Look.nam{_, Ent{_, Node.prim{_, _, _}, _, _}}:
      True{}
    case Look.nam{_, Ent{_, Node.part{_, _, _}, _, _}}:
      True{}
    case Look.nam{_, Ent{_, Node.tail{_, _, _}, _, _}}:
      True{}
    case _:
      False{}

# whether each path goes on with a copy of the frame f
def Fr.copies(+l: Look, +f: Cd.Code, vs: List<&2, Sym>, o: Mode) -> Bool:
  Bool.or(Bool.or(Look.is_list(l), Mode.is_held(o)),
    Bool.or(Code.is_small(f), Bool.and(Bool.not(Look.is_plain(l)), Hole.is_used(f, List.length(&2, Sym, vs)))))

def St.join.if(few: Bool, +cx: Ctx, +s: St, +x: Sym, w: World, t: Tpl, as: List<&2, Fl.Atom>) -> Acted:
  match few:
    case True{}:
      Pushed.act(Placed.push(World.place(w, t), cx,
        f => w2 => Frs.push(Abs.fuel(), cx, St.tab(s), St.is_slow(s), Frs.older(St.frames(s)), w2, Fl.Code.jump{f, as})), s)
    case False{}:
      Acted.step(St.pop(s, x), w)

def St.join.made(m: Made, cx: Ctx, +s: St, x: Sym, w: World, as: List<&2, Fl.Atom>) -> Acted:
  match m:
    case Made.ok{t, bs}:
      +cs = List.append(&2, Fl.Atom, as, bs)
      St.join.if(Nat.is_le(List.length(&2, Fl.Atom, cs), Jump.limit()), cx, s, x, w, t, cs)
    case Made.miss{i, _}:
      Acted.step(St.task(s, i), w)
    case _:
      Acted.step(St.pop(s, x), w)

def St.join.got(g: Got, cx: Ctx, +s: St, x: Sym, w: World) -> Acted:
  match g:
    case Got.ok{as}:
      St.join.made(Frs.tpl(St.tab(s), Fl.Way.run{}, Frs.top(St.frames(s)), St.is_slow(s)), cx, s, x, w, as)
    case Got.miss{i}:
      Acted.step(St.task(s, i), w)
    case Got.no{}:
      Acted.fail(w)

# give the value x to the frames, in the one block that all paths share; or in
# a copy of it
def St.give(copy: Bool, cx: Ctx, +s: St, +x: Sym, w: World) -> Acted:
  match copy:
    case True{}:
      Acted.step(St.pop(s, x), w)
    case False{}:
      St.join.got(Tab.atoms(St.tab(s), [x]), cx, s, x, w)

def Pap.act(ok: Bool, i: Nat, d: Bool, as: List<&2, Fl.Atom>, cx: Ctx, +s: St, x: Sym, w: World) -> Acted:
  match ok:
    case True{}:
      Acted.end(Fl.Code.op{Fl.Op.fun{Ctx.fn(cx, i), as}, Fl.Code.ret{Fl.Atom.loc{Tab.vals(St.tab(s))}}}, w)
    case False{}:
      St.tail(cx, s, s, w, [x], Ret.code)

def Look.is_fun(l: Look, d: Bool) -> Bool:
  match l:
    case Look.nam{_, Ent{_, Node.fun{e, _, _}, _, _}}:
      Nt.Bool.is_eq(e, d)
    case _:
      False{}

# end the block with the value x
def St.end(en: End, cx: Ctx, +s: St, +x: Sym, w: World) -> Acted:
  match en:
    case End.ret{}:
      St.tail(cx, s, s, w, [x], Ret.code)
    case End.pap{i, +d, as}:
      Pap.act(Bool.and(Bool.not(Mode.is_walk(St.mode(s))), Look.is_fun(Tab.look(St.tab(s), x), d)), i, d, as, cx, s, x, w)

def Mode.end(o: Mode) -> End:
  match o:
    case Mode{_, _, _, _, _, en}:
      en

# end with the value x
def St.ret(cx: Ctx, +s: St, +x: Sym, w: World) -> Acted:
  match s:
    case St{+c, +e, Nil{}, +t, +o}:
      St.end(Mode.end(o), cx, St{c, e, Nil{}, t, o}, x, w)
    case St{+c, +e, Con{Fr{+f, +vs, +mk}, +fs}, +t, +o}:
      St.give(Bool.or(Bool.not(Mark.is_two(mk)), Fr.copies(Tab.look(t, x), f, vs, o)), cx, St{c, e, Con{Fr{f, vs, mk}, fs}, t, o}, x, w)

# Pairs
# -----

# the symbol s, with the names t
type Named is Data:
  Named{s: Sym, t: Tab}

# a new name that has the node nd
def Tab.node(+t: Tab, nd: Node, so: Sort) -> Named:
  Named{Tab.next(t), Tab.add(t, Ent{None{}, nd, so, None{}})}

def Row.short(ok: Bool, as: List<&2, Sym>) -> Maybe<&2, List<&2, Sym>>:
  match ok:
    case True{}:
      Some{as}
    case False{}:
      None{}

# the row that l is, when a constructor can have it
def Look.row(l: Look) -> Maybe<&2, List<&2, Sym>>:
  match l:
    case Look.imm{Fl.Val.lab{k}}:
      Row.short(Sd.Name.is_eq(k, Pg.Program.name.unit()), Nil{})
    case Look.nam{_, Ent{_, Node.row{+as}, _, _}}:
      Row.short(Nat.is_lt(List.length(&2, Sym, as), 15n), as)
    case _:
      None{}

def Syms.vals.con(v: Fl.Val, r: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  match r:
    case Some{vs}:
      Some{Fl.Val.con{v, vs}}
    case None{}:
      None{}

# the list of the values of ss, when they have no cells
def Syms.vals(ss: List<&2, Sym>) -> Maybe<&2, Fl.Val>:
  match ss:
    case Nil{}:
      Some{Fl.Val.nil{}}
    case Con{Sym.imm{v}, rest}:
      Syms.vals.con(v, Syms.vals(rest))
    case _:
      None{}

# v, when it has no cell
def Val.flat(v: Fl.Val) -> Maybe<&2, Fl.Val>:
  match v:
    case Fl.Val.nat{n}:
      Some{Fl.Val.nat{n}}
    case Fl.Val.u32{x}:
      Some{Fl.Val.u32{x}}
    case Fl.Val.word{n, w}:
      Some{Fl.Val.word{n, w}}
    case Fl.Val.ctor{k, Fl.Val.nil{}}:
      Some{Fl.Val.ctor{k, Fl.Val.nil{}}}
    case _:
      None{}

def Ent.up(e: Ent) -> Maybe<&2, Nat>:
  match e:
    case Ent{_, _, _, up}:
      up

def Ctor.same(e: Ent, k: List<&2, Word(8n)>, as: List<&2, Sym>) -> Bool:
  match e:
    case Ent{_, Node.ctor{l, bs}, _, _}:
      Bool.all(Sd.Name.is_eq(k, l), u => Syms.is_eq(as, bs))
    # a number has no pairs of another quantity
    case Ent{_, Node.view{l, bs}, Sort.num{_}, _}:
      Bool.all(Sd.Name.is_eq(k, l), u => Syms.is_eq(as, bs))
    case _:
      False{}

def Ctor.old.if(same: Bool, p: Nat) -> Maybe<&2, Nat>:
  match same:
    case True{}:
      Some{p}
    case False{}:
      None{}

def Ctor.old.of(up: Maybe<&2, Nat>, t: Tab, k: List<&2, Word(8n)>, as: List<&2, Sym>) -> Maybe<&2, Nat>:
  match up:
    case Some{+p}:
      Ctor.old.if(Ctor.same(Tab.at(t, p), k, as), p)
    case None{}:
      None{}

# the name of the constructor k with the fields as, when a case has taken it
# apart
def Ctor.old(+t: Tab, k: List<&2, Word(8n)>, as: List<&2, Sym>) -> Maybe<&2, Nat>:
  match as:
    case Con{Sym.nam{+i}, rest}:
      Ctor.old.of(Ent.up(Tab.at(t, i)), t, k, Con{Sym.nam{i}, rest})
    case _:
      None{}

def Look.sort(l: Look) -> Sort:
  match l:
    case Look.imm{v}:
      Val.sort(Fl.Val.number(v))
    case Look.nam{_, e}:
      Ent.sort(e)
    case Look.con{_, _}:
      Sort.any{}

# x is a Bool
def Val.is_bool(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.ctor{k, Fl.Val.nil{}}:
      Maybe.is_some(&2, Bool, Pg.Program.unbit(k))
    case _:
      False{}

def Look.is_bool(l: Look) -> Bool:
  match l:
    case Look.imm{v}:
      Val.is_bool(v)
    case Look.nam{_, Ent{_, Node.pick{_, _, _, Sym.imm{x}, Sym.imm{y}}, _, _}}:
      Bool.and(Val.is_bool(x), Val.is_bool(y))
    case _:
      False{}

def Ctor.sort.succ(so: Sort) -> Sort:
  match so:
    case Sort.num{Nt.Num.nat{}}:
      Sort.num{Nt.Num.nat{}}
    case _:
      Sort.any{}

def Ctor.sort.u32(so: Sort) -> Sort:
  match so:
    case Sort.num{Nt.Num.word{32n}}:
      Sort.num{Nt.Num.u32{}}
    case _:
      Sort.any{}

def Ctor.sort.word(bit: Bool, so: Sort) -> Sort:
  match bit so:
    case True{} Sort.num{Nt.Num.word{+n}}:
      Sort.when(Nat.is_lt(n, 32n), Sort.num{Nt.Num.word{1n+n}})
    case _ _:
      Sort.any{}

# whether the constructor of the label s is a number for sure
def Ctor.sort(s: Nt.Special, as: List<&2, Sym>, +t: Tab) -> Sort:
  match s as:
    case Nt.Special.succ{} Con{p, Nil{}}:
      Ctor.sort.succ(Look.sort(Tab.look(t, p)))
    case Nt.Special.wcon{} Con{b, Con{w, Nil{}}}:
      Ctor.sort.word(Look.is_bool(Tab.look(t, b)), Look.sort(Tab.look(t, w)))
    case Nt.Special.u32{} Con{w, Nil{}}:
      Ctor.sort.u32(Look.sort(Tab.look(t, w)))
    case _ _:
      Sort.any{}

def Ctor.named.of(p: Maybe<&2, Nat>, +t: Tab, +k: List<&2, Word(8n)>, +as: List<&2, Sym>) -> Named:
  match p:
    case Some{i}:
      Named{Sym.nam{i}, t}
    case None{}:
      Tab.node(t, Node.ctor{k, as}, Ctor.sort(Nt.Special.of(k), as, t))

def Ctor.named.if(v: Maybe<&2, Fl.Val>, +t: Tab, +k: List<&2, Word(8n)>, +as: List<&2, Sym>) -> Named:
  match v:
    case Some{v0}:
      Named{Sym.imm{v0}, t}
    case None{}:
      Ctor.named.of(Ctor.old(t, k, as), t, k, as)

# the constructor k with the fields as
def Ctor.named(t: Tab, +k: List<&2, Word(8n)>, +as: List<&2, Sym>) -> Named:
  Ctor.named.if(Maybe.bind(&2, Fl.Val, Fl.Val, Syms.vals(as), vs => Val.flat(Fl.Val.pack(k, vs))), t, k, as)

def Look.label(l: Look) -> Maybe<&2, List<&2, Word(8n)>>:
  match l:
    case Look.imm{Fl.Val.lab{k}}:
      Some{k}
    case _:
      None{}

def Row.named(k: Maybe<&2, List<&2, Word(8n)>>, t: Tab, a: Sym, as: List<&2, Sym>) -> Named:
  match k:
    case Some{j}:
      Ctor.named(t, j, as)
    case None{}:
      Tab.node(t, Node.row{Con{a, as}}, Sort.any{})

def Pair.named.of(row: Maybe<&2, List<&2, Sym>>, +t: Tab, +a: Sym, b: Sym) -> Named:
  match row:
    case Some{as}:
      Row.named(Look.label(Tab.look(t, a)), t, a, as)
    case None{}:
      Tab.node(t, Node.tup{Bk.Quan.Q1{}, a, b}, Sort.any{})

# the pair of a and b
def Pair.named(q: Bk.Quan, +t: Tab, a: Sym, +b: Sym) -> Named:
  match q:
    case Bk.Quan.Q1{}:
      Pair.named.of(Look.row(Tab.look(t, b)), t, a, b)
    case q0:
      Tab.node(t, Node.tup{q0, a, b}, Sort.any{})

# the row as; its first symbol can be a label
def Rest.named(as: List<&2, Sym>, +t: Tab) -> Named:
  match as:
    case Nil{}:
      Named{Sym.unit(), t}
    case Con{+a, rest}:
      Row.named(Look.label(Tab.look(t, a)), t, a, rest)

# the components of a pair: l is the name of the quantity of a
type Parts is Data:
  Parts.ok{l: Sym, a: Sym, b: Sym, t: Tab}
  # it is no pair
  Parts.no{}
  # it is the name i, which is built, and only the program can say
  Parts.ask{i: Nat, e: Ent}

def Parts.live(a: Sym, r: Named) -> Parts:
  match r:
    case Named{b, t}:
      Parts.ok{Sym.quan(False{}), a, b, t}

def View.parts(v: Maybe<&2, Fl.View>, t: Tab) -> Parts:
  match v:
    case Some{Fl.View{k, vs}}:
      Parts.live(Sym.lab(k), Rest.named(Val.syms(vs), t))
    case None{}:
      Parts.no{}

# the components of the pair i, whose first one is live: the code takes i apart
# when it needs one of them
def Tab.parts(+t: Tab, +i: Nat, so: Sort) -> Parts:
  +m = Tab.names(t)
  Parts.ok{Sym.quan(False{}), Sym.nam{m}, Sym.nam{1n+m},
    Tab.add(Tab.add(t, Ent{None{}, Node.part{Sym.nam{i}, True{}, 1n+m}, Sort.data{}, None{}}), Ent{None{}, Node.part{Sym.nam{i}, False{}, m}, Sort.part(so), None{}})}

# the symbol for what follows i fields of the constructor x, which has the
# values as from there on
def Tail.named(+t: Tab, x: Sym, i: Nat, as: List<&2, Sym>, so: Sort) -> Named:
  match as:
    case Nil{}:
      Named{Sym.unit(), t}
    case Con{a, rest}:
      Tab.node(t, Node.tail{x, i, Con{a, rest}}, so)

# the components of a tail that is open
def Tab.opened(+t: Tab, i: Nat) -> Parts:
  +m = Tab.names(t)
  Parts.ok{Sym.quan(False{}), Sym.nam{m}, Sym.nam{1n+m}, Tab.add(Tab.add(t, Ent{Some{Fl.Atom.loc{0n}}, Node.any{}, Sort.any{}, None{}}), Ent{None{}, Node.open{1n+i}, Sort.any{}, None{}})}

def Look.parts(l: Look, t: Tab) -> Parts:
  match l:
    case Look.nam{_, Ent{_, Node.tail{x, i, Con{a, as}}, so, _}}:
      Parts.live(a, Tail.named(t, x, 1n+i, as, so))
    case Look.nam{_, Ent{_, Node.open{i}, _, _}}:
      Tab.opened(t, i)
    case Look.imm{v}:
      View.parts(Fl.Val.view(v), t)
    case Look.con{_, _}:
      Parts.no{}
    case Look.nam{_, Ent{_, Node.tup{q, a, b}, _, _}}:
      Parts.ok{Sym.quan(Cd.Quan.is_dead(q)), a, b, t}
    case Look.nam{_, Ent{_, Node.row{Con{a, as}}, _, _}}:
      Parts.live(a, Rest.named(as, t))
    case Look.nam{_, Ent{_, Node.ctor{k, as}, _, _}}:
      Parts.live(Sym.lab(k), Rest.named(as, t))
    case Look.nam{_, Ent{_, Node.two{q, a, b}, _, _}}:
      Parts.ok{q, a, b, t}
    case Look.nam{_, Ent{_, Node.fun{_, _, _}, _, _}}:
      Parts.no{}
    case Look.nam{_, Ent{_, Node.exp{_, _}, _, _}}:
      Parts.no{}
    # a constructor, whatever the quantities of its pairs are
    case Look.nam{i, Ent{_, Node.norm{_}, so, _}}:
      Tab.parts(t, i, so)
    case Look.nam{i, Ent{_, Node.view{k, as}, so, _}}:
      Parts.live(Sym.lab(k), Tail.named(t, Sym.nam{i}, 0n, as, so))
    case Look.nam{i, Ent{_, Node.pick{_, _, _, _, _}, so, _}}:
      Tab.parts(t, i, so)
    case Look.nam{i, Ent{_, _, Sort.num{u}, _}}:
      Tab.parts(t, i, Sort.num{u})
    case Look.nam{i, e}:
      Parts.ask{i, e}

# Arithmetic
# ----------
#
# A call of a def that is arithmetic becomes an operation, once its arguments
# are numbers. What the code does not know, it tests; when the test fails, it
# starts the block again in the plain version, which calls the def.

type Fit is Data:
  Fit.ok{}
  Fit.no{}
  # once the name i is built
  Fit.miss{i: Nat}
  # when the name i, which is at a, is a number of the kind t
  Fit.ask{i: Nat, t: Nt.Num, a: Fl.Atom}

def Fit.if(b: Bool) -> Fit:
  match b:
    case True{}:
      Fit.ok{}
    case False{}:
      Fit.no{}

# whether the value l is a number of the kind t
def Look.fit(l: Look, t: Nt.Num) -> Fit:
  match l:
    case Look.imm{v}:
      Fit.if(Fl.Val.is_num(t, v))
    case Look.con{_, _}:
      Fit.no{}
    case Look.nam{_, Ent{_, _, Sort.num{u}, _}}:
      Fit.if(Nt.Num.is_eq(t, u))
    case Look.nam{_, Ent{_, Node.fun{_, _, _}, _, _}}:
      Fit.no{}
    case Look.nam{_, Ent{_, Node.exp{_, _}, _, _}}:
      Fit.no{}
    case Look.nam{i, Ent{Some{a}, _, _, _}}:
      Fit.ask{i, t, a}
    case Look.nam{i, _}:
      Fit.miss{i}

def Fit.then(f: Fit, next: Unit -> Fit) -> Fit:
  match f:
    case Fit.ok{}:
      next(Unit{})
    case f0:
      f0

def Nums.two(+t: Nt.Num) -> List<&2, Nt.Num>:
  [t, t]

def Args.fit(ts: List<&2, Nt.Num>, xs: List<&2, Sym>, +t: Tab) -> Fit:
  match ts xs:
    case Nil{} Nil{}:
      Fit.ok{}
    case Con{u, ts2} Con{x, xs2}:
      Fit.then(Look.fit(Tab.look(t, x), u), z => Args.fit(ts2, xs2, t))
    case _ _:
      Fit.no{}

def Val.small.if(none: Bool, v: Fl.Val) -> Maybe<&2, Fl.Val>:
  match none:
    case True{}:
      None{}
    case False{}:
      Some{v}

# v, when it is no number x that no word can hold
def Val.small(v: Fl.Val, x: Maybe<&2, Nt.Number>) -> Maybe<&2, Fl.Val>:
  match x:
    case Some{x0}:
      Val.small.if(Nt.Wd.is_none(Nt.Number.wd(x0)), v)
    case None{}:
      Some{v}

# the constant that p gives, when a word can hold it
def Prim.fold(p: Nt.Prim, x: Look, y: Look) -> Maybe<&2, Fl.Val>:
  match x y:
    case Look.imm{a} Look.imm{b}:
      Maybe.bind(&2, Fl.Val, Fl.Val, Fl.Prim.run(p, a, b), +v => Val.small(v, Fl.Val.number(v)))
    case _ _:
      None{}

def Prim.named.of(v: Maybe<&2, Fl.Val>, t: Tab, +p: Nt.Prim, x: Sym, y: Sym) -> Named:
  match v:
    case Some{v0}:
      Named{Sym.imm{v0}, t}
    case None{}:
      Tab.node(t, Node.prim{p, x, y}, Sort.num{Nt.Prim.num(p)})

def Prim.named(+t: Tab, +p: Nt.Prim, +x: Sym, +y: Sym) -> Named:
  Prim.named.of(Prim.fold(p, Tab.look(t, x), Tab.look(t, y)), t, p, x, y)

def Rel.fold(r: Nt.Rel, x: Look, y: Look) -> Maybe<&2, Bool>:
  match x y:
    case Look.imm{a} Look.imm{b}:
      Fl.Rel.run(r, a, b)
    case _ _:
      None{}

def Pick.named.of(b: Maybe<&2, Bool>, t: Tab, r: Nt.Rel, x: Sym, y: Sym, u: Sym, v: Sym, so: Sort) -> Named:
  match b:
    case Some{True{}}:
      Named{u, t}
    case Some{False{}}:
      Named{v, t}
    case None{}:
      Tab.node(t, Node.pick{r, x, y, u, v}, so)

# u when the numbers x and y are so, else v
def Pick.named(+t: Tab, +r: Nt.Rel, +x: Sym, +y: Sym, u: Sym, v: Sym, so: Sort) -> Named:
  Pick.named.of(Rel.fold(r, Tab.look(t, x), Tab.look(t, y)), t, r, x, y, u, v, so)

def Rel.named(t: Tab, r: Nt.Rel, flip: Bool, +neg: Bool, x: Sym, y: Sym) -> Named:
  match flip:
    case False{}:
      Pick.named(t, r, x, y, Sym.bool(Bool.not(neg)), Sym.bool(neg), Sort.data{})
    case True{}:
      Pick.named(t, r, y, x, Sym.bool(Bool.not(neg)), Sym.bool(neg), Sort.data{})

def Named.with(r: Named, next: Sym -> Tab -> Named) -> Named:
  match r:
    case Named{s, t}:
      next(s, t)

def Sym.name(k: List<&2, Word(8n)>) -> Sym:
  Sym.imm{Fl.Val.nullary(k)}

# how x and y compare
def Cmp.named(+t: Tab, +x: Sym, +y: Sym) -> Named:
  Named.with(Pick.named(t, Nt.Rel.eq{}, x, y, Sym.name(Nt.Name.eq()), Sym.name(Nt.Name.gt()), Sort.data{}),
    z => t2 => Pick.named(t2, Nt.Rel.lt{}, x, y, Sym.name(Nt.Name.lt()), z, Sort.data{}))

# what the operation d gives for the numbers x and y, which are of the kind u;
# x and x for one number
def Does.named(d: Does, t: Tab, u: Nt.Num, +x: Sym, +y: Sym) -> Named:
  match d:
    case Does.prim{p}:
      Prim.named(t, p, x, y)
    case Does.rel{r, flip, neg}:
      Rel.named(t, r, flip, neg, x, y)
    case Does.cmp{}:
      Cmp.named(t, x, y)
    case Does.zero{}:
      Rel.named(t, Nt.Rel.eq{}, False{}, False{}, x, Sym.imm{Fl.Val.u32{0}})
    case Does.max{}:
      Pick.named(t, Nt.Rel.lt{}, x, y, y, x, Sort.num{u})
    case Does.min{}:
      Pick.named(t, Nt.Rel.lt{}, x, y, x, y, Sort.num{u})

def Args.named(d: Does, t: Tab, ts: List<&2, Nt.Num>, xs: List<&2, Sym>) -> Maybe<&2, Named>:
  match ts xs:
    case Con{u, _} Con{+x, Nil{}}:
      Some{Does.named(d, t, u, x, x)}
    case Con{u, _} Con{x, Con{y, Nil{}}}:
      Some{Does.named(d, t, u, x, y)}
    case _ _:
      None{}

# end with the value that the call gives
def Named.ret(r: Maybe<&2, Named>, s: St, w: World) -> Acted:
  match r:
    case Some{Named{x, t}}:
      Acted.step(St.go(s, Cd.Code.ret{Cd.Atom.loc{0n}}, [x], t), w)
    case None{}:
      Acted.fail(w)

def Levels.of(n: Nat, +i: Nat) -> List<&2, Fl.Atom>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Fl.Atom.loc{i}, Levels.of(p, 1n+i)}

# the plain version of a template
def Tpl.plain(t: Tpl) -> Tpl:
  match t:
    case Tpl{_, St{c, e, fs, t2, Mode{_, _, wk, _, _, en}}}:
      Tpl{Fl.Way.run{}, St{c, e, fs, t2, Mode.new(wk, True{}, en)}}

def Tpl.count(t: Tpl) -> Nat:
  match t:
    case Tpl{_, St{_, _, _, t2, _}}:
      Tab.vals(t2)

def World.with_plain(w: World, pl: Plain) -> World:
  match w:
    case World{u, ms, td, or, lg, z, _}:
      World{u, ms, td, or, lg, z, pl}

def World.plain(w: World) -> Plain:
  match w:
    case World{_, _, _, _, _, _, pl}:
      pl

def Plain.jump(cx: Ctx, u: Nat, n: Nat) -> Fl.Code:
  Fl.Code.jump{Ctx.fn(cx, u), Levels.of(n, 0n)}

def Plain.placed(r: Placed, cx: Ctx, +n: Nat, next: Fl.Code -> World -> Acted) -> Acted:
  match r:
    case Placed{+u, w}:
      next(Plain.jump(cx, u, n), World.with_plain(w, Plain.at{u, n}))

# do next with the jump to the plain version of the block at hand
def Plain.act(pl: Plain, cx: Ctx, w: World, next: Fl.Code -> World -> Acted) -> Acted:
  match pl:
    case Plain.none{}:
      Acted.fail(w)
    case Plain.tpl{+t}:
      Plain.placed(World.place(w, Tpl.plain(t)), cx, Tpl.count(t), next)
    case Plain.at{u, n}:
      next(Plain.jump(cx, u, n), w)

def Plain.is_none(pl: Plain) -> Bool:
  match pl:
    case Plain.none{}:
      True{}
    case _:
      False{}

def Ent.num(e: Ent, t: Nt.Num) -> Ent:
  match e:
    case Ent{at, nd, _, up}:
      Ent{at, nd, Sort.num{t}, up}

# the block at hand has no plain version to go back to
def St.is_plain(s: St, w: World) -> Bool:
  Bool.or(Mode.is_held(St.mode(s)), Plain.is_none(World.plain(w)))

def St.arith.ask(plain: Bool, other: World -> Acted, w: World, ask: Unit -> Acted) -> Acted:
  match plain:
    case True{}:
      other(w)
    case False{}:
      ask(Unit{})

# the call of a def that is the arithmetic d on the arguments xs of the kinds
# ts; other: leave it as it is
def St.arith.of(f: Fit, d: Does, ts: List<&2, Nt.Num>, xs: List<&2, Sym>, +cx: Ctx, +s: St, +w: World, other: World -> Acted) -> Acted:
  match f:
    case Fit.ok{}:
      Named.ret(Args.named(d, St.tab(s), ts, xs), s, w)
    case Fit.no{}:
      other(w)
    case Fit.miss{+i}:
      St.emit(cx, s, w, z => Acted.step(St.task(s, i), w))
    case Fit.ask{+i, +t, +a}:
      St.arith.ask(St.is_plain(s, w), other, w, z => St.emit(cx, s, w, y => Plain.act(World.plain(w), cx, w,
        c => w2 => Acted{Act.guard{t, a, c, St.names(s, Tab.set(St.tab(s), i, Ent.num(Tab.at(St.tab(s), i), t)))}, w2})))

def St.arith.word(small: Bool, +ts: List<&2, Nt.Num>, d: Does, +xs: List<&2, Sym>, cx: Ctx, +s: St, w: World, other: World -> Acted) -> Acted:
  match small:
    case True{}:
      St.arith.of(Args.fit(ts, xs, St.tab(s)), d, ts, xs, cx, s, w, other)
    case False{}:
      other(w)

def St.arith(g: Maybe<&2, Arith>, rest: Sym, +xs: List<&2, Sym>, cx: Ctx, +s: St, +w: World, other: World -> Acted) -> Acted:
  match g rest xs:
    case Some{Arith{+ts, d}} Sym.imm{_} +ys:
      St.arith.of(Args.fit(ts, ys, St.tab(s)), d, ts, ys, cx, s, w, other)
    case Some{Arith.word{d}} Sym.imm{_} Con{Sym.imm{Fl.Val.nat{+n}}, +ys}:
      St.arith.word(Nat.is_le(n, 32n), Nums.two(Nt.Num.word{n}), d, ys, cx, s, w, other)
    case Some{Arith.nat{}} Sym.imm{_} Con{Sym.imm{Fl.Val.nat{+n}}, +ys}:
      St.arith.word(Nat.is_le(n, 32n), [Nt.Num.word{n}], Does.prim{Nt.Prim.word_nat{n}}, ys, cx, s, w, other)
    case _ _ _:
      other(w)

def Arith.one(t: Nt.Num, p: Nt.Prim) -> Maybe<&2, Arith>:
  Some{Arith{[t], Does.prim{p}}}

def Arith.two(+t: Nt.Num, p: Nt.Prim) -> Maybe<&2, Arith>:
  Some{Arith{[t, t], Does.prim{p}}}

def Arith.rel(+t: Nt.Num, r: Nt.Rel, flip: Bool, neg: Bool) -> Maybe<&2, Arith>:
  Some{Arith{[t, t], Does.rel{r, flip, neg}}}

def Arith.pair(+t: Nt.Num, d: Does) -> Maybe<&2, Arith>:
  Some{Arith{[t, t], d}}

# what a primitive does with numbers
def Arith.of(p: Pm.Prim) -> Maybe<&2, Arith>:
  match p:
    case Pm.Prim.nat_add{}:
      Arith.two(Nt.Num.nat{}, Nt.Prim.nat_add{})
    case Pm.Prim.nat_sub{}:
      Arith.two(Nt.Num.nat{}, Nt.Prim.nat_sub{})
    case Pm.Prim.nat_mul{}:
      Arith.two(Nt.Num.nat{}, Nt.Prim.nat_mul{})
    case Pm.Prim.nat_double{}:
      Arith.one(Nt.Num.nat{}, Nt.Prim.nat_double{})
    case Pm.Prim.nat_cmp{}:
      Arith.pair(Nt.Num.nat{}, Does.cmp{})
    case Pm.Prim.nat_is_eq{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.eq{}, False{}, False{})
    case Pm.Prim.nat_is_ne{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.eq{}, False{}, True{})
    case Pm.Prim.nat_is_lt{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.lt{}, False{}, False{})
    case Pm.Prim.nat_is_le{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.lt{}, True{}, True{})
    case Pm.Prim.nat_is_gt{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.lt{}, True{}, False{})
    case Pm.Prim.nat_is_ge{}:
      Arith.rel(Nt.Num.nat{}, Nt.Rel.lt{}, False{}, True{})
    case Pm.Prim.nat_min{}:
      Arith.pair(Nt.Num.nat{}, Does.min{})
    case Pm.Prim.nat_max{}:
      Arith.pair(Nt.Num.nat{}, Does.max{})
    case Pm.Prim.word_cmp{}:
      Some{Arith.word{Does.cmp{}}}
    case Pm.Prim.word_to_nat{}:
      Some{Arith.nat{}}
    case Pm.Prim.u32_add{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_add{})
    case Pm.Prim.u32_sub{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_sub{})
    case Pm.Prim.u32_mul{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_mul{})
    case Pm.Prim.u32_and{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_and{})
    case Pm.Prim.u32_or{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_or{})
    case Pm.Prim.u32_xor{}:
      Arith.two(Nt.Num.u32{}, Nt.Prim.u32_xor{})
    case Pm.Prim.u32_not{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_not{})
    case Pm.Prim.u32_inc{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_inc{})
    case Pm.Prim.u32_shl{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_shl{})
    case Pm.Prim.u32_shr{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_shr{})
    case Pm.Prim.u32_shln{}:
      Some{Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Does.prim{Nt.Prim.u32_shln{}}}}
    case Pm.Prim.u32_shrn{}:
      Some{Arith{[Nt.Num.u32{}, Nt.Num.nat{}], Does.prim{Nt.Prim.u32_shrn{}}}}
    case Pm.Prim.u32_cmp{}:
      Arith.pair(Nt.Num.u32{}, Does.cmp{})
    case Pm.Prim.u32_is_eq{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.eq{}, False{}, False{})
    case Pm.Prim.u32_is_ne{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.eq{}, False{}, True{})
    case Pm.Prim.u32_is_lt{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.lt{}, False{}, False{})
    case Pm.Prim.u32_is_le{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.lt{}, True{}, True{})
    case Pm.Prim.u32_is_gt{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.lt{}, True{}, False{})
    case Pm.Prim.u32_is_ge{}:
      Arith.rel(Nt.Num.u32{}, Nt.Rel.lt{}, False{}, True{})
    case Pm.Prim.u32_is_zero{}:
      Some{Arith{[Nt.Num.u32{}], Does.zero{}}}
    case Pm.Prim.u32_min{}:
      Arith.pair(Nt.Num.u32{}, Does.min{})
    case Pm.Prim.u32_max{}:
      Arith.pair(Nt.Num.u32{}, Does.max{})
    case Pm.Prim.u32_to_nat{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_to_nat{})
    case Pm.Prim.u32_from_nat{}:
      Arith.one(Nt.Num.nat{}, Nt.Prim.u32_from_nat{})
    case Pm.Prim.byte_is_eq{}:
      Arith.rel(Nt.Num.word{8n}, Nt.Rel.eq{}, False{}, False{})
    case Pm.Prim.byte_from_u32{}:
      Arith.one(Nt.Num.u32{}, Nt.Prim.u32_byte{})
    case Pm.Prim.byte_to_u32{}:
      Arith.one(Nt.Num.word{8n}, Nt.Prim.byte_u32{})
    case _:
      None{}

# what the def k does with numbers
def Ctx.arith(cx: Ctx, k: List<&2, Word(8n)>) -> Maybe<&2, Arith>:
  match cx:
    case Ctx{_, _, _, ps}:
      Maybe.bind(&2, Pm.Prim, Arith, Nm.Trie.get(Pm.Prim, k, ps), p => Arith.of(p))

# Calls
# -----

# the frame that gives the rest p of a list of arguments, when there is one
def Rest.frames(p: Sym, t: Bool, fs: List<&2, Fr>) -> List<&2, Fr>:
  match p:
    case Sym.con{a, b}:
      Con{Fr{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Sym.con{a, b}], Mark.one{}}, fs}
    case _:
      fs

def Sym.is_con(p: Sym) -> Bool:
  match p:
    case Sym.con{_, _}:
      True{}
    case _:
      False{}

def Mode.give(o: Mode, more: Bool) -> Mode:
  match o:
    case Mode{tk, sh, wk, no, sl, en}:
      Mode{tk, sh, Bool.and(wk, more), no, sl, en}

# a call that leaves the arguments p to a frame
def St.rest(s: St, +p: Sym, t: Bool) -> St:
  match s:
    case St{c, e, Nil{}, n, o}:
      St{c, e, Rest.frames(p, t, Nil{}), n, Mode.give(o, Sym.is_con(p))}
    case St{c, e, Con{f, fs}, n, o}:
      St{c, e, Rest.frames(p, t, Con{f, fs}), n, o}

# go on with the code c of a function, and the environment e
def St.enter(s: St, +c: Cd.Code, e: List<&2, Sym>) -> St:
  match s:
    case St{_, _, fs, t, +o}:
      St{c, e, fs, t, Mode.shared(o, Bool.or(Mode.is_shared(o), Bool.not(Code.is_small(c))))}

def Call.if(ok: Bool, w: World, next: World -> Acted) -> Acted:
  match ok:
    case True{}:
      next(w)
    case False{}:
      Acted.stuck(w)

# call f, which is l, with x, in the state r; s is the state to look at again
def St.call.of(l: Look, cx: Ctx, s: St, +r: St, +d: Bool, +f: Sym, +x: Sym, w: World) -> Acted:
  match l:
    case Look.imm{Fl.Val.fun{_, _}}:
      St.tail(cx, s, r, w, [f, x], as => App.code(d, as))
    case Look.nam{_, Ent{_, Node.fun{e, c, vs}, _, _}}:
      Call.if(Nt.Bool.is_eq(d, e), w, w2 => Acted.step(St.enter(r, c, Syms.snoc(vs, x)), w2))
    case Look.nam{_, Ent{_, Node.any{}, Sort.any{}, _}}:
      St.tail(cx, s, r, w, [f, x], as => App.code(d, as))
    case Look.nam{i, Ent{_, Node.part{_, _, _}, Sort.any{}, _}}:
      Acted.step(St.task(s, i), w)
    case _:
      Acted.stuck(w)

def St.call(cx: Ctx, +s: St, r: St, d: Bool, +f: Sym, x: Sym, w: World) -> Acted:
  St.call.of(Tab.look(St.tab(s), f), cx, s, r, d, f, x, w)

# a call of the def k that gives it all the arguments of its face: x and xs;
# p: the list after x; rest: the list after xs
type Known is Data:
  Known{k: List<&2, Word(8n)>, xs: List<&2, Sym>, rest: Sym}

type Taken is Data:
  Taken{xs: List<&2, Sym>, rest: Sym}

def Taken.con(x: Sym, r: Maybe<&2, Taken>) -> Maybe<&2, Taken>:
  match r:
    case Some{Taken{xs, rest}}:
      Some{Taken{Con{x, xs}, rest}}
    case None{}:
      None{}

def Taken.if(ok: Bool, x: Sym, rest: Unit -> Maybe<&2, Taken>) -> Maybe<&2, Taken>:
  match ok:
    case True{}:
      Taken.con(x, rest(Unit{}))
    case False{}:
      None{}

# the arguments ds of the list p
def Args.take(ds: List<&2, Bool>, p: Sym) -> Maybe<&2, Taken>:
  match ds p:
    case Nil{} p0:
      Some{Taken{Nil{}, p0}}
    case Con{+d, rest} Sym.con{Sym.imm{Fl.Val.lab{q}}, Sym.con{x, p2}}:
      Taken.if(Sd.Name.is_eq(q, Cd.Name.quan(d)), x, u => Args.take(rest, p2))
    case _ _:
      None{}

def Taken.known(r: Taken, k: List<&2, Word(8n)>) -> Maybe<&2, Known>:
  match r:
    case Taken{xs, rest}:
      Some{Known{k, xs, rest}}

def Known.of(ds: List<&2, Bool>, k: List<&2, Word(8n)>, p: Sym) -> Maybe<&2, Known>:
  match ds:
    case Nil{}:
      None{}
    case Con{d, rest}:
      Maybe.bind(&2, Taken, Known, Args.take(Con{d, rest}, p), r => Taken.known(r, k))

def Ctx.args(cx: Ctx, k: List<&2, Word(8n)>) -> List<&2, Bool>:
  match cx:
    case Ctx{_, fs, _, _}:
      Fc.Face.args(Maybe.default(&2, Fc.Face, Nm.Trie.get(Fc.Face, k, fs), Fc.Face.run{}))

def Ctx.body(cx: Ctx, k: List<&2, Word(8n)>) -> Maybe<&2, Body>:
  match cx:
    case Ctx{_, _, bs, _}:
      Nm.Trie.get(Body, k, bs)

# t: the live arguments are unevaluated
def Call.known(cx: Ctx, t: Bool, f: Sym, p: Sym) -> Maybe<&2, Known>:
  match t f:
    case False{} Sym.imm{Fl.Val.fun{Nt.Fn.val{+k, 0n}, _}}:
      Known.of(Ctx.args(cx, k), k, p)
    case _ _:
      None{}

def St.stay(s: St) -> St:
  match s:
    case St{c, e, fs, t, Mode{tk, sh, wk, _, sl, en}}:
      St{c, e, fs, t, Mode{tk, sh, wk, True{}, sl, en}}

# the plain version keeps all calls
def Mode.stays(o: Mode) -> Bool:
  match o:
    case Mode{_, _, _, no, sl, _}:
      Bool.or(no, sl)

# leave the call of the def k
def St.leave(cx: Ctx, +s: St, +t: Bool, k: List<&2, Word(8n)>, xs: List<&2, Sym>, rest: Sym, w: World) -> Acted:
  St.tail(cx, s, St.rest(s, rest, t), w, xs, as => Fl.Code.jump{Nt.Fn.def{k, 0n}, as})

def Def.is_fun(d: Cd.Def) -> Maybe<&2, Cd.Code>:
  match d:
    case Cd.Def.fun{_, _, _, c}:
      Some{c}
    case _:
      None{}

def Def.is_run(d: Cd.Def) -> Maybe<&2, Cd.Code>:
  match d:
    case Cd.Def.run{_, _, c}:
      Some{c}
    case _:
      None{}

# what to do with a call: next(c) puts the code c in its place
def Asked.act(r: Asked, c: Cd.Code, s: St, next: Cd.Code -> World -> Acted) -> Acted:
  match r:
    case Asked{True{}, w}:
      next(c, w)
    case Asked{False{}, w}:
      Acted.step(St.stay(s), w)

def Body.act.of(c: Maybe<&2, Cd.Code>, z: Nat, k: List<&2, Word(8n)>, s: St, w: World, next: Cd.Code -> World -> Acted, stay: World -> Acted) -> Acted:
  match c:
    case Some{c0}:
      Asked.act(World.ask(w, z, k), c0, s, next)
    case None{}:
      stay(w)

def Body.act(b: Maybe<&2, Body>, stays: Bool, get: Cd.Def -> Maybe<&2, Cd.Code>, k: List<&2, Word(8n)>, s: St, w: World, next: Cd.Code -> World -> Acted, stay: World -> Acted) -> Acted:
  match b stays:
    case Some{Body{z, d}} False{}:
      Body.act.of(get(d), z, k, s, w, next, stay)
    case _ _:
      stay(w)

# the first argument of a list: whether it is dead, and the rest
type First is Data:
  First.of{d: Bool, x: Sym, rest: Sym}
  First.none{}

def Args.first(p: Sym) -> First:
  match p:
    case Sym.con{Sym.imm{Fl.Val.lab{q}}, Sym.con{x, rest}}:
      First.of{Sd.Name.is_eq(q, Cd.Name.quan(True{})), x, rest}
    case _:
      First.none{}

# put the code c of the function in place of its call with a list
def St.apply.body(f: First, s: St, t: Bool, c: Cd.Code, w: World) -> Acted:
  match f:
    case First.of{_, x, rest}:
      Acted.step(St.enter(St.rest(s, rest, t), c, [Sym.nil(), x]), w)
    case First.none{}:
      Acted.fail(w)

def St.frame(s: St, f: Fr) -> St:
  match s:
    case St{c, e, fs, t, o}:
      St{c, e, Con{f, fs}, t, o}

def St.apply.live(t: Bool, cx: Ctx, +s: St, f: Sym, x: Sym, +rest: Sym, w: World) -> Acted:
  match t:
    case False{}:
      St.call(cx, s, St.rest(s, rest, False{}), False{}, f, x, w)
    case True{}:
      Acted.step(St.go(St.frame(St.rest(s, rest, True{}), Fr{Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, [f], Mark.one{}}),
        Cd.Code.eval{Cd.Atom.loc{0n}}, [x], St.tab(s)), w)

# call f with the first argument of a list
def St.apply.first(a: First, cx: Ctx, +s: St, +t: Bool, f: Sym, w: World) -> Acted:
  match a:
    case First.of{True{}, x, rest}:
      St.call(cx, s, St.rest(s, rest, t), True{}, f, x, w)
    case First.of{False{}, x, rest}:
      St.apply.live(t, cx, s, f, x, rest, w)
    case First.none{}:
      Acted.fail(w)

def St.apply.known(g: Maybe<&2, Known>, +cx: Ctx, +s: St, +t: Bool, f: Sym, +p: Sym, w: World) -> Acted:
  match g:
    case Some{Known{+k, +xs, +rest}}:
      +w0 = w
      St.arith(Ctx.arith(cx, k), rest, xs, cx, s, w0,
        w1 => Body.act(Ctx.body(cx, k), Mode.stays(St.mode(s)), Def.is_fun, k, s, w1,
          c => w2 => St.apply.body(Args.first(p), s, t, c, w2),
          w2 => St.leave(cx, s, t, k, xs, rest, w2)))
    case None{}:
      St.apply.first(Args.first(p), cx, s, t, f, w)

# call f with the list p of its arguments
def St.apply(+cx: Ctx, +s: St, +t: Bool, +f: Sym, +p: Sym, w: World) -> Acted:
  match p:
    case Sym.imm{Fl.Val.nil{}}:
      St.ret(cx, s, f, w)
    case _:
      St.apply.known(Call.known(cx, t, f, p), cx, s, t, f, p, w)

def Call.one.if(ok: Bool, k: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ok:
    case True{}:
      Some{k}
    case False{}:
      None{}

def Call.one.of(ds: List<&2, Bool>, d: Bool, k: List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ds:
    case Con{e, Nil{}}:
      Call.one.if(Nt.Bool.is_eq(d, e), k)
    case _:
      None{}

# the def that f is, when it takes just one argument, dead or not (d)
def Call.one(cx: Ctx, d: Bool, f: Sym) -> Maybe<&2, List<&2, Word(8n)>>:
  match f:
    case Sym.imm{Fl.Val.fun{Nt.Fn.val{+k, 0n}, _}}:
      Call.one.of(Ctx.args(cx, k), d, k)
    case _:
      None{}

def St.app.known(g: Maybe<&2, List<&2, Word(8n)>>, +cx: Ctx, +s: St, d: Bool, f: Sym, +x: Sym, w: World) -> Acted:
  match g:
    case Some{+k}:
      +w0 = w
      St.arith(Ctx.arith(cx, k), Sym.nil(), [x], cx, s, w0,
        w1 => Body.act(Ctx.body(cx, k), Mode.stays(St.mode(s)), Def.is_fun, k, s, w1,
          c => w2 => Acted.step(St.enter(s, c, [Sym.nil(), x]), w2),
          w2 => St.leave(cx, s, False{}, k, [x], Sym.nil(), w2)))
    case None{}:
      St.call(cx, s, s, d, f, x, w)

def St.app(+cx: Ctx, s: St, +d: Bool, +f: Sym, x: Sym, w: World) -> Acted:
  St.app.known(Call.one(cx, d, f), cx, s, d, f, x, w)

def St.jump.code(b: Maybe<&2, Body>, +cx: Ctx, +s: St, +k: List<&2, Word(8n)>, w: World) -> Acted:
  Body.act(b, Mode.stays(St.mode(s)), Def.is_run, k, s, w,
    c => w2 => Acted.step(St.enter(s, c, [Sym.nil()]), w2),
    w2 => St.tail(cx, s, s, w2, Nil{}, as => Fl.Code.jump{Nt.Fn.def{k, 0n}, as}))

def St.jump.of(b: Maybe<&2, Body>, +cx: Ctx, +s: St, +k: List<&2, Word(8n)>, w: World) -> Acted:
  match b:
    case Some{Body.val{v}}:
      Named.ret(Some{Named{Sym.imm{v}, St.tab(s)}}, s, w)
    case b0:
      St.jump.code(b0, cx, s, k, w)

# go on with the def k, which is no function
def St.jump(+cx: Ctx, s: St, +k: List<&2, Word(8n)>, w: World) -> Acted:
  St.jump.of(Ctx.body(cx, k), cx, s, k, w)

# Tests
# -----

def Acted.bind(b: Bind, s: St, w: World) -> Acted:
  Acted{Act.bind{b, s}, w}

# do act, which needs the value of the name i, whose entry is e, in its code
def St.use(e: Ent, +cx: Ctx, +s: St, i: Nat, +w: World, act: Fl.Atom -> Acted) -> Acted:
  match e:
    case Ent{Some{a}, _, _, _}:
      St.emit(cx, s, w, u => act(a))
    case Ent{None{}, _, _, _}:
      Acted.step(St.task(s, i), w)

# t, where the name i has the node nd
def Ent.with(e: Ent, nd: Node) -> Ent:
  match e:
    case Ent{at, _, so, up}:
      Ent{at, nd, so, up}

def Ent.data(e: Ent) -> Ent:
  match e:
    case Ent{at, nd, so, up}:
      Ent{at, nd, Sort.sure(so), up}

# the value is v, which has no cell and is Data
def Ent.known(e: Ent, v: Fl.Val) -> Ent:
  match e:
    case Ent{_, _, _, up}:
      Ent{Some{Fl.Atom.imm{v}}, Node.any{}, Sort.data{}, up}

# the value i is a constructor k with r fields: names for it and for them
def Tab.hit.of(+r: Nat, +t: Tab, a: Fl.Atom, i: Nat, +k: List<&2, Word(8n)>, +e: Ent, +as: List<&2, Sym>) -> Tab:
  +j = Nat.add(r, Tab.names(t))
  Tab.set(Tab.add(Tab.news(r, t, Sort.part(Ent.sort(e)), Some{j}), Ent{Some{a}, Node.ctor{k, as}, Ent.sort(e), None{}}), i, Ent.with(e, Node.view{k, as}))

# s, where the value i, whose normal form is at a, is a constructor k with r
# fields, which come next in the environment
def St.hit(+s: St, h: Cd.Code, +e2: List<&2, Sym>, a: Fl.Atom, i: Nat, e: Ent, k: List<&2, Word(8n)>, +r: Nat) -> St:
  +t = St.tab(s)
  +as = Sym.nams(r, Tab.names(t))
  St.go(s, h, Syms.append(e2, as), Tab.hit.of(r, t, a, i, k, e, as))

# whether k takes the constructor j with the fields as: h or m
def St.case.if(same: Bool, full: Bool, s: St, h: Cd.Code, m: Cd.Code, +e: List<&2, Sym>, as: List<&2, Sym>, +t: Tab, w: World) -> Acted:
  match same full:
    case True{} True{}:
      Acted.step(St.go(s, h, Syms.append(e, as), t), w)
    case True{} False{}:
      Acted.stuck(w)
    case False{} _:
      Acted.step(St.go(s, m, e, t), w)

def St.case.known(s: St, j: List<&2, Word(8n)>, +as: List<&2, Sym>, k: List<&2, Word(8n)>, r: Nat, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>, t: Tab, w: World) -> Acted:
  St.case.if(Sd.Name.is_eq(j, k), Nat.is_eq(List.length(&2, Sym, as), r), s, h, m, e, as, t, w)

def St.case.view(v: Maybe<&2, Fl.View>, s: St, k: List<&2, Word(8n)>, r: Nat, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>, t: Tab, w: World) -> Acted:
  match v:
    case Some{Fl.View{j, vs}}:
      St.case.known(s, j, Val.syms(vs), k, r, h, m, e, t, w)
    case None{}:
      Acted.stuck(w)

# a row whose first symbol can be a label by now
def St.case.row(l: Maybe<&2, List<&2, Word(8n)>>, as: List<&2, Sym>, s: St, k: List<&2, Word(8n)>, r: Nat, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>, t: Tab, w: World, other: Unit -> Acted) -> Acted:
  match l:
    case Some{j}:
      St.case.known(s, j, as, k, r, h, m, e, t, w)
    case None{}:
      other(Unit{})

# the label of a pair that can be a constructor, and the fields that follow it
def Node.label(nd: Node, t: Tab) -> Maybe<&2, List<&2, Word(8n)>>:
  match nd:
    case Node.row{Con{a, _}}:
      Look.label(Tab.look(t, a))
    case _:
      None{}

def Node.rest(nd: Node) -> List<&2, Sym>:
  match nd:
    case Node.row{Con{_, as}}:
      as
    case _:
      Nil{}

# the constructor that a number is
#
# The case of a number needs no code to find its constructor, but for a Nat: is
# it 0? Its fields are numbers again, which the code makes when it needs them.

# t, where the number i, whose entry is e, is the constructor k, whose one
# field p gives
def Tab.field(+t: Tab, +i: Nat, e: Ent, k: List<&2, Word(8n)>, +p: Nt.Prim) -> Tab:
  Tab.set(Tab.add(t, Ent{None{}, Node.prim{p, Sym.nam{i}, Sym.nam{i}}, Sort.num{Nt.Prim.num(p)}, Some{i}}), i, Ent.with(e, Node.view{k, [Tab.next(t)]}))

# the same for the Word i of 1 + n bits
def Tab.bits(+t: Tab, +i: Nat, e: Ent, +n: Nat) -> Tab:
  +m = Tab.names(t)
  Tab.set(Tab.add(Tab.add(t,
    Ent{None{}, Node.pick{Nt.Rel.bit{}, Sym.nam{i}, Sym.nam{i}, Sym.bool(True{}), Sym.bool(False{})}, Sort.data{}, Some{i}}),
    Ent{None{}, Node.prim{Nt.Prim.word_tail{n}, Sym.nam{i}, Sym.nam{i}}, Sort.num{Nt.Num.word{n}}, Some{i}}),
    i, Ent.with(e, Node.view{Pg.Program.name.wcon(), [Sym.nam{m}, Sym.nam{1n+m}]}))

# look into the number i, whose entry is e; m: the code of the miss
def St.case.num(u: Nt.Num, +cx: Ctx, +s: St, +i: Nat, +e: Ent, +t: Tab, +m: Cd.Code, +w: World) -> Acted:
  match u:
    case Nt.Num.nat{}:
      St.use(e, cx, s, i, w, a => Acted.fork(Fork.test{Nt.Rel.eq{}, a, Fl.Atom.imm{Fl.Val.nat{0n}}},
        St.names(s, Tab.set(t, i, Ent.known(e, Fl.Val.nat{0n}))), St.names(s, Tab.field(t, i, e, Nt.Name.succ(), Nt.Prim.nat_pred{})), m, w))
    case Nt.Num.u32{}:
      Acted.step(St.names(s, Tab.field(t, i, e, Nt.Name.u32(), Nt.Prim.u32_word{})), w)
    case Nt.Num.word{0n}:
      Acted.step(St.names(s, Tab.set(t, i, Ent.known(e, Fl.Val.word{0n, WNil{}}))), w)
    case Nt.Num.word{1n+n}:
      Acted.step(St.names(s, Tab.bits(t, i, e, n)), w)

# e, whose value is that of the symbol l
def Ent.as(e: Ent, l: Look) -> Ent:
  match l:
    case Look.imm{v}:
      Ent.known(e, v)
    case Look.nam{_, Ent{_, nd, so, _}}:
      Ent{None{}, nd, so, None{}}
    case _:
      e

def St.case.pick.got(g: Got, r: Nt.Rel, x: Sym, y: Sym, +cx: Ctx, +s: St, +i: Nat, +e: Ent, m: Cd.Code, w: World) -> Acted:
  match g:
    case Got.ok{Con{a, Con{b, _}}}:
      +t = St.tab(s)
      Acted.fork(Fork.test{r, a, b}, St.names(s, Tab.set(t, i, Ent.as(e, Tab.look(t, x)))), St.names(s, Tab.set(t, i, Ent.as(e, Tab.look(t, y)))), m, w)
    case Got.miss{j}:
      Acted.step(St.task(s, j), w)
    case _:
      Acted.fail(w)

def St.case.of(l: Look, +cx: Ctx, +s: St, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Sym>, +t: Tab, +w: World) -> Acted:
  match l:
    case Look.imm{v}:
      St.case.view(Fl.Val.view(v), s, k, r, h, m, e, t, w)
    case Look.con{_, _}:
      Acted.fail(w)
    case Look.nam{_, Ent{_, Node.ctor{j, as}, _, _}}:
      St.case.known(s, j, as, k, r, h, m, e, t, w)
    case Look.nam{_, Ent{_, Node.view{j, as}, _, _}}:
      St.case.known(s, j, as, k, r, h, m, e, t, w)
    case Look.nam{+i, Ent{+at, +nd, Sort.num{+u}, +up}}:
      St.case.num(u, cx, s, i, Ent{at, nd, Sort.num{u}, up}, t, m, w)
    case Look.nam{+i, Ent{+at, Node.pick{+q, +a, +b, +x, +y}, Sort.data{}, +up}}:
      St.emit(cx, s, w, u => St.case.pick.got(Tab.atoms(t, [a, b]), q, x, y, cx, s, i, Ent{at, Node.pick{q, a, b, x, y}, Sort.data{}, up}, m, w))
    case Look.nam{+i, Ent{+at, Node.norm{+a}, +so, +up}}:
      St.emit(cx, s, w, u => Acted.fork(Fork.arm{a, k, r, Fl.Code.stuck{}}, St.hit(s, h, e, a, i, Ent{at, Node.norm{a}, so, up}, k, r), St.go(s, m, e, t), m, w))
    case Look.nam{_, Ent{_, Node.fun{_, _, _}, _, _}}:
      Acted.stuck(w)
    case Look.nam{_, Ent{_, Node.exp{_, _}, _, _}}:
      Acted.stuck(w)
    case Look.nam{+i, Ent{+at, +nd, +so, +up}}:
      St.case.row(Node.label(nd, t), Node.rest(nd), s, k, r, h, m, e, t, w,
        u => St.use(Ent{at, nd, so, up}, cx, s, i, w,
          a => Acted.bind(Bind.norm{a}, St.names(s, Tab.bind(Tab.set(t, i, Ent{at, Node.norm{Fl.Atom.loc{Tab.vals(t)}}, so, up}))), w)))

def St.case(cx: Ctx, +s: St, x: Sym, k: List<&2, Word(8n)>, r: Nat, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>, w: World) -> Acted:
  St.case.of(Tab.look(St.tab(s), x), cx, s, k, r, h, m, e, St.tab(s), w)

def St.split.if(same: Bool, s: St, c: Cd.Code, e: List<&2, Sym>, a: Sym, b: Sym, t: Tab, w: World) -> Acted:
  match same:
    case True{}:
      Acted.step(St.go(s, c, Syms.append(e, [a, b]), t), w)
    case False{}:
      Acted.stuck(w)

# the parts of the pair i, which the code binds from the next value on, after
# its label when l is new
def Tab.two(+t: Tab, i: Nat, +e: Ent, l: Sym, d: Bool) -> Tab:
  +m = Tab.names(t)
  Tab.set(Tab.new(Tab.new(t, Node.any{}, Sort.when(d, Sort.part(Ent.sort(e))), None{}), Node.any{}, Sort.part(Ent.sort(e)), None{}), i, Ent.with(e, Node.two{l, Sym.nam{m}, Sym.nam{1n+m}}))

def St.split.new(cx: Ctx, +s: St, +d: Bool, +c: Cd.Code, +e: List<&2, Sym>, +i: Nat, +x: Ent, +t: Tab, +w: World) -> Acted:
  +m = Tab.names(t)
  St.use(x, cx, s, i, w, a => Acted.bind(Bind.split{d, a}, St.go(s, c, Syms.append(e, Sym.nams(2n, m)), Tab.two(t, i, x, Sym.quan(d), Bool.not(d))), w))

def St.split.label(l: Maybe<&2, List<&2, Word(8n)>>, cx: Ctx, s: St, +d: Bool, c: Cd.Code, e: List<&2, Sym>, a: Sym, b: Sym, t: Tab, w: World) -> Acted:
  match l:
    case Some{q}:
      St.split.if(Sd.Name.is_eq(q, Cd.Name.quan(d)), s, c, e, a, b, t, w)
    # the quantity of a pair that the program took apart: no code asks for it
    # again
    case None{}:
      Acted.fail(w)

def St.split(p: Parts, cx: Ctx, +s: St, d: Bool, c: Cd.Code, e: List<&2, Sym>, w: World) -> Acted:
  match p:
    case Parts.ok{l, a, b, +t}:
      St.split.label(Look.label(Tab.look(t, l)), cx, s, d, c, e, a, b, t, w)
    case Parts.no{}:
      Acted.stuck(w)
    case Parts.ask{i, x}:
      St.split.new(cx, s, d, c, e, i, x, St.tab(s), w)

def St.unpair.new(cx: Ctx, +s: St, +c: Cd.Code, +e: List<&2, Sym>, +i: Nat, +x: Ent, +t: Tab, +w: World) -> Acted:
  +m = Tab.names(t)
  St.use(x, cx, s, i, w, a => Acted.bind(Bind.unpair{a}, St.go(s, c, Syms.append(e, Sym.nams(3n, m)), Tab.two(Tab.new(t, Node.any{}, Sort.data{}, None{}), i, x, Sym.nam{m}, False{})), w))

def St.unpair(p: Parts, cx: Ctx, +s: St, c: Cd.Code, e: List<&2, Sym>, w: World) -> Acted:
  match p:
    case Parts.ok{l, a, b, t}:
      Acted.step(St.go(s, c, Syms.append(e, [l, a, b]), t), w)
    case Parts.no{}:
      Acted.stuck(w)
    case Parts.ask{i, x}:
      St.unpair.new(cx, s, c, e, i, x, St.tab(s), w)

# how many symbols to look at to see that a value is Data
def Data.limit() -> Nat:
  U32.to_nat(64)

def Look.all(l: Look, +cx: Ctx, +s: St, +w: World) -> Acted:
  match l:
    case Look.nam{+i, +x}:
      St.use(x, cx, s, i, w, a => Acted.bind(Bind.data{a}, St.names(s, Tab.set(St.tab(s), i, Ent.data(x))), w))
    case _:
      Acted.fail(w)

# go on with the code c when d says that x is Data
def St.data(d: Dat, cx: Ctx, +s: St, x: Sym, c: Cd.Code, e: List<&2, Sym>, w: World) -> Acted:
  match d:
    case Dat.yes{}:
      Acted.step(St.go(s, c, e, St.tab(s)), w)
    case Dat.no{}:
      Acted.stuck(w)
    case Dat.ask{+i}:
      Look.all(Look.nam{i, Tab.at(St.tab(s), i)}, cx, s, w)
    case Dat.far{}:
      Look.all(Tab.look(St.tab(s), x), cx, s, w)

def St.pick(same: Bool, +s: St, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>, w: World) -> Acted:
  match same:
    case True{}:
      Acted.step(St.go(s, h, e, St.tab(s)), w)
    case False{}:
      Acted.step(St.go(s, m, e, St.tab(s)), w)

# whether the constructor x, whose entry is v, has the label k: y is the name of
# its label, and z of the rest. The program asks for all its fields at once when
# it can go back to the plain version of the block
def St.shape(v: Ent, plain: Bool, +cx: Ctx, +s: St, +x: Nat, +y: Nat, +z: Nat, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Sym>, +w: World) -> Acted:
  match v plain:
    case Ent{_, Node.norm{+a}, _, _} False{}:
      +t = St.tab(s)
      +one = Code.is_stuck(m)
      St.emit(cx, s, w, u => Plain.act(World.plain(w), cx, w,
        o => w2 => Acted{Act.shape{a, k, x, y, z, o, St.mark.if(one, St.go(s, h, e, t)), St.mark.if(one, St.go(s, m, e, t)), St.task(s, y)}, w2}))
    case _ _:
      Acted.step(St.task(s, y), w)

def Open.fields(end: Bool, i: Nat, w: World) -> Acted:
  match end:
    case True{}:
      Acted{Act.fields{i}, w}
    case False{}:
      Acted.fail(w)

def St.mat(l: Look, +cx: Ctx, +s: St, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Sym>, +w: World) -> Acted:
  match l:
    case Look.nam{+i, Ent{None{}, Node.part{Sym.nam{+x}, True{}, +j}, _, _}}:
      St.shape(Tab.at(St.tab(s), x), St.is_plain(s, w), cx, s, x, i, j, k, h, m, e, w)
    case Look.nam{_, Ent{_, Node.open{i}, _, _}}:
      Open.fields(Sd.Name.is_eq(k, Pg.Program.name.unit()), i, w)
    case Look.imm{Fl.Val.lab{j}}:
      St.pick(Sd.Name.is_eq(j, k), s, h, m, e, w)
    case Look.nam{+i, Ent{Some{+a}, Node.any{}, +so, +up}}:
      +t = St.tab(s)
      St.emit(cx, s, w, u => Acted.fork(Fork.mat{a, k}, St.go(s, h, e, Tab.set(t, i, Ent.known(Ent{Some{a}, Node.any{}, so, up}, Fl.Val.lab{k}))), St.go(s, m, e, t), m, w))
    case Look.nam{i, Ent{_, Node.part{_, _, _}, _, _}}:
      Acted.step(St.task(s, i), w)
    case Look.con{_, _}:
      Acted.fail(w)
    case _:
      Acted.stuck(w)

def St.rfl(l: Look, +cx: Ctx, +s: St, +c: Cd.Code, +e: List<&2, Sym>, +w: World) -> Acted:
  match l:
    case Look.imm{Fl.Val.rfl{}}:
      Acted.step(St.go(s, c, e, St.tab(s)), w)
    case Look.nam{+i, Ent{Some{+a}, Node.any{}, +so, +up}}:
      St.emit(cx, s, w, u => Acted.bind(Bind.rfl{a}, St.go(s, c, e, Tab.set(St.tab(s), i, Ent.known(Ent{Some{a}, Node.any{}, so, up}, Fl.Val.rfl{}))), w))
    case Look.nam{i, Ent{_, Node.part{_, _, _}, _, _}}:
      Acted.step(St.task(s, i), w)
    case Look.con{_, _}:
      Acted.fail(w)
    case _:
      Acted.stuck(w)

def St.min.of(m: Maybe<Bk.Term>, cx: Ctx, s: St, w: World) -> Acted:
  match m:
    case Some{Bk.Term.Lab{k}}:
      St.ret(cx, s, Sym.lab(k), w)
    case _:
      Acted.stuck(w)

def St.min(a: Look, b: Look, +cx: Ctx, +s: St, x: Sym, y: Sym, w: World) -> Acted:
  match a b:
    case Look.imm{Fl.Val.lab{i}} Look.imm{Fl.Val.lab{j}}:
      St.min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), cx, s, w)
    case _ _:
      St.tail(cx, s, s, w, [x, y], Min.code)

# Evaluation
# ----------

def Eval.live(s: St, dead: Bool, q: Bk.Quan, a: Sym, b: Sym, t: Tab) -> St:
  match dead:
    case True{}:
      St.go(St.frame(s, Fr{Cd.Code.pair_b(q), [a], Mark.one{}}), Cd.Code.eval{Cd.Atom.loc{0n}}, [b], t)
    case False{}:
      St.go(St.frame(s, Fr{Cd.Code.pair_a(q), [b], Mark.one{}}), Cd.Code.eval{Cd.Atom.loc{0n}}, [a], t)

# the quantity of a pair that is not built
def Look.quan(l: Look) -> Bk.Quan:
  match l:
    case Look.nam{_, Ent{_, Node.tup{q, _, _}, _, _}}:
      q
    case _:
      Bk.Quan.Q1{}

# s ends with the value of the pair p of the quantity q
def Eval.parts(p: Parts, cx: Ctx, +s: St, x: Sym, +q: Bk.Quan, w: World) -> Acted:
  match p:
    case Parts.ok{_, a, b, t}:
      Acted.step(Eval.live(s, Cd.Quan.is_dead(q), q, a, b, t), w)
    case Parts.no{}:
      St.ret(cx, s, x, w)
    case Parts.ask{_, _}:
      St.tail(cx, s, s, w, [x], Eval.code)

def Look.is_open(l: Look) -> Bool:
  match l:
    case Look.nam{_, Ent{_, Node.tup{_, _, _}, _, _}}:
      True{}
    case Look.nam{_, Ent{_, Node.row{_}, _, _}}:
      True{}
    case Look.nam{_, Ent{_, Node.ctor{_, _}, _, _}}:
      True{}
    case _:
      False{}

def Eval.pair(open: Bool, l: Look, cx: Ctx, +s: St, x: Sym, w: World) -> Acted:
  match open:
    case True{}:
      +l2 = l
      Eval.parts(Look.parts(l2, St.tab(s)), cx, s, x, Look.quan(l2), w)
    case False{}:
      St.tail(cx, s, s, w, [x], Eval.code)

def Eval.data(d: Dat, +l: Look, cx: Ctx, +s: St, x: Sym, w: World) -> Acted:
  match d:
    case Dat.yes{}:
      St.ret(cx, s, x, w)
    case _:
      Eval.pair(Look.is_open(l), l, cx, s, x, w)

def Val.is_thunk(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.exp{_, _}:
      True{}
    case _:
      False{}

def Eval.imm(thunk: Bool, cx: Ctx, +s: St, x: Sym, w: World) -> Acted:
  match thunk:
    case True{}:
      St.tail(cx, s, s, w, [x], Eval.code)
    case False{}:
      St.ret(cx, s, x, w)

# end with the value of the unevaluated x, which is l
def St.eval.of(l: Look, +cx: Ctx, +s: St, +x: Sym, w: World) -> Acted:
  match l:
    case Look.imm{v}:
      Eval.imm(Val.is_thunk(v), cx, s, x, w)
    case Look.con{_, _}:
      Acted.fail(w)
    case Look.nam{_, Ent{_, Node.exp{f, vs}, _, _}}:
      Acted.step(St.enter(s, f, vs), w)
    case Look.nam{_, Ent{_, Node.fun{_, _, _}, _, _}}:
      St.ret(cx, s, x, w)
    case l0:
      Eval.data(Tab.data(Data.limit(), St.tab(s), [x]), l0, cx, s, x, w)

def St.eval(cx: Ctx, +s: St, +x: Sym, w: World) -> Acted:
  St.eval.of(Tab.look(St.tab(s), x), cx, s, x, w)

# Steps
# -----

def Look.kids(l: Look) -> List<&2, Sym>:
  match l:
    case Look.nam{_, Ent{None{}, nd, _, _}}:
      Node.kids(nd)
    case _:
      Nil{}

# n less the number of symbols that a block captures or builds for the values ss
def Tab.left(n: Nat, +t: Tab, ss: List<&2, Sym>) -> Nat:
  match n ss:
    case 1n+(+p) Con{s, +rest}:
      Tab.left(p, t, Syms.append(Look.kids(Tab.look(t, s)), rest))
    case n0 _:
      n0

# at most how big a value is that is not built
def Node.room(nd: Node) -> Nat:
  match nd:
    case Node.fun{_, _, _}:
      U32.to_nat(96)
    case Node.exp{_, _}:
      U32.to_nat(96)
    case Node.row{_}:
      U32.to_nat(400)
    case _:
      24n

def St.big(big: Bool, s: St, i: Nat) -> St:
  match big:
    case True{}:
      St.task(s, i)
    case False{}:
      s

def Ent.node(e: Ent) -> Node:
  match e:
    case Ent{_, nd, _, _}:
      nd

def St.named(s: St, c: Cd.Code, e: List<&2, Sym>, r: Named) -> St:
  match r:
    case Named{Sym.nam{+i}, +t}:
      St.big(Nat.is_eq(Tab.left(Node.room(Ent.node(Tab.at(t, i))), t, [Sym.nam{i}]), 0n), St.go(s, c, Syms.snoc(e, Sym.nam{i}), t), i)
    case Named{x, t}:
      St.go(s, c, Syms.snoc(e, x), t)

def St.open(p: Sym, +s: St, c: Cd.Code, e: List<&2, Sym>, w: World) -> Acted:
  match p:
    case Sym.con{a, b}:
      Acted.step(St.go(s, c, Syms.append(e, [a, b]), St.tab(s)), w)
    case _:
      Acted.fail(w)

def St.cut(sh: Bool, cx: Ctx, s: St, w: World) -> Acted:
  match sh:
    case True{}:
      St.memo(cx, s, w)
    case False{}:
      Acted.step(s, w)

# what to do in the state s, whose code is c and whose environment is e
def St.code(c: Cd.Code, +cx: Ctx, +s: St, +e: List<&2, Sym>, w: World) -> Acted:
  match c:
    case Cd.Code.ret{a}:
      St.ret(cx, s, Atom.sym(e, a), w)
    case Cd.Code.eval{a}:
      St.eval(cx, s, Atom.sym(e, a), w)
    case Cd.Code.app{d, f, x}:
      St.app(cx, s, d, Atom.sym(e, f), Atom.sym(e, x), w)
    case Cd.Code.apply{t, f, p}:
      St.apply(cx, s, t, Atom.sym(e, f), Atom.sym(e, p), w)
    case Cd.Code.jump{k, _, _}:
      St.jump(cx, s, k, w)
    case Cd.Code.push{f, as, c2}:
      Acted.step(St.go(St.frame(s, Fr{f, Atom.syms(e, as), Mark.one{}}), c2, e, St.tab(s)), w)
    case Cd.Code.tup{q, a, b, c2}:
      Acted.step(St.named(s, c2, e, Pair.named(q, St.tab(s), Atom.sym(e, a), Atom.sym(e, b))), w)
    case Cd.Code.con{a, b, c2}:
      Acted.step(St.go(s, c2, Syms.snoc(e, Sym.con{Atom.sym(e, a), Atom.sym(e, b)}), St.tab(s)), w)
    case Cd.Code.clo{d, f, as, c2}:
      Acted.step(St.named(s, c2, e, Tab.node(St.tab(s), Node.fun{d, f, Atom.syms(e, as)}, Sort.any{})), w)
    case Cd.Code.exp{f, as, c2}:
      Acted.step(St.named(s, c2, e, Tab.node(St.tab(s), Node.exp{f, Atom.syms(e, as)}, Sort.any{})), w)
    case Cd.Code.open{a, c2}:
      St.open(Atom.sym(e, a), s, c2, e, w)
    case Cd.Code.split{d, a, c2}:
      St.split(Look.parts(Tab.look(St.tab(s), Atom.sym(e, a)), St.tab(s)), cx, s, d, c2, e, w)
    case Cd.Code.unpair{a, c2}:
      St.unpair(Look.parts(Tab.look(St.tab(s), Atom.sym(e, a)), St.tab(s)), cx, s, c2, e, w)
    case Cd.Code.data{a, c2}:
      +x = Atom.sym(e, a)
      St.data(Tab.data(Data.limit(), St.tab(s), [x]), cx, s, x, c2, e, w)
    case Cd.Code.mat{a, k, h, m}:
      St.mat(Tab.look(St.tab(s), Atom.sym(e, a)), cx, s, k, h, m, e, w)
    case Cd.Code.case{a, k, n, h, m}:
      St.case(cx, s, Atom.sym(e, a), k, n, h, m, e, w)
    case Cd.Code.rfl{a, c2}:
      St.rfl(Tab.look(St.tab(s), Atom.sym(e, a)), cx, s, c2, e, w)
    case Cd.Code.min{a, b}:
      +x = Atom.sym(e, a)
      +y = Atom.sym(e, b)
      St.min(Tab.look(St.tab(s), x), Tab.look(St.tab(s), y), cx, s, x, y, w)
    case Cd.Code.cut{as, c2}:
      St.cut(Mode.is_shared(St.mode(s)), cx, St.go(s, c2, Atom.syms(e, as), St.tab(s)), w)
    case Cd.Code.mark{_, _, c2}:
      Acted.step(St.go(s, c2, e, St.tab(s)), w)
    case Cd.Code.stuck{}:
      Acted.stuck(w)

# what to do in the state s
def St.act(cx: Ctx, s: St, w: World) -> Acted:
  match s:
    case St{+c, +e, +fs, +t, Mode{Con{+i, +tk}, +sh, +wk, +no, +sl, +en}}:
      St.build(Tab.at(t, i), cx, St{c, e, fs, t, Mode{Con{i, tk}, sh, wk, no, sl, en}}, i, w)
    case St{+c, +e, +fs, +t, +o}:
      St.code(c, cx, St{c, e, fs, t, o}, e, w)

# Blocks
# ------

type Driven is Data:
  Driven{c: Maybe<&2, Fl.Code>, w: World}

def Driven.bind(b: Bind, r: Driven) -> Driven:
  match r:
    case Driven{Some{c}, w}:
      Driven{Some{Bind.code(b, c)}, w}
    case r0:
      r0

def Driven.guard(t: Nt.Num, a: Fl.Atom, c: Fl.Code, r: Driven) -> Driven:
  match r:
    case Driven{Some{h}, w}:
      Driven{Some{Fl.Code.num{t, a, h, c}}, w}
    case r0:
      r0

def Driven.fork.of(f: Fork, h: Fl.Code, r: Driven) -> Driven:
  match r:
    case Driven{Some{m}, w}:
      Driven{Some{Fork.code(f, h, m)}, w}
    case r0:
      r0

def Driven.fork(f: Fork, r: Driven, next: World -> Driven) -> Driven:
  match r:
    case Driven{Some{h}, w}:
      Driven.fork.of(f, h, next(w))
    case r0:
      r0

# w, after one act more, when it may still do one
def World.tick(w: World) -> Maybe<&2, World>:
  match w:
    case World{u, ms, td, or, lg, 1n+z, pl}:
      Some{World{u, ms, td, or, lg, z, pl}}
    case _:
      None{}

def World.act(w: Maybe<&2, World>, cx: Ctx, s: St, w0: World) -> Acted:
  match w:
    case Some{w1}:
      St.act(cx, s, w1)
    case None{}:
      Acted.fail(w0)

def World.next(cx: Ctx, s: St, +w: World) -> Acted:
  World.act(World.tick(w), cx, s, w)

# The fields of a constructor
#
# The code of a def takes a constructor apart pair by pair, when it looks into
# its fields on the way. Drive.guess runs that code on a constructor with any
# number of fields, up to where it wants them to end; then one test does for all
# of them.

# s, where the name y is the label k, and z what follows it, with any number of
# fields
def St.opened(+s: St, y: Nat, z: Nat, k: List<&2, Word(8n)>) -> St:
  St.names(s, Tab.set(Tab.set(St.tab(s), y, Ent.known(Ent.none(), Fl.Val.lab{k})), z, Ent{None{}, Node.open{0n}, Sort.any{}, None{}}))

def Drive.guess(n: Nat, +cx: Ctx, r: Acted) -> Maybe<&2, Nat>:
  match n r:
    case _ Acted{Act.fields{i}, _}:
      Some{i}
    case 1n+p Acted{Act.step{s}, w}:
      Drive.guess(p, cx, World.next(cx, s, w))
    case 1n+p Acted{Act.bind{_, s}, w}:
      Drive.guess(p, cx, World.next(cx, s, w))
    case 1n+p Acted{Act.guard{_, _, _, s}, w}:
      Drive.guess(p, cx, World.next(cx, s, w))
    case 1n+p Acted{Act.fork{_, h, _}, w}:
      Drive.guess(p, cx, World.next(cx, h, w))
    case 1n+p Acted{Act.shape{_, _, _, _, _, _, _, _, g}, w}:
      Drive.guess(p, cx, World.next(cx, g, w))
    case _ _:
      None{}

def Tail.ent(x: Nat, as: List<&2, Sym>, so: Sort) -> Ent:
  match as:
    case Nil{}:
      Ent.known(Ent.none(), Fl.Val.lab{Pg.Program.name.unit()})
    case Con{a, rest}:
      Ent{None{}, Node.tail{Sym.nam{x}, 0n, Con{a, rest}}, so, None{}}

# s, where the value x, whose normal form is at a, is the constructor k with r
# fields: the names y and z are its label and what follows
def St.shaped(+s: St, a: Fl.Atom, +k: List<&2, Word(8n)>, +x: Nat, y: Nat, z: Nat, +r: Nat) -> St:
  +t = St.tab(s)
  +v = Tab.at(t, x)
  +as = Sym.nams(r, Tab.names(t))
  St.names(s, Tab.set(Tab.set(Tab.hit.of(r, t, a, x, k, v, as), y, Ent.known(Ent.none(), Fl.Val.lab{k})), z, Tail.ent(x, as, Sort.part(Ent.sort(v)))))

def Shape.if(small: Bool, n: Nat, yes: Nat -> Driven, no: Unit -> Driven) -> Driven:
  match small:
    case True{}:
      yes(n)
    case False{}:
      no(Unit{})

def Shape.then(r: Maybe<&2, Nat>, yes: Nat -> Driven, no: Unit -> Driven) -> Driven:
  match r:
    case Some{+n}:
      Shape.if(Nat.is_lt(n, 16n), n, yes, no)
    case None{}:
      no(Unit{})

# the code that does r and what follows; n: at most how many acts on a path
def Drive.run(n: Nat, +cx: Ctx, r: Acted) -> Driven:
  match n r:
    case _ Acted{Act.tail{c}, w}:
      Driven{Some{c}, w}
    case 1n+p Acted{Act.step{s}, w}:
      Drive.run(p, cx, World.next(cx, s, w))
    case 1n+p Acted{Act.bind{b, s}, w}:
      Driven.bind(b, Drive.run(p, cx, World.next(cx, s, w)))
    case 1n+p Acted{Act.guard{t, a, c, s}, w}:
      Driven.guard(t, a, c, Drive.run(p, cx, World.next(cx, s, w)))
    case 1n+(+p) Acted{Act.shape{+a, +k, +x, +y, +z, +o, +s, +m, +g}, +w}:
      Shape.then(Drive.guess(U32.to_nat(400), cx, World.next(cx, St.opened(s, y, z, k), w)),
        +r => Driven.fork(Fork.arm{a, k, r, o}, Drive.run(p, cx, World.next(cx, St.shaped(s, a, k, x, y, z, r), w)), w2 => Drive.run(p, cx, World.next(cx, m, w2))),
        u => Drive.run(p, cx, World.next(cx, g, w)))
    case 1n+(+p) Acted{Act.fork{+f, h, +m}, w}:
      Driven.fork(f, Drive.run(p, cx, World.next(cx, h, w)), w2 => Drive.run(p, cx, World.next(cx, m, w2)))
    case _ Acted{_, w}:
      Driven{None{}, w}

# Rounds
# ------
#
# The code of a template can ask for more templates: these wait for the next
# round.

# the blocks so far, the last one first; None{}: one of them failed
type Blocks is Data:
  Blocks{bs: Maybe<&2, List<&2, Fl.Block>>, w: World}

def Tpl.state(t: Tpl) -> St:
  match t:
    case Tpl{_, s}:
      s

def Tpl.block(t: Tpl, f: Nt.Fn, c: Fl.Code) -> Fl.Block:
  match t:
    case Tpl{w, St{_, _, _, t2, _}}:
      Fl.Block{f, w, Tab.vals(t2), c}

def Driven.block(r: Driven, b: Fl.Code -> Fl.Block, bs: List<&2, Fl.Block>, next: List<&2, Fl.Block> -> World -> Blocks) -> Blocks:
  match r:
    case Driven{Some{c}, w}:
      next(Con{b(c), bs}, w)
    case Driven{None{}, w}:
      Blocks{None{}, w}

# at most how many acts there are on a path
def Drive.depth() -> Nat:
  U32.to_nat(1000000)

def Plain.if(ok: Bool, t: Tpl) -> Plain:
  match ok:
    case True{}:
      Plain.tpl{t}
    case False{}:
      Plain.none{}

# a block has a plain version when a jump can give that one its values
def Plain.of(+t: Tpl) -> Plain:
  match t:
    case Tpl{_, St{_, _, _, _, Mode{_, _, _, _, False{}, End.ret{}}}}:
      Plain.if(Nat.is_le(Tpl.count(t), Jump.limit()), t)
    case _:
      Plain.none{}

# the block f of the template t
def Tpl.run(+t: Tpl, cx: Ctx, f: Nt.Fn, bs: List<&2, Fl.Block>, w: World, next: List<&2, Fl.Block> -> World -> Blocks) -> Blocks:
  +cx2 = cx
  Driven.block(Drive.run(Drive.depth(), cx2, World.next(cx2, Tpl.state(t), World.with_plain(w, Plain.of(t)))), c => Tpl.block(t, f, c), bs, next)

def Todos.run(td: List<&2, Todo>, +cx: Ctx, bs: List<&2, Fl.Block>, w: World) -> Blocks:
  match td:
    case Nil{}:
      Blocks{Some{bs}, w}
    case Con{Todo{u, t}, +rest}:
      Tpl.run(t, cx, Ctx.fn(cx, u), bs, w, bs2 => w2 => Todos.run(rest, cx, bs2, w2))

def Todos.rev(td: List<&2, Todo>, r: List<&2, Todo>) -> List<&2, Todo>:
  match td:
    case Nil{}:
      r
    case Con{x, rest}:
      Todos.rev(rest, Con{x, r})

# n: at most how many rounds
def Rounds.run(n: Nat, +cx: Ctx, b: Blocks) -> Blocks:
  match n b:
    case 1n+p Blocks{Some{bs}, World{u, ms, Con{x, td}, or, lg, z, pl}}:
      Rounds.run(p, cx, Todos.run(Todos.rev(Con{x, td}, Nil{}), cx, bs, World{u, ms, Nil{}, or, lg, z, pl}))
    case 0n Blocks{Some{_}, World{u, ms, Con{x, td}, or, lg, z, pl}}:
      Blocks{None{}, World{u, ms, Con{x, td}, or, lg, z, pl}}
    case _ b0:
      b0

# Calls of a def
# --------------
#
# The first block takes all the arguments that a call gives.

# the arguments ss, dead or not (ds), as the list that a call gives
def Args.zip(ds: List<&2, Bool>, ss: List<&2, Sym>) -> Sym:
  match ds ss:
    case Con{d, ds2} Con{x, ss2}:
      Sym.con{Sym.quan(d), Sym.con{x, Args.zip(ds2, ss2)}}
    case _ _:
      Sym.nil()

# the code c of a function of the arguments ds, once it has the i values ss
def Walk.state(c: Cd.Code, ds: List<&2, Bool>, ss: List<&2, Sym>, i: Nat, en: End) -> St:
  match ds ss:
    case Con{_, ds2} Con{x, ss2}:
      +p = Args.zip(ds2, ss2)
      St{c, [Sym.nil(), x], Rest.frames(p, False{}, Nil{}), Tab.news(i, Tab{Nil{}, 0n, 0n}, Sort.any{}, None{}), Mode.new(Sym.is_con(p), False{}, en)}
    case _ _:
      St{Cd.Code.stuck{}, Nil{}, Nil{}, Tab{Nil{}, 0n, 0n}, Mode.new(False{}, False{}, en)}

# the codes that test whether the values from i on are of the kinds ts: c when
# they are, else no
def Guards.code(ts: List<&2, Nt.Num>, +i: Nat, +no: Fl.Code, c: Fl.Code) -> Fl.Code:
  match ts:
    case Nil{}:
      c
    case Con{t, rest}:
      Fl.Code.num{t, Fl.Atom.loc{i}, Guards.code(rest, 1n+i, no, c), no}

def Rel.code(r: Nt.Rel, flip: Bool, +neg: Bool, x: Fl.Atom, y: Fl.Atom) -> Fl.Op:
  match flip:
    case False{}:
      Fl.Op.pick{r, x, y, Fl.Atom.imm{Fl.Val.bool(Bool.not(neg))}, Fl.Atom.imm{Fl.Val.bool(neg)}}
    case True{}:
      Fl.Op.pick{r, y, x, Fl.Atom.imm{Fl.Val.bool(Bool.not(neg))}, Fl.Atom.imm{Fl.Val.bool(neg)}}

def Does.op(d: Does, +x: Fl.Atom, +y: Fl.Atom) -> Fl.Op:
  match d:
    case Does.prim{p}:
      Fl.Op.prim{p, x, y}
    case Does.rel{r, flip, neg}:
      Rel.code(r, flip, neg, x, y)
    # Arith.block makes the two operations of this one
    case Does.cmp{}:
      Fl.Op.pick{Nt.Rel.eq{}, x, y, Fl.Atom.imm{Fl.Val.nullary(Nt.Name.eq())}, Fl.Atom.imm{Fl.Val.nullary(Nt.Name.gt())}}
    case Does.zero{}:
      Rel.code(Nt.Rel.eq{}, False{}, False{}, x, Fl.Atom.imm{Fl.Val.u32{0}})
    case Does.max{}:
      Fl.Op.pick{Nt.Rel.lt{}, x, y, y, x}
    case Does.min{}:
      Fl.Op.pick{Nt.Rel.lt{}, x, y, x, y}

# the last one of n values
def Last.atom(n: Nat) -> Fl.Atom:
  Fl.Atom.loc{Nat.sub(n, 1n)}

# end with what d gives for the first of n values and the last one
def Does.code(d: Does, +n: Nat) -> Fl.Code:
  match d:
    case Does.cmp{}:
      Fl.Code.op{Does.op(Does.cmp{}, Fl.Atom.loc{0n}, Last.atom(n)),
        Fl.Code.op{Fl.Op.pick{Nt.Rel.lt{}, Fl.Atom.loc{0n}, Last.atom(n), Fl.Atom.imm{Fl.Val.nullary(Nt.Name.lt())}, Fl.Atom.loc{n}}, Fl.Code.ret{Fl.Atom.loc{1n+n}}}}
    case d0:
      Fl.Code.op{Does.op(d0, Fl.Atom.loc{0n}, Last.atom(n)), Fl.Code.ret{Fl.Atom.loc{n}}}

# the first block of a def that is the arithmetic d on numbers of the kinds ts;
# r: the block of its own code
def Arith.worker(r: Placed, ts: List<&2, Nt.Num>, d: Does, +cx: Ctx, +n: Nat) -> Blocks:
  match r:
    case Placed{u, w}:
      Blocks{Some{[Fl.Block{Ctx.fn(cx, 0n), Fl.Way.run{}, n, Guards.code(ts, 0n, Plain.jump(cx, u, n), Does.code(d, n))}]}, w}

# the first block of a def, whose template is t
def Tpl.first(t: Tpl, +cx: Ctx, w: World) -> Blocks:
  Tpl.run(t, cx, Ctx.fn(cx, 0n), Nil{}, w, bs => w2 => Blocks{Some{bs}, w2})

def Worker.run(a: Maybe<&2, Arith>, +t: Tpl, +cx: Ctx, w: World) -> Blocks:
  match a:
    case Some{Arith{ts, d}}:
      Arith.worker(World.place(w, t), ts, d, cx, Tpl.count(t))
    # how many bits a Word has, only a call can say
    case _:
      Tpl.first(t, cx, w)

def Def.world(u: Nat, or: Oracle, z: Nat) -> World:
  World{u, Memos.none{}, Nil{}, or, Nil{}, z, Plain.none{}}

# the blocks for the calls of the def d, which give it the arguments ds. z: how
# many acts they may take
def Def.calls(d: Cd.Def, +cx: Ctx, +ds: List<&2, Bool>, or: Oracle, z: Nat) -> Blocks:
  match d:
    case Cd.Def.fun{k, _, _, c}:
      +n = List.length(&2, Bool, ds)
      Rounds.run(Drive.depth(), cx, Worker.run(Ctx.arith(cx, k), Tpl{Fl.Way.run{}, Walk.state(c, ds, Sym.nams(n, 0n), n, End.ret{})}, cx, Def.world(1n, or, z)))
    case Cd.Def.run{_, _, c}:
      Rounds.run(Drive.depth(), cx, Tpl.first(Tpl{Fl.Way.run{}, St{c, [Sym.nil()], Nil{}, Tab{Nil{}, 0n, 0n}, Mode.plain(False{})}}, cx, Def.world(1n, or, z)))

# The value of a def
# ------------------
#
# A function of n arguments is a chain of n functions: the block i - 1 takes the
# argument i, and gives the closure of the next one; the last one makes the call.

# the first i arguments in the block that takes the last one of them
def Pap.syms(i: Nat) -> List<&2, Sym>:
  match i:
    case 0n:
      Nil{}
    case 1n+p:
      Syms.snoc(Sym.nams(p, 1n), Sym.nam{0n})

def Pap.atoms(i: Nat) -> List<&2, Fl.Atom>:
  match i:
    case 0n:
      Nil{}
    case 1n+p:
      List.append(&2, Fl.Atom, Levels.of(p, 1n), [Fl.Atom.loc{0n}])

# the blocks for the arguments ds of the def k, after the first i ones; all: all
# arguments
def Paps.run(ds: List<&2, Bool>, +i: Nat, +k: List<&2, Word(8n)>, +all: List<&2, Bool>, +c: Cd.Code, +cx: Ctx, bs: List<&2, Fl.Block>, w: World) -> Blocks:
  match ds:
    case Con{d, Con{+e, +rest}}:
      Tpl.run(Tpl{Fl.Way.fun{d}, Walk.state(c, all, Pap.syms(1n+i), 1n+i, End.pap{1n+i, e, Pap.atoms(1n+i)})}, cx, Ctx.fn(cx, i), bs, w,
        bs2 => w2 => Paps.run(Con{e, rest}, 1n+i, k, all, c, cx, bs2, w2))
    case Con{d, Nil{}}:
      Blocks{Some{Con{Fl.Block{Ctx.fn(cx, i), Fl.Way.fun{d}, 1n+i, Fl.Code.jump{Nt.Fn.def{k, 0n}, Pap.atoms(1n+i)}}, bs}}, w}
    case Nil{}:
      Blocks{None{}, w}

# the blocks for the value of the def d, a function of the arguments ds
def Def.values(d: Cd.Def, +cx: Ctx, +ds: List<&2, Bool>, or: Oracle, z: Nat) -> Blocks:
  match d:
    case Cd.Def.fun{k, _, _, c}:
      Rounds.run(Drive.depth(), cx, Paps.run(ds, 0n, k, ds, c, cx, Nil{}, Def.world(List.length(&2, Bool, ds), or, z)))
    case Cd.Def.run{_, _, _}:
      Blocks{None{}, Def.world(0n, or, z)}

# Results
# -------

# the blocks for the calls or the value of a def, and the choices that led to
# them, in their order; None{}: the optimizer gave up, and they are the blocks of
# Flat
type Opt is Data:
  Opt{bs: List<&2, Fl.Block>, lg: Maybe<&2, List<&2, Choice>>}

def Choices.rev(cs: List<&2, Choice>, r: List<&2, Choice>) -> List<&2, Choice>:
  match cs:
    case Nil{}:
      r
    case Con{c, rest}:
      Choices.rev(rest, Con{c, r})

def Blocks.opt(b: Blocks, flat: Unit -> List<&2, Fl.Block>) -> Opt:
  match b:
    case Blocks{Some{bs}, World{_, _, _, _, lg, _, _}}:
      Opt{Fa.Blocks.rev(bs, Nil{}), Some{Choices.rev(lg, Nil{})}}
    case Blocks{None{}, _}:
      Opt{flat(Unit{}), None{}}

def Def.size(d: Cd.Def) -> Nat:
  match d:
    case Cd.Def.fun{_, _, _, c}:
      Code.size(c)
    case Cd.Def.run{_, _, c}:
      Code.size(c)

# how much code of other defs a def of the size z may take
def Growth.of(+z: Nat) -> Nat:
  Nat.add(U32.to_nat(300), Nat.mul(8n, z))

# how many acts a def of the size z may take
def Acts.of(+z: Nat) -> Nat:
  Nat.add(U32.to_nat(20000), Nat.mul(U32.to_nat(200), z))

def Ctx.home(cx: Ctx, o: Fa.Home) -> Ctx:
  match cx:
    case Ctx{_, fs, bs, ps}:
      Ctx{o, fs, bs, ps}

def Def.name(d: Cd.Def) -> List<&2, Word(8n)>:
  match d:
    case Cd.Def.fun{k, _, _, _}:
      k
    case Cd.Def.run{k, _, _}:
      k

# the oracle of a def of the size z, for n defs in place of their calls
def Oracle.of(n: Nat, z: Nat) -> Oracle:
  Oracle.fuel{n, Growth.of(z)}

# the best blocks for the calls of the def d, which give it the arguments ds,
# that n defs in place of calls allow
def Def.call(n: Nat, cx: Ctx, +ds: List<&2, Bool>, +d: Cd.Def) -> Opt:
  match n:
    case 0n:
      Opt{Fa.Def.call(ds, d), None{}}
    case 1n+p:
      +z = Def.size(d)
      Blocks.opt(Def.calls(d, Ctx.home(cx, Fa.Home.def{Def.name(d)}), ds, Oracle.of(1n+p, z), Acts.of(z)), u => Fa.Def.call(ds, d))

# the same for the value of the def d, a function
def Def.value(n: Nat, cx: Ctx, +ds: List<&2, Bool>, +d: Cd.Def) -> Opt:
  match n:
    case 0n:
      Opt{Fa.Def.value(d), None{}}
    case 1n+p:
      +z = Def.size(d)
      Blocks.opt(Def.values(d, Ctx.home(cx, Fa.Home.val{Def.name(d)}), ds, Oracle.of(1n+p, z), Acts.of(z)), u => Fa.Def.value(d))

# Small bodies
# ------------

# at most how much code goes in place of a call
def Body.limit() -> Nat:
  U32.to_nat(40)

def Left.if(hit: Bool, n: Nat) -> Nat:
  match hit:
    case True{}:
      0n
    case False{}:
      n

# n less the size of the term t, which must not name the def k; 0 when it does
def Term.left(t: Bk.Term, +k: List<&2, Word(8n)>, n: Nat) -> Nat:
  match t n:
    case _ 0n:
      0n
    case Bk.Term.Ref{j} 1n+p:
      Left.if(Sd.Name.is_eq(j, k), p)
    case Bk.Term.Ann{x, _} n0:
      Term.left(x, k, n0)
    case Bk.Term.Let{_, v, f} 1n+p:
      Term.left(v, k, Term.left(f, k, p))
    case Bk.Term.Min{a, b} 1n+p:
      Term.left(a, k, Term.left(b, k, p))
    case Bk.Term.Lam{_, f} 1n+p:
      Term.left(f, k, p)
    case Bk.Term.App{_, f, x} 1n+p:
      Term.left(f, k, Term.left(x, k, p))
    case Bk.Term.Tup{_, a, b} 1n+p:
      Term.left(a, k, Term.left(b, k, p))
    case Bk.Term.Prj{h} 1n+p:
      Term.left(h, k, p)
    case Bk.Term.Mat{_, h, m} 1n+p:
      Term.left(h, k, Term.left(m, k, p))
    case Bk.Term.Rwt{e, _, f} 1n+p:
      Term.left(e, k, Term.left(f, k, p))
    case _ 1n+p:
      p

def Body.fit(ok: Bool, z: Nat, d: Cd.Def) -> Maybe<&2, Body>:
  match ok:
    case True{}:
      Some{Body{z, d}}
    case False{}:
      None{}

def Body.of(+d: Cd.Def) -> Maybe<&2, Body>:
  +z = Def.size(d)
  Body.fit(Nat.is_le(z, Body.limit()), z, d)

def Fields.con(v: Maybe<&2, Fl.Val>, rest: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  match v rest:
    case Some{x} Some{xs}:
      Some{Fl.Val.con{x, xs}}
    case _ _:
      None{}

def Fields.end(ok: Bool) -> Maybe<&2, Fl.Val>:
  match ok:
    case True{}:
      Some{Fl.Val.nil{}}
    case False{}:
      None{}

# the value of the term t, when it is Data without a cell. in: t is the rest of
# a constructor, whose fields this gives as a list
def Term.const(t: Bk.Term, in: Bool) -> Maybe<&2, Fl.Val>:
  match t in:
    case Bk.Term.Lab{k} True{}:
      Fields.end(Sd.Name.is_eq(k, Pg.Program.name.unit()))
    case Bk.Term.Lab{k} False{}:
      Some{Fl.Val.lab{k}}
    case Bk.Term.Tup{Bk.Quan.Q1{}, a, b} True{}:
      Fields.con(Term.const(a, False{}), Term.const(b, True{}))
    case Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{+k}, b} False{}:
      Maybe.bind(&2, Fl.Val, Fl.Val, Term.const(b, True{}), vs => Val.flat(Fl.Val.pack(k, vs)))
    case _ _:
      None{}

def Body.const(v: Maybe<&2, Fl.Val>, rest: Unit -> Maybe<&2, Body>) -> Maybe<&2, Body>:
  match v:
    case Some{x}:
      Some{Body.val{x}}
    case None{}:
      rest(Unit{})

def Body.if(ok: Bool, d: Unit -> Cd.Def) -> Maybe<&2, Body>:
  match ok:
    case True{}:
      Body.of(d(Unit{}))
    case False{}:
      None{}

# what goes in place of a call of the def d, when something can
def Def.body(+d: Bk.Def, code: Bk.Def -> Cd.Def) -> Maybe<&2, Body>:
  match d:
    case Bk.Def{+k, t, +v, o}:
      Body.const(Term.const(v, False{}), u => Body.if(Nat.is_lt(0n, Term.left(v, k, U32.to_nat(80))), z => code(Bk.Def{k, t, v, o})))
