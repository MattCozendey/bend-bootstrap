import Base
import ../shared.bend as Cfg
import ../../Shared/shared.bend as Sd
import ../../Shared/tree.bend as Tr
import ../../Shared/tree_nat.bend as Tn
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl
import ../Face/impl.bend as Fc
import ../Flat/impl.bend as Fa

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
  # the def k on the list p of its first arguments; d: the next one is dead
  Node.pap{k: List<&2, Word(8n)>, d: Bool, p: Sym}
  Node.exp{f: Cd.Code, vs: List<&2, Sym>}
  # the first component (fst) or the second one of x, a pair with a live first
  # component; j: the name of the other one, if it has one
  Node.part{x: Sym, fst: Bool, j: Maybe<&2, Nat>}
  # what follows the first i fields of the constructor x
  Node.rest{x: Sym, i: Nat}
  # the same: pairs of the values as, then the label ()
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
  # nothing; but it is a function or a thunk that captures no value, so to build
  # it costs nothing
  Sort.free{}
  Sort.data{}
  # a number of the kind t: Data too
  Sort.num{t: Nt.Num}

# a name. at: where its value is, when it is built; up: the name of the
# constructor that it is a field of
type Ent is Data:
  Ent{at: Maybe<&2, Fl.Atom>, nd: Node, so: Sort, up: Maybe<&2, Nat>}

# the m names, the last one first, and how many values the code has bound
type Tab is Data:
  Tab{es: Tr.Tree<Maybe<&2, Ent>>, m: Nat, n: Nat}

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

type Mode is Data:
  Mode{
    # the names to build first
    tk: List<&2, Nat>,
    # another path can come to this state too
    sh: Bool,
    # the call at hand stays
    no: Bool,
    # the plain version of a block, which has no arithmetic of its own and leaves
    # all calls
    sl: Bool,
    # the block has a plain version, where it can go back to its start
    pl: Bool,
    # the block has done a step of the naive code. Before that, it does not go on
    # in another block: else a program could go from block to block for ever
    go: Bool,
    # what the naive code at hand started with, while the frames are still the ones
    # that waited then
    ev: Maybe<&2, List<&2, Sym>>}

# what the state does next
type Run is Data:
  # the code c with the environment e
  Run.code{c: Cd.Code, e: List<&2, Sym>}
  # the first frame gets the value x
  Run.val{x: Sym}
  # call the function f with x, which is dead (d) or not
  Run.app{d: Bool, f: Sym, x: Sym}
  # call the def k with the list p of its arguments
  Run.args{k: List<&2, Word(8n)>, p: Sym}

type St is Data:
  St{r: Run, fs: List<&2, Fr>, t: Tab, o: Mode}

# what a block does; its first value is the one that it gets: the argument of a
# function, or what a frame waited for
type Body is Data:
  # the code f with the values vs, then that value
  Body.fun{f: Cd.Code, vs: List<&2, Sym>}
  # the def k with the list p of its first arguments, then that value, which is
  # dead (d) or not
  Body.pap{k: List<&2, Word(8n)>, d: Bool, p: Sym}
  # the def k with the list p of its arguments: this block gets no other value
  Body.args{k: List<&2, Word(8n)>, p: Sym}
  # the frames fs get that value
  Body.frs{fs: List<&2, Fr>}
  # the code c with the environment e, for the frames fs; the first n values that
  # the block captures are those that e needs
  Body.go{c: Cd.Code, e: List<&2, Sym>, fs: List<&2, Fr>, n: Nat}

# a block that gets its values in the way w and starts with the names t; sl: in
# the plain version of a block
type Tpl is Data:
  Tpl{w: Fl.Way, b: Body, t: Tab, sl: Bool}

# The program so far
# ------------------

# what the optimizer decided for a call of the def k: to put its code here (u),
# or to leave the call
type Choice is Data:
  Choice{k: List<&2, Word(8n)>, u: Bool}

# where the decisions come from: how many defs it may still put in place, and
# how much code; or the decisions of an earlier run, in their order
type Oracle is Data:
  Oracle.fuel{n: Nat, g: Nat}
  Oracle.log{cs: List<&2, Choice>}
  # they were not the ones of this run
  Oracle.bad{}

# lg: the decisions so far, the last one first
type Chooser is Data:
  Chooser{or: Oracle, lg: List<&2, Choice>}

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
  # ms: those with the hash h
  Memos.node{h: U32, ms: List<&2, Memo>, lo: Memos, hi: Memos}
  # when they are many: eq has them by a hash that reads more (Hash.read)
  Memos.more{h: U32, eq: Memos, lo: Memos, hi: Memos}

type Todo is Data:
  Todo{u: Nat, t: Tpl}

# u: the next number of a block; td: the blocks so far, the last one first; z:
# how many acts it may still do; pl: the number of the plain version of the block
# at hand, once it has one
type World is Data:
  World{u: Nat, ms: Memos, td: List<&2, Todo>, z: Nat, pl: Maybe<&2, Nat>}

# what kind of number each one of some values is, when that is known
def Kinds() -> Data:
  List<&2, Maybe<&2, Nt.Num>>

# what is known of the def at hand as a loop (Loops)
type Loop is Data:
  # it is none
  Loop.no{}
  # it can call itself
  Loop.may{}
  # a call of it by itself goes to the block that knows that its arguments are of the kinds ks
  Loop.at{ks: Kinds()}

# what is known of the defs, by their names (t), and of the def at hand
type Infos is Data:
  Infos{t: Nm.Trie<Fc.Info>, l: Loop}

# a call of another def stays as it is
type Ctx is Data:
  # o: what the blocks are named after; d: the def that they are made of
  Ctx{o: Nt.Home, d: Cd.Def, ns: Infos}

# Acts
# ----
#
# What to do in a state: only Drive.run gives a template its number, so an act
# names the block of a template by the template.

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
  # whether the constructor a is k with n fields
  Fork.arm{a: Fl.Atom, k: List<&2, Word(8n)>, n: Nat}
  # whether a is a number of the kind t
  Fork.num{t: Nt.Num, a: Fl.Atom}

# a frame: the block of the template h, which gets the values as
type Push is Data:
  Push{h: Tpl, as: List<&2, Fl.Atom>}

# how a block ends
type End is Data:
  End.ret{a: Fl.Atom}
  End.eval{a: Fl.Atom}
  End.app{d: Bool, f: Fl.Atom, x: Fl.Atom}
  End.min{a: Fl.Atom, b: Fl.Atom}
  # with a call of the def k, which gets the values as
  End.call{k: List<&2, Word(8n)>, as: List<&2, Fl.Atom>}
  # with a jump to the block of the template h
  End.goto{h: Tpl, as: List<&2, Fl.Atom>}
  # the same by a frame, which gets a value that it does not use
  End.box{h: Tpl, as: List<&2, Fl.Atom>}
  End.stuck{}
  End.none{}

type Act is Data:
  # nothing: go on with the state s
  Act.step{s: St}
  Act.bind{b: Bind, s: St}
  # build the name i, whose node is nd: the function or the thunk of the template
  # h, which captures the values as
  Act.hold{h: Tpl, as: List<&2, Fl.Atom>, i: Nat, nd: Node, s: St}
  Act.fork{f: Fork, h: St, m: St}
  # go on with s when a is a number of the kind t; else start again in the plain
  # version of the block
  Act.guard{t: Nt.Num, a: Fl.Atom, s: St}
  # is the value at a, which the code has as a constructor, the constructor k?
  # The names x, y and z are that value, its label and its other fields, and s
  # and m the states for yes and no. g: the state that takes the pair apart
  Act.shape{a: Fl.Atom, k: List<&2, Word(8n)>, x: Nat, y: Nat, z: Nat, s: St, m: St, g: St}
  # yes when the code of the def k, of the size z, goes in place of its call
  Act.ask{z: Nat, k: List<&2, Word(8n)>, yes: St, no: St}
  # go on with the shared state s: in its block, when another path has been here
  Act.memo{s: St}
  # push the frames ps, the newest one first, and end with e
  Act.end{ps: List<&2, Push>, e: End}
  # so many fields has the constructor that Drive.guess asks for
  Act.fields{n: Nat}
  # give up
  Act.fail{}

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

# o: the code for a constructor k that has not n fields
def Fork.code(f: Fork, o: Fl.Code, h: Fl.Code, m: Fl.Code) -> Fl.Code:
  match f:
    case Fork.test{r, a, b}:
      Fl.Code.test{r, a, b, h, m}
    case Fork.mat{a, k}:
      Fl.Code.mat{a, k, h, m}
    case Fork.arm{a, k, n}:
      Fl.Code.arm{a, k, n, h, o, m}
    case Fork.num{t, a}:
      Fl.Code.num{t, a, h, m}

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

# the entry that the name i reads, of m names: the last one when there is no i
def Ix.at(lt: Bool, es: Tr.Tree<Maybe<&2, Ent>>, +i: Nat, m: Nat) -> Maybe<&2, Ent>:
  match lt m:
    case True{} _:
      Tn.Tree.nat.get(~Ent, es, i)
    case False{} 0n:
      None{}
    case False{} 1n+p:
      Tn.Tree.nat.get(~Ent, es, p)

# the name i
def Tab.at(t: Tab, +i: Nat) -> Ent:
  match t:
    case Tab{es, +m, _}:
      Maybe.default(&2, Ent, Ix.at(Nat.is_lt(i, m), es, i, m), Ent.none())

def Ix.put(lt: Bool, es: Tr.Tree<Maybe<&2, Ent>>, +i: Nat, +m: Nat, e: Ent) -> Tr.Tree<Maybe<&2, Ent>>:
  match lt m:
    case True{} _:
      Tn.Tree.nat.add(~Ent, es, i, e)
    case False{} 0n:
      es
    case False{} 1n+(+p):
      Tn.Tree.nat.add(~Ent, es, p, e)

def Tab.set(t: Tab, +i: Nat, e: Ent) -> Tab:
  match t:
    case Tab{es, +m, n}:
      Tab{Ix.put(Nat.is_lt(i, m), es, i, m, e), m, n}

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
    case Tab{es, +m, n}:
      Tab{Tn.Tree.nat.add(~Ent, es, m, e), 1n+m, n}

# the code binds one value more
def Tab.bind(t: Tab) -> Tab:
  match t:
    case Tab{es, m, n}:
      Tab{es, m, 1n+n}

# a new name for the next value that the code binds
def Tab.new(t: Tab, nd: Node, so: Sort, up: Maybe<&2, Nat>) -> Tab:
  match t:
    case Tab{es, +m, +n}:
      Tab{Tn.Tree.nat.add(~Ent, es, m, Ent{Some{Fl.Atom.loc{n}}, nd, so, up}), 1n+m, 1n+n}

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
    case Ent{_, Node.pap{_, _, _}, _, _}:
      Dig.no{}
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
    case Look.imm{Fl.Val.nil{}}:
      Got.no{}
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

# of two constants
def Lit.is_eq(a: Cd.Val, b: Cd.Val) -> Bool:
  match a b:
    case Cd.Val.lab{k} Cd.Val.lab{l}:
      Sd.Name.is_eq(k, l)
    case Cd.Val.rfl{} Cd.Val.rfl{}:
      True{}
    case Cd.Val.tup{p, x, y} Cd.Val.tup{q, z, w}:
      Bool.all(Nt.Quan.is_eq(p, q), u => Bool.all(Lit.is_eq(x, z), u => Lit.is_eq(y, w)))
    case _ _:
      False{}

def Code.is_eq(a: Cd.Code, b: Cd.Code) -> Bool:
  match a b:
    case Cd.Code.ret{x} Cd.Code.ret{y}:
      Atom.is_eq(x, y)
    case Cd.Code.lit{x} Cd.Code.lit{y}:
      Lit.is_eq(x, y)
    case Cd.Code.eval{x} Cd.Code.eval{y}:
      Atom.is_eq(x, y)
    case Cd.Code.app{d, f, x} Cd.Code.app{e, g, y}:
      Bool.all(Nt.Bool.is_eq(d, e), u => Bool.all(Atom.is_eq(f, g), u => Atom.is_eq(x, y)))
    case Cd.Code.apply{d, f, x} Cd.Code.apply{e, g, y}:
      Bool.all(Nt.Bool.is_eq(d, e), u => Bool.all(Atom.is_eq(f, g), u => Atom.is_eq(x, y)))
    case Cd.Code.call{k, as} Cd.Code.call{l, bs}:
      Bool.all(Sd.Name.is_eq(k, l), u => Atoms.is_eq(as, bs))
    case Cd.Code.jump{k} Cd.Code.jump{l}:
      Sd.Name.is_eq(k, l)
    case Cd.Code.pap{k, d, x, c} Cd.Code.pap{l, e, y, f}:
      Bool.all(Nt.Bool.is_eq(d, e), u => Bool.all(Atom.is_eq(x, y), u => Bool.all(Sd.Name.is_eq(k, l), u => Code.is_eq(c, f))))
    case Cd.Code.more{x, h, m} Cd.Code.more{y, i, n}:
      Bool.all(Atom.is_eq(x, y), u => Bool.all(Code.is_eq(h, i), u => Code.is_eq(m, n)))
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
    case Cd.Code.stuck{} Cd.Code.stuck{}:
      True{}
    case _ _:
      False{}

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
    case Node.pap{k, d, p} Node.pap{l, e, q}:
      Bool.all(Nt.Bool.is_eq(d, e), u => Bool.all(Sd.Name.is_eq(k, l), u => Sym.is_eq(p, q)))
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
    case Sort.data{}:
      Sort.data{}
    case Sort.num{_}:
      Sort.data{}
    case _:
      Sort.any{}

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
    case Sort.free{} Sort.free{}:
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

def Ent.maybe_eq(a: Maybe<&2, Ent>, b: Maybe<&2, Ent>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      Ent.is_eq(x, y)
    case None{} None{}:
      True{}
    case _ _:
      False{}

def Ents.is_eq(as: Tr.Tree<Maybe<&2, Ent>>, bs: Tr.Tree<Maybe<&2, Ent>>) -> Bool:
  match as bs:
    case Tr.Tree.none{} Tr.Tree.none{}:
      True{}
    case Tr.Tree.node{a, l, r} Tr.Tree.node{b, k, s}:
      Bool.all(Ent.maybe_eq(a, b), u => Bool.all(Ents.is_eq(l, k), u => Ents.is_eq(r, s)))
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

def Body.is_eq(a: Body, b: Body) -> Bool:
  match a b:
    case Body.fun{f, vs} Body.fun{g, ws}:
      Bool.all(Syms.is_eq(vs, ws), u => Code.is_eq(f, g))
    case Body.pap{k, d, p} Body.pap{l, e, q}:
      Bool.all(Nt.Bool.is_eq(d, e), u => Bool.all(Sym.is_eq(p, q), u => Sd.Name.is_eq(k, l)))
    case Body.args{k, p} Body.args{l, q}:
      Bool.all(Sym.is_eq(p, q), u => Sd.Name.is_eq(k, l))
    case Body.frs{fs} Body.frs{gs}:
      Frs.is_eq(fs, gs)
    case Body.go{c, e, fs, m} Body.go{d, g, gs, n}:
      Bool.all(Nat.is_eq(m, n), u => Bool.all(Syms.is_eq(e, g), u => Bool.all(Code.is_eq(c, d), u => Frs.is_eq(fs, gs))))
    case _ _:
      False{}

def Tpl.is_eq(a: Tpl, b: Tpl) -> Bool:
  match a b:
    case Tpl{v, c, t, x} Tpl{w, d, u, y}:
      Bool.all(Nt.Bool.is_eq(x, y), z => Bool.all(Fl.Way.is_eq(v, w), z => Bool.all(Tab.is_eq(t, u), z => Body.is_eq(c, d))))

# Hashes
# ------
#
# The first hash of a state has the shape of its first codes, but not the names that they call or
# match, and not the codes of the frames that wait: to read them costs more than it saves. States
# that differ only there have one hash, and the longer ones tell them apart (Hashes that read more).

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
    case Cd.Atom.lab{_}:
      Hash.mix(h, 78)
    case Cd.Atom.glo{_}:
      Hash.mix(h, 79)
    case _:
      Hash.mix(h, 77)

# the shape of the first n levels of the constant v. A label counts as one, whatever its name: the
# bytes of its name cost more than the collisions they avoid
def Hash.lit(n: Nat, v: Cd.Val, h: U32) -> U32:
  match n v:
    case 1n+(+p) Cd.Val.tup{_, a, b}:
      Hash.lit(p, b, Hash.lit(p, a, Hash.mix(h, 3)))
    case _ Cd.Val.lab{_}:
      Hash.mix(h, 5)
    case _ _:
      Hash.mix(h, 7)

# the first n levels of the code c
def Hash.code(n: Nat, c: Cd.Code, h: U32) -> U32:
  match n c:
    case 0n _:
      h
    case 1n+_ Cd.Code.ret{a}:
      Hash.atom(a, Hash.mix(h, 1))
    case 1n+_ Cd.Code.lit{v}:
      Hash.lit(4n, v, Hash.mix(h, 23))
    case 1n+_ Cd.Code.eval{a}:
      Hash.atom(a, Hash.mix(h, 2))
    case 1n+_ Cd.Code.app{_, f, x}:
      Hash.atom(f, Hash.atom(x, Hash.mix(h, 3)))
    case 1n+_ Cd.Code.apply{_, f, x}:
      Hash.atom(f, Hash.atom(x, Hash.mix(h, 4)))
    case 1n+_ Cd.Code.jump{_}:
      Hash.mix(h, 5)
    case 1n+_ Cd.Code.call{_, _}:
      Hash.mix(h, 20)
    case 1n+p Cd.Code.pap{_, _, _, d}:
      Hash.code(p, d, Hash.mix(h, 21))
    case 1n+p Cd.Code.more{_, d, _}:
      Hash.code(p, d, Hash.mix(h, 22))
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
    case 1n+(+p) Cd.Code.mat{a, _, d, e}:
      Hash.code(p, d, Hash.code(p, e, Hash.atom(a, Hash.mix(h, 15))))
    case 1n+(+p) Cd.Code.case{a, _, _, d, e}:
      Hash.code(p, d, Hash.code(p, e, Hash.atom(a, Hash.mix(h, 16))))
    case 1n+p Cd.Code.rfl{_, d}:
      Hash.code(p, d, Hash.mix(h, 17))
    case 1n+_ Cd.Code.min{_, _}:
      Hash.mix(h, 18)
    case 1n+p Cd.Code.cut{as, d}:
      Hash.code(p, d, Hash.nat(Hash.mix(h, 19), List.length(&2, Cd.Atom, as)))
    case 1n+_ Cd.Code.stuck{}:
      Hash.mix(h, 21)

def Hash.frs(fs: List<&2, Fr>, h: U32) -> U32:
  match fs:
    case Nil{}:
      h
    case Con{Fr{_, vs, _}, rest}:
      Hash.frs(rest, Hash.nat(h, List.length(&2, Sym, vs)))

# of the code c with the environment e, for the frames fs
def Go.hash(c: Cd.Code, e: List<&2, Sym>, fs: List<&2, Fr>) -> U32:
  Hash.frs(fs, Hash.code(6n, c, Hash.nat(5, List.length(&2, Sym, e))))

def Body.hash(b: Body) -> U32:
  match b:
    case Body.fun{f, vs}:
      Hash.code(6n, f, Hash.nat(6, List.length(&2, Sym, vs)))
    case Body.pap{k, _, _}:
      Hash.name(k, 7)
    case Body.args{k, _}:
      Hash.name(k, 9)
    case Body.frs{fs}:
      Hash.frs(fs, 8)
    case Body.go{c, e, fs, _}:
      Go.hash(c, e, fs)

def Tpl.hash(t: Tpl) -> U32:
  match t:
    case Tpl{_, b, _, _}:
      Body.hash(b)

# the same for the template of the state s
def St.hash(s: St) -> U32:
  match s:
    case St{Run.code{c, e}, fs, _, _}:
      Go.hash(c, e, fs)
    case _:
      0

# Hashes that read more
#
# Each rest of a long list of calls has a code of its own, but these differ only at
# their ends, so they have one hash, and a look for one of them compares it with all.
# So when many states have one hash, the next one reads four times as many codes.

# h: of the first codes of a state; all: it has no others
type Read is Data:
  Read{h: U32, all: Bool}

def Read.hash(r: Read) -> U32:
  match r:
    case Read{h, _}:
      h

def Read.is_all(r: Read) -> Bool:
  match r:
    case Read{_, all}:
      all

def Read.then(cs: List<&2, Cd.Code>, h: U32, next: Cd.Code -> List<&2, Cd.Code> -> U32 -> Read) -> Read:
  match cs:
    case Nil{}:
      Read{Hash.mix(h, 1), True{}}
    case Con{c, rest}:
      next(c, rest, h)

# h with the first n codes of c, and then of cs. The most frequent codes come first:
# a match tries its cases one after the other
def Hash.read(n: Nat, c: Cd.Code, cs: List<&2, Cd.Code>, h: U32) -> Read:
  match n c:
    case 0n _:
      Read{h, False{}}
    case 1n+p Cd.Code.open{_, d}:
      Hash.read(p, d, cs, Hash.mix(h, 2))
    case 1n+p Cd.Code.con{_, _, d}:
      Hash.read(p, d, cs, Hash.mix(h, 3))
    case 1n+p Cd.Code.cut{_, d}:
      Hash.read(p, d, cs, Hash.mix(h, 4))
    case 1n+p Cd.Code.push{f, _, d}:
      Hash.read(p, d, Con{f, cs}, Hash.mix(h, 5))
    case 1n+p Cd.Code.mat{_, k, d, e}:
      Hash.read(p, d, Con{e, cs}, Hash.name(k, Hash.mix(h, 6)))
    case 1n+p Cd.Code.case{_, k, _, d, e}:
      Hash.read(p, d, Con{e, cs}, Hash.name(k, Hash.mix(h, 7)))
    case 1n+p Cd.Code.call{k, _}:
      Read.then(cs, Hash.name(k, Hash.mix(h, 8)), d => ds => i => Hash.read(p, d, ds, i))
    case 1n+p Cd.Code.lit{v}:
      Read.then(cs, Hash.lit(4n, v, Hash.mix(h, 9)), d => ds => i => Hash.read(p, d, ds, i))
    case 1n+p Cd.Code.tup{_, _, _, d}:
      Hash.read(p, d, cs, Hash.mix(h, 10))
    case 1n+p Cd.Code.clo{_, f, _, d}:
      Hash.read(p, d, Con{f, cs}, Hash.mix(h, 11))
    case 1n+p Cd.Code.exp{f, _, d}:
      Hash.read(p, d, Con{f, cs}, Hash.mix(h, 12))
    case 1n+p Cd.Code.split{_, _, d}:
      Hash.read(p, d, cs, Hash.mix(h, 13))
    case 1n+p Cd.Code.unpair{_, d}:
      Hash.read(p, d, cs, Hash.mix(h, 14))
    case 1n+p Cd.Code.data{_, d}:
      Hash.read(p, d, cs, Hash.mix(h, 15))
    case 1n+p Cd.Code.rfl{_, d}:
      Hash.read(p, d, cs, Hash.mix(h, 16))
    case 1n+p Cd.Code.pap{k, _, _, d}:
      Hash.read(p, d, cs, Hash.name(k, Hash.mix(h, 17)))
    case 1n+p Cd.Code.more{_, d, e}:
      Hash.read(p, d, Con{e, cs}, Hash.mix(h, 18))
    case 1n+p Cd.Code.jump{k}:
      Read.then(cs, Hash.name(k, Hash.mix(h, 19)), d => ds => i => Hash.read(p, d, ds, i))
    case 1n+p _:
      Read.then(cs, Hash.mix(h, 20), d => ds => i => Hash.read(p, d, ds, i))

# where s has lists: a template has them where its state has them
def Hash.sym(s: Sym, h: U32) -> U32:
  match s:
    case Sym.con{a, b}:
      Hash.sym(b, Hash.sym(a, Hash.mix(h, 2)))
    case _:
      Hash.mix(h, 1)

def Hash.syms(ss: List<&2, Sym>, h: U32) -> U32:
  match ss:
    case Nil{}:
      Hash.mix(h, 3)
    case Con{s, rest}:
      Hash.syms(rest, Hash.sym(s, h))

def Frs.codes(fs: List<&2, Fr>) -> List<&2, Cd.Code>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fr{f, _, _}, rest}:
      Con{f, Frs.codes(rest)}

def Hash.values(fs: List<&2, Fr>, h: U32) -> U32:
  match fs:
    case Nil{}:
      h
    case Con{Fr{_, vs, _}, rest}:
      Hash.values(rest, Hash.syms(vs, h))

# the hash of b that reads n codes
def Body.read(b: Body, n: Nat) -> Read:
  match b:
    case Body.fun{f, vs}:
      Hash.read(n, f, Nil{}, Hash.syms(vs, 6))
    case Body.pap{_, _, p}:
      Read{Hash.sym(p, 7), True{}}
    case Body.args{_, p}:
      Read{Hash.sym(p, 9), True{}}
    case Body.frs{+fs}:
      Hash.read(n, Cd.Code.stuck{}, Frs.codes(fs), Hash.values(fs, 8))
    case Body.go{c, e, +fs, _}:
      Hash.read(n, c, Frs.codes(fs), Hash.values(fs, Hash.syms(e, 5)))

def Tpl.read(t: Tpl, n: Nat) -> Read:
  match t:
    case Tpl{_, b, _, _}:
      Body.read(b, n)

# the same for the template of m
def Memo.read(m: Memo, n: Nat) -> Read:
  match m:
    case Memo.raw{St{Run.code{c, e}, fs, _, _}}:
      Body.read(Body.go{c, e, fs, 0n}, n)
    case Memo.raw{_}:
      Read{0, True{}}
    case Memo.tpl{t, _}:
      Tpl.read(t, n)

# Sorts of nodes
# --------------

def Ent.sort(e: Ent) -> Sort:
  match e:
    case Ent{_, _, so, _}:
      so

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

def Ctor.sort.nat(so: Sort) -> Sort:
  match so:
    case Sort.num{Nt.Num.nat{}}:
      Sort.num{Nt.Num.nat{}}
    case _:
      Sort.any{}

# that of Succ of l. No word holds the successor of a constant that is still a node
# (Ctor.named)
def Ctor.sort.succ(l: Look) -> Sort:
  match l:
    case Look.imm{_}:
      Sort.any{}
    case l0:
      Ctor.sort.nat(Look.sort(l0))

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
      Ctor.sort.succ(Tab.look(t, p))
    case Nt.Special.wcon{} Con{b, Con{w, Nil{}}}:
      Ctor.sort.word(Look.is_bool(Tab.look(t, b)), Look.sort(Tab.look(t, w)))
    case Nt.Special.u32{} Con{w, Nil{}}:
      Ctor.sort.u32(Look.sort(Tab.look(t, w)))
    case _ _:
      Sort.any{}

# that of a name whose node nd is not built. so: what the state says of it
def Node.sort(nd: Node, so: Sort, t: Tab) -> Sort:
  match nd so:
    case Node.ctor{k, as} _:
      Ctor.sort(Nt.Special.of(k), as, t)
    case _ Sort.free{}:
      Sort.free{}
    case _ _:
      Sort.any{}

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
  Visit.node{i: Nat, nd: Node, so: Sort}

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
      Visit.node{i, nd, so}

def Abs.ent(e: Ent, bd: Bool, b: Abs, i: Nat) -> Visit:
  match e:
    case Ent{Some{Fl.Atom.imm{_}}, Node.fun{d, f, vs}, _, _}:
      Visit.node{i, Node.fun{d, f, vs}, Sort.free{}}
    case Ent{Some{Fl.Atom.imm{_}}, Node.pap{k, d, p}, _, _}:
      Visit.node{i, Node.pap{k, d, p}, Sort.free{}}
    case Ent{Some{Fl.Atom.imm{_}}, Node.exp{f, vs}, _, _}:
      Visit.node{i, Node.exp{f, vs}, Sort.free{}}
    case Ent{Some{Fl.Atom.imm{v}}, _, _, _}:
      Visit.done{Sym.imm{v}, b}
    case Ent{Some{a}, _, so, _}:
      Abs.capture(b, i, a, so)
    case Ent{None{}, Node.fun{d, f, vs}, so, _}:
      Visit.node{i, Node.fun{d, f, vs}, so}
    case Ent{None{}, Node.pap{k, d, p}, so, _}:
      Visit.node{i, Node.pap{k, d, p}, so}
    case Ent{None{}, Node.exp{f, vs}, so, _}:
      Visit.node{i, Node.exp{f, vs}, so}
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

# at most how many names a template has
def Abs.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, Cfg.Template{n, _, _, _}, _, _, _, _, _, _}:
      n

# Templates pass only the counts they use to their .at helpers. The helpers
# share one body across all choices of limits.
def Abs.has_room.at(+abs_limit: Nat, b: Abs) -> Bool:
  match b:
    case Abs{_, _, t, _, _}:
      Nat.is_lt(Tab.names(t), abs_limit)

def Abs.has_room(~limits: Cfg.Limits, b: Abs) -> Bool:
  Abs.has_room.at(Cfg.limit(~Abs.limit(limits)), b)

def Abs.new(ok: Bool, t: Tab, bd: Bool, b: Abs, +i: Nat) -> Visit:
  match ok:
    case True{}:
      Abs.ent(Tab.at(t, i), bd, b, i)
    case False{}:
      Abs.fail(b)

def Abs.nam.at(+abs_limit: Nat, hit: Maybe<&2, Sym>, t: Tab, bd: Bool, +b: Abs, i: Nat) -> Visit:
  match hit:
    case Some{s}:
      Visit.done{s, b}
    case None{}:
      Abs.new(Abs.has_room.at(abs_limit, b), t, bd, b, i)

def Abs.nam(~limits: Cfg.Limits, hit: Maybe<&2, Sym>, t: Tab, bd: Bool, +b: Abs, i: Nat) -> Visit:
  Abs.nam.at(Cfg.limit(~Abs.limit(limits)), hit, t, bd, b, i)

# bd: a pair must be built before the block captures it
def Abs.visit.at(+abs_limit: Nat, s: Sym, t: Tab, bd: Bool, +b: Abs) -> Visit:
  match s:
    case Sym.imm{v}:
      Visit.done{Sym.imm{v}, b}
    case Sym.con{x, y}:
      Visit.con{x, y}
    case Sym.nam{+i}:
      Abs.nam.at(abs_limit, Abs.seen(b, i), t, bd, b, i)

def Abs.visit(~limits: Cfg.Limits, s: Sym, t: Tab, bd: Bool, +b: Abs) -> Visit:
  Abs.visit.at(Cfg.limit(~Abs.limit(limits)), s, t, bd, b)

# the symbols of a node that goes into a template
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
    case Node.pap{_, _, p}:
      [p]
    case Node.exp{_, vs}:
      vs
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
    case Node.pap{k, d, _} Con{p, Nil{}}:
      Node.pap{k, d, p}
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
      next(Abs{Nil{}, Nil{}, Tab{Tr.Tree.none{}, 0n, 0n}, None{}, False{}})

def Visit.con.end(r: AbsSyms, next: Abs -> AbsSyms) -> AbsSyms:
  match r:
    case AbsSyms{Con{x, Con{y, Nil{}}}, b}:
      AbsSyms.con(Sym.con{x, y}, next(b))
    case AbsSyms{_, b}:
      next(b)

def Abs.tab(b: Abs) -> Tab:
  match b:
    case Abs{_, _, t, _, _}:
      t

def Visit.node.add(+b: Abs, i: Nat, +nd: Node, so: Sort, next: Abs -> AbsSyms) -> AbsSyms:
  Visit.end(Abs.add(b, i, Ent{None{}, nd, Node.sort(nd, so, Abs.tab(b)), None{}}), next)

def Visit.node.end(r: AbsSyms, i: Nat, nd: Node, so: Sort, next: Abs -> AbsSyms) -> AbsSyms:
  match r:
    case AbsSyms{ss, b}:
      Visit.node.add(b, i, Node.with(nd, ss), so, next)

def Visit.then(v: Visit, b: Abs, kids: List<&2, Sym> -> Abs -> AbsSyms, next: Abs -> AbsSyms) -> AbsSyms:
  match v:
    case Visit.done{s, b2}:
      AbsSyms.con(s, next(b2))
    case Visit.con{x, y}:
      Visit.con.end(kids([x, y], b), next)
    case Visit.node{i, +nd, so}:
      Visit.node.end(kids(Node.kids(nd), b), i, nd, so, next)

# the symbols of the template for ss; n: at most how many to visit on a path
def Abs.syms.at(+abs_limit: Nat, n: Nat, +t: Tab, +bd: Bool, ss: List<&2, Sym>, +b: Abs) -> AbsSyms:
  match n ss:
    case _ Nil{}:
      AbsSyms{Nil{}, b}
    case 1n+(+p) Con{s, rest}:
      Visit.then(Abs.visit.at(abs_limit, s, t, bd, b), b, ks => b2 => Abs.syms.at(abs_limit, p, t, bd, ks, b2), b2 => Abs.syms.at(abs_limit, p, t, bd, rest, b2))
    case 0n _:
      Visit.end(Abs.fail(b), b2 => AbsSyms{Nil{}, b2})

def Abs.syms(~limits: Cfg.Limits, n: Nat, +t: Tab, +bd: Bool, ss: List<&2, Sym>, +b: Abs) -> AbsSyms:
  Abs.syms.at(Cfg.limit(~Abs.limit(limits)), n, t, bd, ss, b)

def Abs.fuel(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, Cfg.Template{_, n, _, _}, _, _, _, _, _, _}:
      n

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
def Abs.frs.at(+abs_fuel: Nat, +abs_limit: Nat, +t: Tab, fs: List<&2, Fr>, mk: Mark, b: Abs) -> AbsFrs:
  match fs:
    case Nil{}:
      AbsFrs{Nil{}, b}
    case Con{Fr{f, vs, _}, rest}:
      AbsFrs.then(Abs.syms.at(abs_limit, abs_fuel, t, False{}, vs, b), f, mk, b2 => Abs.frs.at(abs_fuel, abs_limit, t, rest, Mark.some{}, b2))

def Abs.frs(~limits: Cfg.Limits, +t: Tab, fs: List<&2, Fr>, mk: Mark, b: Abs) -> AbsFrs:
  Abs.frs.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), t, fs, mk, b)

# a template with no names; with one for the value that the block gets
def Abs.start() -> Abs:
  Abs{Nil{}, Nil{}, Tab{Tr.Tree.none{}, 0n, 0n}, None{}, True{}}

def Abs.hole() -> Abs:
  Abs{Nil{}, Nil{}, Tab.new(Tab{Tr.Tree.none{}, 0n, 0n}, Node.any{}, Sort.any{}, None{}), None{}, True{}}

# a template, and what its block captures
# a template, and what its block captures
type Made is Data:
  Made.ok{t: Tpl, as: List<&2, Fl.Atom>}
  # once the name i is built; t: the template then
  Made.miss{i: Nat, t: Tpl}
  Made.no{}

def Abs.made(b: Abs, w: Fl.Way, d: Body, sl: Bool) -> Made:
  match b:
    case Abs{_, as, t, None{}, True{}}:
      Made.ok{Tpl{w, d, t, sl}, List.reverse(&2, Fl.Atom, as)}
    case Abs{_, _, t, Some{i}, True{}}:
      Made.miss{i, Tpl{w, d, t, sl}}
    case _:
      Made.no{}

def Fun.made(r: AbsSyms, d: Bool, f: Cd.Code) -> Made:
  match r:
    case AbsSyms{vs, b}:
      Abs.made(b, Fl.Way.fun{d}, Body.fun{f, vs}, False{})

# the block of a function that has the code f and the values vs
def Fun.tpl.at(+abs_fuel: Nat, +abs_limit: Nat, t: Tab, d: Bool, f: Cd.Code, vs: List<&2, Sym>) -> Made:
  Fun.made(Abs.syms.at(abs_limit, abs_fuel, t, True{}, vs, Abs.hole()), d, f)

def Fun.tpl(~limits: Cfg.Limits, t: Tab, d: Bool, f: Cd.Code, vs: List<&2, Sym>) -> Made:
  Fun.tpl.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), t, d, f, vs)

def Pap.made(r: AbsSyms, k: List<&2, Word(8n)>, +d: Bool) -> Made:
  match r:
    case AbsSyms{Con{p, Nil{}}, b}:
      Abs.made(b, Fl.Way.fun{d}, Body.pap{k, d, p}, False{})
    case _:
      Made.no{}

# the block of the function that the def k is on the list p of arguments
def Pap.tpl.at(+abs_fuel: Nat, +abs_limit: Nat, t: Tab, k: List<&2, Word(8n)>, d: Bool, p: Sym) -> Made:
  Pap.made(Abs.syms.at(abs_limit, abs_fuel, t, True{}, [p], Abs.hole()), k, d)

def Pap.tpl(~limits: Cfg.Limits, t: Tab, k: List<&2, Word(8n)>, d: Bool, p: Sym) -> Made:
  Pap.tpl.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), t, k, d, p)

# how many values the block captures so far
def Abs.count(b: Abs) -> Nat:
  match b:
    case Abs{_, as, _, _, _}:
      List.length(&2, Fl.Atom, as)

def Exp.made(r: AbsSyms, f: Cd.Code) -> Made:
  match r:
    case AbsSyms{vs, +b}:
      Abs.made(b, Fl.Way.exp{}, Body.go{f, vs, Nil{}, Abs.count(b)}, False{})

def Exp.tpl.at(+abs_fuel: Nat, +abs_limit: Nat, t: Tab, f: Cd.Code, vs: List<&2, Sym>) -> Made:
  Exp.made(Abs.syms.at(abs_limit, abs_fuel, t, True{}, vs, Abs.start()), f)

def Exp.tpl(~limits: Cfg.Limits, t: Tab, f: Cd.Code, vs: List<&2, Sym>) -> Made:
  Exp.tpl.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), t, f, vs)

def Frs.made(r: AbsFrs, w: Fl.Way, sl: Bool) -> Made:
  match r:
    case AbsFrs{fs, b}:
      Abs.made(b, w, Body.frs{fs}, sl)

# the block that gives a value to the frames fs
def Frs.tpl.at(+abs_fuel: Nat, +abs_limit: Nat, t: Tab, w: Fl.Way, fs: List<&2, Fr>, sl: Bool) -> Made:
  Frs.made(Abs.frs.at(abs_fuel, abs_limit, t, fs, Mark.one{}, Abs.hole()), w, sl)

def Frs.tpl(~limits: Cfg.Limits, t: Tab, w: Fl.Way, fs: List<&2, Fr>, sl: Bool) -> Made:
  Frs.tpl.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), t, w, fs, sl)

def Go.made(r: AbsFrs, w: Fl.Way, c: Cd.Code, e: List<&2, Sym>, n: Nat, sl: Bool) -> Made:
  match r:
    case AbsFrs{fs, b}:
      Abs.made(b, w, Body.go{c, e, fs, n}, sl)

def Go.made.env.at(+abs_fuel: Nat, +abs_limit: Nat, r: AbsSyms, t: Tab, w: Fl.Way, c: Cd.Code, fs: List<&2, Fr>, sl: Bool) -> Made:
  match r:
    case AbsSyms{e, +b}:
      Go.made(Abs.frs.at(abs_fuel, abs_limit, t, fs, Mark.some{}, b), w, c, e, Abs.count(b), sl)

def Go.made.env(~limits: Cfg.Limits, r: AbsSyms, t: Tab, w: Fl.Way, c: Cd.Code, fs: List<&2, Fr>, sl: Bool) -> Made:
  Go.made.env.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), r, t, w, c, fs, sl)

# the block that goes on with the code c and the environment e, for the frames
# fs. b: what the block gets first
def Go.tpl.at(+abs_fuel: Nat, +abs_limit: Nat, +t: Tab, w: Fl.Way, b: Abs, c: Cd.Code, e: List<&2, Sym>, fs: List<&2, Fr>, sl: Bool) -> Made:
  Go.made.env.at(abs_fuel, abs_limit, Abs.syms.at(abs_limit, abs_fuel, t, False{}, e, b), t, w, c, fs, sl)

def Go.tpl(~limits: Cfg.Limits, +t: Tab, w: Fl.Way, b: Abs, c: Cd.Code, e: List<&2, Sym>, fs: List<&2, Fr>, sl: Bool) -> Made:
  Go.tpl.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), t, w, b, c, e, fs, sl)

def Mode.is_slow(o: Mode) -> Bool:
  match o:
    case Mode{_, _, _, sl, _, _, _}:
      sl

# the block that goes on with the state s
def St.tpl.at(+abs_fuel: Nat, +abs_limit: Nat, s: St, w: Fl.Way, b: Abs) -> Made:
  match s:
    case St{Run.code{c, e}, fs, t, o}:
      Go.tpl.at(abs_fuel, abs_limit, t, w, b, c, e, fs, Mode.is_slow(o))
    case _:
      Made.no{}

def St.tpl(~limits: Cfg.Limits, s: St, w: Fl.Way, b: Abs) -> Made:
  St.tpl.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), s, w, b)

# by a jump
def St.made.at(+abs_fuel: Nat, +abs_limit: Nat, s: St) -> Made:
  St.tpl.at(abs_fuel, abs_limit, s, Fl.Way.run{}, Abs.start())

def St.made(~limits: Cfg.Limits, s: St) -> Made:
  St.made.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), s)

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

def Memo.is.at(+abs_fuel: Nat, +abs_limit: Nat, m: Memo, t: Tpl) -> Bool:
  match m:
    case Memo.raw{s}:
      Made.is(St.made.at(abs_fuel, abs_limit, s), t)
    case Memo.tpl{t2, _}:
      Tpl.is_eq(t2, t)

def Memo.is(~limits: Cfg.Limits, m: Memo, t: Tpl) -> Bool:
  Memo.is.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), m, t)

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

def Memo.find.at(+abs_fuel: Nat, +abs_limit: Nat, ms: List<&2, Memo>, +t: Tpl) -> Hit:
  match ms:
    case Nil{}:
      Hit.none{}
    case Con{+m, +rest}:
      Hit.pick(Memo.is.at(abs_fuel, abs_limit, m, t), Memo.num(m), u => Memo.find.at(abs_fuel, abs_limit, rest, t))

def Memo.find(~limits: Cfg.Limits, ms: List<&2, Memo>, +t: Tpl) -> Hit:
  Memo.find.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), ms, t)

# how many codes the first one of these hashes reads
def Read.first(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, Cfg.Template{_, _, n, _}, _, _, _, _, _, _}:
      n

# h: the hash of t; b: the bits of it that are left; n: how many codes the next hash
# reads
def Memos.find.at(+abs_fuel: Nat, +abs_limit: Nat, ms: Memos, +b: U32, +h: U32, +n: Nat, +t: Tpl) -> Hit:
  match ms:
    case Memos.none{}:
      Hit.none{}
    case Memos.node{i, +ms0, +lo, +hi}:
      Bit.pick(~Hit, U32.is_eq(i, h), x => Memo.find.at(abs_fuel, abs_limit, ms0, t),
        x => Bit.pick(~Hit, Bit.is_zero(b), y => Memos.find.at(abs_fuel, abs_limit, lo, U32.shr(b), h, n, t), y => Memos.find.at(abs_fuel, abs_limit, hi, U32.shr(b), h, n, t)))
    case Memos.more{i, +eq, +lo, +hi}:
      Bit.pick(~Hit, U32.is_eq(i, h), x => (+j = Read.hash(Tpl.read(t, n)); Memos.find.at(abs_fuel, abs_limit, eq, j, j, Nat.mul(4n, n), t)),
        x => Bit.pick(~Hit, Bit.is_zero(b), y => Memos.find.at(abs_fuel, abs_limit, lo, U32.shr(b), h, n, t), y => Memos.find.at(abs_fuel, abs_limit, hi, U32.shr(b), h, n, t)))

def Memos.find(~limits: Cfg.Limits, ms: Memos, +b: U32, +h: U32, +n: Nat, +t: Tpl) -> Hit:
  Memos.find.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), ms, b, h, n, t)

# whether there is a memo with the hash h
def Memos.has(ms: Memos, +b: U32, +h: U32) -> Bool:
  match ms:
    case Memos.none{}:
      False{}
    case Memos.node{i, _, +lo, +hi}:
      Bool.any(U32.is_eq(i, h), x => Bit.pick(~Bool, Bit.is_zero(b), y => Memos.has(lo, U32.shr(b), h), y => Memos.has(hi, U32.shr(b), h)))
    case Memos.more{i, _, +lo, +hi}:
      Bool.any(U32.is_eq(i, h), x => Bit.pick(~Bool, Bit.is_zero(b), y => Memos.has(lo, U32.shr(b), h), y => Memos.has(hi, U32.shr(b), h)))

# ms with m, which has the hash h; ms is from Memos.split, so it has no Memos.more
def Memos.put(ms: Memos, +b: U32, +h: U32, +m: Memo) -> Memos:
  match ms:
    case Memos.node{+i, +ms0, +lo, +hi}:
      Bit.pick(~Memos, U32.is_eq(i, h), x => Memos.node{i, Con{m, ms0}, lo, hi},
        x => Bit.pick(~Memos, Bit.is_zero(b), y => Memos.node{i, ms0, Memos.put(lo, U32.shr(b), h, m), hi}, y => Memos.node{i, ms0, lo, Memos.put(hi, U32.shr(b), h, m)}))
    case _:
      Memos.node{h, [m], Memos.none{}, Memos.none{}}

# the memos ms by the hash that reads n codes
def Memos.split(ms: List<&2, Memo>, +n: Nat) -> Memos:
  match ms:
    case Nil{}:
      Memos.none{}
    case Con{+m, rest}:
      +h = Read.hash(Memo.read(m, n))
      Memos.put(Memos.split(rest, n), h, h, m)

# at most how many memos wait in a list for the next hash
def Memos.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, Cfg.Template{_, _, _, n}, _, _, _, _, _, _}:
      n

# the memos ms and m, which have the hash h; few: a list can have them
def Memos.join(few: Bool, h: U32, n: Nat, ms: List<&2, Memo>, m: Memo, lo: Memos, hi: Memos) -> Memos:
  match few:
    case True{}:
      Memos.node{h, Con{m, ms}, lo, hi}
    case False{}:
      Memos.more{h, Memos.split(Con{m, ms}, n), lo, hi}

# r: the hash of m; b and n as in Memos.find
def Memos.add.at(+memos_limit: Nat, ms: Memos, +b: U32, +r: Read, +n: Nat, +m: Memo) -> Memos:
  match ms:
    case Memos.none{}:
      Memos.node{Read.hash(r), [m], Memos.none{}, Memos.none{}}
    case Memos.node{+i, +ms0, +lo, +hi}:
      Bit.pick(~Memos, U32.is_eq(i, Read.hash(r)),
        x => Memos.join(Bool.or(Read.is_all(r), Nat.is_lt(List.length(&2, Memo, ms0), memos_limit)), i, n, ms0, m, lo, hi),
        x => Bit.pick(~Memos, Bit.is_zero(b), y => Memos.node{i, ms0, Memos.add.at(memos_limit, lo, U32.shr(b), r, n, m), hi}, y => Memos.node{i, ms0, lo, Memos.add.at(memos_limit, hi, U32.shr(b), r, n, m)}))
    case Memos.more{+i, +eq, +lo, +hi}:
      Bit.pick(~Memos, U32.is_eq(i, Read.hash(r)),
        x => (+q = Memo.read(m, n); Memos.more{i, Memos.add.at(memos_limit, eq, Read.hash(q), q, Nat.mul(4n, n), m), lo, hi}),
        x => Bit.pick(~Memos, Bit.is_zero(b), y => Memos.more{i, eq, Memos.add.at(memos_limit, lo, U32.shr(b), r, n, m), hi}, y => Memos.more{i, eq, lo, Memos.add.at(memos_limit, hi, U32.shr(b), r, n, m)}))

def Memos.add(~limits: Cfg.Limits, ms: Memos, +b: U32, +r: Read, +n: Nat, +m: Memo) -> Memos:
  Memos.add.at(Cfg.limit(~Memos.limit(limits)), ms, b, r, n, m)

def World.find.at(+abs_fuel: Nat, +abs_limit: Nat, +read_first: Nat, w: World, +t: Tpl) -> Hit:
  match w:
    case World{_, ms, _, _, _}:
      +h = Tpl.hash(t)
      Memos.find.at(abs_fuel, abs_limit, ms, h, h, read_first, t)

def World.find(~limits: Cfg.Limits, w: World, +t: Tpl) -> Hit:
  World.find.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Read.first(limits)), w, t)

def World.has(w: World, +h: U32) -> Bool:
  match w:
    case World{_, ms, _, _, _}:
      Memos.has(ms, h, h)

# w with a memo of the hash h
def World.memo.at(+memos_limit: Nat, +read_first: Nat, w: World, +h: U32, +m: Memo) -> World:
  match w:
    case World{u, ms, td, z, pl}:
      World{u, Memos.add.at(memos_limit, ms, h, Read{h, False{}}, read_first, m), td, z, pl}

def World.memo(~limits: Cfg.Limits, w: World, +h: U32, +m: Memo) -> World:
  World.memo.at(Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), w, h, m)

# the number of the block of a template
type Placed is Data:
  Placed{u: Nat, w: World}

def World.new.at(+memos_limit: Nat, +read_first: Nat, w: World, +t: Tpl) -> Placed:
  match w:
    case World{+u, ms, td, z, pl}:
      +h = Tpl.hash(t)
      Placed{u, World{1n+u, Memos.add.at(memos_limit, ms, h, Read{h, False{}}, read_first, Memo.tpl{t, Some{u}}), Con{Todo{u, t}, td}, z, pl}}

def World.new(~limits: Cfg.Limits, w: World, +t: Tpl) -> Placed:
  World.new.at(Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), w, t)

def World.place.of.at(+memos_limit: Nat, +read_first: Nat, h: Hit, w: World, t: Tpl) -> Placed:
  match h:
    case Hit.at{u}:
      Placed{u, w}
    case _:
      World.new.at(memos_limit, read_first, w, t)

def World.place.of(~limits: Cfg.Limits, h: Hit, w: World, t: Tpl) -> Placed:
  World.place.of.at(Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), h, w, t)

def World.place.at(+abs_fuel: Nat, +abs_limit: Nat, +memos_limit: Nat, +read_first: Nat, +w: World, +t: Tpl) -> Placed:
  World.place.of.at(memos_limit, read_first, World.find.at(abs_fuel, abs_limit, read_first, w, t), w, t)

def World.place(~limits: Cfg.Limits, +w: World, +t: Tpl) -> Placed:
  World.place.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), w, t)

# Sizes
# -----

# n less the size of the constant v
def Lit.left(v: Cd.Val, n: Nat) -> Nat:
  match v n:
    case _ 0n:
      0n
    case Cd.Val.tup{_, a, b} 1n+p:
      Lit.left(a, Lit.left(b, p))
    case _ 1n+p:
      p

def Special.is_some(k: Nt.Special) -> Bool:
  match k:
    case Nt.Special.none{}:
      False{}
    case _:
      True{}

# whether the constant v has the label of a number
def Lit.is_number(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.tup{_, Cd.Val.lab{k}, _}:
      Special.is_some(Nt.Special.of(k))
    case _:
      False{}

def Lit.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, Cfg.Calls{n, _, _, _, _, _}, _, _, _, _, _}:
      n

# whether the constant v is made in one step: a number is one symbol, whatever its size
def Lit.is_small.at(+lit_limit: Nat, +v: Cd.Val) -> Bool:
  Bool.any(Lit.is_number(v), u => Nat.is_lt(0n, Lit.left(v, lit_limit)))

def Lit.is_small(~limits: Cfg.Limits, +v: Cd.Val) -> Bool:
  Lit.is_small.at(Cfg.limit(~Lit.limit(limits)), v)

# n less the size of c, a code with no case; 0 when it has one
def Code.left(c: Cd.Code, n: Nat) -> Nat:
  match c n:
    case _ 0n:
      0n
    case Cd.Code.lit{v} n0:
      Lit.left(v, n0)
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
    case Cd.Code.pap{_, _, _, d} 1n+p:
      Code.left(d, p)
    case Cd.Code.more{_, _, _} _:
      0n
    case _ 1n+p:
      1n+p

def Code.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, Cfg.Calls{_, n, _, _, _, _}, _, _, _, _, _}:
      n

# a copy of c costs no more than a jump to it
def Code.is_small.at(+code_limit: Nat, c: Cd.Code) -> Bool:
  Nat.is_lt(0n, Code.left(c, code_limit))

def Code.is_small(~limits: Cfg.Limits, c: Cd.Code) -> Bool:
  Code.is_small.at(Cfg.limit(~Code.limit(limits)), c)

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
    case Cd.Code.lit{_}:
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
    case Cd.Code.more{_, h, _}:
      Hole.is_used(h, l)
    case _:
      False{}

# Moves
# -----

def Act.stuck() -> Act:
  Act.end{Nil{}, End.stuck{}}

def St.tab(s: St) -> Tab:
  match s:
    case St{_, _, t, _}:
      t

def St.frames(s: St) -> List<&2, Fr>:
  match s:
    case St{_, fs, _, _}:
      fs

def St.mode(s: St) -> Mode:
  match s:
    case St{_, _, _, o}:
      o

# sl: in the plain version of a block; pl: in a block that has one
def Mode.new(sl: Bool, pl: Bool, ev: Maybe<&2, List<&2, Sym>>) -> Mode:
  Mode{Nil{}, False{}, False{}, sl, pl, False{}, ev}

def Mode.is_shared(o: Mode) -> Bool:
  match o:
    case Mode{_, sh, _, _, _, _, _}:
      sh

def Mode.stays(o: Mode) -> Bool:
  match o:
    case Mode{_, _, no, sl, _, _, _}:
      Bool.or(no, sl)

def Mode.has_plain(o: Mode) -> Bool:
  match o:
    case Mode{_, _, _, _, pl, _, _}:
      pl

def Mode.goes(o: Mode) -> Bool:
  match o:
    case Mode{_, _, _, _, _, go, _}:
      go

def Mode.shared(o: Mode, b: Bool) -> Mode:
  match o:
    case Mode{tk, _, no, sl, pl, go, ev}:
      Mode{tk, b, no, sl, pl, go, ev}

# most steps are not the first one of their block
def Mode.moved.if(go: Bool, o: Mode) -> Mode:
  match go o:
    case True{} o0:
      o0
    case False{} Mode{tk, sh, no, sl, pl, _, ev}:
      Mode{tk, sh, no, sl, pl, True{}, ev}

def Mode.moved(+o: Mode) -> Mode:
  Mode.moved.if(Mode.goes(o), o)

# at the start of a naive code with the environment e; sh: another path can come
# there too
def Mode.enter(o: Mode, sh: Bool, e: List<&2, Sym>) -> Mode:
  match o:
    case Mode{tk, _, no, sl, pl, go, _}:
      Mode{tk, sh, no, sl, pl, go, Some{e}}

# with other frames
def Mode.framed(o: Mode) -> Mode:
  match o:
    case Mode{tk, sh, no, sl, pl, go, _}:
      Mode{tk, sh, no, sl, pl, go, None{}}

def Mode.start(o: Mode) -> Maybe<&2, List<&2, Sym>>:
  match o:
    case Mode{_, _, _, _, _, _, ev}:
      ev

def St.is_slow(s: St) -> Bool:
  Mode.is_slow(St.mode(s))

def St.goes(s: St) -> Bool:
  Mode.goes(St.mode(s))

# s in other words: r says what s does next
def St.as(s: St, r: Run) -> St:
  match s:
    case St{_, fs, t, o}:
      St{r, fs, t, o}

# s, after a step of the naive code
def St.moved(s: St) -> St:
  match s:
    case St{r, fs, t, o}:
      St{r, fs, t, Mode.moved(o)}

# s, after a step to the code c with the environment e and the names t
def St.go(s: St, c: Cd.Code, e: List<&2, Sym>, t: Tab) -> St:
  match s:
    case St{_, fs, _, o}:
      St{Run.code{c, e}, fs, t, Mode.moved(o)}

def St.names(s: St, t: Tab) -> St:
  match s:
    case St{r, fs, _, o}:
      St{r, fs, t, o}

# s, once the name i is built
def St.task(s: St, i: Nat) -> St:
  match s:
    case St{r, fs, t, Mode{tk, sh, no, sl, pl, go, ev}}:
      St{r, fs, t, Mode{Con{i, tk}, sh, no, sl, pl, go, ev}}

# s with the names t, in which the first task is done
def St.done(s: St, t: Tab) -> St:
  match s:
    case St{r, fs, _, Mode{Con{_, tk}, sh, no, sl, pl, go, ev}}:
      St{r, fs, t, Mode{tk, sh, no, sl, pl, go, ev}}
    case St{r, fs, _, o}:
      St{r, fs, t, o}

def St.shared(s: St, b: Bool) -> St:
  match s:
    case St{r, fs, t, o}:
      St{r, fs, t, Mode.shared(o, b)}

def St.frame(s: St, f: Fr) -> St:
  match s:
    case St{r, fs, t, o}:
      St{r, Con{f, fs}, t, Mode.framed(o)}

def Frs.mark(fs: List<&2, Fr>) -> List<&2, Fr>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Fr{f, vs, _}, rest}:
      Con{Fr{f, vs, Mark.two{}}, Frs.mark(rest)}

def St.mark.if(one: Bool, s: St) -> St:
  match one s:
    case False{} St{r, fs, t, o}:
      St{r, Frs.mark(fs), t, o}
    case _ s0:
      s0

def Code.is_stuck(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.stuck{}:
      True{}
    case _:
      False{}

# a test: h, or the code m in the state s2
def Act.test(f: Fork, h: St, s2: St, +m: Cd.Code) -> Act:
  +one = Code.is_stuck(m)
  Act.fork{f, St.mark.if(one, h), St.mark.if(one, s2)}

# Ends
# ----

# the frames to push, the newest one first
type Pushes is Data:
  Pushes.ok{ps: List<&2, Push>}
  # once the name i is built
  Pushes.miss{i: Nat}
  Pushes.no{}

def Pushes.con(p: Push, r: Pushes) -> Pushes:
  match r:
    case Pushes.ok{ps}:
      Pushes.ok{Con{p, ps}}
    case r0:
      r0

def Made.push(m: Made, next: Unit -> Pushes) -> Pushes:
  match m:
    case Made.ok{h, as}:
      Pushes.con(Push{h, as}, next(Unit{}))
    case Made.miss{i, _}:
      Pushes.miss{i}
    case Made.no{}:
      Pushes.no{}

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
    case Cd.Code.pap{_, _, a, d}:
      Bool.any(Atom.is_loc(a, l), u => List.waits(d, l))
    case Cd.Code.more{a, h, _}:
      Bool.any(Atom.is_loc(a, l), u => List.waits(h, l))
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
      +n = Nat.max(1n, Syms.weight(vs))
      Frs.count.if(Bool.any(Bool.any(first, u => Nat.is_le(n, room)), u => List.waits(f, List.length(&2, Sym, vs))), u => Frs.count(rest, False{}, Nat.sub(room, n)))

def Frs.room(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, Cfg.Calls{_, _, n, _, _, _}, _, _, _, _, _}:
      n

def Frs.top.at(+frs_room: Nat, +fs: List<&2, Fr>) -> List<&2, Fr>:
  List.take(&2, Fr, fs, Frs.count(fs, True{}, frs_room))

def Frs.top(~limits: Cfg.Limits, +fs: List<&2, Fr>) -> List<&2, Fr>:
  Frs.top.at(Cfg.limit(~Frs.room(limits)), fs)

def Frs.older.at(+frs_room: Nat, +fs: List<&2, Fr>) -> List<&2, Fr>:
  List.drop(&2, Fr, fs, Frs.count(fs, True{}, frs_room))

def Frs.older(~limits: Cfg.Limits, +fs: List<&2, Fr>) -> List<&2, Fr>:
  Frs.older.at(Cfg.limit(~Frs.room(limits)), fs)

def St.with(s: St, fs: List<&2, Fr>) -> St:
  match s:
    case St{r, _, t, o}:
      St{r, fs, t, o}

# s with the frames that go into its template
def St.topped.at(+frs_room: Nat, +s: St) -> St:
  St.with(s, Frs.top.at(frs_room, St.frames(s)))

def St.topped(~limits: Cfg.Limits, +s: St) -> St:
  St.topped.at(Cfg.limit(~Frs.room(limits)), s)

# the frames fs as blocks; n: at most how many
def Frs.pushes.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, n: Nat, +t: Tab, +sl: Bool, fs: List<&2, Fr>) -> Pushes:
  match n fs:
    case _ Nil{}:
      Pushes.ok{Nil{}}
    case 1n+p Con{+f, +rest}:
      +k = Frs.count(Con{f, rest}, True{}, frs_room)
      Made.push(Frs.tpl.at(abs_fuel, abs_limit, t, Fl.Way.frame{}, List.take(&2, Fr, Con{f, rest}, k), sl), u => Frs.pushes.at(abs_fuel, abs_limit, frs_room, p, t, sl, List.drop(&2, Fr, Con{f, rest}, k)))
    case 0n _:
      Pushes.no{}

def Frs.pushes(~limits: Cfg.Limits, n: Nat, +t: Tab, +sl: Bool, fs: List<&2, Fr>) -> Pushes:
  Frs.pushes.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), n, t, sl, fs)

# end the state s with e, when the block has done a step (go)
def St.end(r: Pushes, go: Bool, s: St, e: End) -> Act:
  match r go:
    case Pushes.ok{ps} True{}:
      Act.end{ps, e}
    case Pushes.miss{i} _:
      Act.step{St.task(s, i)}
    case _ _:
      Act.fail{}

# the same; the frames fs wait
def St.push(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +s: St, go: Bool, fs: List<&2, Fr>, e: End) -> Act:
  St.end(Frs.pushes.at(abs_fuel, abs_limit, frs_room, abs_fuel, St.tab(s), St.is_slow(s), fs), go, s, e)

# what a block can end with, once some values are built
type Fin is Data:
  Fin.ret{}
  Fin.eval{}
  Fin.app{d: Bool}
  Fin.min{}
  Fin.call{k: List<&2, Word(8n)>}
  # with a jump to the block of the template h
  Fin.goto{h: Tpl}

def Fin.end(f: Fin, as: List<&2, Fl.Atom>) -> End:
  match f as:
    case Fin.ret{} Con{a, _}:
      End.ret{a}
    case Fin.eval{} Con{a, _}:
      End.eval{a}
    case Fin.app{d} Con{g, Con{x, _}}:
      End.app{d, g, x}
    case Fin.min{} Con{a, Con{b, _}}:
      End.min{a, b}
    case Fin.call{k} as0:
      End.call{k, as0}
    case Fin.goto{h} as0:
      End.goto{h, as0}
    case _ _:
      End.none{}

def St.tail.got.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, g: Got, +s: St, go: Bool, f: Fin) -> Act:
  match g:
    case Got.ok{as}:
      St.push(abs_fuel, abs_limit, frs_room, s, go, St.frames(s), Fin.end(f, as))
    case Got.miss{i}:
      Act.step{St.task(s, i)}
    case Got.no{}:
      Act.fail{}

def St.tail.got(~limits: Cfg.Limits, g: Got, +s: St, go: Bool, f: Fin) -> Act:
  St.tail.got.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), g, s, go, f)

# end the state s with f of the values ss
def St.tail.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +s: St, go: Bool, ss: List<&2, Sym>, f: Fin) -> Act:
  St.tail.got.at(abs_fuel, abs_limit, frs_room, Tab.atoms(St.tab(s), ss), s, go, f)

def St.tail(~limits: Cfg.Limits, +s: St, go: Bool, ss: List<&2, Sym>, f: Fin) -> Act:
  St.tail.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), s, go, ss, f)

# Going on in another block
# -------------------------
#
# A block starts only with values that the naive code at hand started with. So a
# block never holds more memory at its start than the naive code does at the start
# of one of its own.

# how many values a jump may give
def Jump.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, Cfg.Calls{_, _, _, n, _, _}, _, _, _, _, _}:
      n

def Loc.is_eq(a: Fl.Atom, b: Fl.Atom) -> Bool:
  match a b:
    case Fl.Atom.loc{i} Fl.Atom.loc{j}:
      Nat.is_eq(i, j)
    case _ _:
      False{}

def Atoms.less.if(hit: Bool, b: Fl.Atom, bs: List<&2, Fl.Atom>, rest: Unit -> Maybe<&2, List<&2, Fl.Atom>>) -> Maybe<&2, List<&2, Fl.Atom>>:
  match hit:
    case True{}:
      Some{bs}
    case False{}:
      Maybe.map(&2, List<&2, Fl.Atom>, List<&2, Fl.Atom>, cs => Con{b, cs}, rest(Unit{}))

# the atoms bs without one that is a
def Atoms.less(bs: List<&2, Fl.Atom>, +a: Fl.Atom) -> Maybe<&2, List<&2, Fl.Atom>>:
  match bs:
    case Nil{}:
      None{}
    case Con{+b, +rest}:
      Atoms.less.if(Loc.is_eq(a, b), b, rest, u => Atoms.less(rest, a))

def Atoms.within.if(bs: Maybe<&2, List<&2, Fl.Atom>>, next: List<&2, Fl.Atom> -> Bool) -> Bool:
  match bs:
    case Some{bs0}:
      next(bs0)
    case None{}:
      False{}

# whether bs has each of the atoms as
def Atoms.within(as: List<&2, Fl.Atom>, bs: List<&2, Fl.Atom>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Atoms.within.if(Atoms.less(bs, a), cs => Atoms.within(rest, cs))

def AbsSyms.atoms(r: AbsSyms) -> List<&2, Fl.Atom>:
  match r:
    case AbsSyms{_, Abs{_, as, _, _, _}}:
      as

# the values that the environment e holds, in the order in which a template takes them: so
# Atoms.within finds each one among the first
def Env.atoms.at(+abs_fuel: Nat, +abs_limit: Nat, +t: Tab, e: List<&2, Sym>) -> List<&2, Fl.Atom>:
  List.reverse(&2, Fl.Atom, AbsSyms.atoms(Abs.syms.at(abs_limit, abs_fuel, t, False{}, e, Abs.start())))

def Env.atoms(~limits: Cfg.Limits, +t: Tab, e: List<&2, Sym>) -> List<&2, Fl.Atom>:
  Env.atoms.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), t, e)

def Tpl.env(h: Tpl, as: List<&2, Fl.Atom>) -> List<&2, Fl.Atom>:
  match h:
    case Tpl{_, Body.go{_, _, _, n}, _, _}:
      List.take(&2, Fl.Atom, as, n)
    case _:
      as

def St.keeps.of.at(+abs_fuel: Nat, +abs_limit: Nat, e: Maybe<&2, List<&2, Sym>>, t: Tab, as: List<&2, Fl.Atom>) -> Bool:
  match e:
    case Some{e0}:
      Atoms.within(as, Env.atoms.at(abs_fuel, abs_limit, t, e0))
    case None{}:
      False{}

def St.keeps.of(~limits: Cfg.Limits, e: Maybe<&2, List<&2, Sym>>, t: Tab, as: List<&2, Fl.Atom>) -> Bool:
  St.keeps.of.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), e, t, as)

# whether the naive code of s started with the values that the environment of the
# template h needs: as has what its block gets. The frames are the same
def St.keeps(+abs_fuel: Nat, +abs_limit: Nat, +s: St, h: Tpl, as: List<&2, Fl.Atom>) -> Bool:
  St.keeps.of.at(abs_fuel, abs_limit, Mode.start(St.mode(s)), St.tab(s), Tpl.env(h, as))

def Act.if(ok: Bool, act: Unit -> Act) -> Maybe<&2, Act>:
  match ok:
    case True{}:
      Some{act(Unit{})}
    case False{}:
      None{}

def Act.or(a: Maybe<&2, Act>, other: Unit -> Act) -> Act:
  match a:
    case Some{a0}:
      a0
    case None{}:
      other(Unit{})

# end s with a jump to the block of the template h, which has its first frames
def St.goto.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +s: St, +h: Tpl, +as: List<&2, Fl.Atom>) -> Maybe<&2, Act>:
  Act.if(St.keeps(abs_fuel, abs_limit, s, h, as), u => St.push(abs_fuel, abs_limit, frs_room, s, St.goes(s), Frs.older.at(frs_room, St.frames(s)), End.goto{h, as}))

def St.goto(~limits: Cfg.Limits, +s: St, +h: Tpl, +as: List<&2, Fl.Atom>) -> Maybe<&2, Act>:
  St.goto.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), s, h, as)

def St.box.made.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, m: Made, +s: St, +n: Nat) -> Maybe<&2, Act>:
  match m:
    case Made.ok{+h, +as}:
      Act.if(St.keeps(abs_fuel, abs_limit, s, h, as),
        u => St.push(abs_fuel, abs_limit, frs_room, s, St.goes(s), List.drop(&2, Fr, St.frames(s), n), End.box{h, as}))
    case Made.miss{i, _}:
      Some{Act.step{St.task(s, i)}}
    case Made.no{}:
      None{}

def St.box.made(~limits: Cfg.Limits, m: Made, +s: St, +n: Nat) -> Maybe<&2, Act>:
  St.box.made.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), m, s, n)

# n: how many frames go into the template
def St.box.of.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +n: Nat, +s: St) -> Maybe<&2, Act>:
  St.box.made.at(abs_fuel, abs_limit, frs_room, St.tpl.at(abs_fuel, abs_limit, St.with(s, List.take(&2, Fr, St.frames(s), n)), Fl.Way.frame{}, Abs.hole()), s, n)

def St.box.of(~limits: Cfg.Limits, +n: Nat, +s: St) -> Maybe<&2, Act>:
  St.box.of.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), n, s)

def St.weight(s: St) -> Nat:
  match s:
    case St{Run.code{_, e}, _, _, _}:
      Syms.weight(e)
    case _:
      0n

# the same with a frame, which gets a value that it does not use: it can have
# more values than a jump gives
def St.box.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +s: St) -> Maybe<&2, Act>:
  St.box.of.at(abs_fuel, abs_limit, frs_room, Frs.count(St.frames(s), False{}, Nat.sub(frs_room, St.weight(s))), s)

def St.box(~limits: Cfg.Limits, +s: St) -> Maybe<&2, Act>:
  St.box.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), s)

# few: a jump can give all the values
def St.leave.if.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, few: Bool, +s: St, h: Tpl, as: List<&2, Fl.Atom>) -> Maybe<&2, Act>:
  match few:
    case True{}:
      St.goto.at(abs_fuel, abs_limit, frs_room, s, h, as)
    case False{}:
      St.box.at(abs_fuel, abs_limit, frs_room, s)

def St.leave.if(~limits: Cfg.Limits, few: Bool, +s: St, h: Tpl, as: List<&2, Fl.Atom>) -> Maybe<&2, Act>:
  St.leave.if.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), few, s, h, as)

# go on with the state s in the block of the template h; None{}: it cannot
def St.leave.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +jump_limit: Nat, +s: St, h: Tpl, +as: List<&2, Fl.Atom>) -> Maybe<&2, Act>:
  St.leave.if.at(abs_fuel, abs_limit, frs_room, Nat.is_le(List.length(&2, Fl.Atom, as), jump_limit), s, h, as)

def St.leave(~limits: Cfg.Limits, +s: St, h: Tpl, +as: List<&2, Fl.Atom>) -> Maybe<&2, Act>:
  St.leave.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), Cfg.limit(~Jump.limit(limits)), s, h, as)

# Shared states
# -------------

# a copy of what s does next costs no more than a jump to it
def St.is_alone.at(+code_limit: Nat, s: St) -> Bool:
  match s:
    case St{Run.code{c, _}, _, _, _}:
      Code.is_small.at(code_limit, c)
    case _:
      True{}

def St.is_alone(~limits: Cfg.Limits, s: St) -> Bool:
  St.is_alone.at(Cfg.limit(~Code.limit(limits)), s)

def St.memo.if(alone: Bool, s: St) -> Act:
  match alone:
    case True{}:
      Act.step{St.shared(s, False{})}
    case False{}:
      Act.memo{s}

# go on with the shared state s
def St.memo.at(+code_limit: Nat, +s: St) -> Act:
  St.memo.if(St.is_alone.at(code_limit, s), s)

def St.memo(~limits: Cfg.Limits, +s: St) -> Act:
  St.memo.at(Cfg.limit(~Code.limit(limits)), s)

def St.emit.if.at(+code_limit: Nat, sh: Bool, s: St, act: Unit -> Act) -> Act:
  match sh:
    case True{}:
      St.memo.at(code_limit, s)
    case False{}:
      act(Unit{})

def St.emit.if(~limits: Cfg.Limits, sh: Bool, s: St, act: Unit -> Act) -> Act:
  St.emit.if.at(Cfg.limit(~Code.limit(limits)), sh, s, act)

# do act in the state s; it writes code
def St.emit.at(+code_limit: Nat, +s: St, act: Unit -> Act) -> Act:
  St.emit.if.at(code_limit, Mode.is_shared(St.mode(s)), s, act)

def St.emit(~limits: Cfg.Limits, +s: St, act: Unit -> Act) -> Act:
  St.emit.at(Cfg.limit(~Code.limit(limits)), s, act)

# Building
# --------

def Tab.put(+t: Tab, +i: Nat, a: Fl.Atom, nd: Node) -> Tab:
  Tab.set(t, i, Ent{Some{a}, nd, Ent.sort(Tab.at(t, i)), None{}})

# the operation o builds the name i, whose node is nd
def St.built(+s: St, +t: Tab, i: Nat, nd: Node, o: Fl.Op) -> Act:
  Act.bind{Bind.op{o}, St.done(s, Tab.bind(Tab.put(t, i, Fl.Atom.loc{Tab.vals(t)}, nd)))}

def St.build.got(g: Got, +s: St, i: Nat, nd: Node, mk: List<&2, Fl.Atom> -> Fl.Op) -> Act:
  match g:
    case Got.ok{as}:
      St.built(s, St.tab(s), i, nd, mk(as))
    case Got.miss{j}:
      Act.step{St.task(s, j)}
    case Got.no{}:
      Act.fail{}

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

def Made.hold(m: Made, +s: St, i: Nat, nd: Node) -> Act:
  match m:
    case Made.ok{h, as}:
      Act.hold{h, as, i, nd, s}
    case Made.miss{j, _}:
      Act.step{St.task(s, j)}
    case Made.no{}:
      Act.fail{}

# the pair of a and of the row as, for the name i
def Row.split(as: List<&2, Sym>, +t: Tab, i: Nat, a: Sym) -> Tab:
  match as:
    case Nil{}:
      Tab.set(t, i, Ent{None{}, Node.tup{Bk.Quan.Q1{}, a, Sym.unit()}, Sort.any{}, None{}})
    case Con{b, rest}:
      Tab.set(Tab.add(t, Ent{None{}, Node.row{Con{b, rest}}, Sort.any{}, None{}}), i, Ent{None{}, Node.tup{Bk.Quan.Q1{}, a, Tab.next(t)}, Sort.any{}, None{}})

def Tab.half(+t: Tab, j: Maybe<&2, Nat>, a: Fl.Atom) -> Tab:
  match j:
    case Some{+j0}:
      Tab.set(t, j0, Ent{Some{a}, Node.any{}, Sort.part(Ent.sort(Tab.at(t, j0))), None{}})
    case None{}:
      t

def Tab.halves(t: Tab, fst: Bool, i: Nat, j: Maybe<&2, Nat>, +n: Nat) -> Tab:
  match fst:
    case True{}:
      Tab.half(Tab.half(t, Some{i}, Fl.Atom.loc{n}), j, Fl.Atom.loc{1n+n})
    case False{}:
      Tab.half(Tab.half(t, j, Fl.Atom.loc{n}), Some{i}, Fl.Atom.loc{1n+n})

# take the pair apart whose components are the names i and j
def St.build.part(g: Got, +s: St, i: Nat, fst: Bool, j: Maybe<&2, Nat>) -> Act:
  match g:
    case Got.ok{Con{a, _}}:
      +t = St.tab(s)
      Act.bind{Bind.split{False{}, a}, St.done(s, Tab.bind(Tab.bind(Tab.halves(t, fst, i, j, Tab.vals(t)))))}
    case Got.miss{h}:
      Act.step{St.task(s, h)}
    case _:
      Act.fail{}

# the name i, which follows the first n fields of the constructor x, is the second
# component of what follows the first ones but the last
def Tab.rest(+t: Tab, i: Nat, x: Sym, n: Nat, so: Sort) -> Tab:
  match n:
    case 0n:
      Tab.set(t, i, Ent{None{}, Node.part{x, False{}, None{}}, so, None{}})
    case 1n+p:
      Tab.set(Tab.add(t, Ent{None{}, Node.rest{x, p}, Sort.any{}, None{}}), i, Ent{None{}, Node.part{Tab.next(t), False{}, None{}}, so, None{}})

def Args.prefix.con(x: Sym, r: Maybe<&2, List<&2, Sym>>) -> Maybe<&2, List<&2, Sym>>:
  match r:
    case Some{xs}:
      Some{Con{x, xs}}
    case None{}:
      None{}

def Args.prefix.if(ok: Bool, x: Sym, rest: Unit -> Maybe<&2, List<&2, Sym>>) -> Maybe<&2, List<&2, Sym>>:
  match ok:
    case True{}:
      Args.prefix.con(x, rest(Unit{}))
    case False{}:
      None{}

def Args.prefix.end(ok: Bool) -> Maybe<&2, List<&2, Sym>>:
  match ok:
    case True{}:
      Some{Nil{}}
    case False{}:
      None{}

# the values of the list p of arguments, when these are the first ones that a def
# of the arguments ds takes, and the next one is dead (d) or not
def Args.prefix(ds: List<&2, Bool>, +d: Bool, p: Sym) -> Maybe<&2, List<&2, Sym>>:
  match ds p:
    case Con{+e, rest} Sym.con{Sym.imm{Fl.Val.lab{q}}, Sym.con{x, p2}}:
      Args.prefix.if(Sd.Name.is_eq(q, Cd.Name.quan(e)), x, u => Args.prefix(rest, d, p2))
    case Con{e, _} Sym.imm{Fl.Val.nil{}}:
      Args.prefix.end(Nt.Bool.is_eq(e, d))
    case _ _:
      None{}

# build a def with some of its arguments, xs or p: a function that the def's own
# blocks have, or a new one
def St.build.pap.at(+abs_fuel: Nat, +abs_limit: Nat, xs: Maybe<&2, List<&2, Sym>>, +s: St, i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +p: Sym) -> Act:
  match xs:
    case Some{+xs0}:
      St.build.got(Tab.atoms(St.tab(s), xs0), s, i, Node.pap{k, d, p}, as => Fl.Op.fun{Nt.Fn.value(k, List.length(&2, Sym, xs0)), as})
    case None{}:
      Made.hold(Pap.tpl.at(abs_fuel, abs_limit, St.tab(s), k, d, p), s, i, Node.pap{k, d, p})

def St.build.pap(~limits: Cfg.Limits, xs: Maybe<&2, List<&2, Sym>>, +s: St, i: Nat, +k: List<&2, Word(8n)>, +d: Bool, +p: Sym) -> Act:
  St.build.pap.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), xs, s, i, k, d, p)

def Ctx.info(cx: Ctx, k: List<&2, Word(8n)>) -> Maybe<&2, Fc.Info>:
  match cx:
    case Ctx{_, _, Infos{t, _}}:
      Nm.Trie.get(Fc.Info, k, t)

# l is a number, and so is stored as one
def Look.is_num(l: Look) -> Bool:
  match l:
    case Look.imm{v}:
      Maybe.is_some(&2, Nt.Number, Fl.Val.number(v))
    case Look.nam{_, Ent{_, _, Sort.num{_}, _}}:
      True{}
    case _:
      False{}

def Syms.are_nums(ss: List<&2, Sym>, +t: Tab) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{s, rest}:
      Bool.and(Look.is_num(Tab.look(t, s)), Syms.are_nums(rest, t))

def St.build.if(ok: Bool, act: Unit -> Act) -> Act:
  match ok:
    case True{}:
      act(Unit{})
    case False{}:
      Act.fail{}

# twice the names of t still fit in a word. A sum of constants grows with the names,
# so a Nat that fits in no word is one that the naive code has held
def Tab.is_short(t: Tab) -> Bool:
  Nt.Nat.fits(Nat.double(Tab.names(t)))

# build a value with an operation on the numbers ss
def St.build.num(ss: List<&2, Sym>, +s: St, act: Unit -> Act) -> Act:
  St.build.if(Bool.and(Syms.are_nums(ss, St.tab(s)), Tab.is_short(St.tab(s))), act)

# build the name i, whose entry is e
def St.build.at(+abs_fuel: Nat, +abs_limit: Nat, e: Ent, cx: Ctx, +s: St, +i: Nat) -> Act:
  match e:
    case Ent{Some{_}, _, _, _}:
      Act.step{St.done(s, St.tab(s))}
    # what the sort of a name says of its value must be true of what is stored
    case Ent{None{}, Node.tup{_, _, _}, Sort.num{_}, _}:
      Act.fail{}
    case Ent{None{}, Node.tup{+q, +a, +b}, _, _}:
      St.build.got(Tab.atoms(St.tab(s), [a, b]), s, i, Node.tup{q, a, b}, as => Tup.op(q, as))
    case Ent{None{}, Node.ctor{+k, Con{+p, Nil{}}}, Sort.num{Nt.Num.nat{}}, _}:
      St.build.num([p], s, u => St.build.got(Tab.atoms(St.tab(s), [p]), s, i, Node.ctor{k, [p]}, bs => Prim.op(Nt.Prim.nat_add{}, Con{Fl.Atom.imm{Fl.Val.nat{1n}}, bs})))
    case Ent{None{}, Node.part{x, fst, j}, _, _}:
      St.build.part(Tab.atoms(St.tab(s), [x]), s, i, fst, j)
    case Ent{None{}, Node.rest{x, n}, so, _}:
      Act.step{St.names(s, Tab.rest(St.tab(s), i, x, n, so))}
    case Ent{None{}, Node.tail{x, n, _}, so, _}:
      Act.step{St.names(s, Tab.rest(St.tab(s), i, x, n, so))}
    case Ent{None{}, Node.prim{+p, +a, +b}, Sort.num{_}, _}:
      St.build.num([a, b], s, u => St.build.got(Tab.atoms(St.tab(s), [a, b]), s, i, Node.prim{p, a, b}, bs => Prim.op(p, bs)))
    case Ent{None{}, Node.pick{+r, +a, +b, +x, +y}, Sort.num{_}, _}:
      St.build.num([a, b, x, y], s, u => St.build.got(Tab.atoms(St.tab(s), [a, b, x, y]), s, i, Node.pick{r, a, b, x, y}, bs => Pick.op(r, bs)))
    case Ent{None{}, Node.pick{+r, +a, +b, +x, +y}, _, _}:
      St.build.num([a, b], s, u => St.build.got(Tab.atoms(St.tab(s), [a, b, x, y]), s, i, Node.pick{r, a, b, x, y}, bs => Pick.op(r, bs)))
    case Ent{None{}, Node.ctor{+k, +as}, Sort.num{t}, _}:
      St.build.if(Sort.is_eq(Sort.num{t}, Ctor.sort(Nt.Special.of(k), as, St.tab(s))), u => St.build.got(Tab.atoms(St.tab(s), as), s, i, Node.ctor{k, as}, bs => Fl.Op.ctor{k, bs}))
    case Ent{None{}, Node.ctor{+k, +as}, _, _}:
      St.build.got(Tab.atoms(St.tab(s), as), s, i, Node.ctor{k, as}, bs => Fl.Op.ctor{k, bs})
    case Ent{None{}, Node.row{Con{a, as}}, _, _}:
      Act.step{St.names(s, Row.split(as, St.tab(s), i, a))}
    case Ent{None{}, Node.fun{+d, +f, +vs}, _, _}:
      Made.hold(Fun.tpl.at(abs_fuel, abs_limit, St.tab(s), d, f, vs), s, i, Node.fun{d, f, vs})
    case Ent{None{}, Node.pap{+k, +d, +p}, _, _}:
      St.build.pap.at(abs_fuel, abs_limit, Args.prefix(Fc.Info.args(Ctx.info(cx, k)), d, p), s, i, k, d, p)
    case Ent{None{}, Node.exp{+f, +vs}, _, _}:
      Made.hold(Exp.tpl.at(abs_fuel, abs_limit, St.tab(s), f, vs), s, i, Node.exp{f, vs})
    case _:
      Act.fail{}

def St.build(~limits: Cfg.Limits, e: Ent, cx: Ctx, +s: St, +i: Nat) -> Act:
  St.build.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), e, cx, s, i)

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
    case St{_, Con{Fr{f, vs, mk}, fs}, t, +o}:
      +e = Syms.snoc(vs, x)
      St{Run.code{f, e}, fs, t, Mode.enter(o, Bool.or(Mark.is_shared(mk), Mode.is_shared(o)), e)}
    case s0:
      s0

def Look.is_list(l: Look) -> Bool:
  match l:
    case Look.con{_, _}:
      True{}
    case Look.imm{Fl.Val.nil{}}:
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
def Fr.copies.at(+code_limit: Nat, +l: Look, +f: Cd.Code, vs: List<&2, Sym>) -> Bool:
  Bool.any(Look.is_list(l),
    u => Bool.any(Code.is_small.at(code_limit, f), u => Bool.all(Bool.not(Look.is_plain(l)), u => Hole.is_used(f, List.length(&2, Sym, vs)))))

def Fr.copies(~limits: Cfg.Limits, +l: Look, +f: Cd.Code, vs: List<&2, Sym>) -> Bool:
  Fr.copies.at(Cfg.limit(~Code.limit(limits)), l, f, vs)

def St.join.if.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, few: Bool, +s: St, x: Sym, h: Tpl, as: List<&2, Fl.Atom>) -> Act:
  match few:
    case True{}:
      St.push(abs_fuel, abs_limit, frs_room, s, St.goes(s), Frs.older.at(frs_room, St.frames(s)), End.goto{h, as})
    case False{}:
      St.tail.at(abs_fuel, abs_limit, frs_room, s, St.goes(s), [x], Fin.ret{})

def St.join.if(~limits: Cfg.Limits, few: Bool, +s: St, x: Sym, h: Tpl, as: List<&2, Fl.Atom>) -> Act:
  St.join.if.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), few, s, x, h, as)

def St.join.made.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +jump_limit: Nat, m: Made, +s: St, x: Sym, as: List<&2, Fl.Atom>) -> Act:
  match m:
    case Made.ok{h, bs}:
      +cs = List.append(&2, Fl.Atom, as, bs)
      St.join.if.at(abs_fuel, abs_limit, frs_room, Nat.is_le(List.length(&2, Fl.Atom, cs), jump_limit), s, x, h, cs)
    case Made.miss{i, _}:
      Act.step{St.task(s, i)}
    case Made.no{}:
      Act.step{St.pop(s, x)}

def St.join.made(~limits: Cfg.Limits, m: Made, +s: St, x: Sym, as: List<&2, Fl.Atom>) -> Act:
  St.join.made.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), Cfg.limit(~Jump.limit(limits)), m, s, x, as)

def St.join.got.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +jump_limit: Nat, g: Got, +s: St, x: Sym) -> Act:
  match g:
    case Got.ok{as}:
      St.join.made.at(abs_fuel, abs_limit, frs_room, jump_limit, Frs.tpl.at(abs_fuel, abs_limit, St.tab(s), Fl.Way.run{}, Frs.top.at(frs_room, St.frames(s)), St.is_slow(s)), s, x, as)
    case Got.miss{i}:
      Act.step{St.task(s, i)}
    case Got.no{}:
      Act.fail{}

def St.join.got(~limits: Cfg.Limits, g: Got, +s: St, x: Sym) -> Act:
  St.join.got.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), Cfg.limit(~Jump.limit(limits)), g, s, x)

# give the value x to the frames, in the one block that all paths share; or in
# a copy of it
def St.give.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, +jump_limit: Nat, copy: Bool, +s: St, +x: Sym) -> Act:
  match copy:
    case True{}:
      Act.step{St.pop(s, x)}
    case False{}:
      St.join.got.at(abs_fuel, abs_limit, frs_room, jump_limit, Tab.atoms(St.tab(s), [x]), s, x)

def St.give(~limits: Cfg.Limits, copy: Bool, +s: St, +x: Sym) -> Act:
  St.give.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), Cfg.limit(~Jump.limit(limits)), copy, s, x)

# the state s, where the first frame gets the value x
def St.ret(~limits: Cfg.Limits, s: St, +x: Sym) -> Act:
  match s:
    case St{_, Con{Fr{+f, +vs, +mk}, +fs}, +t, +o}:
      St.give.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), Cfg.limit(~Jump.limit(limits)), Bool.any(Bool.not(Bool.and(Mark.is_two(mk), Mode.goes(o))), u => Fr.copies.at(Cfg.limit(~Code.limit(limits)), Tab.look(t, x), f, vs)), St{Run.val{x}, Con{Fr{f, vs, mk}, fs}, t, o}, x)
    case St{_, Nil{}, +t, +o}:
      St.tail.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), St{Run.val{x}, Nil{}, t, o}, Mode.goes(o), [x], Fin.ret{})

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
  Ctor.named.if(Maybe.bind(&2, Fl.Val, Fl.Val, Syms.vals(as), vs => Fc.Val.flat(Fl.Val.pack(k, vs))), t, k, as)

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

# the name x, when a and b are the two components of x as a look took them apart (Tab.parts): x is
# a constructor or a pair whose first component is live, so the pair of a and b of the quantity Q1
# is x but when x is a pair of the quantity Q2 (Fl.Op.whole)
def Pair.whole.if(same: Bool, x: Sym) -> Maybe<&2, Sym>:
  match same:
    case True{}:
      Some{x}
    case False{}:
      None{}

def Pair.whole(l: Look, +b: Sym) -> Maybe<&2, Sym>:
  match l b:
    case Look.nam{_, Ent{_, Node.part{x, True{}, Some{j}}, _, _}} Sym.nam{k}:
      Pair.whole.if(Nat.is_eq(j, k), x)
    case _ _:
      None{}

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
    Tab.add(Tab.add(t, Ent{None{}, Node.part{Sym.nam{i}, True{}, Some{1n+m}}, Sort.data{}, None{}}), Ent{None{}, Node.part{Sym.nam{i}, False{}, Some{m}}, Sort.part(so), None{}})}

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
      Parts.live(a, Tail.named(t, x, 1n+i, as, Sort.part(so)))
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
    case Look.nam{_, Ent{_, Node.pap{_, _, _}, _, _}}:
      Parts.no{}
    case Look.nam{_, Ent{_, Node.exp{_, _}, _, _}}:
      Parts.no{}
    # a constructor, whatever the quantities of its pairs are
    case Look.nam{i, Ent{_, Node.norm{_}, so, _}}:
      Tab.parts(t, i, so)
    case Look.nam{i, Ent{_, Node.view{k, as}, so, _}}:
      Parts.live(Sym.lab(k), Tail.named(t, Sym.nam{i}, 0n, as, Sort.part(so)))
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
    case Look.nam{_, Ent{_, Node.pap{_, _, _}, _, _}}:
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

# the pair of the quotient and the remainder of the Nats x and y
def Divmod.named(t: Tab, +x: Sym, +y: Sym) -> Named:
  Named.with(Prim.named(t, Nt.Prim.nat_div{}, x, y), +q => t2 => Named.with(Prim.named(t2, Nt.Prim.nat_mod{}, x, y), r => t3 => Ctor.named(t3, Nt.Name.tuple(), [q, r])))

# what the operation d gives for the numbers x and y, which are of the kind u;
# x and x for one number
def Does.named(d: Fc.Does, t: Tab, u: Nt.Num, +x: Sym, +y: Sym) -> Named:
  match d:
    case Fc.Does.prim{p}:
      Prim.named(t, p, x, y)
    case Fc.Does.rel{r, flip, neg}:
      Rel.named(t, r, flip, neg, x, y)
    case Fc.Does.cmp{}:
      Cmp.named(t, x, y)
    case Fc.Does.zero{}:
      Rel.named(t, Nt.Rel.eq{}, False{}, False{}, x, Sym.imm{Fl.Val.u32{0}})
    case Fc.Does.max{}:
      Pick.named(t, Nt.Rel.lt{}, x, y, y, x, Sort.num{u})
    case Fc.Does.min{}:
      Pick.named(t, Nt.Rel.lt{}, x, y, x, y, Sort.num{u})
    case Fc.Does.divmod{}:
      Divmod.named(t, x, y)

def Args.named(d: Fc.Does, t: Tab, ts: List<&2, Nt.Num>, xs: List<&2, Sym>) -> Maybe<&2, Named>:
  match ts xs:
    case Con{u, _} Con{+x, Nil{}}:
      Some{Does.named(d, t, u, x, x)}
    case Con{u, _} Con{x, Con{y, Nil{}}}:
      Some{Does.named(d, t, u, x, y)}
    case _ _:
      None{}

# the state s, where the first frame gets the value that r names
def Named.ret(s: St, r: Named) -> St:
  match s r:
    case St{_, fs, _, o} Named{x, t}:
      St{Run.val{x}, fs, t, o}

def Named.act(s: St, r: Maybe<&2, Named>) -> Maybe<&2, Act>:
  match r:
    case Some{n}:
      Some{Act.step{Named.ret(s, n)}}
    case None{}:
      None{}

def Ent.num(e: Ent, t: Nt.Num) -> Ent:
  match e:
    case Ent{at, nd, _, up}:
      Ent{at, nd, Sort.num{t}, up}

def St.stay(s: St) -> St:
  match s:
    case St{r, fs, t, Mode{tk, sh, _, sl, pl, go, ev}}:
      St{r, fs, t, Mode{tk, sh, True{}, sl, pl, go, ev}}

# s: the state once the name i is a number of the kind t; s0: the call. Without a plain
# version, a test goes on with s, or with the call that stays
def St.arith.ask(plain: Bool, s: St, i: Nat, t: Nt.Num, a: Fl.Atom, s0: St) -> Maybe<&2, Act>:
  match plain:
    case True{}:
      Some{Act.guard{t, a, s}}
    case False{}:
      Some{Act.fork{Fork.num{t, a}, s, St.stay(s0)}}

# the call s of a def that is the arithmetic d on the arguments xs of the kinds
# ts; None{}: it stays a call
def St.arith.of(f: Fit, d: Fc.Does, ts: List<&2, Nt.Num>, xs: List<&2, Sym>, +s: St) -> Maybe<&2, Act>:
  match f:
    case Fit.ok{}:
      Named.act(s, Args.named(d, St.tab(s), ts, xs))
    case Fit.no{}:
      None{}
    case Fit.miss{i}:
      Some{Act.step{St.task(s, i)}}
    case Fit.ask{+i, +t, a}:
      St.arith.ask(Mode.has_plain(St.mode(s)), St.names(s, Tab.set(St.tab(s), i, Ent.num(Tab.at(St.tab(s), i), t))), i, t, a, s)

def St.arith.word(small: Bool, +ts: List<&2, Nt.Num>, d: Fc.Does, +xs: List<&2, Sym>, +s: St) -> Maybe<&2, Act>:
  match small:
    case True{}:
      St.arith.of(Args.fit(ts, xs, St.tab(s)), d, ts, xs, s)
    case False{}:
      None{}

# Calls with constant arguments (Fc.Shape.of)
# -------------------------------------------

def Sym.nat(x: Sym) -> Nat:
  match x:
    case Sym.imm{Fl.Val.nat{n}}:
      n
    case _:
      0n

# the constant Nat that is the argument i, else 0
def Syms.nat(xs: List<&2, Sym>, i: Nat) -> Nat:
  match xs i:
    case Nil{} _:
      0n
    case Con{x, _} 0n:
      Sym.nat(x)
    case Con{_, rest} 1n+j:
      Syms.nat(rest, j)

def Syms.is_true(xs: List<&2, Sym>, i: Nat) -> Bool:
  match xs i:
    case Nil{} _:
      False{}
    case Con{x, _} 0n:
      Sym.is_eq(x, Sym.imm{Fl.Val.bool(True{})})
    case Con{_, rest} 1n+j:
      Syms.is_true(rest, j)

def Sym.u32(x: Sym) -> U32:
  match x:
    case Sym.imm{Fl.Val.u32{u}}:
      u
    case _:
      0

# the constant U32 that is the argument i, else 0
def Syms.u32(xs: List<&2, Sym>, i: Nat) -> U32:
  match xs i:
    case Nil{} _:
      0
    case Con{x, _} 0n:
      Sym.u32(x)
    case Con{_, rest} 1n+j:
      Syms.u32(rest, j)

def Pars.then(ok: Bool, rest: Unit -> Maybe<&2, List<&2, Sym>>) -> Maybe<&2, List<&2, Sym>>:
  match ok:
    case True{}:
      rest(Unit{})
    case False{}:
      None{}

def Pars.con(x: Sym, rest: Maybe<&2, List<&2, Sym>>) -> Maybe<&2, List<&2, Sym>>:
  match rest:
    case Some{xs}:
      Some{Con{x, xs}}
    case None{}:
      None{}

# the arguments of xs that are numbers, if the others are the constants that ps says
def Pars.fit(ps: List<&2, Fc.Par>, xs: List<&2, Sym>) -> Maybe<&2, List<&2, Sym>>:
  match ps xs:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{Fc.Par.fix{v}, ps2} Con{x, xs2}:
      Pars.then(Sym.is_eq(x, Sym.imm{v}), u => Pars.fit(ps2, xs2))
    case Con{Fc.Par.num{_}, ps2} Con{x, xs2}:
      Pars.con(x, Pars.fit(ps2, xs2))
    case _ _:
      None{}

# the names of the operations that f stands for, one after the other
def Form.named(f: Fc.Form, t: Tab, +x: Sym, +y: Sym) -> Named:
  match f:
    case Fc.Form.two{p, +n}:
      Named.with(Prim.named(t, Nt.Prim.word_u32{n}, x, x), a => t2 => Named.with(Prim.named(t2, Nt.Prim.word_u32{n}, y, y), b => t3 =>
        Named.with(Prim.named(t3, p, a, b), +c => t4 => Prim.named(t4, Nt.Prim.u32_fit{n}, c, c))))
    case Fc.Form.one{p, +n}:
      Named.with(Prim.named(t, Nt.Prim.word_u32{n}, x, x), +a => t2 => Named.with(Prim.named(t2, p, a, a), +c => t3 => Prim.named(t3, Nt.Prim.u32_fit{n}, c, c)))
    case Fc.Form.size{n, m}:
      Named.with(Prim.named(t, Nt.Prim.word_u32{n}, x, x), +a => t2 => Prim.named(t2, Nt.Prim.u32_fit{m}, a, a))
    case Fc.Form.by{n}:
      Divmod.named(t, x, Sym.imm{Fl.Val.nat{n}})
    case Fc.Form.split{+b}:
      Named.with(Prim.named(t, Nt.Prim.word_u32{32n}, x, x), +a => t2 => Named.with(Prim.named(t2, Nt.Prim.u32_div{}, a, Sym.imm{Fl.Val.u32{b}}), +q => t3 =>
        Named.with(Prim.named(t3, Nt.Prim.u32_word{}, q, q), w => t4 => Named.with(Prim.named(t4, Nt.Prim.u32_mod{}, a, Sym.imm{Fl.Val.u32{b}}), r => t5 => Ctor.named(t5, Nt.Name.tuple(), [w, r])))))

def Form.args(f: Fc.Form, t: Tab, xs: List<&2, Sym>) -> Maybe<&2, Named>:
  match xs:
    case Con{+x, Nil{}}:
      Some{Form.named(f, t, x, x)}
    case Con{x, Con{y, Nil{}}}:
      Some{Form.named(f, t, x, y)}
    case _:
      None{}

# the call s that gives what g gives for the arguments xs, as St.arith.of
def St.form.of(f: Fit, g: Fc.Form, xs: List<&2, Sym>, +s: St) -> Maybe<&2, Act>:
  match f:
    case Fit.ok{}:
      Named.act(s, Form.args(g, St.tab(s), xs))
    case Fit.no{}:
      None{}
    case Fit.miss{i}:
      Some{Act.step{St.task(s, i)}}
    case Fit.ask{+i, +t, a}:
      St.arith.ask(Mode.has_plain(St.mode(s)), St.names(s, Tab.set(St.tab(s), i, Ent.num(Tab.at(St.tab(s), i), t))), i, t, a, s)

def St.form(ys: Maybe<&2, List<&2, Sym>>, ts: List<&2, Nt.Num>, g: Fc.Form, +s: St) -> Maybe<&2, Act>:
  match ys:
    case Some{+xs}:
      St.form.of(Args.fit(ts, xs, St.tab(s)), g, xs, s)
    case None{}:
      None{}

def St.sized(h: Maybe<&2, Fc.Shape>, xs: List<&2, Sym>, s: St) -> Maybe<&2, Act>:
  match h:
    case Some{Fc.Shape{+ps, g}}:
      St.form(Pars.fit(ps, xs), Fc.Pars.nums(ps), g, s)
    case None{}:
      None{}

# g, unless the call stays: a test found no number there
def Arith.unless(stays: Bool, g: Maybe<&2, Fc.Arith>) -> Maybe<&2, Fc.Arith>:
  match stays:
    case True{}:
      None{}
    case False{}:
      g

def St.arith(g: Maybe<&2, Fc.Arith>, xs: List<&2, Sym>, +s: St) -> Maybe<&2, Act>:
  match g xs:
    case Some{Fc.Arith{+ts, d}} +ys:
      St.arith.of(Args.fit(ts, ys, St.tab(s)), d, ts, ys, s)
    case Some{Fc.Arith.word{d}} Con{Sym.imm{Fl.Val.nat{+n}}, ys}:
      St.arith.word(Nat.is_le(n, 32n), Nums.two(Nt.Num.word{n}), d, ys, s)
    case Some{Fc.Arith.nat{}} Con{Sym.imm{Fl.Val.nat{+n}}, ys}:
      St.arith.word(Nat.is_le(n, 32n), [Nt.Num.word{n}], Fc.Does.prim{Nt.Prim.word_nat{n}}, ys, s)
    case Some{Fc.Arith.form{p}} +ys:
      St.sized(Fc.Shape.of(p, Syms.nat(ys, 0n), Syms.nat(ys, 1n), Syms.is_true(ys, 3n), Syms.u32(ys, 2n)), ys, s)
    case _ _:
      None{}

# Loops
# -----
#
# A def that calls itself with numbers has a block of its own code that knows them, and that
# each round goes to. The first block of the def only tests its arguments (Loop.first), so a
# loop tests them once.

# the arguments ss, dead or not (ds), as the list that a call gives
def Args.zip(ds: List<&2, Bool>, ss: List<&2, Sym>) -> Sym:
  match ds ss:
    case Con{d, ds2} Con{x, ss2}:
      Sym.con{Sym.quan(d), Sym.con{x, Args.zip(ds2, ss2)}}
    case _ _:
      Sym.nil()

def Tab.args(n: Nat) -> Tab:
  Tab.news(n, Tab{Tr.Tree.none{}, 0n, 0n}, Sort.any{}, None{})

def Kind.sort(k: Maybe<&2, Nt.Num>) -> Sort:
  match k:
    case Some{t}:
      Sort.num{t}
    case None{}:
      Sort.any{}

def Sort.is_num(so: Sort, u: Nt.Num) -> Bool:
  match so:
    case Sort.num{t}:
      Nt.Num.is_eq(t, u)
    case _:
      False{}

# whether the values xs are of the kinds ks
def Syms.are(ks: Kinds(), xs: List<&2, Sym>, +t: Tab) -> Bool:
  match ks xs:
    case Nil{} Nil{}:
      True{}
    case Con{None{}, ks2} Con{_, rest}:
      Syms.are(ks2, rest, t)
    case Con{Some{u}, +ks2} Con{x, +rest}:
      Bool.all(Sort.is_num(Look.sort(Tab.look(t, x)), u), z => Syms.are(ks2, rest, t))
    case _ _:
      False{}

# t, and names for the next values, which are of the kinds ks
def Tab.kinds(ks: Kinds(), t: Tab) -> Tab:
  match ks:
    case Nil{}:
      t
    case Con{k, rest}:
      Tab.kinds(rest, Tab.new(t, Node.any{}, Kind.sort(k), None{}))

# the def k on the values of the table t. ds: whether each one is dead
def Loop.body(k: List<&2, Word(8n)>, +ds: List<&2, Bool>, t: Tab, sl: Bool) -> Tpl:
  Tpl{Fl.Way.run{}, Body.args{k, Args.zip(ds, Sym.nams(List.length(&2, Bool, ds), 0n))}, t, sl}

# the block that knows that the values are of the kinds ks
def Loop.tpl(k: List<&2, Word(8n)>, ds: List<&2, Bool>, ks: Kinds()) -> Tpl:
  Loop.body(k, ds, Tab.kinds(ks, Tab{Tr.Tree.none{}, 0n, 0n}), False{})

# its plain version, which is one for all kinds
def Loop.plain(k: List<&2, Word(8n)>, +ds: List<&2, Bool>) -> Tpl:
  Loop.body(k, ds, Tab.args(List.length(&2, Bool, ds)), True{})

def Loop.if(ok: Bool, h: Unit -> Tpl) -> Maybe<&2, Tpl>:
  match ok:
    case True{}:
      Some{h(Unit{})}
    case False{}:
      None{}

# the block for calls of the def k by another def, when k gets copies (Fc.Copy.kinds)
def Loop.copy(ks: Maybe<&2, Kinds()>, own: Bool, k: List<&2, Word(8n)>, ds: List<&2, Bool>, xs: List<&2, Sym>, t: Tab) -> Maybe<&2, Tpl>:
  match ks:
    case Some{+js}:
      Loop.if(Bool.all(Bool.not(own), u => Syms.are(js, xs, t)), u => Loop.tpl(k, ds, js))
    case None{}:
      None{}

# the block where a call of the def k with the arguments xs goes, when it is a round of a loop
def Loop.or(a: Maybe<&2, Tpl>, b: Unit -> Maybe<&2, Tpl>) -> Maybe<&2, Tpl>:
  match a:
    case Some{t}:
      Some{t}
    case None{}:
      b(Unit{})

def Loop.round(l: Loop, +own: Bool, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Sym>, +t: Tab) -> Maybe<&2, Tpl>:
  match l:
    case Loop.at{+ks}:
      Loop.or(Loop.if(Bool.all(own, u => Syms.are(ks, xs, t)), u => Loop.tpl(k, ds, ks)), u => Loop.copy(Fc.Copy.kinds(k), own, k, ds, xs, t))
    case _:
      Loop.copy(Fc.Copy.kinds(k), own, k, ds, xs, t)

def Ctx.loop(cx: Ctx, +k: List<&2, Word(8n)>, ds: List<&2, Bool>, xs: List<&2, Sym>, t: Tab) -> Maybe<&2, Tpl>:
  match cx:
    case Ctx{_, d, Infos{_, l}}:
      Loop.round(l, Sd.Name.is_eq(Cd.Def.name(d), k), k, ds, xs, t)

# end the state s with a call of the def k with the arguments xs. h: the block of the loop
def St.self.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, h: Maybe<&2, Tpl>, +s: St, xs: List<&2, Sym>, k: List<&2, Word(8n)>) -> Act:
  match h:
    case Some{t}:
      St.tail.at(abs_fuel, abs_limit, frs_room, s, St.goes(s), xs, Fin.goto{t})
    case None{}:
      St.tail.at(abs_fuel, abs_limit, frs_room, s, St.goes(s), xs, Fin.call{k})

def St.self(~limits: Cfg.Limits, h: Maybe<&2, Tpl>, +s: St, xs: List<&2, Sym>, k: List<&2, Word(8n)>) -> Act:
  St.self.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), h, s, xs, k)

# Calls
# -----

# go on with the code c of a function, and the environment e
def St.enter.at(+code_limit: Nat, s: St, +c: Cd.Code, +e: List<&2, Sym>) -> St:
  match s:
    case St{_, fs, t, +o}:
      St{Run.code{c, e}, fs, t, Mode.enter(o, Bool.or(Mode.is_shared(o), Bool.not(Code.is_small.at(code_limit, c))), e)}

def St.enter(~limits: Cfg.Limits, s: St, +c: Cd.Code, +e: List<&2, Sym>) -> St:
  St.enter.at(Cfg.limit(~Code.limit(limits)), s, c, e)

# how the arguments of a call fit those that the def takes at once
type Take is Data:
  # they are all of them
  Take.all{xs: List<&2, Sym>}
  # they are the first ones: the list p of m arguments, then x, which is dead (d)
  # or not
  Take.some{m: Nat, p: Sym, d: Bool, x: Sym}
  # there are no more
  Take.end{}
  Take.no{}

def Take.con(+d: Bool, +x: Sym, r: Take) -> Take:
  match r:
    case Take.all{xs}:
      Take.all{Con{x, xs}}
    case Take.some{m, p, e, y}:
      Take.some{1n+m, Sym.con{Sym.quan(d), Sym.con{x, p}}, e, y}
    case Take.end{}:
      Take.some{0n, Sym.nil(), d, x}
    case Take.no{}:
      Take.no{}

def Take.if(ok: Bool, d: Bool, x: Sym, rest: Unit -> Take) -> Take:
  match ok:
    case True{}:
      Take.con(d, x, rest(Unit{}))
    case False{}:
      Take.no{}

# ds: the arguments that the def takes; p: the list of the arguments
def Args.take(ds: List<&2, Bool>, p: Sym) -> Take:
  match ds p:
    case Nil{} Sym.imm{Fl.Val.nil{}}:
      Take.all{Nil{}}
    case Con{+d, rest} Sym.con{Sym.imm{Fl.Val.lab{q}}, Sym.con{x, p2}}:
      Take.if(Sd.Name.is_eq(q, Cd.Name.quan(d)), d, x, u => Args.take(rest, p2))
    case Con{_, _} Sym.imm{Fl.Val.nil{}}:
      Take.end{}
    case _ _:
      Take.no{}

# the list p of arguments, then x, which is dead (d) or not
def Args.snoc(p: Sym, d: Bool, x: Sym) -> Sym:
  match p:
    case Sym.con{a, rest}:
      Sym.con{a, Args.snoc(rest, d, x)}
    case _:
      Sym.con{Sym.quan(d), Sym.con{x, Sym.nil()}}

def Fun.code(d: Cd.Def) -> Maybe<&2, Cd.Code>:
  match d:
    case Cd.Def.fun{_, _, c}:
      Some{c}
    case Cd.Def.run{_, _}:
      None{}

def Ctx.code.if(own: Bool, d: Cd.Def, i: Maybe<&2, Fc.Info>) -> Maybe<&2, Cd.Code>:
  match own i:
    case True{} _:
      Fun.code(d)
    case False{} Some{Fc.Info{_, _, Some{Fc.Body{_, e}}, _, _}}:
      Fun.code(e)
    case False{} _:
      None{}

# the code of the function k, when it is at hand
def Ctx.code(cx: Ctx, i: Maybe<&2, Fc.Info>, k: List<&2, Word(8n)>) -> Maybe<&2, Cd.Code>:
  match cx:
    case Ctx{_, +d, _}:
      Ctx.code.if(Sd.Name.is_eq(Cd.Def.name(d), k), d, i)

# go on with the code c of the def, whatever the oracle says: nothing else can do
# the call
def St.inline.at(+code_limit: Nat, c: Maybe<&2, Cd.Code>, s: St, p: Sym) -> Act:
  match c:
    case Some{c0}:
      Act.step{St.enter.at(code_limit, s, c0, [p])}
    case None{}:
      Act.fail{}

def St.inline(~limits: Cfg.Limits, c: Maybe<&2, Cd.Code>, s: St, p: Sym) -> Act:
  St.inline.at(Cfg.limit(~Code.limit(limits)), c, s, p)

def Closed.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, Cfg.Calls{_, _, _, _, n, _}, _, _, _, _, _}:
      n

# s has no name, and each Nat in it is small enough to unfold a recursive call
def Sym.is_closed.at(+closed_limit: Nat, s: Sym) -> Bool:
  match s:
    case Sym.imm{Fl.Val.nat{n}}:
      Nat.is_le(n, closed_limit)
    case Sym.imm{Fl.Val.u32{_}}:
      False{}
    case Sym.imm{_}:
      True{}
    case Sym.con{a, b}:
      Bool.and(Sym.is_closed.at(closed_limit, a), Sym.is_closed.at(closed_limit, b))
    case Sym.nam{_}:
      False{}

def Sym.is_closed(~limits: Cfg.Limits, s: Sym) -> Bool:
  Sym.is_closed.at(Cfg.limit(~Closed.limit(limits)), s)

# put a small def in place of its call s with the list p of arguments
def St.small.at(+closed_limit: Nat, +code_limit: Nat, b: Maybe<&2, Fc.Body>, stays: Bool, k: List<&2, Word(8n)>, +p: Sym, +s: St) -> Maybe<&2, Act>:
  match b stays:
    case Some{Fc.Body{z, Cd.Def.fun{_, _, c}}} False{}:
      Some{Act.ask{z, k, St.enter.at(code_limit, s, c, [p]), St.stay(s)}}
    case Some{Fc.Body.rec{z, Cd.Def.fun{_, _, c}}} False{}:
      Act.if(Sym.is_closed.at(closed_limit, p), u => Act.ask{z, k, St.enter.at(code_limit, s, c, [p]), St.stay(s)})
    case _ _:
      None{}

def St.small(~limits: Cfg.Limits, b: Maybe<&2, Fc.Body>, stays: Bool, k: List<&2, Word(8n)>, +p: Sym, +s: St) -> Maybe<&2, Act>:
  St.small.at(Cfg.limit(~Closed.limit(limits)), Cfg.limit(~Code.limit(limits)), b, stays, k, p, s)

# call the function that the def k is on the list p of arguments, with x
def St.part.call(s: St, k: List<&2, Word(8n)>, +d: Bool, p: Sym, x: Sym) -> St:
  match s:
    case St{_, fs, +t, o}:
      St.stay(St{Run.app{d, Tab.next(t), x}, fs, Tab.add(t, Ent{None{}, Node.pap{k, d, p}, Sort.any{}, None{}}), o})

# Large bodies
# ------------
#
# A body is in the book of what is known (Fc.Body) when it has at most Cfg.limit(~Fc.Body.limit(limits))
# instructions. A short one goes in place of its call wherever the oracle lets it. A
# longer one does so only in a call that knows a number among its arguments: there its
# arithmetic meets the arithmetic around it, and elsewhere it is only copied.

def Body.short(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, Cfg.Calls{_, _, _, _, _, n}, _, _, _, _, _}:
      n

def Ent.is_num(e: Ent) -> Bool:
  match e:
    case Ent{_, _, Sort.num{_}, _}:
      True{}
    case Ent{_, Node.pick{_, _, _, _, _}, _, _}:
      True{}
    case _:
      False{}

# whether x is a number, or one of two values by a comparison of numbers
def Sym.is_num(x: Sym, t: Tab) -> Bool:
  match x:
    case Sym.nam{i}:
      Ent.is_num(Tab.at(t, i))
    case Sym.imm{Fl.Val.nat{_}}:
      True{}
    case Sym.imm{Fl.Val.u32{_}}:
      True{}
    case Sym.imm{Fl.Val.word{_, _}}:
      True{}
    case _:
      False{}

# whether one of the live arguments xs is a number; ds: which ones are dead
def Syms.have_num(ds: List<&2, Bool>, xs: List<&2, Sym>, +t: Tab) -> Bool:
  match ds xs:
    case Con{False{}, es} Con{x, ys}:
      Bool.or(Sym.is_num(x, t), Syms.have_num(es, ys, t))
    case Con{True{}, es} Con{_, ys}:
      Syms.have_num(es, ys, t)
    case _ _:
      False{}

def Body.when(ok: Bool, b: Fc.Body) -> Maybe<&2, Fc.Body>:
  match ok:
    case True{}:
      Some{b}
    case False{}:
      None{}

# whether the calls of the def k are calls of a loop. An instruction is none, and the walks of
# Base down an array have a body
def Info.is_loop(i: Maybe<&2, Fc.Info>) -> Bool:
  match i:
    case Some{Fc.Info{_, _, None{}, None{}, c}}:
      c
    case Some{Fc.Info{_, _, Some{Fc.Body.rec{_, _}}, None{}, c}}:
      c
    case _:
      False{}

# whether the code c of a chain names a loop
def Code.runs(c: Cd.Code, +cx: Ctx) -> Bool:
  match c:
    case Cd.Code.call{k, _}:
      Info.is_loop(Ctx.info(cx, k))
    case Cd.Code.jump{k}:
      Info.is_loop(Ctx.info(cx, k))
    case Cd.Code.pap{k, _, _, d}:
      Info.is_loop(Ctx.info(cx, k)) || Code.runs(d, cx)
    case Cd.Code.push{f, _, d}:
      Code.runs(f, cx) || Code.runs(d, cx)
    case Cd.Code.clo{_, f, _, d}:
      Code.runs(f, cx) || Code.runs(d, cx)
    case Cd.Code.exp{f, _, d}:
      Code.runs(f, cx) || Code.runs(d, cx)
    case Cd.Code.tup{_, _, _, d}:
      Code.runs(d, cx)
    case Cd.Code.con{_, _, d}:
      Code.runs(d, cx)
    case Cd.Code.open{_, d}:
      Code.runs(d, cx)
    case Cd.Code.split{_, _, d}:
      Code.runs(d, cx)
    case Cd.Code.unpair{_, d}:
      Code.runs(d, cx)
    case Cd.Code.data{_, d}:
      Code.runs(d, cx)
    case Cd.Code.mat{_, _, h, m}:
      Code.runs(h, cx) || Code.runs(m, cx)
    case Cd.Code.case{_, _, _, h, m}:
      Code.runs(h, cx) || Code.runs(m, cx)
    case Cd.Code.rfl{_, d}:
      Code.runs(d, cx)
    case Cd.Code.cut{_, d}:
      Code.runs(d, cx)
    case Cd.Code.more{_, h, m}:
      Code.runs(h, cx) || Code.runs(m, cx)
    case _:
      False{}

# whether the def d is a chain (Fc.Info) that names a loop
def Ctx.runs(cx: Ctx, chain: Bool, d: Cd.Def) -> Bool:
  match chain d:
    case True{} Cd.Def.fun{_, _, c}:
      Code.runs(c, cx)
    case True{} Cd.Def.run{_, c}:
      Code.runs(c, cx)
    case False{} _:
      False{}

# b, unless it is a chain with a loop (runs), or is long and the call knows no number (num)
def Body.fit.at(+body_short: Nat, +face_body_limit: Nat, b: Maybe<&2, Fc.Body>, runs: Cd.Def -> Bool, num: Unit -> Bool) -> Maybe<&2, Fc.Body>:
  match b:
    case Some{Fc.Body{+z, +d}}:
      Body.when(Bool.all(Bool.or(Nat.is_le(z, body_short), Bool.all(Nat.is_le(z, face_body_limit), u => num(u))), u => Bool.not(runs(d))), Fc.Body{z, d})
    case b0:
      b0

def Body.fit(~limits: Cfg.Limits, b: Maybe<&2, Fc.Body>, runs: Cd.Def -> Bool, num: Unit -> Bool) -> Maybe<&2, Fc.Body>:
  Body.fit.at(Cfg.limit(~Body.short(limits)), Cfg.limit(~Fc.Body.limit(limits)), b, runs, num)

# what can go in place of a call: not the code of a def that is an instruction, because its
# call looks for numbers and this code does not
def Body.slow.at(+body_short: Nat, +face_body_limit: Nat, a: Maybe<&2, Fc.Arith>, b: Maybe<&2, Fc.Body>, runs: Cd.Def -> Bool, num: Unit -> Bool) -> Maybe<&2, Fc.Body>:
  match a:
    case Some{_}:
      None{}
    case None{}:
      Body.fit.at(body_short, face_body_limit, b, runs, num)

def Body.slow(~limits: Cfg.Limits, a: Maybe<&2, Fc.Arith>, b: Maybe<&2, Fc.Body>, runs: Cd.Def -> Bool, num: Unit -> Bool) -> Maybe<&2, Fc.Body>:
  Body.slow.at(Cfg.limit(~Body.short(limits)), Cfg.limit(~Fc.Body.limit(limits)), a, b, runs, num)

# the call s of the def k with the list p of arguments, which are not all: p2 has
# those before the last one, x. few: the def looks into none of them
def St.args.some.at(+body_short: Nat, +closed_limit: Nat, +code_limit: Nat, +face_body_limit: Nat, runs: Cd.Def -> Bool, few: Bool, e: Bool, b: Maybe<&2, Fc.Body>, +s: St, +k: List<&2, Word(8n)>, p: Sym, d: Bool, p2: Sym, x: Sym) -> Act:
  match few:
    case True{}:
      Act.step{Named.ret(s, Tab.node(St.tab(s), Node.pap{k, e, p}, Sort.any{}))}
    case False{}:
      Act.or(St.small.at(closed_limit, code_limit, Body.fit.at(body_short, face_body_limit, b, runs, u => False{}), Mode.stays(St.mode(s)), k, p, s), u => Act.step{St.part.call(s, k, d, p2, x)})

def St.args.some(~limits: Cfg.Limits, runs: Cd.Def -> Bool, few: Bool, e: Bool, b: Maybe<&2, Fc.Body>, +s: St, +k: List<&2, Word(8n)>, p: Sym, d: Bool, p2: Sym, x: Sym) -> Act:
  St.args.some.at(Cfg.limit(~Body.short(limits)), Cfg.limit(~Closed.limit(limits)), Cfg.limit(~Code.limit(limits)), Cfg.limit(~Fc.Body.limit(limits)), runs, few, e, b, s, k, p, d, p2, x)

def St.args.of(~limits: Cfg.Limits, f: Take, i: Maybe<&2, Fc.Info>, +cx: Ctx, +s: St, +k: List<&2, Word(8n)>, +p: Sym) -> Act:
  match f i:
    case Take.all{+xs} Some{Fc.Info{+ds, _, b, +a, c}}:
      Act.or(St.arith(Arith.unless(Mode.stays(St.mode(s)), a), xs, s), u => Act.or(St.small.at(Cfg.limit(~Closed.limit(limits)), Cfg.limit(~Code.limit(limits)), Body.slow.at(Cfg.limit(~Body.short(limits)), Cfg.limit(~Fc.Body.limit(limits)), a, b, d => Ctx.runs(cx, c, d), u => Syms.have_num(ds, xs, St.tab(s))), Mode.stays(St.mode(s)), k, p, s), u => St.self.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), Ctx.loop(cx, k, ds, xs, St.tab(s)), s, xs, k)))
    case Take.some{+m, p2, d, x} Some{Fc.Info{ds, n, b, _, c}}:
      St.args.some.at(Cfg.limit(~Body.short(limits)), Cfg.limit(~Closed.limit(limits)), Cfg.limit(~Code.limit(limits)), Cfg.limit(~Fc.Body.limit(limits)), d => Ctx.runs(cx, c, d), Nat.is_lt(m, n), Maybe.default(&2, Bool, List.get(&2, Bool, ds, 1n+m), False{}), b, s, k, p, d, p2, x)
    case _ i0:
      St.inline.at(Cfg.limit(~Code.limit(limits)), Ctx.code(cx, i0, k), s, p)

# the state s, which calls the def k with the list p of arguments
def St.args(~limits: Cfg.Limits, +cx: Ctx, +s: St, +k: List<&2, Word(8n)>, +p: Sym) -> Act:
  +i = Ctx.info(cx, k)
  St.args.of(~limits, Args.take(Fc.Info.args(i), p), i, cx, s, k, p)

# go on with the state s when ok; else the program is stuck
def Act.when(ok: Bool, next: Unit -> Act) -> Act:
  match ok:
    case True{}:
      next(Unit{})
    case False{}:
      Act.stuck()

# call the def k with the list p of arguments
def St.args.as(~limits: Cfg.Limits, cx: Ctx, s: St, +k: List<&2, Word(8n)>, +p: Sym) -> Act:
  St.args(~limits, cx, St.as(s, Run.args{k, p}), k, p)

# call the def k, which has the value f, with its first argument x
def St.call.glo(~limits: Cfg.Limits, ds: List<&2, Bool>, cx: Ctx, +s: St, +d: Bool, f: Sym, k: List<&2, Word(8n)>, x: Sym) -> Act:
  match ds:
    case Con{e, _}:
      Act.when(Nt.Bool.is_eq(d, e), u => St.args.as(~limits, cx, s, k, Sym.con{Sym.quan(d), Sym.con{x, Sym.nil()}}))
    case Nil{}:
      St.tail.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), s, St.goes(s), [f, x], Fin.app{d})

def St.call.pap(~limits: Cfg.Limits, stays: Bool, cx: Ctx, +s: St, +d: Bool, f: Sym, x: Sym, k: List<&2, Word(8n)>, e: Bool, p: Sym) -> Act:
  match stays:
    case True{}:
      St.tail.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), s, St.goes(s), [f, x], Fin.app{d})
    case False{}:
      Act.when(Nt.Bool.is_eq(d, e), u => St.args.as(~limits, cx, s, k, Args.snoc(p, d, x)))

def Mode.calls(o: Mode) -> Bool:
  match o:
    case Mode{_, _, no, _, _, _, _}:
      no

def St.call.of(~limits: Cfg.Limits, l: Look, +cx: Ctx, +s: St, +d: Bool, +f: Sym, x: Sym) -> Act:
  match l:
    case Look.imm{Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, +k, 0n}, Fl.Val.nil{}}}:
      St.call.glo(~limits, Fc.Info.args(Ctx.info(cx, k)), cx, s, d, f, k, x)
    case Look.imm{Fl.Val.fun{_, _}}:
      St.tail.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), s, St.goes(s), [f, x], Fin.app{d})
    case Look.nam{_, Ent{_, Node.fun{e, c, vs}, _, _}}:
      Act.when(Nt.Bool.is_eq(d, e), u => Act.step{St.enter.at(Cfg.limit(~Code.limit(limits)), s, c, Syms.snoc(vs, x))})
    case Look.nam{_, Ent{_, Node.pap{k, e, p}, _, _}}:
      St.call.pap(~limits, Mode.calls(St.mode(s)), cx, s, d, f, x, k, e, p)
    # a closure of which nothing else is known
    case Look.nam{_, Ent{_, _, Sort.free{}, _}}:
      St.tail.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), s, St.goes(s), [f, x], Fin.app{d})
    case Look.nam{_, Ent{_, Node.any{}, Sort.any{}, _}}:
      St.tail.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), s, St.goes(s), [f, x], Fin.app{d})
    case Look.nam{i, Ent{_, Node.part{_, _, _}, Sort.any{}, _}}:
      Act.step{St.task(s, i)}
    case Look.nam{_, Ent{_, Node.rest{_, _}, _, _}}:
      Act.fail{}
    case Look.nam{_, Ent{_, Node.pick{_, _, _, _, _}, Sort.any{}, _}}:
      Act.fail{}
    case _:
      Act.stuck()

# the state s, which calls f with x; d: x is dead
def St.call(~limits: Cfg.Limits, cx: Ctx, +s: St, d: Bool, +f: Sym, x: Sym) -> Act:
  St.call.of(~limits, Tab.look(St.tab(s), f), cx, s, d, f, x)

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

# the frame that gives the rest p of a list of arguments, when there is one
def Rest.frames(p: Sym, t: Bool, fs: List<&2, Fr>) -> List<&2, Fr>:
  match p:
    case Sym.con{a, b}:
      Con{Fr{Cd.Code.apply{t, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}}, [Sym.con{a, b}], Mark.one{}}, fs}
    case _:
      fs

# call f with x, for the frames of s, the first one of which gives the arguments
# p to what comes back
def St.app(s: St, p: Sym, t: Bool, d: Bool, f: Sym, x: Sym) -> St:
  match s:
    case St{_, fs, n, o}:
      St{Run.app{d, f, x}, Rest.frames(p, t, fs), n, Mode.framed(o)}

# the same, when x is unevaluated and runs first
def St.app.eval(s: St, p: Sym, f: Sym, x: Sym) -> St:
  match s:
    case St{_, fs, n, o}:
      St{Run.code{Cd.Code.eval{Cd.Atom.loc{0n}}, [x]}, Con{Fr{Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}}, [f], Mark.one{}}, Rest.frames(p, True{}, fs)}, n, Mode.framed(o)}

def St.apply.live(~limits: Cfg.Limits, t: Bool, cx: Ctx, s: St, +f: Sym, +x: Sym, rest: Sym) -> Act:
  match t:
    case False{}:
      St.call(~limits, cx, St.app(s, rest, False{}, False{}, f, x), False{}, f, x)
    case True{}:
      Act.step{St.app.eval(s, rest, f, x)}

# call f with the first argument of a list
def St.apply.first(~limits: Cfg.Limits, a: First, cx: Ctx, s: St, t: Bool, +f: Sym) -> Act:
  match a:
    case First.of{True{}, +x, rest}:
      St.call(~limits, cx, St.app(s, rest, t, True{}, f, x), True{}, f, x)
    case First.of{False{}, x, rest}:
      St.apply.live(~limits, t, cx, s, f, x, rest)
    case First.none{}:
      Act.fail{}

# call f with the list p of its arguments, for the frames of s
def St.apply(~limits: Cfg.Limits, cx: Ctx, s: St, t: Bool, +f: Sym, p: Sym) -> Act:
  match p:
    case Sym.imm{Fl.Val.nil{}}:
      St.ret(~limits, s, f)
    case p0:
      St.apply.first(~limits, Args.first(p0), cx, s, t, f)

def St.jump.of.at(+abs_fuel: Nat, +abs_limit: Nat, +code_limit: Nat, +frs_room: Nat, b: Maybe<&2, Fc.Body>, stays: Bool, +s: St, +k: List<&2, Word(8n)>) -> Act:
  match b stays:
    case Some{Fc.Body.val{v}} _:
      Act.step{St.as(St.moved(s), Run.val{Sym.imm{v}})}
    case Some{Fc.Body{z, Cd.Def.run{_, c}}} False{}:
      Act.ask{z, k, St.enter.at(code_limit, St.moved(s), c, [Sym.nil()]), St.stay(s)}
    case _ _:
      St.tail.at(abs_fuel, abs_limit, frs_room, s, True{}, Nil{}, Fin.call{k})

def St.jump.of(~limits: Cfg.Limits, b: Maybe<&2, Fc.Body>, stays: Bool, +s: St, +k: List<&2, Word(8n)>) -> Act:
  St.jump.of.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Code.limit(limits)), Cfg.limit(~Frs.room(limits)), b, stays, s, k)

def Info.body(i: Maybe<&2, Fc.Info>) -> Maybe<&2, Fc.Body>:
  match i:
    case Some{Fc.Info{_, _, b, _, _}}:
      b
    case None{}:
      None{}

# whether k has a body and is a chain
def Info.chain(i: Maybe<&2, Fc.Info>) -> Bool:
  match i:
    case Some{Fc.Info{_, _, _, _, c}}:
      c
    case None{}:
      False{}

# the state s, whose code goes on with the def k, which is no function
def St.jump(~limits: Cfg.Limits, +cx: Ctx, +s: St, +k: List<&2, Word(8n)>) -> Act:
  +i = Ctx.info(cx, k)
  St.jump.of.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Code.limit(limits)), Cfg.limit(~Frs.room(limits)), Body.fit.at(Cfg.limit(~Body.short(limits)), Cfg.limit(~Fc.Body.limit(limits)), Info.body(i), d => Ctx.runs(cx, Info.chain(i), d), u => False{}), Mode.stays(St.mode(s)), s, k)

# the list of the values ss
def Syms.list(ss: List<&2, Sym>) -> Sym:
  match ss:
    case Nil{}:
      Sym.nil()
    case Con{s, rest}:
      Sym.con{s, Syms.list(rest)}

# Tests
# -----

# do act, which needs the value of the name i, whose entry is e, in its code
def St.use.at(+code_limit: Nat, e: Ent, +s: St, i: Nat, act: Fl.Atom -> Act) -> Act:
  match e:
    case Ent{Some{a}, _, _, _}:
      St.emit.at(code_limit, s, u => act(a))
    case Ent{None{}, _, _, _}:
      Act.step{St.task(s, i)}

def St.use(~limits: Cfg.Limits, e: Ent, +s: St, i: Nat, act: Fl.Atom -> Act) -> Act:
  St.use.at(Cfg.limit(~Code.limit(limits)), e, s, i, act)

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
  +so = Sort.part(Ent.sort(e))
  Tab.set(Tab.add(Tab.news(r, t, so, Some{j}), Ent{Some{a}, Node.ctor{k, as}, so, None{}}), i, Ent.with(e, Node.view{k, as}))

# s, where the value i, whose normal form is at a, is a constructor k with r
# fields, which come next in the environment
def St.hit(+s: St, h: Cd.Code, +e2: List<&2, Sym>, a: Fl.Atom, i: Nat, e: Ent, k: List<&2, Word(8n)>, +r: Nat) -> St:
  +t = St.tab(s)
  +as = Sym.nams(r, Tab.names(t))
  St.go(s, h, Syms.append(e2, as), Tab.hit.of(r, t, a, i, k, e, as))

# whether k takes the constructor j with the fields as: h or m
def St.case.if(same: Bool, full: Bool, s: St, h: Cd.Code, m: Cd.Code, +e: List<&2, Sym>, as: List<&2, Sym>, +t: Tab) -> Act:
  match same full:
    case True{} True{}:
      Act.step{St.go(s, h, Syms.append(e, as), t)}
    case True{} False{}:
      Act.stuck()
    case False{} _:
      Act.step{St.go(s, m, e, t)}

def St.case.known(s: St, j: List<&2, Word(8n)>, +as: List<&2, Sym>, k: List<&2, Word(8n)>, r: Nat, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>, t: Tab) -> Act:
  St.case.if(Sd.Name.is_eq(j, k), Nat.is_eq(List.length(&2, Sym, as), r), s, h, m, e, as, t)

def St.case.view(v: Maybe<&2, Fl.View>, s: St, k: List<&2, Word(8n)>, r: Nat, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>, t: Tab) -> Act:
  match v:
    case Some{Fl.View{j, vs}}:
      St.case.known(s, j, Val.syms(vs), k, r, h, m, e, t)
    case None{}:
      Act.stuck()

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

# go on with s2 once the name i, whose entry is e, is built
def St.once(e: Ent, s: St, i: Nat, s2: St) -> Act:
  match e:
    case Ent{Some{_}, _, _, _}:
      Act.step{s2}
    case Ent{None{}, _, _, _}:
      Act.step{St.task(s, i)}

# look into the number i, whose entry is e; m: the code of the miss
def St.case.num.at(+code_limit: Nat, u: Nt.Num, +s: St, +i: Nat, +e: Ent, +t: Tab, +m: Cd.Code) -> Act:
  match u:
    case Nt.Num.nat{}:
      St.use.at(code_limit, e, s, i, a => Act.test(Fork.test{Nt.Rel.eq{}, a, Fl.Atom.imm{Fl.Val.nat{0n}}},
        St.names(s, Tab.set(t, i, Ent.known(e, Fl.Val.nat{0n}))), St.names(s, Tab.field(t, i, e, Nt.Name.succ(), Nt.Prim.nat_pred{})), m))
    case Nt.Num.u32{}:
      St.once(e, s, i, St.names(s, Tab.field(t, i, e, Nt.Name.u32(), Nt.Prim.u32_word{})))
    case Nt.Num.word{0n}:
      Act.step{St.names(s, Tab.set(t, i, Ent.known(e, Fl.Val.word{0n, WNil{}})))}
    case Nt.Num.word{1n+n}:
      St.once(e, s, i, St.names(s, Tab.bits(t, i, e, n)))

def St.case.num(~limits: Cfg.Limits, u: Nt.Num, +s: St, +i: Nat, +e: Ent, +t: Tab, +m: Cd.Code) -> Act:
  St.case.num.at(Cfg.limit(~Code.limit(limits)), u, s, i, e, t, m)

# e, whose value is Data, and that of the symbol l
def Ent.as(e: Ent, l: Look) -> Ent:
  match l:
    case Look.imm{v}:
      Ent.known(e, v)
    case Look.nam{_, Ent{at, nd, _, _}}:
      Ent{at, nd, Sort.data{}, None{}}
    case _:
      e

# look into the value i, whose entry is e: it is x or y
def St.case.pick.got(g: Got, r: Nt.Rel, x: Sym, y: Sym, +s: St, +i: Nat, +e: Ent, m: Cd.Code) -> Act:
  match g:
    case Got.ok{Con{a, Con{b, _}}}:
      +t = St.tab(s)
      Act.test(Fork.test{r, a, b}, St.names(s, Tab.set(t, i, Ent.as(e, Tab.look(t, x)))), St.names(s, Tab.set(t, i, Ent.as(e, Tab.look(t, y)))), m)
    case Got.miss{j}:
      Act.step{St.task(s, j)}
    case _:
      Act.fail{}

# bind the value i, whose entry is x, as a constructor
def St.norm.at(+code_limit: Nat, +x: Ent, +s: St, +i: Nat) -> Act:
  +t = St.tab(s)
  St.use.at(code_limit, x, s, i, a => Act.bind{Bind.norm{a}, St.names(s, Tab.bind(Tab.set(t, i, Ent.with(x, Node.norm{Fl.Atom.loc{Tab.vals(t)}}))))})

def St.norm(~limits: Cfg.Limits, +x: Ent, +s: St, +i: Nat) -> Act:
  St.norm.at(Cfg.limit(~Code.limit(limits)), x, s, i)

# the fields of a constructor that a case has taken apart
def Ent.fields(e: Ent) -> List<&2, Sym>:
  match e:
    case Ent{_, Node.view{_, as}, _, _}:
      as
    case _:
      Nil{}

# whether the value i is one of ss, or a field of one of them; n: how many symbols to
# look at
def Tab.holds(n: Nat, +t: Tab, ss: List<&2, Sym>, +i: Nat) -> Bool:
  match n ss:
    case 1n+(+p) Con{Sym.nam{+j}, +rest}:
      Bool.any(Nat.is_eq(i, j), u => Tab.holds(p, t, Syms.append(rest, Ent.fields(Tab.at(t, j))), i))
    case 1n+(+p) Con{Sym.con{+a, +b}, +rest}:
      Tab.holds(p, t, Con{a, Con{b, rest}}, i)
    case 1n+(+p) Con{Sym.imm{_}, +rest}:
      Tab.holds(p, t, rest, i)
    case _ _:
      False{}

def Hold.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, Cfg.Search{n, _, _, _, _, _}, _, _, _, _}:
      n

# whether the block has a plain version, and the naive code at hand started with the
# value i: then a number that i is has no more units than the naive code has held
def St.holds.at(+hold_limit: Nat, s: St, +i: Nat) -> Bool:
  match s:
    case St{_, _, +t, Mode{_, _, _, _, True{}, _, Some{e}}}:
      Tab.holds(hold_limit, t, e, i)
    case _:
      False{}

def St.holds(~limits: Cfg.Limits, s: St, +i: Nat) -> Bool:
  St.holds.at(Cfg.limit(~Hold.limit(limits)), s, i)

# go on with the value i as a Nat; when it is no number, start again in the plain version
def St.count.at(+code_limit: Nat, +x: Ent, +s: St, +i: Nat) -> Act:
  St.use.at(code_limit, x, s, i, a => Act.guard{Nt.Num.nat{}, a, St.names(s, Tab.set(St.tab(s), i, Ent.num(x, Nt.Num.nat{})))})

def St.count(~limits: Cfg.Limits, +x: Ent, +s: St, +i: Nat) -> Act:
  St.count.at(Cfg.limit(~Code.limit(limits)), x, s, i)

def St.look.if.at(+code_limit: Nat, held: Bool, +x: Ent, +s: St, +i: Nat) -> Act:
  match held:
    case True{}:
      St.count.at(code_limit, x, s, i)
    case False{}:
      St.norm.at(code_limit, x, s, i)

def St.look.if(~limits: Cfg.Limits, held: Bool, +x: Ent, +s: St, +i: Nat) -> Act:
  St.look.if.at(Cfg.limit(~Code.limit(limits)), held, x, s, i)

# look into the value i, where the code looks for the constructor u. It takes a number
# apart in fewer instructions than a cell, so a value that can be a Nat is a number first
def St.look.at(+code_limit: Nat, +hold_limit: Nat, u: Nt.Special, +x: Ent, +s: St, +i: Nat) -> Act:
  match u:
    case Nt.Special.zero{}:
      St.look.if.at(code_limit, St.holds.at(hold_limit, s, i), x, s, i)
    case Nt.Special.succ{}:
      St.look.if.at(code_limit, St.holds.at(hold_limit, s, i), x, s, i)
    case _:
      St.norm.at(code_limit, x, s, i)

def St.look(~limits: Cfg.Limits, u: Nt.Special, +x: Ent, +s: St, +i: Nat) -> Act:
  St.look.at(Cfg.limit(~Code.limit(limits)), Cfg.limit(~Hold.limit(limits)), u, x, s, i)

# a value that no code has looked into; or a row whose first symbol is a label by
# now
def St.case.other.at(+code_limit: Nat, +hold_limit: Nat, l: Maybe<&2, List<&2, Word(8n)>>, as: List<&2, Sym>, x: Ent, +s: St, i: Nat, k: List<&2, Word(8n)>, r: Nat, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>, t: Tab) -> Act:
  match l:
    case Some{j}:
      St.case.known(s, j, as, k, r, h, m, e, t)
    case None{}:
      St.look.at(code_limit, hold_limit, Nt.Special.of(k), x, s, i)

def St.case.other(~limits: Cfg.Limits, l: Maybe<&2, List<&2, Word(8n)>>, as: List<&2, Sym>, x: Ent, +s: St, i: Nat, k: List<&2, Word(8n)>, r: Nat, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>, t: Tab) -> Act:
  St.case.other.at(Cfg.limit(~Code.limit(limits)), Cfg.limit(~Hold.limit(limits)), l, as, x, s, i, k, r, h, m, e, t)

# the label of a pair that can be a constructor, and the fields that follow it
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

def St.case.of.at(+code_limit: Nat, +hold_limit: Nat, l: Look, +s: St, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Sym>, +t: Tab) -> Act:
  match l:
    case Look.imm{v}:
      St.case.view(Fl.Val.view(v), s, k, r, h, m, e, t)
    case Look.con{_, _}:
      Act.fail{}
    case Look.nam{_, Ent{_, Node.ctor{j, as}, _, _}}:
      St.case.known(s, j, as, k, r, h, m, e, t)
    case Look.nam{_, Ent{_, Node.view{j, as}, _, _}}:
      St.case.known(s, j, as, k, r, h, m, e, t)
    case Look.nam{+i, Ent{+at, +nd, Sort.num{+u}, +up}}:
      St.case.num.at(code_limit, u, s, i, Ent{at, nd, Sort.num{u}, up}, t, m)
    case Look.nam{+i, Ent{+at, Node.pick{+q, +a, +b, +x, +y}, Sort.data{}, +up}}:
      St.emit.at(code_limit, s, u => St.build.num([a, b], s, z => St.case.pick.got(Tab.atoms(t, [a, b]), q, x, y, s, i, Ent{at, Node.pick{q, a, b, x, y}, Sort.data{}, up}, m)))
    case Look.nam{+i, Ent{+at, Node.norm{+a}, +so, +up}}:
      St.emit.at(code_limit, s, u => Act.test(Fork.arm{a, k, r}, St.hit(s, h, e, a, i, Ent{at, Node.norm{a}, so, up}, k, r), St.go(s, m, e, t), m))
    case Look.nam{_, Ent{_, Node.fun{_, _, _}, _, _}}:
      Act.stuck()
    case Look.nam{_, Ent{_, Node.pap{_, _, _}, _, _}}:
      Act.stuck()
    case Look.nam{_, Ent{_, Node.exp{_, _}, _, _}}:
      Act.stuck()
    case Look.nam{+i, Ent{+at, +nd, +so, +up}}:
      St.case.other.at(code_limit, hold_limit, Node.label(nd, t), Node.rest(nd), Ent{at, nd, so, up}, s, i, k, r, h, m, e, t)

def St.case.of(~limits: Cfg.Limits, l: Look, +s: St, +k: List<&2, Word(8n)>, +r: Nat, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Sym>, +t: Tab) -> Act:
  St.case.of.at(Cfg.limit(~Code.limit(limits)), Cfg.limit(~Hold.limit(limits)), l, s, k, r, h, m, e, t)

# few: the constructor k has as few fields as Flow can count
def St.case.at(+code_limit: Nat, +hold_limit: Nat, few: Bool, +s: St, x: Sym, k: List<&2, Word(8n)>, r: Nat, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>) -> Act:
  match few:
    case True{}:
      St.case.of.at(code_limit, hold_limit, Tab.look(St.tab(s), x), s, k, r, h, m, e, St.tab(s))
    case False{}:
      Act.fail{}

def St.case(~limits: Cfg.Limits, few: Bool, +s: St, x: Sym, k: List<&2, Word(8n)>, r: Nat, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>) -> Act:
  St.case.at(Cfg.limit(~Code.limit(limits)), Cfg.limit(~Hold.limit(limits)), few, s, x, k, r, h, m, e)

def St.split.if(same: Bool, s: St, c: Cd.Code, e: List<&2, Sym>, a: Sym, b: Sym, t: Tab) -> Act:
  match same:
    case True{}:
      Act.step{St.go(s, c, Syms.append(e, [a, b]), t)}
    case False{}:
      Act.stuck()

# the parts of the pair i, which the code binds from the next value on, after
# its label when l is new
def Tab.two(+t: Tab, i: Nat, +e: Ent, l: Sym, d: Bool) -> Tab:
  +m = Tab.names(t)
  Tab.set(Tab.new(Tab.new(t, Node.any{}, Sort.when(d, Sort.part(Ent.sort(e))), None{}), Node.any{}, Sort.part(Ent.sort(e)), None{}), i, Ent.with(e, Node.two{l, Sym.nam{m}, Sym.nam{1n+m}}))

def St.split.new.at(+code_limit: Nat, +s: St, +d: Bool, +c: Cd.Code, +e: List<&2, Sym>, +i: Nat, +x: Ent, +t: Tab) -> Act:
  +m = Tab.names(t)
  St.use.at(code_limit, x, s, i, a => Act.bind{Bind.split{d, a}, St.go(s, c, Syms.append(e, Sym.nams(2n, m)), Tab.two(t, i, x, Sym.quan(d), Bool.not(d)))})

def St.split.new(~limits: Cfg.Limits, +s: St, +d: Bool, +c: Cd.Code, +e: List<&2, Sym>, +i: Nat, +x: Ent, +t: Tab) -> Act:
  St.split.new.at(Cfg.limit(~Code.limit(limits)), s, d, c, e, i, x, t)

def St.split.label(l: Maybe<&2, List<&2, Word(8n)>>, s: St, +d: Bool, c: Cd.Code, e: List<&2, Sym>, a: Sym, b: Sym, t: Tab) -> Act:
  match l:
    case Some{q}:
      St.split.if(Sd.Name.is_eq(q, Cd.Name.quan(d)), s, c, e, a, b, t)
    # the quantity of a pair that the program took apart: no code asks for it
    # again
    case None{}:
      Act.fail{}

# whether c looks for a label at the level l, once it has made its two environments
def Code.is_mat(c: Cd.Code, +l: Nat) -> Bool:
  match c:
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.mat{Cd.Atom.loc{i}, _, _, _}}}:
      Nat.is_eq(i, l)
    case _:
      False{}

# take the pair i apart, whose entry is x. A pair whose first component must be a
# label is a constructor, or the program is stuck: then the code of a case does it
def St.split.ask.at(+code_limit: Nat, d: Bool, asks: Bool, +s: St, +c: Cd.Code, +e: List<&2, Sym>, +i: Nat, +x: Ent) -> Act:
  match d asks:
    case False{} True{}:
      St.norm.at(code_limit, x, s, i)
    case d0 _:
      St.split.new.at(code_limit, s, d0, c, e, i, x, St.tab(s))

def St.split.ask(~limits: Cfg.Limits, d: Bool, asks: Bool, +s: St, +c: Cd.Code, +e: List<&2, Sym>, +i: Nat, +x: Ent) -> Act:
  St.split.ask.at(Cfg.limit(~Code.limit(limits)), d, asks, s, c, e, i, x)

def St.split.at(+code_limit: Nat, p: Parts, +s: St, +d: Bool, +c: Cd.Code, +e: List<&2, Sym>) -> Act:
  match p:
    case Parts.ok{l, a, b, +t}:
      St.split.label(Look.label(Tab.look(t, l)), s, d, c, e, a, b, t)
    case Parts.no{}:
      Act.stuck()
    case Parts.ask{i, x}:
      St.split.ask.at(code_limit, d, Code.is_mat(c, List.length(&2, Sym, e)), s, c, e, i, x)

def St.split(~limits: Cfg.Limits, p: Parts, +s: St, +d: Bool, +c: Cd.Code, +e: List<&2, Sym>) -> Act:
  St.split.at(Cfg.limit(~Code.limit(limits)), p, s, d, c, e)

def St.unpair.new.at(+code_limit: Nat, +s: St, +c: Cd.Code, +e: List<&2, Sym>, +i: Nat, +x: Ent, +t: Tab) -> Act:
  +m = Tab.names(t)
  St.use.at(code_limit, x, s, i, a => Act.bind{Bind.unpair{a}, St.go(s, c, Syms.append(e, Sym.nams(3n, m)), Tab.two(Tab.new(t, Node.any{}, Sort.data{}, None{}), i, x, Sym.nam{m}, False{}))})

def St.unpair.new(~limits: Cfg.Limits, +s: St, +c: Cd.Code, +e: List<&2, Sym>, +i: Nat, +x: Ent, +t: Tab) -> Act:
  St.unpair.new.at(Cfg.limit(~Code.limit(limits)), s, c, e, i, x, t)

def St.unpair.at(+code_limit: Nat, p: Parts, +s: St, c: Cd.Code, e: List<&2, Sym>) -> Act:
  match p:
    case Parts.ok{l, a, b, t}:
      Act.step{St.go(s, c, Syms.append(e, [l, a, b]), t)}
    case Parts.no{}:
      Act.stuck()
    case Parts.ask{i, x}:
      St.unpair.new.at(code_limit, s, c, e, i, x, St.tab(s))

def St.unpair(~limits: Cfg.Limits, p: Parts, +s: St, c: Cd.Code, e: List<&2, Sym>) -> Act:
  St.unpair.at(Cfg.limit(~Code.limit(limits)), p, s, c, e)

# how many symbols to look at to see that a value is Data
def Data.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, Cfg.Search{_, n, _, _, _, _}, _, _, _, _}:
      n

def Look.all.at(+code_limit: Nat, l: Look, +s: St) -> Act:
  match l:
    case Look.nam{+i, +x}:
      St.use.at(code_limit, x, s, i, a => Act.bind{Bind.data{a}, St.names(s, Tab.set(St.tab(s), i, Ent.data(x)))})
    case _:
      Act.fail{}

def Look.all(~limits: Cfg.Limits, l: Look, +s: St) -> Act:
  Look.all.at(Cfg.limit(~Code.limit(limits)), l, s)

# go on with the code c when d says that x is Data
def St.data.at(+code_limit: Nat, d: Dat, +s: St, x: Sym, c: Cd.Code, e: List<&2, Sym>) -> Act:
  match d:
    case Dat.yes{}:
      Act.step{St.go(s, c, e, St.tab(s))}
    case Dat.no{}:
      Act.stuck()
    case Dat.ask{+i}:
      Look.all.at(code_limit, Look.nam{i, Tab.at(St.tab(s), i)}, s)
    case Dat.far{}:
      Look.all.at(code_limit, Tab.look(St.tab(s), x), s)

def St.data(~limits: Cfg.Limits, d: Dat, +s: St, x: Sym, c: Cd.Code, e: List<&2, Sym>) -> Act:
  St.data.at(Cfg.limit(~Code.limit(limits)), d, s, x, c, e)

def St.pick(same: Bool, +s: St, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>) -> Act:
  match same:
    case True{}:
      Act.step{St.go(s, h, e, St.tab(s))}
    case False{}:
      Act.step{St.go(s, m, e, St.tab(s))}

# whether the constructor x, whose entry is v, has the label k: y is the name of
# its label, and z of the rest. The program asks for all its fields at once when
# it can go back to the plain version of the block
def St.shape.at(+code_limit: Nat, v: Ent, plain: Bool, +s: St, +x: Nat, +y: Nat, +z: Nat, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Sym>) -> Act:
  match v plain:
    case Ent{_, Node.norm{+a}, _, _} True{}:
      +t = St.tab(s)
      +one = Code.is_stuck(m)
      St.emit.at(code_limit, s, u => Act.shape{a, k, x, y, z, St.mark.if(one, St.go(s, h, e, t)), St.mark.if(one, St.go(s, m, e, t)), St.task(s, y)})
    case _ _:
      Act.step{St.task(s, y)}

def St.shape(~limits: Cfg.Limits, v: Ent, plain: Bool, +s: St, +x: Nat, +y: Nat, +z: Nat, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Sym>) -> Act:
  St.shape.at(Cfg.limit(~Code.limit(limits)), v, plain, s, x, y, z, k, h, m, e)

def Open.fields(end: Bool, i: Nat) -> Act:
  match end:
    case True{}:
      Act.fields{i}
    case False{}:
      Act.fail{}

def St.mat.at(+code_limit: Nat, l: Look, +s: St, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Sym>) -> Act:
  match l:
    case Look.nam{+i, Ent{None{}, Node.part{Sym.nam{+x}, True{}, Some{+j}}, _, _}}:
      St.shape.at(code_limit, Tab.at(St.tab(s), x), Mode.has_plain(St.mode(s)), s, x, i, j, k, h, m, e)
    case Look.nam{_, Ent{_, Node.open{i}, _, _}}:
      Open.fields(Sd.Name.is_eq(k, Pg.Program.name.unit()), i)
    case Look.imm{Fl.Val.lab{j}}:
      St.pick(Sd.Name.is_eq(j, k), s, h, m, e)
    case Look.nam{+i, Ent{Some{+a}, Node.any{}, +so, +up}}:
      +t = St.tab(s)
      St.emit.at(code_limit, s, u => Act.test(Fork.mat{a, k}, St.go(s, h, e, Tab.set(t, i, Ent.known(Ent{Some{a}, Node.any{}, so, up}, Fl.Val.lab{k}))), St.go(s, m, e, t), m))
    case Look.nam{i, Ent{_, Node.part{_, _, _}, _, _}}:
      Act.step{St.task(s, i)}
    case Look.con{_, _}:
      Act.fail{}
    case Look.nam{_, Ent{_, Node.rest{_, _}, _, _}}:
      Act.fail{}
    case Look.nam{_, Ent{_, Node.pick{_, _, _, _, _}, _, _}}:
      Act.stuck()
    case _:
      Act.stuck()

def St.mat(~limits: Cfg.Limits, l: Look, +s: St, +k: List<&2, Word(8n)>, +h: Cd.Code, +m: Cd.Code, +e: List<&2, Sym>) -> Act:
  St.mat.at(Cfg.limit(~Code.limit(limits)), l, s, k, h, m, e)

def St.rfl.at(+code_limit: Nat, l: Look, +s: St, +c: Cd.Code, +e: List<&2, Sym>) -> Act:
  match l:
    case Look.imm{Fl.Val.rfl{}}:
      Act.step{St.go(s, c, e, St.tab(s))}
    case Look.nam{+i, Ent{Some{+a}, Node.any{}, +so, +up}}:
      St.emit.at(code_limit, s, u => Act.bind{Bind.rfl{a}, St.go(s, c, e, Tab.set(St.tab(s), i, Ent.known(Ent{Some{a}, Node.any{}, so, up}, Fl.Val.rfl{})))})
    case Look.nam{i, Ent{_, Node.part{_, _, _}, _, _}}:
      Act.step{St.task(s, i)}
    case Look.con{_, _}:
      Act.fail{}
    case Look.nam{_, Ent{_, Node.rest{_, _}, _, _}}:
      Act.fail{}
    case _:
      Act.stuck()

def St.rfl(~limits: Cfg.Limits, l: Look, +s: St, +c: Cd.Code, +e: List<&2, Sym>) -> Act:
  St.rfl.at(Cfg.limit(~Code.limit(limits)), l, s, c, e)

def St.min.of(~limits: Cfg.Limits, m: Maybe<Bk.Term>, +s: St) -> Act:
  match m:
    case Some{Bk.Term.Lab{k}}:
      St.ret(~limits, St.moved(s), Sym.lab(k))
    case _:
      Act.stuck()

def St.min(~limits: Cfg.Limits, a: Look, b: Look, +s: St, x: Sym, y: Sym) -> Act:
  match a b:
    case Look.imm{Fl.Val.lab{i}} Look.imm{Fl.Val.lab{j}}:
      St.min.of(~limits, El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), s)
    case _ _:
      St.tail.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), s, True{}, [x, y], Fin.min{})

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
def Eval.parts.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, p: Parts, +s: St, x: Sym, +q: Bk.Quan) -> Act:
  match p:
    case Parts.ok{_, a, b, t}:
      Act.step{Eval.live(s, Cd.Quan.is_dead(q), q, a, b, t)}
    case Parts.no{}:
      Act.fail{}
    case Parts.ask{_, _}:
      St.tail.at(abs_fuel, abs_limit, frs_room, s, True{}, [x], Fin.eval{})

def Eval.parts(~limits: Cfg.Limits, p: Parts, +s: St, x: Sym, +q: Bk.Quan) -> Act:
  Eval.parts.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), p, s, x, q)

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

def Eval.pair.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, open: Bool, +l: Look, +s: St, x: Sym) -> Act:
  match open:
    case True{}:
      Eval.parts.at(abs_fuel, abs_limit, frs_room, Look.parts(l, St.tab(s)), s, x, Look.quan(l))
    case False{}:
      St.tail.at(abs_fuel, abs_limit, frs_room, s, True{}, [x], Fin.eval{})

def Eval.pair(~limits: Cfg.Limits, open: Bool, +l: Look, +s: St, x: Sym) -> Act:
  Eval.pair.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), open, l, s, x)

def Eval.data(~limits: Cfg.Limits, d: Dat, +l: Look, +s: St, x: Sym) -> Act:
  match d:
    case Dat.yes{}:
      St.ret(~limits, St.moved(s), x)
    case _:
      Eval.pair.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), Look.is_open(l), l, s, x)

def Val.is_thunk(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.exp{_, _}:
      True{}
    case _:
      False{}

def Eval.imm(~limits: Cfg.Limits, thunk: Bool, +s: St, x: Sym) -> Act:
  match thunk:
    case True{}:
      St.tail.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), s, True{}, [x], Fin.eval{})
    case False{}:
      St.ret(~limits, St.moved(s), x)

# end with the value of the unevaluated x, which is l
def St.eval.of(~limits: Cfg.Limits, l: Look, +s: St, +x: Sym) -> Act:
  match l:
    case Look.imm{v}:
      Eval.imm(~limits, Val.is_thunk(v), s, x)
    case Look.con{_, _}:
      Act.fail{}
    case Look.nam{_, Ent{_, Node.exp{f, vs}, _, _}}:
      Act.step{St.enter.at(Cfg.limit(~Code.limit(limits)), St.moved(s), f, vs)}
    case Look.nam{_, Ent{_, Node.fun{_, _, _}, _, _}}:
      St.ret(~limits, St.moved(s), x)
    case Look.nam{_, Ent{_, Node.pap{_, _, _}, _, _}}:
      St.ret(~limits, St.moved(s), x)
    case l0:
      Eval.data(~limits, Tab.data(Cfg.limit(~Data.limit(limits)), St.tab(s), [x]), l0, s, x)

def St.eval(~limits: Cfg.Limits, +s: St, +x: Sym) -> Act:
  St.eval.of(~limits, Tab.look(St.tab(s), x), s, x)

# Steps
# -----

def Lit.or(x: Maybe<&2, Fl.Val>, t: Tab, rest: Tab -> Named) -> Named:
  match x:
    case Some{v}:
      Named{Sym.imm{v}, t}
    case None{}:
      rest(t)

# the constant v
def Lit.named(+v: Cd.Val, t: Tab) -> Named:
  match v:
    case Cd.Val.lab{k}:
      Named{Sym.lab(k), t}
    case Cd.Val.tup{+q, +a, +b}:
      Lit.or(Fc.Lit.number(Cd.Val.tup{q, a, b}), t,
        t2 => Named.with(Lit.named(a, t2), x => t3 => Named.with(Lit.named(b, t3), y => t4 => Pair.named(q, t4, x, y))))
    case _:
      Named{Sym.imm{Fl.Val.rfl{}}, t}

def Look.kids.of(so: Sort, nd: Node) -> List<&2, Sym>:
  match so:
    case Sort.free{}:
      Nil{}
    case _:
      Node.kids(nd)

# the symbols that a block captures or builds for the value l
def Look.kids(l: Look) -> List<&2, Sym>:
  match l:
    case Look.nam{_, Ent{None{}, nd, so, _}}:
      Look.kids.of(so, nd)
    case _:
      Nil{}

# n less the number of symbols that a block captures or builds for the values ss
def Tab.left(n: Nat, +t: Tab, ss: List<&2, Sym>) -> Nat:
  match n ss:
    case 1n+(+p) Con{s, +rest}:
      Tab.left(p, t, Syms.append(Look.kids(Tab.look(t, s)), rest))
    case n0 _:
      n0

def Node.closure_limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, Cfg.Search{_, _, n, _, _, _}, _, _, _, _}:
      n

def Node.row_limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, Cfg.Search{_, _, _, n, _, _}, _, _, _, _}:
      n

def Node.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, Cfg.Search{_, _, _, _, n, _}, _, _, _, _}:
      n

# at most how big a value is that is not built
def Node.room(~limits: Cfg.Limits, nd: Node) -> Nat:
  match nd:
    case Node.fun{_, _, _}:
      Cfg.limit(~Node.closure_limit(limits))
    case Node.pap{_, _, _}:
      Cfg.limit(~Node.closure_limit(limits))
    case Node.exp{_, _}:
      Cfg.limit(~Node.closure_limit(limits))
    case Node.row{_}:
      Cfg.limit(~Node.row_limit(limits))
    case _:
      Cfg.limit(~Node.limit(limits))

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

# s, once the name i is built when it is big
def St.trim(~limits: Cfg.Limits, s: St, +t: Tab, +i: Nat) -> St:
  St.big(Nat.is_eq(Tab.left(Node.room(~limits, Ent.node(Tab.at(t, i))), t, [Sym.nam{i}]), 0n), s, i)

# s, after a step to the code c, whose environment is e and then the value that r
# names
def St.named(~limits: Cfg.Limits, s: St, c: Cd.Code, e: List<&2, Sym>, r: Named) -> St:
  match r:
    case Named{Sym.nam{+i}, +t}:
      St.trim(~limits, St.go(s, c, Syms.snoc(e, Sym.nam{i}), t), t, i)
    case Named{x, t}:
      St.go(s, c, Syms.snoc(e, x), t)

# the pair of a and b of the quantity Q1, which is Fl.Op.whole of w when the two are its components
def St.tup(~limits: Cfg.Limits, w: Maybe<&2, Sym>, +s: St, a: Cd.Atom, b: Cd.Atom, c: Cd.Code, +e: List<&2, Sym>) -> Act:
  match w:
    case Some{Sym.nam{+i}}:
      +t = St.tab(s)
      St.use.at(Cfg.limit(~Code.limit(limits)), Tab.at(t, i), s, i, x => Act.bind{Bind.op{Fl.Op.whole{x}}, St.go(s, c, Syms.snoc(e, Sym.nam{Tab.names(t)}), Tab.new(t, Node.any{}, Sort.any{}, None{}))})
    case _:
      Act.step{St.named(~limits, s, c, e, Pair.named(Bk.Quan.Q1{}, St.tab(s), Atom.sym(e, a), Atom.sym(e, b)))}

# the same, when the frames get that value
def St.named.ret(~limits: Cfg.Limits, s: St, r: Named) -> St:
  match r:
    case Named{Sym.nam{+i}, +t}:
      St.trim(~limits, Named.ret(St.moved(s), Named{Sym.nam{i}, t}), t, i)
    case Named{x, t}:
      Named.ret(St.moved(s), Named{x, t})

def St.open(p: Sym, +s: St, c: Cd.Code, e: List<&2, Sym>) -> Act:
  match p:
    case Sym.con{a, b}:
      Act.step{St.go(s, c, Syms.append(e, [a, b]), St.tab(s))}
    case _:
      Act.fail{}

def St.cut.at(+code_limit: Nat, sh: Bool, s: St) -> Act:
  match sh:
    case True{}:
      St.memo.at(code_limit, s)
    case False{}:
      Act.step{s}

def St.cut(~limits: Cfg.Limits, sh: Bool, s: St) -> Act:
  St.cut.at(Cfg.limit(~Code.limit(limits)), sh, s)

# h when the list p has a value, else m
def St.more(p: Sym, +s: St, h: Cd.Code, m: Cd.Code, e: List<&2, Sym>) -> Act:
  match p:
    case Sym.con{_, _}:
      Act.step{St.go(s, h, e, St.tab(s))}
    case Sym.imm{Fl.Val.nil{}}:
      Act.step{St.go(s, m, e, St.tab(s))}
    case _:
      Act.fail{}

# s ends with the constant v. A large one is built from its components, one after
# the other
def St.lit(~limits: Cfg.Limits, small: Bool, v: Cd.Val, +s: St) -> St:
  match small v:
    case False{} Cd.Val.tup{q, a, b}:
      St.go(St.frame(s, Fr{Cd.Code.push{Cd.Code.pair_b(q), [Cd.Atom.loc{0n}], Cd.Code.lit{b}}, Nil{}, Mark.one{}}), Cd.Code.lit{a}, Nil{}, St.tab(s))
    case _ v0:
      St.named.ret(~limits, s, Lit.named(v0, St.tab(s)))

# Selects
# -------
#
# A case of a value that is one of two constants, where each way ends at once with a
# number or a constant, is one of two values again: it needs no fork.

# the atom a, whose symbol the environment e has
def Arm.atom(e: List<&2, Sym>, a: Cd.Atom) -> Maybe<&2, Sym>:
  match a:
    case Cd.Atom.loc{i}:
      List.get(&2, Sym, e, i)
    case Cd.Atom.lab{k}:
      Some{Sym.lab(k)}
    case Cd.Atom.nil{}:
      Some{Sym.nil()}
    case _:
      None{}

def Arm.atoms(+e: List<&2, Sym>, as: List<&2, Cd.Atom>) -> Maybe<&2, List<&2, Sym>>:
  match as:
    case Nil{}:
      Some{Nil{}}
    case Con{a, rest}:
      Maybe.bind(&2, Sym, List<&2, Sym>, Arm.atom(e, a), s => Maybe.map(&2, List<&2, Sym>, List<&2, Sym>, ss => Con{s, ss}, Arm.atoms(e, rest)))

def Arm.if(ok: Bool, r: Unit -> Maybe<&2, Sym>) -> Maybe<&2, Sym>:
  match ok:
    case True{}:
      r(Unit{})
    case False{}:
      None{}

def Arm.pick(same: Bool, h: Cd.Code, m: Cd.Code, go: Cd.Code -> Maybe<&2, Sym>) -> Maybe<&2, Sym>:
  match same:
    case True{}:
      go(h)
    case False{}:
      go(m)

def Arm.open(p: Sym, go: Sym -> Sym -> Maybe<&2, Sym>) -> Maybe<&2, Sym>:
  match p:
    case Sym.con{a, b}:
      go(a, b)
    case _:
      None{}

def Arm.more(p: Sym, h: Cd.Code, m: Cd.Code, go: Cd.Code -> Maybe<&2, Sym>) -> Maybe<&2, Sym>:
  match p:
    case Sym.con{_, _}:
      go(h)
    case Sym.imm{Fl.Val.nil{}}:
      go(m)
    case _:
      None{}

def Arm.mat(l: Sym, k: List<&2, Word(8n)>, h: Cd.Code, m: Cd.Code, go: Cd.Code -> Maybe<&2, Sym>) -> Maybe<&2, Sym>:
  match l:
    case Sym.imm{Fl.Val.lab{j}}:
      Arm.pick(Sd.Name.is_eq(j, k), h, m, go)
    case _:
      None{}

def Arm.case(x: Sym, i: Nat, go: Unit -> Maybe<&2, Sym>) -> Maybe<&2, Sym>:
  match x:
    case Sym.nam{l}:
      Arm.if(Nat.is_eq(l, i), go)
    case _:
      None{}

def Arm.jump(b: Maybe<&2, Fc.Body>) -> Maybe<&2, Sym>:
  match b:
    case Some{Fc.Body.val{v}}:
      Some{Sym.imm{v}}
    case _:
      None{}

# what the code c gives after at most n steps, when the name i is the constant j
def Arm.end(n: Nat, c: Cd.Code, +cx: Ctx, +e: List<&2, Sym>, +i: Nat, +j: List<&2, Word(8n)>) -> Maybe<&2, Sym>:
  match n c:
    case 1n+_ Cd.Code.ret{a}:
      Arm.atom(e, a)
    case 1n+_ Cd.Code.lit{v}:
      Maybe.map(&2, Fl.Val, Sym, x => Sym.imm{x}, Fc.Lit.const(v, False{}))
    case 1n+_ Cd.Code.jump{k}:
      Arm.jump(Info.body(Ctx.info(cx, k)))
    case 1n+(+p) Cd.Code.cut{as, +d}:
      Maybe.bind(&2, List<&2, Sym>, Sym, Arm.atoms(e, as), e2 => Arm.end(p, d, cx, e2, i, j))
    case 1n+(+p) Cd.Code.con{a, +b, +d}:
      Maybe.bind(&2, Sym, Sym, Arm.atom(e, a), x => Maybe.bind(&2, Sym, Sym, Arm.atom(e, b), y => Arm.end(p, d, cx, Syms.snoc(e, Sym.con{x, y}), i, j)))
    case 1n+(+p) Cd.Code.open{a, +d}:
      Maybe.bind(&2, Sym, Sym, Arm.atom(e, a), s => Arm.open(s, x => y => Arm.end(p, d, cx, Syms.append(e, [x, y]), i, j)))
    case 1n+(+p) Cd.Code.more{a, +h, +m}:
      Maybe.bind(&2, Sym, Sym, Arm.atom(e, a), s => Arm.more(s, h, m, c => Arm.end(p, c, cx, e, i, j)))
    case 1n+(+p) Cd.Code.mat{a, +k, +h, +m}:
      Maybe.bind(&2, Sym, Sym, Arm.atom(e, a), s => Arm.mat(s, k, h, m, c => Arm.end(p, c, cx, e, i, j)))
    case 1n+(+p) Cd.Code.case{a, +k, 0n, +h, +m}:
      Maybe.bind(&2, Sym, Sym, Arm.atom(e, a), s => Arm.case(s, i, u => Arm.pick(Sd.Name.is_eq(j, k), h, m, c => Arm.end(p, c, cx, e, i, j))))
    case _ _:
      None{}

def Sel.sort(b: Bool, so: Sort) -> Maybe<&2, Sort>:
  match b:
    case True{}:
      Some{so}
    case False{}:
      None{}

def Look.is_unit(l: Look) -> Bool:
  match l:
    case Look.imm{Fl.Val.ctor{_, Fl.Val.nil{}}}:
      True{}
    case _:
      False{}

# how the one of the values of x and y is stored, when both are numbers of one kind, or
# constructors without fields
def Sel.sorts(a: Sort, b: Sort, x: Look, y: Look) -> Maybe<&2, Sort>:
  match a b:
    case Sort.num{+u} Sort.num{v}:
      Sel.sort(Nt.Num.is_eq(u, v), Sort.num{u})
    case _ _:
      Sel.sort(Bool.and(Look.is_unit(x), Look.is_unit(y)), Sort.data{})

def Sel.act(so: Maybe<&2, Sort>, +s: St, r: Nt.Rel, a: Sym, b: Sym, x: Sym, y: Sym) -> Maybe<&2, Act>:
  match so:
    case Some{so0}:
      Some{Act.step{Named.ret(s, Tab.node(St.tab(s), Node.pick{r, a, b, x, y}, so0))}}
    case None{}:
      None{}

def Sel.looks(+l: Look, +m: Look, +s: St, r: Nt.Rel, a: Sym, b: Sym, x: Sym, y: Sym) -> Maybe<&2, Act>:
  Sel.act(Sel.sorts(Look.sort(l), Look.sort(m), l, m), s, r, a, b, x, y)

def Sel.of(x: Maybe<&2, Sym>, y: Maybe<&2, Sym>, +s: St, r: Nt.Rel, a: Sym, b: Sym) -> Maybe<&2, Act>:
  match x y:
    case Some{+x0} Some{+y0}:
      Sel.looks(Tab.look(St.tab(s), x0), Tab.look(St.tab(s), y0), s, r, a, b, x0, y0)
    case _ _:
      None{}

def Arm.steps(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, Cfg.Search{_, _, _, _, _, n}, _, _, _, _}:
      n

# the label of a constructor without fields
def Sym.unit_of(x: Sym) -> Maybe<&2, List<&2, Word(8n)>>:
  match x:
    case Sym.imm{Fl.Val.ctor{k, Fl.Val.nil{}}}:
      Some{k}
    case _:
      None{}

def Sel.ways.at(+arm_steps: Nat, j: Maybe<&2, List<&2, Word(8n)>>, k: Maybe<&2, List<&2, Word(8n)>>, +cx: Ctx, +s: St, +c: Cd.Code, +e: List<&2, Sym>, +i: Nat, q: Nt.Rel, a: Sym, b: Sym) -> Maybe<&2, Act>:
  match j k:
    case Some{+j0} Some{+k0}:
      Sel.of(Arm.end(arm_steps, c, cx, e, i, j0), Arm.end(arm_steps, c, cx, e, i, k0), s, q, a, b)
    case _ _:
      None{}

def Sel.ways(~limits: Cfg.Limits, j: Maybe<&2, List<&2, Word(8n)>>, k: Maybe<&2, List<&2, Word(8n)>>, +cx: Ctx, +s: St, +c: Cd.Code, +e: List<&2, Sym>, +i: Nat, q: Nt.Rel, a: Sym, b: Sym) -> Maybe<&2, Act>:
  Sel.ways.at(Cfg.limit(~Arm.steps(limits)), j, k, cx, s, c, e, i, q, a, b)

# the case c of the value l, which is one of two constants
def St.select.at(+arm_steps: Nat, l: Look, +cx: Ctx, +s: St, +c: Cd.Code, +e: List<&2, Sym>) -> Maybe<&2, Act>:
  match l:
    case Look.nam{i, Ent{_, Node.pick{q, a, b, x, y}, _, _}}:
      Sel.ways.at(arm_steps, Sym.unit_of(x), Sym.unit_of(y), cx, s, c, e, i, q, a, b)
    case _:
      None{}

def St.select(~limits: Cfg.Limits, l: Look, +cx: Ctx, +s: St, +c: Cd.Code, +e: List<&2, Sym>) -> Maybe<&2, Act>:
  St.select.at(Cfg.limit(~Arm.steps(limits)), l, cx, s, c, e)

# what to do in the state s, whose code is c and whose environment is e
def St.code(~limits: Cfg.Limits, c: Cd.Code, +cx: Ctx, +s: St, +e: List<&2, Sym>) -> Act:
  match c:
    case Cd.Code.ret{a}:
      St.ret(~limits, St.moved(s), Atom.sym(e, a))
    case Cd.Code.lit{+v}:
      Act.step{St.lit(~limits, Lit.is_small.at(Cfg.limit(~Lit.limit(limits)), v), v, s)}
    case Cd.Code.eval{a}:
      St.eval(~limits, s, Atom.sym(e, a))
    case Cd.Code.app{+d, f, x}:
      +f0 = Atom.sym(e, f)
      +x0 = Atom.sym(e, x)
      St.call(~limits, cx, St.as(St.moved(s), Run.app{d, f0, x0}), d, f0, x0)
    case Cd.Code.apply{t, f, p}:
      St.apply(~limits, cx, St.moved(s), t, Atom.sym(e, f), Atom.sym(e, p))
    case Cd.Code.call{+k, as}:
      St.args.as(~limits, cx, St.moved(s), k, Syms.list(Atom.syms(e, as)))
    case Cd.Code.jump{k}:
      St.jump(~limits, cx, s, k)
    case Cd.Code.pap{k, d, a, c2}:
      Act.step{St.named(~limits, s, c2, e, Tab.node(St.tab(s), Node.pap{k, d, Atom.sym(e, a)}, Sort.any{}))}
    case Cd.Code.more{a, h, m}:
      St.more(Atom.sym(e, a), s, h, m, e)
    case Cd.Code.push{f, as, c2}:
      Act.step{St.go(St.frame(s, Fr{f, Atom.syms(e, as), Mark.one{}}), c2, e, St.tab(s))}
    case Cd.Code.tup{Bk.Quan.Q1{}, +a, +b, +c2}:
      St.tup(~limits, Pair.whole(Tab.look(St.tab(s), Atom.sym(e, a)), Atom.sym(e, b)), s, a, b, c2, e)
    case Cd.Code.tup{q, a, b, c2}:
      Act.step{St.named(~limits, s, c2, e, Pair.named(q, St.tab(s), Atom.sym(e, a), Atom.sym(e, b)))}
    case Cd.Code.con{a, b, c2}:
      Act.step{St.go(s, c2, Syms.snoc(e, Sym.con{Atom.sym(e, a), Atom.sym(e, b)}), St.tab(s))}
    case Cd.Code.clo{d, f, as, c2}:
      Act.step{St.named(~limits, s, c2, e, Tab.node(St.tab(s), Node.fun{d, f, Atom.syms(e, as)}, Sort.any{}))}
    case Cd.Code.exp{f, as, c2}:
      Act.step{St.named(~limits, s, c2, e, Tab.node(St.tab(s), Node.exp{f, Atom.syms(e, as)}, Sort.any{}))}
    case Cd.Code.open{a, c2}:
      St.open(Atom.sym(e, a), s, c2, e)
    case Cd.Code.split{d, a, c2}:
      St.split.at(Cfg.limit(~Code.limit(limits)), Look.parts(Tab.look(St.tab(s), Atom.sym(e, a)), St.tab(s)), s, d, c2, e)
    case Cd.Code.unpair{a, c2}:
      St.unpair.at(Cfg.limit(~Code.limit(limits)), Look.parts(Tab.look(St.tab(s), Atom.sym(e, a)), St.tab(s)), s, c2, e)
    case Cd.Code.data{a, c2}:
      +x = Atom.sym(e, a)
      St.data.at(Cfg.limit(~Code.limit(limits)), Tab.data(Cfg.limit(~Data.limit(limits)), St.tab(s), [x]), s, x, c2, e)
    case Cd.Code.mat{a, k, h, m}:
      St.mat.at(Cfg.limit(~Code.limit(limits)), Tab.look(St.tab(s), Atom.sym(e, a)), s, k, h, m, e)
    case Cd.Code.case{+a, +k, +n, +h, +m}:
      Act.or(St.select.at(Cfg.limit(~Arm.steps(limits)), Tab.look(St.tab(s), Atom.sym(e, a)), cx, s, Cd.Code.case{a, k, n, h, m}, e), u => St.case.at(Cfg.limit(~Code.limit(limits)), Cfg.limit(~Hold.limit(limits)), Nat.is_lt(n, 16n), s, Atom.sym(e, a), k, n, h, m, e))
    case Cd.Code.rfl{a, c2}:
      St.rfl.at(Cfg.limit(~Code.limit(limits)), Tab.look(St.tab(s), Atom.sym(e, a)), s, c2, e)
    case Cd.Code.min{a, b}:
      +x = Atom.sym(e, a)
      +y = Atom.sym(e, b)
      St.min(~limits, Tab.look(St.tab(s), x), Tab.look(St.tab(s), y), s, x, y)
    case Cd.Code.cut{as, c2}:
      St.cut.at(Cfg.limit(~Code.limit(limits)), Mode.is_shared(St.mode(s)), St.go(s, c2, Atom.syms(e, as), St.tab(s)))
    case Cd.Code.stuck{}:
      Act.stuck()

def St.run(~limits: Cfg.Limits, r: Run, +cx: Ctx, +s: St) -> Act:
  match r:
    case Run.code{c, e}:
      St.code(~limits, c, cx, s, e)
    case Run.val{x}:
      St.ret(~limits, s, x)
    case Run.app{d, f, x}:
      St.call(~limits, cx, s, d, f, x)
    case Run.args{k, p}:
      St.args(~limits, cx, s, k, p)

def St.do(~limits: Cfg.Limits, +cx: Ctx, s: St) -> Act:
  match s:
    case St{+r, +fs, +t, Mode{Con{+i, +tk}, +sh, +no, +sl, +pl, +go, +ev}}:
      St.build.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Tab.at(t, i), cx, St{r, fs, t, Mode{Con{i, tk}, sh, no, sl, pl, go, ev}}, i)
    case St{+r, +fs, +t, +o}:
      St.run(~limits, r, cx, St{r, fs, t, o})

# how many values a block binds before the next block goes on
def Block.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, _, Cfg.Budget{n, _, _, _}, _, _, _}:
      n

# a, or a failure in place of a step. A step of a block that leaves waits for a name
# and changes no other part of the state: the next act leaves in the same way and waits
# again, until no act is left
def Leave.step(a: Act) -> Act:
  match a:
    case Act.step{_}:
      Act.fail{}
    case a0:
      a0

# a, else what other gives
def Leave.or(a: Maybe<&2, Act>, other: Unit -> Act) -> Act:
  match a:
    case Some{a0}:
      Leave.step(a0)
    case None{}:
      other(Unit{})

# a, which builds the name whose entry is e: the steps for rest and tail change the names
def Leave.build(e: Ent, a: Act) -> Act:
  match e:
    case Ent{None{}, Node.rest{_, _}, _, _}:
      a
    case Ent{None{}, Node.tail{_, _, _}, _, _}:
      a
    case Ent{None{}, _, _, _}:
      Leave.step(a)
    case _:
      a

# go on with the state s in another block, when it can; m: the template of s
def St.leave.made(~limits: Cfg.Limits, m: Made, +cx: Ctx, +s: St) -> Act:
  match m:
    case Made.ok{h, as}:
      Leave.or(St.leave.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), Cfg.limit(~Jump.limit(limits)), s, h, as), u => St.do(~limits, cx, s))
    case Made.miss{+i, _}:
      Leave.build(Tab.at(St.tab(s), i), St.build.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Tab.at(St.tab(s), i), cx, St.task(s, i), i))
    case Made.no{}:
      Act.fail{}

def St.act.if(~limits: Cfg.Limits, small: Bool, cx: Ctx, +s: St) -> Act:
  match small:
    case True{}:
      St.do(~limits, cx, s)
    case False{}:
      St.leave.made(~limits, St.made.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), St.topped.at(Cfg.limit(~Frs.room(limits)), s)), cx, s)

# another block can perhaps go on with s: a code of K is about to start
def St.can_leave(s: St) -> Bool:
  match s:
    case St{Run.code{_, e}, _, _, Mode{_, _, _, _, _, go, Some{ev}}}:
      Bool.all(go, u => Syms.is_eq(e, ev))
    case _:
      False{}

# what to do in the state s
def St.act(~limits: Cfg.Limits, cx: Ctx, +s: St) -> Act:
  St.act.if(~limits, Bool.any(Nat.is_lt(Tab.vals(St.tab(s)), Cfg.limit(~Block.limit(limits))), u => Bool.not(St.can_leave(s))), cx, s)

# Code
# ----

def Ctx.fn(cx: Ctx, u: Nat) -> Nt.Fn:
  match cx:
    case Ctx{o, _, _}:
      Nt.Home.fn(o, u)

type Coded is Data:
  Coded{c: Maybe<&2, Fl.Code>, w: World}

def Placed.then(r: Placed, cx: Ctx, next: Nt.Fn -> World -> Coded) -> Coded:
  match r:
    case Placed{u, w}:
      next(Ctx.fn(cx, u), w)

# c, after the frames ps
def Push.codes.at(+abs_fuel: Nat, +abs_limit: Nat, +memos_limit: Nat, +read_first: Nat, ps: List<&2, Push>, +cx: Ctx, c: Fl.Code, w: World) -> Coded:
  match ps:
    case Nil{}:
      Coded{Some{c}, w}
    case Con{Push{h, as}, rest}:
      Placed.then(World.place.at(abs_fuel, abs_limit, memos_limit, read_first, w, h), cx, g => w2 => Push.codes.at(abs_fuel, abs_limit, memos_limit, read_first, rest, cx, Fl.Code.push{g, as, c}, w2))

def Push.codes(~limits: Cfg.Limits, ps: List<&2, Push>, +cx: Ctx, c: Fl.Code, w: World) -> Coded:
  Push.codes.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), ps, cx, c, w)

# a jump to the block of the template t gives it as many values as it takes
def Tpl.takes(t: Tpl, as: List<&2, Fl.Atom>) -> Bool:
  match t:
    case Tpl{Fl.Way.run{}, _, t2, _}:
      Nat.is_eq(List.length(&2, Fl.Atom, as), Tab.vals(t2))
    case _:
      False{}

# the same for a call of the def that i is known of
def Info.takes(i: Maybe<&2, Fc.Info>, as: List<&2, Fl.Atom>) -> Bool:
  match i:
    case Some{Fc.Info{ds, _, _, _, _}}:
      Nat.is_eq(List.length(&2, Fl.Atom, as), List.length(&2, Bool, ds))
    case None{}:
      False{}

def Coded.if(ok: Bool, w: World, next: World -> Coded) -> Coded:
  match ok:
    case True{}:
      next(w)
    case False{}:
      Coded{None{}, w}

# the end e, after the frames ps
def End.code.at(+abs_fuel: Nat, +abs_limit: Nat, +memos_limit: Nat, +read_first: Nat, e: End, ps: List<&2, Push>, +cx: Ctx, w: World) -> Coded:
  match e:
    case End.ret{a}:
      Push.codes.at(abs_fuel, abs_limit, memos_limit, read_first, ps, cx, Fl.Code.ret{a}, w)
    case End.eval{a}:
      Push.codes.at(abs_fuel, abs_limit, memos_limit, read_first, ps, cx, Fl.Code.eval{a}, w)
    case End.app{d, f, x}:
      Push.codes.at(abs_fuel, abs_limit, memos_limit, read_first, ps, cx, Fl.Code.app{d, f, x}, w)
    case End.min{a, b}:
      Push.codes.at(abs_fuel, abs_limit, memos_limit, read_first, ps, cx, Fl.Code.min{a, b}, w)
    case End.call{+k, +as}:
      Coded.if(Info.takes(Ctx.info(cx, k), as), w, w1 => Push.codes.at(abs_fuel, abs_limit, memos_limit, read_first, ps, cx, Fl.Code.jump{Nt.Fn.call(k), as}, w1))
    case End.goto{+h, +as}:
      Coded.if(Tpl.takes(h, as), w, w1 => Placed.then(World.place.at(abs_fuel, abs_limit, memos_limit, read_first, w1, h), cx, g => w2 => Push.codes.at(abs_fuel, abs_limit, memos_limit, read_first, ps, cx, Fl.Code.jump{g, as}, w2)))
    case End.box{h, as}:
      Placed.then(World.place.at(abs_fuel, abs_limit, memos_limit, read_first, w, h), cx, g => w2 => Push.codes.at(abs_fuel, abs_limit, memos_limit, read_first, ps, cx, Fl.Code.push{g, as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2))
    case End.stuck{}:
      Coded{Some{Fl.Code.stuck{}}, w}
    case End.none{}:
      Coded{None{}, w}

def End.code(~limits: Cfg.Limits, e: End, ps: List<&2, Push>, +cx: Ctx, w: World) -> Coded:
  End.code.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), e, ps, cx, w)

def Levels.of(n: Nat, +i: Nat) -> List<&2, Fl.Atom>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Fl.Atom.loc{i}, Levels.of(p, 1n+i)}

def Sort.plain(so: Sort) -> Sort:
  match so:
    case Sort.num{_}:
      Sort.any{}
    case s:
      s

# es: m names for n values
# what Ents.plain does with an entry
type PK is Data:
  PK.stop{}
  PK.loc{j: Nat, so: Sort, up: Maybe<&2, Nat>}
  PK.none{nd: Node, so: Sort, up: Maybe<&2, Nat>}

def PK.of(e: Maybe<&2, Ent>) -> PK:
  match e:
    case Some{Ent{Some{Fl.Atom.loc{j}}, Node.any{}, so, up}}:
      PK.loc{j, so, up}
    case Some{Ent{None{}, nd, so, up}}:
      PK.none{nd, so, up}
    case _:
      PK.stop{}

# es: m names for n values; k: what to do with the entry m-1
def Ents.plain.go(m: Nat, k: PK, +es: Tr.Tree<Maybe<&2, Ent>>, +n: Nat) -> Tr.Tree<Maybe<&2, Ent>>:
  match m k:
    case 1n+(+p) PK.loc{+j, so, up}:
      Tn.Tree.nat.add(~Ent, Ents.plain.go(p, PK.of(Tn.Tree.nat.get(~Ent, es, Nat.sub(p, 1n))), es, j), p, Ent{Some{Fl.Atom.loc{j}}, Node.any{}, Sort.plain(so), up})
    case 1n+(+p) PK.none{+nd, so, up}:
      +r = Ents.plain.go(p, PK.of(Tn.Tree.nat.get(~Ent, es, Nat.sub(p, 1n))), es, n)
      Tn.Tree.nat.add(~Ent, r, p, Ent{None{}, nd, Node.sort(nd, so, Tab{r, p, n}), up})
    case _ _:
      es

def Ents.plain(+es: Tr.Tree<Maybe<&2, Ent>>, +m: Nat, +n: Nat) -> Tr.Tree<Maybe<&2, Ent>>:
  Ents.plain.go(m, PK.of(Tn.Tree.nat.get(~Ent, es, Nat.sub(m, 1n))), es, n)

# the same names, but not which of the values that the block gets are numbers: so the blocks
# that differ only in this have one plain version
def Tab.plain(t: Tab) -> Tab:
  match t:
    case Tab{es, +m, +n}:
      Tab{Ents.plain(es, m, n), m, n}

# the plain version of a template
def Tpl.plain(t: Tpl) -> Tpl:
  match t:
    # Tab.first counts the values of a frame from 1, those of a jump from 0
    case Tpl{Fl.Way.frame{}, Body.go{c, e, fs, _}, t2, _}:
      Tpl{Fl.Way.run{}, Body.go{c, e, fs, 0n}, Tab.plain(t2), True{}}
    case Tpl{_, b, t2, _}:
      Tpl{Fl.Way.run{}, b, Tab.plain(t2), True{}}

def Tpl.count(t: Tpl) -> Nat:
  match t:
    case Tpl{_, _, t2, _}:
      Tab.vals(t2)

# Building closures
# -----------------

# the function or the thunk g, whose block has the template h, with the values vs
def Hold.val(h: Tpl, g: Nt.Fn) -> Fl.Val:
  match h:
    case Tpl{Fl.Way.fun{_}, _, _, _}:
      Fl.Val.fun{g, Fl.Val.nil{}}
    case _:
      Fl.Val.exp{g, Fl.Val.nil{}}

def Hold.op(h: Tpl, g: Nt.Fn, as: List<&2, Fl.Atom>) -> Fl.Op:
  match h:
    case Tpl{Fl.Way.fun{_}, _, _, _}:
      Fl.Op.fun{g, as}
    case _:
      Fl.Op.exp{g, as}

# s, once the code binds the closure i, whose node is nd
def St.held(+s: St, i: Nat, nd: Node) -> St:
  +t = St.tab(s)
  St.done(s, Tab.bind(Tab.put(t, i, Fl.Atom.loc{Tab.vals(t)}, nd)))

# what builds a closure, if anything, and the state after it
type Held is Data:
  Held{b: Maybe<&2, Bind>, s: St, w: World}

def Held.of(as: List<&2, Fl.Atom>, h: Tpl, g: Nt.Fn, +i: Nat, nd: Node, +s: St, w: World) -> Held:
  match as:
    case Nil{}:
      Held{None{}, St.done(s, Tab.put(St.tab(s), i, Fl.Atom.imm{Hold.val(h, g)}, nd)), w}
    case Con{a, rest}:
      Held{Some{Bind.op{Hold.op(h, g, Con{a, rest})}}, St.held(s, i, nd), w}

# Blocks
# ------

type Driven is Data:
  Driven{c: Maybe<&2, Fl.Code>, w: World, h: Chooser}

def Coded.driven(r: Coded, h: Chooser) -> Driven:
  match r:
    case Coded{c, w}:
      Driven{c, w, h}

def Driven.bind(b: Bind, r: Driven) -> Driven:
  match r:
    case Driven{Some{c}, w, h}:
      Driven{Some{Bind.code(b, c)}, w, h}
    case r0:
      r0

def Driven.held(b: Maybe<&2, Bind>, r: Driven) -> Driven:
  match b:
    case Some{b0}:
      Driven.bind(b0, r)
    case None{}:
      r

def Driven.guard(t: Nt.Num, a: Fl.Atom, no: Fl.Code, r: Driven) -> Driven:
  match r:
    case Driven{Some{c}, w, h}:
      Driven{Some{Fl.Code.num{t, a, c, no}}, w, h}
    case r0:
      r0

def Driven.fork.of(f: Fork, o: Fl.Code, c: Fl.Code, r: Driven) -> Driven:
  match r:
    case Driven{Some{d}, w, h}:
      Driven{Some{Fork.code(f, o, c, d)}, w, h}
    case r0:
      r0

def Driven.fork(f: Fork, o: Fl.Code, r: Driven, next: World -> Chooser -> Driven) -> Driven:
  match r:
    case Driven{Some{c}, w, h}:
      Driven.fork.of(f, o, c, next(w, h))
    case r0:
      r0

# Decisions
# ---------

type Chosen is Data:
  Chosen{yes: Bool, h: Chooser}

def Chosen.of(+yes: Bool, or: Oracle, k: List<&2, Word(8n)>, lg: List<&2, Choice>) -> Chosen:
  Chosen{yes, Chooser{or, Con{Choice{k, yes}, lg}}}

def Oracle.next(ok: Bool, n: Nat, g: Nat, z: Nat) -> Oracle:
  match ok:
    case True{}:
      Oracle.fuel{Nat.sub(n, 1n), Nat.sub(g, z)}
    case False{}:
      Oracle.fuel{n, g}

def Chooser.fuel(+ok: Bool, n: Nat, g: Nat, z: Nat, k: List<&2, Word(8n)>, lg: List<&2, Choice>) -> Chosen:
  Chosen.of(ok, Oracle.next(ok, n, g, z), k, lg)

# the next decision of an earlier run, which was about the same def
def Chooser.log(same: Bool, u: Bool, cs: List<&2, Choice>, k: List<&2, Word(8n)>, lg: List<&2, Choice>) -> Chosen:
  match same:
    case True{}:
      Chosen.of(u, Oracle.log{cs}, k, lg)
    case False{}:
      Chosen.of(False{}, Oracle.bad{}, k, lg)

# whether the oracle lets the code of the def k in: there is room for it, or it is in a copy of a walk
# down an array, which costs far more than its code when it has a call in it
def Oracle.lets(room: Bool, k: List<&2, Word(8n)>) -> Bool:
  match room:
    case True{}:
      True{}
    case False{}:
      Fc.Copy.back(k)

# whether the code of the def k, of the size z, goes in place of a call
def Chooser.ask(h: Chooser, +z: Nat, +k: List<&2, Word(8n)>) -> Chosen:
  match h:
    case Chooser{Oracle.fuel{+n, +g}, lg}:
      Chooser.fuel(Oracle.lets(Bool.and(Nat.is_lt(0n, n), Nat.is_le(z, g)), k), n, g, z, k, lg)
    case Chooser{Oracle.log{Con{Choice{j, u}, cs}}, lg}:
      Chooser.log(Sd.Name.is_eq(j, k), u, cs, k, lg)
    case Chooser{_, lg}:
      Chosen.of(False{}, Oracle.bad{}, k, lg)

def Chosen.go(r: Chosen, yes: St, no: St, next: St -> Chooser -> Driven) -> Driven:
  match r:
    case Chosen{True{}, h}:
      next(yes, h)
    case Chosen{False{}, h}:
      next(no, h)

# Shared states
# -------------

type Acted is Data:
  Acted{a: Act, w: World}

# at least how many acts are left when a path goes on with a copy of a block that it would
# go to with frames of its own: a copy saves no frames, and costs only code
def Recall.reserve(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, _, Cfg.Budget{_, n, _, _}, _, _, _}:
      n

# whether the path of s goes on with a copy, in place of a jump that saves its older frames
def Recall.copies.of(+recall_reserve: Nat, fs: List<&2, Fr>, w: World) -> Bool:
  match fs w:
    case Nil{} _:
      False{}
    case _ World{_, _, _, z, _}:
      Nat.is_lt(recall_reserve, z)

def Recall.copies.at(+frs_room: Nat, +recall_reserve: Nat, +s: St, w: World) -> Bool:
  Recall.copies.of(recall_reserve, Frs.older.at(frs_room, St.frames(s)), w)

def Recall.copies(~limits: Cfg.Limits, +s: St, w: World) -> Bool:
  Recall.copies.at(Cfg.limit(~Frs.room(limits)), Cfg.limit(~Recall.reserve(limits)), s, w)

# the path of s goes on with a copy, or to the block of the template t
def Recall.go.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, copy: Bool, +s: St, +t: Tpl, as: List<&2, Fl.Atom>, w: World) -> Acted:
  match copy:
    case True{}:
      Acted{Act.step{St.shared(s, False{})}, w}
    case False{}:
      Acted{Act.or(St.goto.at(abs_fuel, abs_limit, frs_room, s, t, as), u => Act.step{St.shared(s, False{})}), w}

def Recall.go(~limits: Cfg.Limits, copy: Bool, +s: St, +t: Tpl, as: List<&2, Fl.Atom>, w: World) -> Acted:
  Recall.go.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), copy, s, t, as, w)

# h: what is known of the template t of the state s. The first path goes on; the
# next ones go to its block
def Recall.hit(~limits: Cfg.Limits, h: Hit, +s: St, +t: Tpl, as: List<&2, Fl.Atom>, +w: World) -> Acted:
  match h:
    case Hit.none{}:
      Acted{Act.step{St.shared(s, False{})}, World.memo.at(Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), w, Tpl.hash(t), Memo.tpl{t, None{}})}
    case _:
      Recall.go.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), Recall.copies.at(Cfg.limit(~Frs.room(limits)), Cfg.limit(~Recall.reserve(limits)), s, w), s, t, as, w)

def Recall.boxes.at(+abs_fuel: Nat, +abs_limit: Nat, +frs_room: Nat, copy: Bool, +s: St, w: World) -> Acted:
  match copy:
    case True{}:
      Acted{Act.step{St.shared(s, False{})}, w}
    case False{}:
      Acted{Act.or(St.box.at(abs_fuel, abs_limit, frs_room, s), u => Act.step{St.shared(s, False{})}), w}

def Recall.boxes(~limits: Cfg.Limits, copy: Bool, +s: St, w: World) -> Acted:
  Recall.boxes.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), copy, s, w)

# the same when a jump cannot give the values as: only a template that came before, a
# round of a loop, goes into a frame; another path goes on where it is
def Recall.box(~limits: Cfg.Limits, h: Hit, +s: St, +t: Tpl, +w: World) -> Acted:
  match h:
    case Hit.none{}:
      Acted{Act.step{St.shared(s, False{})}, World.memo.at(Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), w, Tpl.hash(t), Memo.tpl{t, None{}})}
    case _:
      Recall.boxes.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Frs.room(limits)), Recall.copies.at(Cfg.limit(~Frs.room(limits)), Cfg.limit(~Recall.reserve(limits)), s, w), s, w)

def Recall.if(~limits: Cfg.Limits, few: Bool, +s: St, +t: Tpl, as: List<&2, Fl.Atom>, +w: World) -> Acted:
  match few:
    case True{}:
      Recall.hit(~limits, World.find.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Read.first(limits)), w, t), s, t, as, w)
    case False{}:
      Recall.box(~limits, World.find.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Read.first(limits)), w, t), s, t, w)

def Recall.made(~limits: Cfg.Limits, m: Made, +s: St, w: World) -> Acted:
  match m:
    case Made.ok{t, +as}:
      Recall.if(~limits, Nat.is_le(List.length(&2, Fl.Atom, as), Cfg.limit(~Jump.limit(limits))), s, t, as, w)
    case Made.miss{i, _}:
      Acted{Act.step{St.task(s, i)}, w}
    case Made.no{}:
      Acted{Act.step{St.shared(s, False{})}, w}

# r: s with the frames that its template has. Only a second path makes a template
def Recall.of(~limits: Cfg.Limits, there: Bool, +s: St, +r: St, w: World) -> Acted:
  match there:
    case False{}:
      Acted{Act.step{St.shared(s, False{})}, World.memo.at(Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), w, St.hash(r), Memo.raw{r})}
    case True{}:
      Recall.made(~limits, St.made.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), r), s, w)

# go on with the shared state s, or go to its block
def World.recall(~limits: Cfg.Limits, +s: St, +w: World) -> Acted:
  +r = St.topped.at(Cfg.limit(~Frs.room(limits)), s)
  Recall.of(~limits, World.has(w, St.hash(r)), s, r, w)

# Runs
# ----

# w, after one act more, when it may still do one
def World.tick(w: World) -> Maybe<&2, World>:
  match w:
    case World{u, ms, td, 1n+z, pl}:
      Some{World{u, ms, td, z, pl}}
    case _:
      None{}

def World.act(~limits: Cfg.Limits, w: Maybe<&2, World>, cx: Ctx, s: St, w0: World) -> Acted:
  match w:
    case Some{w1}:
      Acted{St.act(~limits, cx, s), w1}
    case None{}:
      Acted{Act.fail{}, w0}

def World.next(~limits: Cfg.Limits, cx: Ctx, s: St, +w: World) -> Acted:
  World.act(~limits, World.tick(w), cx, s, w)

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

def Drive.guess(~limits: Cfg.Limits, n: Nat, +cx: Ctx, a: Act) -> Maybe<&2, Nat>:
  match n a:
    case _ Act.fields{i}:
      Some{i}
    case 1n+p Act.step{s}:
      Drive.guess(~limits, p, cx, St.act(~limits, cx, s))
    case 1n+p Act.bind{_, s}:
      Drive.guess(~limits, p, cx, St.act(~limits, cx, s))
    case 1n+p Act.hold{_, _, i, nd, s}:
      Drive.guess(~limits, p, cx, St.act(~limits, cx, St.held(s, i, nd)))
    case 1n+p Act.guard{_, _, s}:
      Drive.guess(~limits, p, cx, St.act(~limits, cx, s))
    case 1n+p Act.fork{_, h, _}:
      Drive.guess(~limits, p, cx, St.act(~limits, cx, h))
    case 1n+p Act.shape{_, _, _, _, _, _, _, g}:
      Drive.guess(~limits, p, cx, St.act(~limits, cx, g))
    case 1n+p Act.ask{_, _, s, _}:
      Drive.guess(~limits, p, cx, St.act(~limits, cx, s))
    case 1n+p Act.memo{s}:
      Drive.guess(~limits, p, cx, St.act(~limits, cx, St.shared(s, False{})))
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

def Placed.held(r: Placed, cx: Ctx, h: Tpl, as: List<&2, Fl.Atom>, i: Nat, nd: Node, s: St) -> Held:
  match r:
    case Placed{u, w}:
      Held.of(as, h, Ctx.fn(cx, u), i, nd, s, w)

def Held.then(r: Held, next: Maybe<&2, Bind> -> St -> World -> Driven) -> Driven:
  match r:
    case Held{b, s, w}:
      next(b, s, w)

# w, where the plain version of the block at hand has the number p, if any
def World.plain(w: World, p: Maybe<&2, Nat>) -> World:
  match w:
    case World{u, ms, td, z, _}:
      World{u, ms, td, z, p}

def Plain.code(cx: Ctx, u: Nat, t: Tpl) -> Fl.Code:
  Fl.Code.jump{Ctx.fn(cx, u), Levels.of(Tpl.count(t), 0n)}

def Plain.new(r: Placed, cx: Ctx, t: Tpl, next: Fl.Code -> World -> Driven) -> Driven:
  match r:
    case Placed{+u, w}:
      next(Plain.code(cx, u, t), World.plain(w, Some{u}))

# go on with the jump back to the start of the block at hand, whose template is
# t, in its plain version
def Plain.jump.at(+abs_fuel: Nat, +abs_limit: Nat, +memos_limit: Nat, +read_first: Nat, w: World, cx: Ctx, +t: Tpl, next: Fl.Code -> World -> Driven) -> Driven:
  match w:
    case World{u, ms, td, z, Some{+p}}:
      next(Plain.code(cx, p, t), World{u, ms, td, z, Some{p}})
    case w0:
      Plain.new(World.place.at(abs_fuel, abs_limit, memos_limit, read_first, w0, Tpl.plain(t)), cx, t, next)

def Plain.jump(~limits: Cfg.Limits, w: World, cx: Ctx, +t: Tpl, next: Fl.Code -> World -> Driven) -> Driven:
  Plain.jump.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), w, cx, t, next)

def Guess.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, _, Cfg.Budget{_, _, n, _}, _, _, _}:
      n

# the code that does r and what follows, in the block of the template t; n: at
# most how many acts on a path
def Drive.run(~limits: Cfg.Limits, n: Nat, +cx: Ctx, +t: Tpl, r: Acted, +h: Chooser) -> Driven:
  match n r:
    case _ Acted{Act.end{ps, e}, w}:
      Coded.driven(End.code(~limits, e, ps, cx, w), h)
    case 1n+p Acted{Act.step{s}, w}:
      Drive.run(~limits, p, cx, t, World.next(~limits, cx, s, w), h)
    case 1n+p Acted{Act.bind{b, s}, w}:
      Driven.bind(b, Drive.run(~limits, p, cx, t, World.next(~limits, cx, s, w), h))
    case 1n+p Acted{Act.hold{+f, as, i, nd, s}, w}:
      Held.then(Placed.held(World.place(~limits, w, f), cx, f, as, i, nd, s), b => s2 => w2 => Driven.held(b, Drive.run(~limits, p, cx, t, World.next(~limits, cx, s2, w2), h)))
    case 1n+p Acted{Act.guard{u, a, s}, w}:
      Plain.jump(~limits, w, cx, t, c => w2 => Driven.guard(u, a, c, Drive.run(~limits, p, cx, t, World.next(~limits, cx, s, w2), h)))
    case 1n+p Acted{Act.ask{z, k, yes, no}, w}:
      Chosen.go(Chooser.ask(h, z, k), yes, no, s => h2 => Drive.run(~limits, p, cx, t, World.next(~limits, cx, s, w), h2))
    case 1n+p Acted{Act.memo{s}, w}:
      Drive.run(~limits, p, cx, t, World.recall(~limits, s, w), h)
    case 1n+(+p) Acted{Act.shape{+a, +k, +x, +y, +z, +s, +m, +g}, +w}:
      Shape.then(Drive.guess(~limits, Cfg.limit(~Guess.limit(limits)), cx, St.act(~limits, cx, St.opened(s, y, z, k))),
        +r => Plain.jump(~limits, w, cx, t, o => w1 => Driven.fork(Fork.arm{a, k, r}, o, Drive.run(~limits, p, cx, t, World.next(~limits, cx, St.shaped(s, a, k, x, y, z, r), w1), h),
          w2 => h2 => Drive.run(~limits, p, cx, t, World.next(~limits, cx, m, w2), h2))),
        u => Drive.run(~limits, p, cx, t, World.next(~limits, cx, g, w), h))
    # K is stuck where a constructor has other fields than the ones that it asks for
    case 1n+(+p) Acted{Act.fork{+f, s, +m}, w}:
      Driven.fork(f, Fl.Code.stuck{}, Drive.run(~limits, p, cx, t, World.next(~limits, cx, s, w), h), w2 => h2 => Drive.run(~limits, p, cx, t, World.next(~limits, cx, m, w2), h2))
    case _ Acted{_, w}:
      Driven{None{}, w, h}

# Long runs of lists
# ------------------
#
# The naive code takes an environment list apart and builds another one value by
# value (open, con). So a def with many variables has runs of hundreds of these
# steps, and each one walks and copies the environment. Drive.fast has the
# environment of a run as an index of its levels.

type Tree is Data:
  Tree.leaf{s: Sym}
  # hi has the levels from m on, and lo those before m
  Tree.node{m: Nat, lo: Tree, hi: Tree}

# the z levels from b on
type Part is Data:
  Part{z: Nat, b: Nat, t: Tree}

# n levels; ps: the parts that have them, the last levels first
type Env is Data:
  Env{n: Nat, ps: List<&2, Part>}

def Tree.at(t: Tree, +i: Nat) -> Sym:
  match t:
    case Tree.leaf{s}:
      s
    case Tree.node{m, +lo, +hi}:
      Bit.pick(~Sym, Nat.is_le(m, i), u => Tree.at(hi, i), u => Tree.at(lo, i))

def Parts.at(ps: List<&2, Part>, +i: Nat) -> Sym:
  match ps:
    case Nil{}:
      Sym.nil()
    case Con{Part{_, b, +t}, +rest}:
      Bit.pick(~Sym, Nat.is_le(b, i), u => Tree.at(t, i), u => Parts.at(rest, i))

# ps, and then the z levels from b on, which are in t: two parts of one size become
# one
def Parts.add(ps: List<&2, Part>, +z: Nat, +b: Nat, +t: Tree) -> List<&2, Part>:
  match ps:
    case Nil{}:
      [Part{z, b, t}]
    case Con{Part{+y, +a, +s}, +rest}:
      Bit.pick(~List<&2, Part>, Nat.is_eq(y, z), u => Parts.add(rest, Nat.add(y, z), a, Tree.node{b, s, t}), u => Con{Part{z, b, t}, Con{Part{y, a, s}, rest}})

# as Syms.snoc
def Env.add(e: Env, s: Sym) -> Env:
  match e:
    case Env{+n, ps}:
      Env{1n+n, Parts.add(ps, 1n, n, Tree.leaf{s})}

# e, and then ss
def Env.adds(ss: List<&2, Sym>, e: Env) -> Env:
  match ss:
    case Nil{}:
      e
    case Con{s, rest}:
      Env.adds(rest, Env.add(e, s))

# the symbols of t, and then ss
def Tree.syms(t: Tree, ss: List<&2, Sym>) -> List<&2, Sym>:
  match t:
    case Tree.leaf{s}:
      Con{s, ss}
    case Tree.node{_, lo, hi}:
      Tree.syms(lo, Tree.syms(hi, ss))

def Parts.syms(ps: List<&2, Part>, ss: List<&2, Sym>) -> List<&2, Sym>:
  match ps:
    case Nil{}:
      ss
    case Con{Part{_, _, t}, rest}:
      Parts.syms(rest, Tree.syms(t, ss))

def Env.syms(e: Env) -> List<&2, Sym>:
  match e:
    case Env{_, ps}:
      Parts.syms(ps, Nil{})

# as Syms.at
def Env.at(e: Env, +i: Nat) -> Sym:
  match e:
    case Env{n, +ps}:
      Bit.pick(~Sym, Nat.is_lt(i, n), u => Parts.at(ps, i), u => Sym.nil())

# as Atom.sym
def Env.sym(e: Env, a: Cd.Atom) -> Sym:
  match a:
    case Cd.Atom.loc{i}:
      Env.at(e, i)
    case a0:
      Atom.sym(Nil{}, a0)

# whether the first n steps of c are of a run
def Code.lists(n: Nat, c: Cd.Code) -> Bool:
  match n c:
    case 0n _:
      True{}
    case 1n+p Cd.Code.open{_, d}:
      Code.lists(p, d)
    case 1n+p Cd.Code.con{_, _, d}:
      Code.lists(p, d)
    case _ _:
      False{}

# whether each step of a run from the environment e on does no more than the naive
# code: no name waits to be built, and the block stays (St.can_leave), since an
# environment with more symbols than ev never becomes ev
def St.walks.at(+block_limit: Nat, s: St, e: List<&2, Sym>) -> Bool:
  match s:
    case St{_, _, t, Mode{Nil{}, _, _, _, _, True{}, ev}}:
      Bool.any(Nat.is_lt(Tab.vals(t), block_limit),
        u => Nat.is_lt(List.length(&2, Sym, Maybe.default(&2, List<&2, Sym>, ev, Nil{})), List.length(&2, Sym, e)))
    case _:
      False{}

def St.walks(~limits: Cfg.Limits, s: St, e: List<&2, Sym>) -> Bool:
  St.walks.at(Cfg.limit(~Block.limit(limits)), s, e)

# what Drive.fast goes on with. n: how many steps of Drive.run are left
type Pace is Data:
  Pace.act{n: Nat, a: Act, w: World}
  # an act of the state s in a run, with the code c and the environment e
  Pace.walk{n: Nat, c: Cd.Code, e: Env, s: St, w: World}

def Pace.of(n: Nat, r: Acted) -> Pace:
  match r:
    case Acted{a, w}:
      Pace.act{n, a, w}

# w: the world after one act more, when it may do one; w0: before it
def Pace.tick(w: Maybe<&2, World>, n: Nat, w0: World, next: World -> Pace) -> Pace:
  match w:
    case Some{w1}:
      next(w1)
    case None{}:
      Pace.act{n, Act.fail{}, w0}

# an act of the state s, whose code is c and whose environment is e; ok: in a run
def Pace.start(~limits: Cfg.Limits, ok: Bool, n: Nat, c: Cd.Code, e: List<&2, Sym>, cx: Ctx, s: St, w: World) -> Pace:
  match ok:
    case True{}:
      Pace.walk{n, c, Env.adds(e, Env{0n, Nil{}}), s, w}
    case False{}:
      Pace.act{n, St.act(~limits, cx, s), w}

# an act of the state s, which does r next. An index pays from 7 steps on
def Pace.run(~limits: Cfg.Limits, r: Run, n: Nat, cx: Ctx, +s: St, w: World) -> Pace:
  match r:
    case Run.code{Cd.Code.open{a, +d}, +e}:
      Pace.start(~limits, Bool.all(Code.lists(6n, d), u => St.walks.at(Cfg.limit(~Block.limit(limits)), s, e)), n, Cd.Code.open{a, d}, e, cx, s, w)
    case Run.code{Cd.Code.con{a, b, +d}, +e}:
      Pace.start(~limits, Bool.all(Code.lists(6n, d), u => St.walks.at(Cfg.limit(~Block.limit(limits)), s, e)), n, Cd.Code.con{a, b, d}, e, cx, s, w)
    case _:
      Pace.act{n, St.act(~limits, cx, s), w}

# Steps that only move values
# ---------------------------
#
# Three of four steps only move values between the environment and the frames. Pace.loop
# does them one after the other with the parts of the state at hand, and makes a state
# only for what comes after them.

def World.left(w: World) -> Nat:
  match w:
    case World{_, _, _, z, _}:
      z

# w, when z acts are left
def World.at(w: World, z: Nat) -> World:
  match w:
    case World{u, ms, td, _, pl}:
      World{u, ms, td, z, pl}

# no name waits to be built, and the block has done a step
def Mode.runs(o: Mode) -> Bool:
  match o:
    case Mode{Nil{}, _, _, _, _, True{}, _}:
      True{}
    case _:
      False{}

def Sym.opened(~T: Data, p: Sym, f: Sym -> Sym -> T, g: Unit -> T) -> T:
  match p:
    case Sym.con{a, b}:
      f(a, b)
    case _:
      g(Unit{})

# the first frame, when only one path comes to it, and the others
def Frs.first(~T: Data, fs: List<&2, Fr>, f: Cd.Code -> List<&2, Sym> -> List<&2, Fr> -> T, g: Unit -> T) -> T:
  match fs:
    case Con{Fr{c, vs, Mark.one{}}, rest}:
      f(c, vs, rest)
    case _:
      g(Unit{})

def Syms.with(~T: Data, +e: List<&2, Sym>, f: List<&2, Sym> -> T) -> T:
  f(e)

# the act of the code c with the environment e
def Pace.stop(~limits: Cfg.Limits, n: Nat, z: Nat, +c: Cd.Code, +cx: Ctx, +e: List<&2, Sym>, +fs: List<&2, Fr>, +t: Tab, +o: Mode, w: World) -> Pace:
  Pace.act{n, St.code(~limits, c, cx, St{Run.code{c, e}, fs, t, o}, e), World.at(w, z)}

# the same at the start of a long run of lists
def Pace.list(~limits: Cfg.Limits, n: Nat, z: Nat, +c: Cd.Code, +cx: Ctx, +e: List<&2, Sym>, +fs: List<&2, Fr>, +t: Tab, +o: Mode, w: World) -> Pace:
  Pace.start(~limits, St.walks.at(Cfg.limit(~Block.limit(limits)), St{Run.code{c, e}, fs, t, o}, e), n, c, e, cx, St{Run.code{c, e}, fs, t, o}, World.at(w, z))

# the same after the steps that only move values. z: how many acts are left after this one
def Pace.loop(~limits: Cfg.Limits, n: Nat, z: Nat, c: Cd.Code, +cx: Ctx, +e: List<&2, Sym>, +fs: List<&2, Fr>, +t: Tab, +o: Mode, +w: World) -> Pace:
  match n z c:
    case 1n+(+p) 1n+(+q) Cd.Code.cut{+as, +d}:
      Bit.pick(~Pace, Mode.is_shared(o), u => Pace.stop(~limits, 1n+p, 1n+q, Cd.Code.cut{as, d}, cx, e, fs, t, o, w), u => Pace.loop(~limits, p, q, d, cx, Atom.syms(e, as), fs, t, o, w))
    case 1n+(+p) 1n+(+q) Cd.Code.open{+a, +d}:
      Bit.pick(~Pace, Code.lists(6n, d), u => Pace.list(~limits, 1n+p, 1n+q, Cd.Code.open{a, d}, cx, e, fs, t, o, w),
        u => Sym.opened(~Pace, Atom.sym(e, a), x => y => Pace.loop(~limits, p, q, d, cx, Syms.append(e, [x, y]), fs, t, o, w), u => Pace.stop(~limits, 1n+p, 1n+q, Cd.Code.open{a, d}, cx, e, fs, t, o, w)))
    case 1n+(+p) 1n+(+q) Cd.Code.con{+a, +b, +d}:
      Bit.pick(~Pace, Code.lists(6n, d), u => Pace.list(~limits, 1n+p, 1n+q, Cd.Code.con{a, b, d}, cx, e, fs, t, o, w),
        u => Pace.loop(~limits, p, q, d, cx, Syms.snoc(e, Sym.con{Atom.sym(e, a), Atom.sym(e, b)}), fs, t, o, w))
    case 1n+(+p) 1n+(+q) Cd.Code.push{+f, +as, +d}:
      Pace.loop(~limits, p, q, d, cx, e, Con{Fr{f, Atom.syms(e, as), Mark.one{}}, fs}, t, Mode.framed(o), w)
    case 1n+(+p) 1n+(+q) Cd.Code.ret{+a}:
      Frs.first(~Pace, fs, f => vs => rest => Syms.with(~Pace, Syms.snoc(vs, Atom.sym(e, a)), +k => Pace.loop(~limits, p, q, f, cx, k, rest, t, Mode.enter(o, Mode.is_shared(o), k), w)),
        u => Pace.stop(~limits, 1n+p, 1n+q, Cd.Code.ret{a}, cx, e, fs, t, o, w))
    case +n0 +z0 +c0:
      Pace.stop(~limits, n0, z0, c0, cx, e, fs, t, o, w)

def Pace.pick(~limits: Cfg.Limits, ok: Bool, n: Nat, z: Nat, +c: Cd.Code, +cx: Ctx, +e: List<&2, Sym>, +fs: List<&2, Fr>, +t: Tab, +o: Mode, w: World) -> Pace:
  match ok:
    case True{}:
      Pace.loop(~limits, n, z, c, cx, e, fs, t, o, w)
    case False{}:
      Pace.run(~limits, Run.code{c, e}, n, cx, St{Run.code{c, e}, fs, t, o}, World.at(w, z))

# an act of the state s, after which z are left
def Pace.from(~limits: Cfg.Limits, z: Nat, n: Nat, cx: Ctx, s: St, w: World) -> Pace:
  match s:
    case St{Run.code{+c, +e}, +fs, +t, +o}:
      Pace.pick(~limits, Bool.all(Mode.runs(o), u => Nat.is_lt(Tab.vals(t), Cfg.limit(~Block.limit(limits)))), n, z, c, cx, e, fs, t, o, w)
    case s0:
      Pace.act{n, St.act(~limits, cx, s0), World.at(w, z)}

def Pace.next.if(~limits: Cfg.Limits, z: Nat, n: Nat, cx: Ctx, s: St, w: World) -> Pace:
  match z:
    case 0n:
      Pace.act{n, Act.fail{}, w}
    case 1n+q:
      Pace.from(~limits, q, n, cx, s, w)

# as World.next
def Pace.next(~limits: Cfg.Limits, n: Nat, cx: Ctx, s: St, +w: World) -> Pace:
  Pace.next.if(~limits, World.left(w), n, cx, s, w)

# the same in a run, after a step to the code c with the environment e
def Pace.go(~limits: Cfg.Limits, +n: Nat, +c: Cd.Code, +e: Env, cx: Ctx, +s: St, +w: World) -> Pace:
  Pace.tick(World.tick(w), n, w, +w1 =>
    Bit.pick(~Pace, Code.lists(1n, c), u => Pace.walk{n, c, e, s, w1}, u => Pace.act{n, St.act(~limits, cx, St.as(s, Run.code{c, Env.syms(e)})), w1}))

def Pace.open(~limits: Cfg.Limits, n: Nat, p: Sym, c: Cd.Code, e: Env, cx: Ctx, s: St, w: World) -> Pace:
  match p:
    case Sym.con{a, b}:
      Pace.go(~limits, n, c, Env.add(Env.add(e, a), b), cx, s, w)
    case _:
      Pace.act{n, Act.fail{}, w}

# a step of a run (St.code)
def Pace.step(~limits: Cfg.Limits, n: Nat, c: Cd.Code, +e: Env, cx: Ctx, s: St, w: World) -> Pace:
  match c:
    case Cd.Code.open{a, d}:
      Pace.open(~limits, n, Env.sym(e, a), d, e, cx, s, w)
    case Cd.Code.con{a, b, d}:
      Pace.go(~limits, n, d, Env.add(e, Sym.con{Env.sym(e, a), Env.sym(e, b)}), cx, s, w)
    case _:
      Pace.act{n, Act.fail{}, w}

# as Drive.run, which is the simple form for the proofs. m: no less than the steps that r
# has left
def Drive.fast(~limits: Cfg.Limits, m: Nat, +cx: Ctx, +t: Tpl, r: Pace, +h: Chooser) -> Driven:
  match m r:
    case _ Pace.act{_, Act.end{ps, e}, w}:
      Coded.driven(End.code(~limits, e, ps, cx, w), h)
    case 1n+l Pace.act{1n+p, Act.step{s}, w}:
      Drive.fast(~limits, l, cx, t, Pace.next(~limits, p, cx, s, w), h)
    case 1n+l Pace.act{1n+p, Act.bind{b, s}, w}:
      Driven.bind(b, Drive.fast(~limits, l, cx, t, Pace.next(~limits, p, cx, s, w), h))
    case 1n+l Pace.act{1n+p, Act.hold{+f, as, i, nd, s}, w}:
      Held.then(Placed.held(World.place(~limits, w, f), cx, f, as, i, nd, s), b => s2 => w2 => Driven.held(b, Drive.fast(~limits, l, cx, t, Pace.next(~limits, p, cx, s2, w2), h)))
    case 1n+l Pace.act{1n+p, Act.guard{u, a, s}, w}:
      Plain.jump(~limits, w, cx, t, c => w2 => Driven.guard(u, a, c, Drive.fast(~limits, l, cx, t, Pace.next(~limits, p, cx, s, w2), h)))
    case 1n+l Pace.act{1n+p, Act.ask{z, k, yes, no}, w}:
      Chosen.go(Chooser.ask(h, z, k), yes, no, s => h2 => Drive.fast(~limits, l, cx, t, Pace.next(~limits, p, cx, s, w), h2))
    case 1n+l Pace.act{1n+p, Act.memo{s}, w}:
      Drive.fast(~limits, l, cx, t, Pace.of(p, World.recall(~limits, s, w)), h)
    case 1n+(+l) Pace.act{1n+(+p), Act.shape{+a, +k, +x, +y, +z, +s, +m2, +g}, +w}:
      Shape.then(Drive.guess(~limits, Cfg.limit(~Guess.limit(limits)), cx, St.act(~limits, cx, St.opened(s, y, z, k))),
        +r => Plain.jump(~limits, w, cx, t, o => w1 => Driven.fork(Fork.arm{a, k, r}, o, Drive.fast(~limits, l, cx, t, Pace.next(~limits, p, cx, St.shaped(s, a, k, x, y, z, r), w1), h),
          w2 => h2 => Drive.fast(~limits, l, cx, t, Pace.next(~limits, p, cx, m2, w2), h2))),
        u => Drive.fast(~limits, l, cx, t, Pace.next(~limits, p, cx, g, w), h))
    case 1n+(+l) Pace.act{1n+(+p), Act.fork{+f, s, +m2}, w}:
      Driven.fork(f, Fl.Code.stuck{}, Drive.fast(~limits, l, cx, t, Pace.next(~limits, p, cx, s, w), h), w2 => h2 => Drive.fast(~limits, l, cx, t, Pace.next(~limits, p, cx, m2, w2), h2))
    case 1n+l Pace.walk{1n+p, c, e, s, w}:
      Drive.fast(~limits, l, cx, t, Pace.step(~limits, p, c, e, cx, s, w), h)
    case _ Pace.walk{_, _, _, _, w}:
      Driven{None{}, w, h}
    case _ Pace.act{_, _, w}:
      Driven{None{}, w, h}

# Rounds
# ------
#
# The code of a template can ask for more templates: these wait for the next
# round.

# the blocks so far, the last one first; None{}: one of them failed
type Blocks is Data:
  Blocks{bs: Maybe<&2, List<&2, Fl.Block>>, w: World, h: Chooser}

# whether a block of n values has a plain version: a jump must give it its values
def Plain.fits.at(+jump_limit: Nat, sl: Bool, n: Nat) -> Bool:
  Bool.and(Bool.not(sl), Nat.is_le(n, jump_limit))

def Plain.fits(~limits: Cfg.Limits, sl: Bool, n: Nat) -> Bool:
  Plain.fits.at(Cfg.limit(~Jump.limit(limits)), sl, n)

def First.if(ok: Bool, i: Nat, rest: List<&2, Sym>) -> List<&2, Sym>:
  match ok:
    case True{}:
      Con{Sym.nam{i}, rest}
    case False{}:
      rest

def First.con(at: Maybe<&2, Fl.Atom>, i: Nat, lo: Nat, hi: Nat, rest: List<&2, Sym>) -> List<&2, Sym>:
  match at:
    case Some{Fl.Atom.loc{+j}}:
      First.if(Bool.and(Nat.is_le(lo, j), Nat.is_lt(j, hi)), i, rest)
    case _:
      rest

# the names of the entries es that are one of the values from lo to hi, without hi; m:
# how many entries there are
def Ent.place.of(e: Maybe<&2, Ent>) -> Maybe<&2, Fl.Atom>:
  match e:
    case Some{Ent{at, _, _, _}}:
      at
    case None{}:
      None{}

def Ents.first.go(m: Nat, +es: Tr.Tree<Maybe<&2, Ent>>, +lo: Nat, +hi: Nat) -> List<&2, Sym>:
  match m:
    case 1n+(+i):
      First.con(Ent.place.of(Tn.Tree.nat.get(~Ent, es, i)), i, lo, hi, Ents.first.go(i, es, lo, hi))
    case 0n:
      Nil{}

def Ents.first(+es: Tr.Tree<Maybe<&2, Ent>>, m: Nat, +lo: Nat, +hi: Nat) -> List<&2, Sym>:
  Ents.first.go(m, es, lo, hi)

# the names of the first n values that a block of the way w captured. A frame's block
# ignores the value that it waited for
def Tab.first(t: Tab, w: Fl.Way, n: Nat) -> List<&2, Sym>:
  match t w:
    case Tab{es, m, _} Fl.Way.frame{}:
      Ents.first(es, m, 1n, 1n+n)
    case Tab{es, m, _} _:
      Ents.first(es, m, 0n, n)

# the state that starts the code c with the environment e, for the frames fs. ev:
# the values that K holds for it; sl and pl as in Mode.new
def Go.start(c: Cd.Code, e: List<&2, Sym>, ev: List<&2, Sym>, fs: List<&2, Fr>, t: Tab, sl: Bool, pl: Bool) -> St:
  St{Run.code{c, e}, fs, t, Mode.new(sl, pl, Some{ev})}

def Fun.start(c: Cd.Code, +e: List<&2, Sym>, t: Tab, sl: Bool, pl: Bool) -> St:
  Go.start(c, e, e, Nil{}, t, sl, pl)

def Pap.start(c: Maybe<&2, Cd.Code>, p: Sym, t: Tab, sl: Bool, pl: Bool) -> Maybe<&2, St>:
  match c:
    case Some{c0}:
      Some{Fun.start(c0, [p], t, sl, pl)}
    case None{}:
      None{}

# the state that a block starts with
def Body.start(b: Body, w: Fl.Way, +cx: Ctx, +t: Tab, sl: Bool, pl: Bool) -> Maybe<&2, St>:
  match b:
    case Body.fun{f, vs}:
      Some{Fun.start(f, Syms.snoc(vs, Sym.nam{0n}), t, sl, pl)}
    case Body.pap{+k, d, p}:
      Pap.start(Ctx.code(cx, Ctx.info(cx, k), k), Args.snoc(p, d, Sym.nam{0n}), t, sl, pl)
    case Body.args{+k, p}:
      Pap.start(Ctx.code(cx, Ctx.info(cx, k), k), p, t, sl, pl)
    case Body.frs{fs}:
      Some{St{Run.val{Sym.nam{0n}}, fs, t, Mode.new(sl, pl, None{})}}
    case Body.go{c, e, fs, n}:
      Some{Go.start(c, e, Tab.first(t, w, n), fs, t, sl, pl)}

def Tpl.start.at(+jump_limit: Nat, t: Tpl, cx: Ctx) -> Maybe<&2, St>:
  match t:
    case Tpl{w, b, +t2, +sl}:
      Body.start(b, w, cx, t2, sl, Plain.fits.at(jump_limit, sl, Tab.vals(t2)))

def Tpl.start(~limits: Cfg.Limits, t: Tpl, cx: Ctx) -> Maybe<&2, St>:
  Tpl.start.at(Cfg.limit(~Jump.limit(limits)), t, cx)

def Tpl.block(t: Tpl, f: Nt.Fn, c: Fl.Code) -> Fl.Block:
  match t:
    case Tpl{w, _, t2, _}:
      Fl.Block{f, w, Tab.vals(t2), c}

def Driven.block(r: Driven, b: Fl.Code -> Fl.Block, bs: List<&2, Fl.Block>, next: List<&2, Fl.Block> -> World -> Chooser -> Blocks) -> Blocks:
  match r:
    case Driven{Some{c}, w, h}:
      next(Con{b(c), bs}, w, h)
    case Driven{None{}, w, h}:
      Blocks{None{}, w, h}

# at most how many steps there are on a path that may do z acts: after an act there
# can be a look into the memos (World.recall)
def Drive.depth(+z: Nat) -> Nat:
  Nat.add(2n, Nat.add(z, z))

def Tpl.drive.of(~limits: Cfg.Limits, s: Maybe<&2, St>, +cx: Ctx, t: Tpl, +w: World, h: Chooser) -> Driven:
  match s:
    case Some{s0}:
      +n = Drive.depth(World.left(w))
      Drive.fast(~limits, n, cx, t, Pace.next(~limits, n, cx, s0, World.plain(w, None{})), h)
    case None{}:
      Driven{None{}, w, h}

# the code of the template t
def Tpl.drive(~limits: Cfg.Limits, +t: Tpl, +cx: Ctx, w: World, h: Chooser) -> Driven:
  Tpl.drive.of(~limits, Tpl.start.at(Cfg.limit(~Jump.limit(limits)), t, cx), cx, t, w, h)

# the block f of the template t
def Tpl.run(~limits: Cfg.Limits, +t: Tpl, +cx: Ctx, f: Nt.Fn, bs: List<&2, Fl.Block>, w: World, h: Chooser, next: List<&2, Fl.Block> -> World -> Chooser -> Blocks) -> Blocks:
  Driven.block(Tpl.drive(~limits, t, cx, w, h), c => Tpl.block(t, f, c), bs, next)

def Todos.run(~limits: Cfg.Limits, td: List<&2, Todo>, +cx: Ctx, bs: List<&2, Fl.Block>, w: World, h: Chooser) -> Blocks:
  match td:
    case Nil{}:
      Blocks{Some{bs}, w, h}
    case Con{Todo{u, t}, +rest}:
      Tpl.run(~limits, t, cx, Ctx.fn(cx, u), bs, w, h, bs2 => w2 => h2 => Todos.run(~limits, rest, cx, bs2, w2, h2))

def Todos.rev(td: List<&2, Todo>, r: List<&2, Todo>) -> List<&2, Todo>:
  match td:
    case Nil{}:
      r
    case Con{x, rest}:
      Todos.rev(rest, Con{x, r})

def Rounds.if(more: Bool, bs: List<&2, Fl.Block>, w: World, h: Chooser, next: List<&2, Fl.Block> -> World -> Chooser -> Blocks) -> Blocks:
  match more:
    case True{}:
      next(bs, w, h)
    case False{}:
      Blocks{Some{bs}, w, h}

# the blocks from the number u on, which have no code yet
def Todos.new(w: World, u: Nat) -> List<&2, Todo>:
  match w:
    case World{m, _, td, _, _}:
      Todos.rev(List.take(&2, Todo, td, Nat.sub(m, u)), Nil{})

def World.count(w: World) -> Nat:
  match w:
    case World{u, _, _, _, _}:
      u

# write the blocks from the number u on, and those that they ask for; n: at most
# how many rounds
def Rounds.run(~limits: Cfg.Limits, n: Nat, +cx: Ctx, +u: Nat, b: Blocks) -> Blocks:
  match n b:
    case 1n+p Blocks{Some{bs}, +w, h}:
      Rounds.if(Nat.is_lt(u, World.count(w)), bs, w, h,
        bs2 => +w2 => h2 => Rounds.run(~limits, p, cx, World.count(w2), Todos.run(~limits, Todos.new(w2, u), cx, bs2, w2, h2)))
    case 0n Blocks{_, w, h}:
      Blocks{None{}, w, h}
    case _ b0:
      b0

# Calls of a def
# --------------
#
# The first block takes all the arguments that a call gives (Flat).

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

def Does.op(d: Fc.Does, +x: Fl.Atom, +y: Fl.Atom) -> Fl.Op:
  match d:
    case Fc.Does.prim{p}:
      Fl.Op.prim{p, x, y}
    case Fc.Does.rel{r, flip, neg}:
      Rel.code(r, flip, neg, x, y)
    # Does.code makes the two operations of this one
    case Fc.Does.cmp{}:
      Fl.Op.pick{Nt.Rel.eq{}, x, y, Fl.Atom.imm{Fl.Val.nullary(Nt.Name.eq())}, Fl.Atom.imm{Fl.Val.nullary(Nt.Name.gt())}}
    case Fc.Does.zero{}:
      Rel.code(Nt.Rel.eq{}, False{}, False{}, x, Fl.Atom.imm{Fl.Val.u32{0}})
    case Fc.Does.max{}:
      Fl.Op.pick{Nt.Rel.lt{}, x, y, y, x}
    case Fc.Does.min{}:
      Fl.Op.pick{Nt.Rel.lt{}, x, y, x, y}
    # and the others of this one
    case Fc.Does.divmod{}:
      Fl.Op.prim{Nt.Prim.nat_div{}, x, y}

# the last one of n values
def Last.atom(n: Nat) -> Fl.Atom:
  Fl.Atom.loc{Nat.sub(n, 1n)}

# end with what d gives for the first of n values and the last one
def Does.code(d: Fc.Does, +n: Nat) -> Fl.Code:
  match d:
    case Fc.Does.cmp{}:
      Fl.Code.op{Does.op(Fc.Does.cmp{}, Fl.Atom.loc{0n}, Last.atom(n)),
        Fl.Code.op{Fl.Op.pick{Nt.Rel.lt{}, Fl.Atom.loc{0n}, Last.atom(n), Fl.Atom.imm{Fl.Val.nullary(Nt.Name.lt())}, Fl.Atom.loc{n}}, Fl.Code.ret{Fl.Atom.loc{1n+n}}}}
    case Fc.Does.divmod{}:
      Fl.Code.op{Does.op(Fc.Does.divmod{}, Fl.Atom.loc{0n}, Last.atom(n)), Fl.Code.op{Fl.Op.prim{Nt.Prim.nat_mod{}, Fl.Atom.loc{0n}, Last.atom(n)},
        Fl.Code.op{Fl.Op.ctor{Nt.Name.tuple(), [Fl.Atom.loc{n}, Fl.Atom.loc{1n+n}]}, Fl.Code.ret{Fl.Atom.loc{2n+n}}}}}
    case d0:
      Fl.Code.op{Does.op(d0, Fl.Atom.loc{0n}, Last.atom(n)), Fl.Code.ret{Fl.Atom.loc{n}}}

# the first block of a def that is the arithmetic d on numbers of the kinds ts;
# r: the block of its own code, which gets the same n values
def Arith.worker(r: Placed, ts: List<&2, Nt.Num>, d: Fc.Does, +cx: Ctx, +n: Nat, h: Chooser) -> Blocks:
  match r:
    case Placed{u, w}:
      Blocks{Some{[Fl.Block{Ctx.fn(cx, 0n), Fl.Way.run{}, n, Guards.code(ts, 0n, Fl.Code.jump{Ctx.fn(cx, u), Levels.of(n, 0n)}, Does.code(d, n))}]}, w, h}

# the first block of a def, whose template is t
def Tpl.first(~limits: Cfg.Limits, t: Tpl, +cx: Ctx, w: World, h: Chooser) -> Blocks:
  Tpl.run(~limits, t, cx, Ctx.fn(cx, 0n), Nil{}, w, h, bs => w2 => h2 => Blocks{Some{bs}, w2, h2})

# i: what is known of the def
def Worker.run(~limits: Cfg.Limits, i: Fc.Info, +t: Tpl, +cx: Ctx, w: World, h: Chooser) -> Blocks:
  match i:
    case Fc.Info{_, _, _, Some{Fc.Arith{ts, d}}, _}:
      Arith.worker(World.place(~limits, w, t), ts, d, cx, Tpl.count(t), h)
    # how many bits a Word has, only a call can say
    case _:
      Tpl.first(~limits, t, cx, w, h)

def Def.world(u: Nat, z: Nat) -> World:
  World{u, Memos.none{}, Nil{}, z, None{}}

# the block that starts the def d. ds: the arguments that its calls give
def Def.entry(+ds: List<&2, Bool>, c: Cd.Code) -> Tpl:
  +n = List.length(&2, Bool, ds)
  Tpl{Fl.Way.run{}, Body.go{c, [Args.zip(ds, Sym.nams(n, 0n))], Nil{}, n}, Tab.args(n), False{}}

def Info.ds(i: Fc.Info) -> List<&2, Bool>:
  match i:
    case Fc.Info{ds, _, _, _, _}:
      ds

def Def.code(d: Cd.Def) -> Cd.Code:
  match d:
    case Cd.Def.fun{_, _, c}:
      c
    case Cd.Def.run{_, c}:
      c

# the code that tests whether the values from i on are of the kinds ks: c when they are, else no
def Kinds.code(ks: Kinds(), +i: Nat, +no: Fl.Code, c: Fl.Code) -> Fl.Code:
  match ks:
    case Nil{}:
      c
    case Con{Some{t}, rest}:
      Fl.Code.num{t, Fl.Atom.loc{i}, Kinds.code(rest, 1n+i, no, c), no}
    case Con{None{}, rest}:
      Kinds.code(rest, 1n+i, no, c)

# u: the block that knows the n arguments; r: its plain version, for all others
def Loop.block(r: Placed, u: Nat, ks: Kinds(), +cx: Ctx, +n: Nat, h: Chooser) -> Blocks:
  match r:
    case Placed{v, w}:
      +as = Levels.of(n, 0n)
      Blocks{Some{[Fl.Block{Ctx.fn(cx, 0n), Fl.Way.run{}, n, Kinds.code(ks, 0n, Fl.Code.jump{Ctx.fn(cx, v), as}, Fl.Code.jump{Ctx.fn(cx, u), as})}]}, w, h}

def Loop.placed.at(+abs_fuel: Nat, +abs_limit: Nat, +memos_limit: Nat, +read_first: Nat, r: Placed, t: Tpl, ks: Kinds(), cx: Ctx, n: Nat, h: Chooser) -> Blocks:
  match r:
    case Placed{u, w}:
      Loop.block(World.place.at(abs_fuel, abs_limit, memos_limit, read_first, w, t), u, ks, cx, n, h)

def Loop.placed(~limits: Cfg.Limits, r: Placed, t: Tpl, ks: Kinds(), cx: Ctx, n: Nat, h: Chooser) -> Blocks:
  Loop.placed.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), r, t, ks, cx, n, h)

# the first block of the def k, whose loop knows that its arguments are of the kinds ks
def Loop.first.at(+abs_fuel: Nat, +abs_limit: Nat, +memos_limit: Nat, +read_first: Nat, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ks: Kinds(), cx: Ctx, w: World, h: Chooser) -> Blocks:
  Loop.placed.at(abs_fuel, abs_limit, memos_limit, read_first, World.place.at(abs_fuel, abs_limit, memos_limit, read_first, w, Loop.tpl(k, ds, ks)), Loop.plain(k, ds), ks, cx, List.length(&2, Bool, ds), h)

def Loop.first(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +ks: Kinds(), cx: Ctx, w: World, h: Chooser) -> Blocks:
  Loop.first.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), k, ds, ks, cx, w, h)

# Which loop
#
# A look at the code of a def, which finds its arguments that have to be numbers. It follows the
# lists of arguments, and the defs that can go in place of calls. An argument that also gets a list,
# or another argument that has to be no number, is none. When each round gets a number from a call,
# there is no loop: the block that calls does not know its kind, so each round would only test more.
# What the look finds is a choice: no proof looks at it.

# a value of the code: it is the argument i of the def, a list, or what a call gives that has a
# block of its own; of this one no kind is known
type Arg is Data:
  Arg.nam{i: Nat}
  Arg.con{a: Arg, b: Arg}
  Arg.call{}
  Arg.any{}

# ks: the kinds of numbers that the arguments have to be; n: at how many cases the look may still
# go; cs: the arguments of the calls of the def by itself
type Wish is Data:
  Wish{ks: Kinds(), n: Nat, cs: List<&2, Arg>}

# what a code ends with: the value that it gives, if it gives one
type Wished is Data:
  Wished{w: Wish, r: Maybe<&2, Arg>}

def Arg.at(es: List<&2, Arg>, i: Nat) -> Arg:
  match es i:
    case Con{x, _} 0n:
      x
    case Con{_, rest} 1n+p:
      Arg.at(rest, p)
    case Nil{} _:
      Arg.any{}

# es: the n values of the code, the last one first
def Arg.of(a: Cd.Atom, es: List<&2, Arg>, n: Nat) -> Arg:
  match a:
    case Cd.Atom.loc{i}:
      Arg.at(es, Nat.sub(n, 1n+i))
    case _:
      Arg.any{}

# the values of a frame or a closure, before those of r
def Args.of(as: List<&2, Cd.Atom>, +es: List<&2, Arg>, +n: Nat, r: List<&2, Arg>) -> List<&2, Arg>:
  match as:
    case Nil{}:
      r
    case Con{a, rest}:
      Args.of(rest, es, n, Con{Arg.of(a, es, n), r})

# the list of the arguments of a call
def Args.list(as: List<&2, Cd.Atom>, +es: List<&2, Arg>, +n: Nat) -> Arg:
  match as:
    case Nil{}:
      Arg.any{}
    case Con{a, rest}:
      Arg.con{Arg.of(a, es, n), Args.list(rest, es, n)}

def Args.any(n: Nat, es: List<&2, Arg>) -> List<&2, Arg>:
  match n:
    case 0n:
      es
    case 1n+p:
      Args.any(p, Con{Arg.any{}, es})

def Args.open(x: Arg, es: List<&2, Arg>) -> List<&2, Arg>:
  match x:
    case Arg.con{a, b}:
      Con{b, Con{a, es}}
    case _:
      Con{Arg.any{}, Con{Arg.any{}, es}}

# the argument i is a number of the kind t, if nothing else is known
def Kinds.set(ks: Kinds(), i: Nat, t: Nt.Num) -> Kinds():
  match ks i:
    case Con{None{}, rest} 0n:
      Con{Some{t}, rest}
    case Con{k, rest} 1n+p:
      Con{k, Kinds.set(rest, p, t)}
    case ks0 _:
      ks0

def Wish.set(x: Arg, w: Wish, t: Nt.Num) -> Wish:
  match x w:
    case Arg.nam{i} Wish{ks, n, cs}:
      Wish{Kinds.set(ks, i, t), n, cs}
    case _ w0:
      w0

# the arguments in the list x are numbers of the kinds ts
def Wish.sets(ts: List<&2, Nt.Num>, x: Arg, w: Wish) -> Wish:
  match ts x:
    case Con{t, rest} Arg.con{_, Arg.con{y, more}}:
      Wish.sets(rest, more, Wish.set(y, w, t))
    case _ _:
      w

# the def calls itself with the list x of arguments
def Wish.call(x: Arg, w: Wish) -> Wish:
  match w:
    case Wish{ks, n, cs}:
      Wish{ks, n, Con{x, cs}}

# x is matched with a constructor
def Wish.label(s: Nt.Special, x: Arg, w: Wish) -> Wish:
  match s:
    case Nt.Special.zero{}:
      Wish.set(x, w, Nt.Num.nat{})
    case Nt.Special.succ{}:
      Wish.set(x, w, Nt.Num.nat{})
    case Nt.Special.u32{}:
      Wish.set(x, w, Nt.Num.u32{})
    case _:
      w

def Wished.any(w: Wish) -> Wished:
  Wished{w, Some{Arg.any{}}}

# a call with the list x of a def of which i is known; own: of the def by itself
def Wished.call(own: Bool, i: Maybe<&2, Fc.Info>, x: Arg, w: Wish, go: Cd.Code -> Arg -> Wish -> Wished) -> Wished:
  match own i:
    case True{} _:
      Wished{Wish.call(x, w), Some{Arg.call{}}}
    case False{} Some{Fc.Info{_, _, _, Some{Fc.Arith{ts, _}}, _}}:
      Wished.any(Wish.sets(ts, x, w))
    case False{} Some{Fc.Info{_, _, Some{Fc.Body{_, d}}, _, _}}:
      go(Def.code(d), x, w)
    case False{} _:
      Wished{w, Some{Arg.call{}}}

def Wished.join(a: Maybe<&2, Arg>, b: Wished) -> Wished:
  match a b:
    case None{} b0:
      b0
    case Some{x} Wished{w, None{}}:
      Wished{w, Some{x}}
    case Some{Arg.call{}} Wished{w, Some{Arg.call{}}}:
      Wished{w, Some{Arg.call{}}}
    case Some{_} Wished{w, Some{_}}:
      Wished.any(w)

# one of two ways
def Wished.or(a: Wished, next: Wish -> Wished) -> Wished:
  match a:
    case Wished{w, r}:
      Wished.join(r, next(w))

# a frame gets the value
def Wished.then(a: Wished, next: Arg -> Wish -> Wished) -> Wished:
  match a:
    case Wished{w, Some{x}}:
      next(x)(w)
    case Wished{w, None{}}:
      Wished{w, None{}}

# the code of a closure gives its value to others
def Wished.clo(a: Wished) -> Wished:
  match a:
    case Wished{w, _}:
      Wished{w, None{}}

# one more case, if there may be one
def Wish.case(w: Wish, next: Wish -> Wished) -> Wished:
  match w:
    case Wish{ks, 1n+p, cs}:
      next(Wish{ks, p, cs})
    case Wish{ks, 0n, cs}:
      Wished{Wish{ks, 0n, cs}, None{}}

def Ctx.is_own(cx: Ctx, k: List<&2, Word(8n)>) -> Bool:
  match cx:
    case Ctx{_, d, _}:
      Sd.Name.is_eq(Cd.Def.name(d), k)

# c: a code of the def, or of one in place of a call; es: its n values, the last one first; q: how
# deep to look into other defs
def Code.wish(q: Nat, c: Cd.Code, +es: List<&2, Arg>, +n: Nat, +cx: Ctx, w: Wish) -> Wished:
  match q c:
    case 0n Cd.Code.call{+j, as}:
      Wished.call(Ctx.is_own(cx, j), Ctx.info(cx, j), Args.list(as, es, n), w, d => x => v => Wished{v, Some{Arg.call{}}})
    case 1n+p Cd.Code.call{+j, as}:
      Wished.call(Ctx.is_own(cx, j), Ctx.info(cx, j), Args.list(as, es, n), w, d => x => v => Code.wish(p, d, [x], 1n, cx, v))
    case _ Cd.Code.ret{a}:
      Wished{w, Some{Arg.of(a, es, n)}}
    case +p Cd.Code.push{f, +as, d}:
      Wished.then(Code.wish(p, d, es, n, cx, w), r => v => Code.wish(p, f, Con{r, Args.of(as, es, n, Nil{})}, 1n+List.length(&2, Cd.Atom, as), cx, v))
    case p Cd.Code.tup{_, _, _, d}:
      Code.wish(p, d, Con{Arg.any{}, es}, 1n+n, cx, w)
    case p Cd.Code.con{a, b, d}:
      Code.wish(p, d, Con{Arg.con{Arg.of(a, es, n), Arg.of(b, es, n)}, es}, 1n+n, cx, w)
    case +p Cd.Code.clo{_, f, +as, d}:
      Wished.or(Wished.clo(Code.wish(p, f, Con{Arg.any{}, Args.of(as, es, n, Nil{})}, 1n+List.length(&2, Cd.Atom, as), cx, w)), v => Code.wish(p, d, Con{Arg.any{}, es}, 1n+n, cx, v))
    case p Cd.Code.exp{_, _, d}:
      Code.wish(p, d, Con{Arg.any{}, es}, 1n+n, cx, w)
    case p Cd.Code.pap{_, _, _, d}:
      Code.wish(p, d, Con{Arg.any{}, es}, 1n+n, cx, w)
    case p Cd.Code.open{a, d}:
      Code.wish(p, d, Args.open(Arg.of(a, es, n), es), 2n+n, cx, w)
    case p Cd.Code.split{_, _, d}:
      Code.wish(p, d, Args.any(2n, es), 2n+n, cx, w)
    case p Cd.Code.unpair{_, d}:
      Code.wish(p, d, Args.any(3n, es), 3n+n, cx, w)
    case p Cd.Code.data{_, d}:
      Code.wish(p, d, es, n, cx, w)
    case +p Cd.Code.mat{_, _, h, m}:
      Wished.or(Code.wish(p, h, es, n, cx, w), v => Code.wish(p, m, es, n, cx, v))
    case +p Cd.Code.case{a, +j, +r, h, m}:
      Wished.or(Wish.case(Wish.label(Nt.Special.of(j), Arg.of(a, es, n), w), v => Code.wish(p, h, Args.any(r, es), Nat.add(r, n), cx, v)), v => Code.wish(p, m, es, n, cx, v))
    case p Cd.Code.rfl{_, d}:
      Code.wish(p, d, es, n, cx, w)
    case p Cd.Code.cut{+as, d}:
      Code.wish(p, d, Args.of(as, es, n, Nil{}), List.length(&2, Cd.Atom, as), cx, w)
    case +p Cd.Code.more{_, h, m}:
      Wished.or(Code.wish(p, h, es, n, cx, w), v => Code.wish(p, m, es, n, cx, v))
    case _ Cd.Code.stuck{}:
      Wished{w, None{}}
    case _ _:
      Wished.any(w)

# the list of the arguments of the def, from the one i on
def Args.own(ds: List<&2, Bool>, +i: Nat) -> Arg:
  match ds:
    case Nil{}:
      Arg.any{}
    case Con{True{}, rest}:
      Arg.con{Arg.any{}, Arg.con{Arg.any{}, Args.own(rest, 1n+i)}}
    case Con{False{}, rest}:
      Arg.con{Arg.any{}, Arg.con{Arg.nam{i}, Args.own(rest, 1n+i)}}

def Kinds.none(ds: List<&2, Bool>) -> Kinds():
  match ds:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      Con{None{}, Kinds.none(rest)}

# whether one of them is known
def Kinds.some(ks: Kinds()) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{Some{_}, _}:
      True{}
    case Con{None{}, rest}:
      Kinds.some(rest)

def Kinds.at(ks: Kinds(), i: Nat) -> Maybe<&2, Nt.Num>:
  match ks i:
    case Con{k, _} 0n:
      k
    case Con{_, rest} 1n+p:
      Kinds.at(rest, p)
    case Nil{} _:
      None{}

def Kind.is_eq(a: Maybe<&2, Nt.Num>, b: Maybe<&2, Nt.Num>) -> Bool:
  match a b:
    case Some{t} Some{u}:
      Nt.Num.is_eq(t, u)
    case _ _:
      False{}

def Kinds.drop(ks: Kinds(), i: Nat) -> Kinds():
  match ks i:
    case Con{_, rest} 0n:
      Con{None{}, rest}
    case Con{k, rest} 1n+p:
      Con{k, Kinds.drop(rest, p)}
    case Nil{} _:
      Nil{}

def Kinds.keep(b: Bool, ks: Kinds(), i: Nat) -> Kinds():
  match b:
    case True{}:
      ks
    case False{}:
      Kinds.drop(ks, i)

# whether an argument of the kind k can get the value y
def Arg.fits(y: Arg, k: Maybe<&2, Nt.Num>, ks: Kinds()) -> Bool:
  match y:
    case Arg.nam{j}:
      Kind.is_eq(k, Kinds.at(ks, j))
    case Arg.con{_, _}:
      False{}
    case _:
      True{}

# ks without the kinds that the arguments x do not have; i: the place of the first one of x
def Kinds.call(x: Arg, +i: Nat, +ks: Kinds()) -> Kinds():
  match x:
    case Arg.con{_, Arg.con{y, rest}}:
      Kinds.call(rest, 1n+i, Kinds.keep(Arg.fits(y, Kinds.at(ks, i), ks), ks, i))
    case _:
      ks

def Kinds.calls(cs: List<&2, Arg>, ks: Kinds()) -> Kinds():
  match cs:
    case Nil{}:
      ks
    case Con{x, rest}:
      Kinds.calls(rest, Kinds.call(x, 0n, ks))

# whether the arguments x can have the kinds ks for the block that calls
def Kinds.stay(ks: Kinds(), x: Arg) -> Bool:
  match ks x:
    case Con{Some{_}, _} Arg.con{_, Arg.con{Arg.call{}, _}}:
      False{}
    case Con{_, rest} Arg.con{_, Arg.con{_, more}}:
      Kinds.stay(rest, more)
    case _ _:
      True{}

# whether one of the calls can stay in the loop
def Kinds.loop(cs: List<&2, Arg>, +ks: Kinds()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{x, Nil{}}:
      Kinds.stay(ks, x)
    case Con{x, Con{+y, +rest}}:
      Bool.any(Kinds.stay(ks, x), u => Kinds.loop(Con{y, rest}, ks))

def Kinds.if(b: Bool, ks: Kinds()) -> Maybe<&2, Kinds()>:
  match b:
    case True{}:
      Some{ks}
    case False{}:
      None{}

def Wished.kinds(w: Wished) -> Maybe<&2, Kinds()>:
  match w:
    case Wished{Wish{ks, _, +cs}, _}:
      +js = Kinds.calls(cs, Kinds.calls(cs, ks))
      Kinds.if(Bool.all(Kinds.some(js), u => Kinds.loop(cs, js)), js)

# at how many cases to look
def Wish.cases(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, _, Cfg.Budget{_, _, _, n}, _, _, _}:
      n

def Loop.find.if(+wish_cases: Nat, may: Bool, i: Fc.Info, cx: Ctx, d: Cd.Def) -> Maybe<&2, Kinds()>:
  match may i:
    # its first block has tests of its own (Arith.worker)
    case True{} Fc.Info{_, _, _, Some{Fc.Arith{_, _}}, _}:
      None{}
    case True{} Fc.Info{+ds, _, _, _, _}:
      Wished.kinds(Code.wish(1n, Def.code(d), [Args.own(ds, 0n)], 1n, cx, Wish{Kinds.none(ds), wish_cases, Nil{}}))
    case False{} _:
      None{}

def Ctx.may(cx: Ctx) -> Bool:
  match cx:
    case Ctx{_, _, Infos{_, Loop.may{}}}:
      True{}
    case _:
      False{}

# the kinds that the arguments of the def d have to be, when it can call itself
def Loop.find.at(+wish_cases: Nat, d: Cd.Def, i: Fc.Info, +cx: Ctx) -> Maybe<&2, Kinds()>:
  Loop.find.if(wish_cases, Ctx.may(cx), i, cx, d)

def Loop.find(~limits: Cfg.Limits, d: Cd.Def, i: Fc.Info, +cx: Ctx) -> Maybe<&2, Kinds()>:
  Loop.find.at(Cfg.limit(~Wish.cases(limits)), d, i, cx)

# one kind for each of the arguments ds, of which there is one
def Loop.fits(ks: Maybe<&2, Kinds()>, ds: List<&2, Bool>) -> Bool:
  match ks ds:
    case Some{js} Con{_, rest}:
      Nat.is_eq(List.length(&2, Maybe<&2, Nt.Num>, js), 1n+List.length(&2, Bool, rest))
    case _ _:
      False{}

# cx, when l is what is known of its def as a loop
def Ctx.with(cx: Ctx, l: Loop) -> Ctx:
  match cx:
    case Ctx{o, d, Infos{t, _}}:
      Ctx{o, d, Infos{t, l}}

# the blocks for the calls of the def d, of which i is known; ks: what its loop knows
def Loop.calls(~limits: Cfg.Limits, fits: Bool, ks: Maybe<&2, Kinds()>, +d: Cd.Def, +i: Fc.Info, +cx: Ctx, or: Oracle, +z: Nat) -> Blocks:
  match fits ks:
    case True{} Some{+js}:
      +cy = Ctx.with(cx, Loop.at{js})
      Rounds.run(~limits, Drive.depth(z), cy, 1n, Loop.first.at(Cfg.limit(~Abs.fuel(limits)), Cfg.limit(~Abs.limit(limits)), Cfg.limit(~Memos.limit(limits)), Cfg.limit(~Read.first(limits)), Cd.Def.name(d), Info.ds(i), js, cy, Def.world(1n, z), Chooser{or, Nil{}}))
    case _ _:
      Rounds.run(~limits, Drive.depth(z), cx, 1n, Worker.run(~limits, i, Def.entry(Info.ds(i), Def.code(d)), cx, Def.world(1n, z), Chooser{or, Nil{}}))

# z: how many acts they may take
def Def.calls(~limits: Cfg.Limits, +d: Cd.Def, +i: Fc.Info, +cx: Ctx, or: Oracle, +z: Nat) -> Blocks:
  +ks = Loop.find.at(Cfg.limit(~Wish.cases(limits)), d, i, cx)
  Loop.calls(~limits, Loop.fits(ks, Info.ds(i)), ks, d, i, cx, or, z)

# The value of a def
# ------------------
#
# The first blocks are the functions that it is with some of its arguments (Flat).

# the function that the def k of the arguments ds is on the first i of them; d:
# the next one is dead
def Def.part(k: List<&2, Word(8n)>, +d: Bool, +i: Nat, ds: List<&2, Bool>) -> Tpl:
  Tpl{Fl.Way.fun{d}, Body.pap{k, d, Args.zip(ds, Sym.nams(i, 1n))}, Tab.args(1n+i), False{}}

# the blocks for the arguments ds of the def k, after the first i ones; all: all
# arguments
def Vals.run(~limits: Cfg.Limits, ds: List<&2, Bool>, +i: Nat, +k: List<&2, Word(8n)>, +all: List<&2, Bool>, +cx: Ctx, bs: List<&2, Fl.Block>, w: World, h: Chooser) -> Blocks:
  match ds:
    case Con{d, Con{+e, +rest}}:
      Tpl.run(~limits, Def.part(k, d, i, all), cx, Ctx.fn(cx, i), bs, w, h, bs2 => w2 => h2 => Vals.run(~limits, Con{e, rest}, 1n+i, k, all, cx, bs2, w2, h2))
    case Con{d, Nil{}}:
      Blocks{Some{Con{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(True{}, k, i, Nil{})}, bs}}, w, h}
    case Nil{}:
      Blocks{None{}, w, h}

# the blocks for the value of the def d, a function, of which i is known
def Def.values(~limits: Cfg.Limits, d: Cd.Def, i: Fc.Info, +cx: Ctx, or: Oracle, +z: Nat) -> Blocks:
  +ds = Info.ds(i)
  +n = List.length(&2, Bool, ds)
  Rounds.run(~limits, Drive.depth(z), cx, n, Vals.run(~limits, ds, 0n, Cd.Def.name(d), ds, cx, Nil{}, Def.world(n, z), Chooser{or, Nil{}}))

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

# the most words that a block may ask for
def Room.limit() -> U32:
  262144

def Blocks.fit(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.and(Fl.Block.fits(b, Room.limit()), Blocks.fit(rest))

def Opt.if(fit: Bool, bs: List<&2, Fl.Block>, lg: List<&2, Choice>, flat: Unit -> List<&2, Fl.Block>) -> Opt:
  match fit:
    case True{}:
      Opt{Fa.Blocks.rev(bs, Nil{}), Some{Choices.rev(lg, Nil{})}}
    case False{}:
      Opt{flat(Unit{}), None{}}

def Blocks.opt(b: Blocks, flat: Unit -> List<&2, Fl.Block>) -> Opt:
  match b:
    case Blocks{Some{+bs}, _, Chooser{_, lg}}:
      Opt.if(Blocks.fit(bs), bs, lg, flat)
    case Blocks{None{}, _, _}:
      Opt{flat(Unit{}), None{}}

# the blocks of a run that took all its decisions from an earlier one, when these
# were the right ones
def Blocks.replayed(b: Blocks) -> Maybe<&2, List<&2, Fl.Block>>:
  match b:
    case Blocks{Some{bs}, _, Chooser{Oracle.log{Nil{}}, _}}:
      Some{Fa.Blocks.rev(bs, Nil{})}
    case _:
      None{}

def Growth.initial(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, _, _, Cfg.Cost{n, _, _, _}, _, _}:
      n

def Growth.rate(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, _, _, Cfg.Cost{_, n, _, _}, _, _}:
      n

# how much code of other defs a def of the size z may take
def Growth.of(~limits: Cfg.Limits, +z: Nat) -> Nat:
  Nat.add(Cfg.limit(~Growth.initial(limits)), Nat.mul(Cfg.limit(~Growth.rate(limits)), z))

def Acts.initial(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, _, _, Cfg.Cost{_, _, n, _}, _, _}:
      n

def Acts.rate(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, _, _, Cfg.Cost{_, _, _, n}, _, _}:
      n

# how many acts a def of the size z may take
def Acts.of(~limits: Cfg.Limits, +z: Nat) -> Nat:
  Nat.add(Cfg.limit(~Acts.initial(limits)), Nat.mul(Cfg.limit(~Acts.rate(limits)), z))

# the oracle of a def of the size z, for n defs in place of their calls
def Oracle.of(~limits: Cfg.Limits, n: Nat, z: Nat) -> Oracle:
  Oracle.fuel{n, Growth.of(~limits, z)}

# own: what the scope of a def says of its own name. It has this name when the def can call itself
def Loop.of(own: Maybe<&2, Fc.Info>) -> Loop:
  match own:
    case Some{_}:
      Loop.may{}
    case None{}:
      Loop.no{}

# the blocks of the def d know what i says of d itself
def Info.own(+ns: Nm.Trie<Fc.Info>, i: Fc.Info, d: Cd.Def) -> Infos:
  +k = Cd.Def.name(d)
  Infos{Nm.Trie.set(Fc.Info, k, Some{i}, ns), Loop.of(Nm.Trie.get(Fc.Info, k, ns))}

def Infos.defs(ns: Infos) -> Nm.Trie<Fc.Info>:
  match ns:
    case Infos{t, _}:
      t

def Def.home(d: Cd.Def) -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, Cd.Def.name(d)}

def Val.home(d: Cd.Def) -> Nt.Home:
  Nt.Home.def{Nt.Side.value{}, Cd.Def.name(d)}

def Call.opt(~limits: Cfg.Limits, n: Nat, +ns: Infos, +i: Fc.Info, +d: Cd.Def) -> Opt:
  match n:
    case 0n:
      Opt{Fa.Def.call(Infos.defs(ns), Info.ds(i), d), None{}}
    case 1n+p:
      +z = Fc.Def.size(d)
      Blocks.opt(Def.calls(~limits, d, i, Ctx{Def.home(d), d, ns}, Oracle.of(~limits, 1n+p, z), Acts.of(~limits, z)), u => Fa.Def.call(Infos.defs(ns), Info.ds(i), d))

def Value.opt(~limits: Cfg.Limits, n: Nat, +ns: Infos, +i: Fc.Info, +d: Cd.Def) -> Opt:
  match n:
    case 0n:
      Opt{Fa.Def.value(Info.ds(i), d), None{}}
    case 1n+p:
      +z = Fc.Def.size(d)
      Blocks.opt(Def.values(~limits, d, i, Ctx{Val.home(d), d, ns}, Oracle.of(~limits, 1n+p, z), Acts.of(~limits, z)), u => Fa.Def.value(Info.ds(i), d))

# the best blocks for the calls of the def d that n defs in place of calls allow.
# i: what is known of d; ns: what is known of the defs that it calls
def Def.call(~limits: Cfg.Limits, n: Nat, ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Opt:
  Call.opt(~limits, n, Info.own(ns, i, d), i, d)

# the same for the value of the def d, a function
def Def.value(~limits: Cfg.Limits, n: Nat, ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +d: Cd.Def) -> Opt:
  Value.opt(~limits, n, Info.own(ns, i, d), i, d)
