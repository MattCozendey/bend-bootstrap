import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Code/impl.bend as Cd
import ../Names/impl.bend as Nm
import ../Native/impl.bend as Nt

# Flow
# ====
#
# The language that the optimizer writes: a program is a list of blocks, and no
# code holds another one: a function, a thunk, a frame and a jump name a block.
# As in Code, a code names the values of its environment by their levels. A
# value says how it is stored: a constructor has one cell, and a number none.

# Types
# -----

type Val is Data:
  Val.lab{k: List<&2, Word(8n)>}
  Val.rfl{}
  Val.opq{}
  Val.tup{q: Bk.Quan, a: Val, b: Val}
  # the constructor k with the list vs of its fields, all of the quantity Q1
  Val.ctor{k: List<&2, Word(8n)>, vs: Val}
  # constructors that are numbers: a Nat, a U32 and a Word of n <= 32 bits
  Val.nat{n: Nat}
  Val.u32{x: U32}
  Val.word{n: Nat, w: Word(n)}
  # what Code.norm gives for a pair with the label k that is no constructor
  Val.odd{k: List<&2, Word(8n)>}
  Val.fun{f: Nt.Fn, vs: Val}
  Val.exp{f: Nt.Fn, vs: Val}
  # a list of values
  Val.nil{}
  Val.con{a: Val, b: Val}

type Atom is Data:
  # the value at the level i
  Atom.loc{i: Nat}
  # a value that has no cell
  Atom.imm{v: Val}

# what a code can bind
type Op is Data:
  Op.tup{q: Bk.Quan, a: Atom, b: Atom}
  Op.con{a: Atom, b: Atom}
  # a constructor with a field
  Op.ctor{k: List<&2, Word(8n)>, as: List<&2, Atom>}
  Op.fun{f: Nt.Fn, as: List<&2, Atom>}
  Op.exp{f: Nt.Fn, as: List<&2, Atom>}
  # an operation on one number does not look at b
  Op.prim{p: Nt.Prim, a: Atom, b: Atom}
  # x when the numbers a and b are so, else y
  Op.pick{r: Nt.Rel, a: Atom, b: Atom, x: Atom, y: Atom}
  # x, but the pair of its components of the quantity Q1 when it is a pair of the quantity Q2
  Op.whole{x: Atom}

type Code is Data:
  Code.op{o: Op, c: Code}
  # run c with a frame of the block f, which has the values as
  Code.push{f: Nt.Fn, as: List<&2, Atom>, c: Code}
  # the codes below do what those of Code do
  Code.open{a: Atom, c: Code}
  Code.split{d: Bool, a: Atom, c: Code}
  Code.unpair{a: Atom, c: Code}
  # split a, which is stored as a pair: any other value is stuck
  Code.pair{d: Bool, a: Atom, c: Code}
  Code.data{a: Atom, c: Code}
  Code.rfl{a: Atom, c: Code}
  Code.mat{a: Atom, k: List<&2, Word(8n)>, h: Code, m: Code}
  # bind a as a constructor: the pairs of its fields get the quantity Q1
  Code.norm{a: Atom, c: Code}
  # a comes from Code.norm: h, which binds the n fields, when a is the
  # constructor k with n fields; o when it is k with others; else m
  Code.arm{a: Atom, k: List<&2, Word(8n)>, n: Nat, h: Code, o: Code, m: Code}
  # h when the list a has a value, else m
  Code.more{a: Atom, h: Code, m: Code}
  # h when a is a number of the kind t, else m
  Code.num{t: Nt.Num, a: Atom, h: Code, m: Code}
  # h when the numbers a and b are so, else m
  Code.test{r: Nt.Rel, a: Atom, b: Atom, h: Code, m: Code}
  # arrays: trees of the constructors ALeaf and ANode. h, which binds what the code gives, when it
  # gives something; else m. How many elements the array a has, a U32
  Code.len{a: Atom, h: Code, m: Code}
  # the element i of the array a of n elements; a with the element x there. n and i are U32
  Code.at{a: Atom, n: Atom, i: Atom, h: Code, m: Code}
  Code.put{a: Atom, n: Atom, i: Atom, x: Atom, h: Code, m: Code}
  Code.ret{a: Atom}
  Code.eval{a: Atom}
  Code.app{d: Bool, f: Atom, x: Atom}
  Code.apply{t: Bool, f: Atom, p: Atom}
  # go on with the block f
  Code.jump{f: Nt.Fn, as: List<&2, Atom>}
  Code.min{a: Atom, b: Atom}
  Code.stuck{}

# how a block gets its values
type Way is Data:
  # from a jump
  Way.run{}
  # the argument of a function, dead (d) or not, then what the function captured
  Way.fun{d: Bool}
  # what a thunk captured
  Way.exp{}
  # the value that a frame waited for, then what the frame holds
  Way.frame{}

# the block f, whose code starts with n values
type Block is Data:
  Block{f: Nt.Fn, w: Way, n: Nat, c: Code}

type Frame is Data:
  Frame{f: Nt.Fn, vs: Val}

type State is Data:
  State{c: Code, e: Val, fs: List<&2, Frame>}

type Step is Data:
  Step.next{s: State}
  Step.done{v: Val}
  Step.stuck{}
  # no code of the compiler does this
  Step.wrong{}

# Blocks of the runtime
# ---------------------

# the code of a thunk that is stuck
def Rt.stuck() -> Nt.Fn:
  Nt.Fn.rt{7n}

# the frame that has the unevaluated second component of a pair of the
# quantity q, and waits for the first
def Rt.pair_a(q: Bk.Quan) -> Nt.Fn:
  match q:
    case Bk.Quan.Q2{}:
      Nt.Fn.rt{34n}
    case _:
      Nt.Fn.rt{32n}

# the frame that has the first component, and waits for the second
def Rt.pair_b(q: Bk.Quan) -> Nt.Fn:
  match q:
    case Bk.Quan.Q0{}:
      Nt.Fn.rt{36n}
    case Bk.Quan.Q1{}:
      Nt.Fn.rt{33n}
    case Bk.Quan.Q2{}:
      Nt.Fn.rt{35n}

# the frame that has a list of arguments, and waits for the function
def Rt.apply(t: Bool) -> Nt.Fn:
  match t:
    case False{}:
      Nt.Fn.rt{37n}
    case True{}:
      Nt.Fn.rt{38n}

# the frame that has a function, and waits for its argument
def Rt.app() -> Nt.Fn:
  Nt.Fn.rt{39n}

# the list of the values of the list a, then those of the list t; r: the values
# of a so far, the last one first
def Rt.spill() -> Nt.Fn:
  Nt.Fn.rt{67n}

# the same from r on
def Rt.unspill() -> Nt.Fn:
  Nt.Fn.rt{68n}

def Block.pair_a(+q: Bk.Quan) -> Block:
  Block{Rt.pair_a(q), Way.frame{}, 2n, Code.push{Rt.pair_b(q), [Atom.loc{0n}], Code.eval{Atom.loc{1n}}}}

def Block.pair_b(+q: Bk.Quan) -> Block:
  Block{Rt.pair_b(q), Way.frame{}, 2n, Code.op{Op.tup{q, Atom.loc{1n}, Atom.loc{0n}}, Code.ret{Atom.loc{2n}}}}

def Block.apply(+t: Bool) -> Block:
  Block{Rt.apply(t), Way.frame{}, 2n, Code.apply{t, Atom.loc{0n}, Atom.loc{1n}}}

# the frames of the runtime, by their numbers, from 32 on
def Rt.blocks() -> List<&2, Block>:
  [Block.pair_a(Bk.Quan.Q1{}), Block.pair_b(Bk.Quan.Q1{}), Block.pair_a(Bk.Quan.Q2{}), Block.pair_b(Bk.Quan.Q2{}),
    Block.pair_b(Bk.Quan.Q0{}), Block.apply(False{}), Block.apply(True{}),
    Block{Rt.app(), Way.frame{}, 2n, Code.app{False{}, Atom.loc{1n}, Atom.loc{0n}}}]

# the thunk that is stuck
def Rt.thunk() -> Block:
  Block{Rt.stuck(), Way.exp{}, 0n, Code.stuck{}}

def Rt.lists() -> List<&2, Block>:
  [Block{Rt.spill(), Way.run{}, 3n, Code.more{Atom.loc{0n},
      Code.open{Atom.loc{0n}, Code.op{Op.con{Atom.loc{3n}, Atom.loc{1n}}, Code.jump{Rt.spill(), [Atom.loc{4n}, Atom.loc{5n}, Atom.loc{2n}]}}},
      Code.jump{Rt.unspill(), [Atom.loc{1n}, Atom.loc{2n}]}}},
    Block{Rt.unspill(), Way.run{}, 2n, Code.more{Atom.loc{0n},
      Code.open{Atom.loc{0n}, Code.op{Op.con{Atom.loc{2n}, Atom.loc{1n}}, Code.jump{Rt.unspill(), [Atom.loc{3n}, Atom.loc{4n}]}}},
      Code.ret{Atom.loc{1n}}}}]

# Values
# ------

def Val.at(e: Val, i: Nat) -> Maybe<&2, Val>:
  match e:
    case Val.con{a, b}:
      match i:
        case 0n:
          Some{a}
        case 1n+p:
          Val.at(b, p)
    case _:
      None{}

def Val.snoc(e: Val, x: Val) -> Val:
  match e:
    case Val.con{a, b}:
      Val.con{a, Val.snoc(b, x)}
    case _:
      Val.con{x, Val.nil{}}

def Val.append(e: Val, vs: Val) -> Val:
  match e:
    case Val.con{a, b}:
      Val.con{a, Val.append(b, vs)}
    case _:
      vs

def Val.length(e: Val) -> Nat:
  match e:
    case Val.con{_, b}:
      1n+Val.length(b)
    case _:
      0n

# the constructor k with no fields
def Val.nullary(k: List<&2, Word(8n)>) -> Val:
  Val.ctor{k, Val.nil{}}

def Val.bool(b: Bool) -> Val:
  Val.nullary(Nt.Name.bool(b))

# the name and the fields of a constructor
type View is Data:
  View{k: List<&2, Word(8n)>, vs: Val}

def Val.view(v: Val) -> Maybe<&2, View>:
  match v:
    case Val.ctor{k, vs}:
      Some{View{k, vs}}
    case Val.nat{0n}:
      Some{View{Nt.Name.zero(), Val.nil{}}}
    case Val.nat{1n+n}:
      Some{View{Nt.Name.succ(), Val.con{Val.nat{n}, Val.nil{}}}}
    case Val.u32{U32{w}}:
      Some{View{Nt.Name.u32(), Val.con{Val.word{32n, w}, Val.nil{}}}}
    case Val.word{0n, _}:
      Some{View{Pg.Program.name.wnil(), Val.nil{}}}
    case Val.word{1n+n, WCon{b, w}}:
      Some{View{Pg.Program.name.wcon(), Val.con{Val.bool(b), Val.con{Val.word{n, w}, Val.nil{}}}}}
    case _:
      None{}

type Two is Data:
  Two{q: Bk.Quan, a: Val, b: Val}

# the pairs of the fields vs
def Val.chain(vs: Val) -> Val:
  match vs:
    case Val.con{a, b}:
      Val.tup{Bk.Quan.Q1{}, a, Val.chain(b)}
    case _:
      Val.lab{Pg.Program.name.unit()}

def View.two(v: Maybe<&2, View>) -> Maybe<&2, Two>:
  match v:
    case Some{View{k, vs}}:
      Some{Two{Bk.Quan.Q1{}, Val.lab{k}, Val.chain(vs)}}
    case None{}:
      None{}

# the pair that v is
def Val.two(v: Val) -> Maybe<&2, Two>:
  match v:
    case Val.tup{q, a, b}:
      Some{Two{q, a, b}}
    case v0:
      View.two(Val.view(v0))

# the pair that v is stored as
def Val.pair(v: Val) -> Maybe<&2, Two>:
  match v:
    case Val.tup{q, a, b}:
      Some{Two{q, a, b}}
    case _:
      None{}

# v is Data: it holds no function, type or thunk, but in dead components. in: v
# is the list of a constructor's fields
def Val.is_data.go(v: Val, in: Bool) -> Bool:
  match v:
    case Val.lab{_}:
      True{}
    case Val.rfl{}:
      True{}
    case Val.tup{q, a, b}:
      Bool.or(Cd.Quan.is_dead(q), Val.is_data.go(a, False{})) && Val.is_data.go(b, False{})
    case Val.ctor{_, vs}:
      Val.is_data.go(vs, True{})
    case Val.nat{_}:
      True{}
    case Val.u32{_}:
      True{}
    case Val.word{_, _}:
      True{}
    case Val.nil{}:
      in
    case Val.con{a, b}:
      in && Val.is_data.go(a, False{}) && Val.is_data.go(b, True{})
    case _:
      False{}

def Val.is_data(v: Val) -> Bool:
  Val.is_data.go(v, False{})

def Fields.end(ok: Bool) -> Maybe<&2, Val>:
  match ok:
    case True{}:
      Some{Val.nil{}}
    case False{}:
      None{}

def Fields.ctor(ok: Bool, vs: Val) -> Maybe<&2, Val>:
  match ok:
    case True{}:
      Some{vs}
    case False{}:
      None{}

# the constructor v, as a list of n fields that starts with its label
def Fields.view(v: Maybe<&2, View>, n: Nat) -> Maybe<&2, Val>:
  match v:
    case Some{View{k, +vs}}:
      Fields.ctor(Nat.is_lt(Val.length(vs), n), Val.con{Val.lab{k}, vs})
    case None{}:
      None{}

# the fields that the pairs of v hold, at most n, when they are live and end
# with the label ()
def Val.fields(n: Nat, v: Val) -> Maybe<&2, Val>:
  match n v:
    case _ Val.lab{k}:
      Fields.end(Sd.Name.is_eq(k, Pg.Program.name.unit()))
    case 1n+_ Val.tup{Bk.Quan.Q0{}, _, _}:
      None{}
    case 1n+p Val.tup{_, a, b}:
      Maybe.map(&2, Val, Val, vs => Val.con{a, vs}, Val.fields(p, b))
    case n0 v0:
      Fields.view(Val.view(v0), n0)

def Norm.of(k: List<&2, Word(8n)>, vs: Maybe<&2, Val>) -> Val:
  match vs:
    case Some{vs0}:
      Val.ctor{k, vs0}
    case None{}:
      Val.odd{k}

# v as a constructor: the pairs of its fields get the quantity Q1
def Val.norm(v: Val) -> Maybe<&2, Val>:
  match v:
    case Val.tup{Bk.Quan.Q0{}, _, _}:
      None{}
    case Val.tup{_, Val.lab{k}, b}:
      Some{Norm.of(k, Val.fields(15n, b))}
    case Val.ctor{k, vs}:
      Some{Val.ctor{k, vs}}
    case Val.nat{n}:
      Some{Val.nat{n}}
    case Val.u32{x}:
      Some{Val.u32{x}}
    case Val.word{n, w}:
      Some{Val.word{n, w}}
    case _:
      None{}

def Pack.nat(top: Bool, n: Nat, k: List<&2, Word(8n)>, vs: Val) -> Val:
  match top:
    case False{}:
      Val.nat{1n+n}
    case True{}:
      Val.ctor{k, vs}

def Pack.con.if(b: Maybe<&2, Bool>, n: Nat, w: Word(n), k: List<&2, Word(8n)>, vs: Val) -> Val:
  match b:
    case Some{c}:
      Val.word{1n+n, WCon{c, w}}
    case None{}:
      Val.ctor{k, vs}

def Pack.con(small: Bool, h: List<&2, Word(8n)>, n: Nat, w: Word(n), k: List<&2, Word(8n)>, vs: Val) -> Val:
  match small:
    case True{}:
      Pack.con.if(Pg.Program.unbit(h), n, w, k, vs)
    case False{}:
      Val.ctor{k, vs}

def Pack.u32(n: Nat, w: Word(n), k: List<&2, Word(8n)>, vs: Val) -> Val:
  match n:
    case 32n:
      Val.u32{U32{w}}
    case _:
      Val.ctor{k, vs}

# the constructor k of the label s
def Val.pack.of(s: Nt.Special, k: List<&2, Word(8n)>, +vs: Val) -> Val:
  match s vs:
    case Nt.Special.zero{} Val.nil{}:
      Val.nat{0n}
    case Nt.Special.succ{} Val.con{Val.nat{+n}, Val.nil{}}:
      Pack.nat(Nt.Nat.is_top(n), n, k, vs)
    case Nt.Special.wnil{} Val.nil{}:
      Val.word{0n, WNil{}}
    case Nt.Special.wcon{} Val.con{Val.ctor{h, Val.nil{}}, Val.con{Val.word{+n, w}, Val.nil{}}}:
      Pack.con(Nat.is_lt(n, 32n), h, n, w, k, vs)
    case Nt.Special.u32{} Val.con{Val.word{n, w}, Val.nil{}}:
      Pack.u32(n, w, k, vs)
    case _ _:
      Val.ctor{k, vs}

# the constructor k with the fields vs: a number when it can be one
def Val.pack(+k: List<&2, Word(8n)>, vs: Val) -> Val:
  Val.pack.of(Nt.Special.of(k), k, vs)

# the number that v is, when it is one
def Val.number(v: Val) -> Maybe<&2, Nt.Number>:
  match v:
    case Val.nat{n}:
      Some{Nt.Number.nat{n}}
    case Val.u32{x}:
      Some{Nt.Number.u32{x}}
    case Val.word{n, w}:
      Some{Nt.Number.word{n, w}}
    case _:
      None{}

def Number.val(x: Nt.Number) -> Val:
  match x:
    case Nt.Number.nat{n}:
      Val.nat{n}
    case Nt.Number.u32{x0}:
      Val.u32{x0}
    case Nt.Number.word{n, w}:
      Val.word{n, w}

def Val.is_num(t: Nt.Num, v: Val) -> Bool:
  Nt.Number.has(Val.number(v), t)

# a second number for an operation or a test that does not look at it
def Number.or(x: Maybe<&2, Nt.Number>) -> Nt.Number:
  Maybe.default(&2, Nt.Number, x, Nt.Number.nat{0n})

def Prim.run(p: Nt.Prim, a: Val, b: Val) -> Maybe<&2, Val>:
  Maybe.bind(&2, Nt.Number, Val, Val.number(a), x => Maybe.map(&2, Nt.Number, Val, z => Number.val(z), Nt.Prim.run(p, x, Number.or(Val.number(b)))))

def Rel.run(r: Nt.Rel, a: Val, b: Val) -> Maybe<&2, Bool>:
  Maybe.bind(&2, Nt.Number, Bool, Val.number(a), x => Nt.Rel.run(r, x, Number.or(Val.number(b))))

# Programs
# --------

def Block.find.if(hit: Bool, b: Block, rest: Unit -> Maybe<&2, Block>) -> Maybe<&2, Block>:
  match hit:
    case True{}:
      Some{b}
    case False{}:
      rest(Unit{})

def Block.is_at(b: Block, f: Nt.Fn) -> Bool:
  match b:
    case Block{g, _, _, _}:
      Nt.Fn.is_eq(g, f)

def Block.find(bs: List<&2, Block>, +f: Nt.Fn) -> Maybe<&2, Block>:
  match bs:
    case Nil{}:
      None{}
    case Con{+b, rest}:
      Block.find.if(Block.is_at(b, f), b, u => Block.find(rest, f))

def Way.is_eq(a: Way, b: Way) -> Bool:
  match a b:
    case Way.run{} Way.run{}:
      True{}
    case Way.fun{c} Way.fun{d}:
      Nt.Bool.is_eq(c, d)
    case Way.exp{} Way.exp{}:
      True{}
    case Way.frame{} Way.frame{}:
      True{}
    case _ _:
      False{}

def Atom.val(e: Val, a: Atom) -> Maybe<&2, Val>:
  match a:
    case Atom.loc{i}:
      Val.at(e, i)
    case Atom.imm{v}:
      Some{v}

def Atom.vals.con(a: Maybe<&2, Val>, b: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match a b:
    case Some{x} Some{xs}:
      Some{Val.con{x, xs}}
    case _ _:
      None{}

# the list of the values of the atoms
def Atom.vals(+e: Val, as: List<&2, Atom>) -> Maybe<&2, Val>:
  match as:
    case Nil{}:
      Some{Val.nil{}}
    case Con{a, rest}:
      Atom.vals.con(Atom.val(e, a), Atom.vals(e, rest))

def Rel.maybe(r: Nt.Rel, a: Maybe<&2, Val>, b: Maybe<&2, Val>) -> Maybe<&2, Bool>:
  match a b:
    case Some{x} Some{y}:
      Rel.run(r, x, y)
    case _ _:
      None{}

def Pick.atom(c: Bool, x: Atom, y: Atom) -> Atom:
  match c:
    case True{}:
      x
    case False{}:
      y

def Atom.val2(+e: Val, a: Atom, b: Atom, f: Val -> Val -> Maybe<&2, Val>) -> Maybe<&2, Val>:
  Maybe.bind(&2, Val, Val, Atom.val(e, a), x => Maybe.bind(&2, Val, Val, Atom.val(e, b), y => f(x, y)))

# v, but the pair of its components of the quantity Q1 when it is a pair of the quantity Q2
def Val.whole(v: Val) -> Val:
  match v:
    case Val.tup{Bk.Quan.Q2{}, a, b}:
      Val.tup{Bk.Quan.Q1{}, a, b}
    case v0:
      v0

# the value that o binds
def Op.run(o: Op, +e: Val) -> Maybe<&2, Val>:
  match o:
    case Op.tup{q, a, b}:
      Atom.val2(e, a, b, x => y => Some{Val.tup{q, x, y}})
    case Op.con{a, b}:
      Atom.val2(e, a, b, x => y => Some{Val.con{x, y}})
    case Op.ctor{k, as}:
      Maybe.map(&2, Val, Val, vs => Val.pack(k, vs), Atom.vals(e, as))
    case Op.fun{f, as}:
      Maybe.map(&2, Val, Val, vs => Val.fun{f, vs}, Atom.vals(e, as))
    case Op.exp{f, as}:
      Maybe.map(&2, Val, Val, vs => Val.exp{f, vs}, Atom.vals(e, as))
    case Op.prim{p, a, b}:
      Atom.val2(e, a, b, x => y => Prim.run(p, x, y))
    case Op.pick{r, a, b, x, y}:
      Maybe.bind(&2, Bool, Val, Rel.maybe(r, Atom.val(e, a), Atom.val(e, b)), c => Atom.val(e, Pick.atom(c, x, y)))
    case Op.whole{x}:
      Maybe.map(&2, Val, Val, v => Val.whole(v), Atom.val(e, x))

# Arrays
# ------

# the constructor of an array of one element, and of two halves
def Name.leaf() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(65), Sd.Byte.from_u32(76), Sd.Byte.from_u32(101), Sd.Byte.from_u32(97), Sd.Byte.from_u32(102)]

def Name.node() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(65), Sd.Byte.from_u32(78), Sd.Byte.from_u32(111), Sd.Byte.from_u32(100), Sd.Byte.from_u32(101)]

def Val.when(b: Bool, v: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match b:
    case True{}:
      v
    case False{}:
      None{}

def Depth.leaf(b: Bool) -> Maybe<&2, Nat>:
  match b:
    case True{}:
      Some{0n}
    case False{}:
      None{}

def Depth.node(b: Bool, d: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match b d:
    case True{} Some{n}:
      Some{1n+n}
    case _ _:
      None{}

# how often the first half of the array v can be taken
def Val.depth(v: Val) -> Maybe<&2, Nat>:
  match v:
    case Val.ctor{k, Val.con{_, Val.nil{}}}:
      Depth.leaf(Sd.Name.is_eq(k, Name.leaf()))
    case Val.ctor{k, Val.con{a, Val.con{_, Val.nil{}}}}:
      Depth.node(Sd.Name.is_eq(k, Name.node()), Val.depth(a))
    case _:
      None{}

def Size.of(d: Maybe<&2, Nat>) -> Maybe<&2, Val>:
  match d:
    case Some{+d0}:
      Val.when(Nat.is_lt(d0, 32n), Some{Val.u32{U32.from_nat(Nt.Flat.size(d0))}})
    case None{}:
      None{}

# how many elements the array v has
def Val.size(v: Val) -> Maybe<&2, Val>:
  Size.of(Val.depth(v))

def Pick.val(b: Bool, x: Maybe<&2, Val>, y: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match b:
    case True{}:
      x
    case False{}:
      y

# whether n elements have two halves of h elements
def Half.is(n: Nat, +h: Nat) -> Bool:
  Nat.is_lt(0n, h) && Nat.is_eq(n, Nat.add(h, h))

# the element i of the array v of n elements, when it is Data
def Val.look(v: Val, +n: Nat, +i: Nat) -> Maybe<&2, Val>:
  match v:
    case Val.ctor{k, Val.con{+x, Val.nil{}}}:
      Val.when(Sd.Name.is_eq(k, Name.leaf()) && Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n) && Val.is_data(x), Some{x})
    case Val.ctor{k, Val.con{a, Val.con{b, Val.nil{}}}}:
      +h = Nt.Nat.half(n)
      Val.when(Sd.Name.is_eq(k, Name.node()) && Half.is(n, h), Pick.val(Nat.is_lt(i, h), Val.look(a, h, i), Val.look(b, h, Nat.sub(i, h))))
    case _:
      None{}

def Node.val(a: Val, b: Val) -> Val:
  Val.ctor{Name.node(), Val.con{a, Val.con{b, Val.nil{}}}}

# the array v of n elements with x in place of the element i
def Val.write(v: Val, +n: Nat, +i: Nat, +x: Val) -> Maybe<&2, Val>:
  match v:
    case Val.ctor{k, Val.con{_, Val.nil{}}}:
      Val.when(Sd.Name.is_eq(k, Name.leaf()) && Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n), Some{Val.ctor{Name.leaf(), Val.con{x, Val.nil{}}}})
    case Val.ctor{k, Val.con{+a, Val.con{+b, Val.nil{}}}}:
      +h = Nt.Nat.half(n)
      Val.when(Sd.Name.is_eq(k, Name.node()) && Half.is(n, h), Pick.val(Nat.is_lt(i, h),
        Maybe.map(&2, Val, Val, a1 => Node.val(a1, b), Val.write(a, h, i, x)), Maybe.map(&2, Val, Val, b1 => Node.val(a, b1), Val.write(b, h, Nat.sub(i, h), x))))
    case _:
      None{}

def Val.if(x: Maybe<&2, Val>, y: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match x:
    case Some{_}:
      y
    case None{}:
      None{}

# f on the element x & (n - 1) of the array v, whose size is n; none when there is no such element
def Val.wrap(n: Maybe<&2, Val>, v: Val, x: U32, f: Nat -> Nat -> Maybe<&2, Val>) -> Maybe<&2, Val>:
  match n:
    case Some{Val.u32{+u}}:
      +i = U32.to_nat(U32.and(x, U32.sub(u, 1)))
      Val.if(Val.look(v, U32.to_nat(u), i), f(U32.to_nat(u), i))
    case _:
      None{}

# f on the U32s n and i
def Val.two_u32(n: Val, i: Val, f: Nat -> Nat -> Maybe<&2, Val>) -> Maybe<&2, Maybe<&2, Val>>:
  match n i:
    case Val.u32{x} Val.u32{y}:
      Some{f(U32.to_nat(x), U32.to_nat(y))}
    case _ _:
      None{}

# whether the atom is no value: then an index goes to the size of its array
def Atom.is_nil(a: Atom) -> Bool:
  match a:
    case Atom.imm{Val.nil{}}:
      True{}
    case _:
      False{}

# f on the element i & (n - 1) of the array v, whose size is n. No array has no element, for any i
def Val.near(n: Maybe<&2, Val>, v: Val, i: Val, f: Nat -> Nat -> Maybe<&2, Val>) -> Maybe<&2, Maybe<&2, Val>>:
  match n:
    case Some{m}:
      match i:
        case Val.u32{y}:
          Some{Val.wrap(Some{m}, v, y, f)}
        case _:
          None{}
    case None{}:
      Some{None{}}

# f on the U32s n and i of the array v, or on the size of v and i when near is True
def Val.index(near: Bool, +v: Val, n: Val, i: Val, f: Nat -> Nat -> Maybe<&2, Val>) -> Maybe<&2, Maybe<&2, Val>>:
  match near:
    case False{}:
      Val.two_u32(n, i, f)
    case True{}:
      Val.near(Val.size(v), v, i, f)

def Found.is_none(m: Maybe<&2, Maybe<&2, Val>>) -> Bool:
  match m:
    case Some{None{}}:
      True{}
    case _:
      False{}

# whether the array v has no element at the index i that goes to its size
def Val.skips(near: Bool, +v: Val, i: Maybe<&2, Val>) -> Bool:
  match near i:
    case True{} Some{y}:
      Found.is_none(Val.near(Val.size(v), v, y, n0 => i0 => Val.look(v, n0, i0)))
    case _ _:
      False{}

# Values as what they are
# -----------------------
#
# In the memory a list of one value is this value, and what Code.norm gives for a pair
# that is no constructor looks like a constructor. So a code must know which of its
# values are lists and which come from Code.norm: a state whose next step takes one of
# these for the value of a term is not fine, and its step is wrong.

# the value of a term: no list, and not what Code.norm gives for a pair that is no
# constructor
def Val.is_term(v: Val) -> Bool:
  match v:
    case Val.nil{}:
      False{}
    case Val.con{_, _}:
      False{}
    case Val.odd{_}:
      False{}
    case _:
      True{}

# the same for an atom of the environment e. One that has no value is wrong in any case
def Atom.is_term(+e: Val, a: Atom) -> Bool:
  Val.is_term(Maybe.default(&2, Val, Atom.val(e, a), Val.nil{}))

def Atom.is_number(+e: Val, a: Atom) -> Bool:
  Maybe.is_some(&2, Nt.Number, Val.number(Maybe.default(&2, Val, Atom.val(e, a), Val.nil{})))

def Atoms.are_terms(+e: Val, as: List<&2, Atom>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Atom.is_term(e, a) && Atoms.are_terms(e, rest)

# the second operand b is a number, when the operation looks at two
def Second.is_fine(two: Bool, +e: Val, b: Atom) -> Bool:
  match two:
    case True{}:
      Atom.is_number(e, b)
    case False{}:
      True{}

def Op.is_fine(o: Op, +e: Val) -> Bool:
  match o:
    case Op.tup{_, a, b}:
      Atom.is_term(e, a) && Atom.is_term(e, b)
    case Op.con{a, _}:
      Atom.is_term(e, a)
    case Op.ctor{_, as}:
      Atoms.are_terms(e, as)
    case Op.prim{p, _, b}:
      Second.is_fine(Nt.Prim.is_two(p), e, b)
    case Op.pick{r, _, b, _, _}:
      Second.is_fine(Nt.Rel.is_two(r), e, b)
    case Op.whole{x}:
      Atom.is_term(e, x)
    case _:
      True{}

# the last value of a run is no list
def Ret.is_fine(+e: Val, a: Atom, fs: List<&2, Frame>) -> Bool:
  match fs:
    case Nil{}:
      Atom.is_term(e, a)
    case Con{_, _}:
      True{}

# the next step of s takes its values as what they are
def State.is_fine(s: State) -> Bool:
  match s:
    case State{c, +e, fs}:
      match c:
        case Code.op{o, _}:
          Op.is_fine(o, e)
        case Code.split{_, a, _}:
          Atom.is_term(e, a)
        case Code.unpair{a, _}:
          Atom.is_term(e, a)
        case Code.pair{_, a, _}:
          Atom.is_term(e, a)
        case Code.data{a, _}:
          Atom.is_term(e, a)
        case Code.rfl{a, _}:
          Atom.is_term(e, a)
        case Code.mat{a, _, _, _}:
          Atom.is_term(e, a)
        case Code.norm{a, _}:
          Atom.is_term(e, a)
        case Code.num{_, a, _, _}:
          Atom.is_term(e, a)
        case Code.test{r, _, b, _, _}:
          Second.is_fine(Nt.Rel.is_two(r), e, b)
        case Code.len{a, _, _}:
          Atom.is_term(e, a)
        case Code.at{a, _, _, _, _}:
          Atom.is_term(e, a)
        case Code.put{+a, n, +i, x, _, _}:
          Atom.is_term(e, a) && (Atom.is_term(e, x) || Val.skips(Atom.is_nil(n), Maybe.default(&2, Val, Atom.val(e, a), Val.nil{}), Atom.val(e, i)))
        case Code.ret{a}:
          Ret.is_fine(e, a, fs)
        case Code.eval{a}:
          Atom.is_term(e, a)
        case Code.app{_, f, _}:
          Atom.is_term(e, f)
        case Code.apply{_, f, _}:
          Atom.is_term(e, f)
        case Code.min{a, b}:
          Atom.is_term(e, a) && Atom.is_term(e, b)
        case _:
          True{}

# Steps
# -----

def Step.start(ok: Bool, c: Code, vs: Val, fs: List<&2, Frame>) -> Step:
  match ok:
    case True{}:
      Step.next{State{c, vs, fs}}
    case False{}:
      Step.wrong{}

# go on with a block that gets the values vs in the way w
def Step.enter(b: Maybe<&2, Block>, w: Way, +vs: Val, fs: List<&2, Frame>) -> Step:
  match b:
    case Some{Block{_, w2, n, c}}:
      Step.start(Way.is_eq(w2, w) && Nat.is_eq(n, Val.length(vs)), c, vs, fs)
    case None{}:
      Step.wrong{}

# end with the value v
def Step.ret(+bs: List<&2, Block>, v: Val, fs: List<&2, Frame>) -> Step:
  match fs:
    case Nil{}:
      Step.done{v}
    case Con{Frame{f, vs}, rest}:
      Step.enter(Block.find(bs, f), Way.frame{}, Val.con{v, vs}, rest)

def Step.eval.pair(dead: Bool, q: Bk.Quan, a: Val, b: Val, fs: List<&2, Frame>) -> Step:
  match dead:
    case True{}:
      Step.next{State{Code.eval{Atom.loc{0n}}, Val.con{b, Val.nil{}}, Con{Frame{Rt.pair_b(q), Val.con{a, Val.nil{}}}, fs}}}
    case False{}:
      Step.next{State{Code.eval{Atom.loc{0n}}, Val.con{a, Val.nil{}}, Con{Frame{Rt.pair_a(q), Val.con{b, Val.nil{}}}, fs}}}

def Step.eval.two(+bs: List<&2, Block>, t: Maybe<&2, Two>, v: Val, fs: List<&2, Frame>) -> Step:
  match t:
    case Some{Two{+q, a, b}}:
      Step.eval.pair(Cd.Quan.is_dead(q), q, a, b, fs)
    case None{}:
      Step.ret(bs, v, fs)

def Step.eval.if(data: Bool, +bs: List<&2, Block>, +v: Val, fs: List<&2, Frame>) -> Step:
  match data v:
    case True{} _:
      Step.ret(bs, v, fs)
    case False{} Val.exp{f, vs}:
      Step.enter(Block.find(bs, f), Way.exp{}, vs, fs)
    case False{} _:
      Step.eval.two(bs, Val.two(v), v, fs)

# end with the value of the unevaluated v
def Step.eval(+bs: List<&2, Block>, +v: Val, fs: List<&2, Frame>) -> Step:
  Step.eval.if(Val.is_data(v), bs, v, fs)

def Step.if(ok: Bool, s: State) -> Step:
  match ok:
    case True{}:
      Step.next{s}
    case False{}:
      Step.stuck{}

def Step.app.if(same: Bool, ok: Bool, c: Code, vs: Val, fs: List<&2, Frame>) -> Step:
  match same:
    case True{}:
      Step.start(ok, c, vs, fs)
    case False{}:
      Step.stuck{}

# go on with a function that gets the values vs, the first one dead (d) or not
def Step.app.enter(b: Maybe<&2, Block>, d: Bool, +vs: Val, fs: List<&2, Frame>) -> Step:
  match b:
    case Some{Block{_, Way.fun{d2}, n, c}}:
      Step.app.if(Nt.Bool.is_eq(d, d2), Nat.is_eq(n, Val.length(vs)), c, vs, fs)
    case _:
      Step.wrong{}

# call f with x; d: x is dead
def Step.app(+bs: List<&2, Block>, d: Bool, f: Val, x: Val, fs: List<&2, Frame>) -> Step:
  match f:
    case Val.fun{g, vs}:
      Step.app.enter(Block.find(bs, g), d, Val.con{x, vs}, fs)
    case _:
      Step.stuck{}

# fs, with a frame that calls the function it waits for with the list xs. A tail that is no
# list goes there too, and is wrong when the frame takes it: the low language keeps it
def Step.apply.rest(t: Bool, xs: Val, fs: List<&2, Frame>) -> List<&2, Frame>:
  match xs:
    case Val.nil{}:
      fs
    case xs0:
      Con{Frame{Rt.apply(t), Val.con{xs0, Val.nil{}}}, fs}

def Step.apply.if(dead: Bool, t: Bool, +bs: List<&2, Block>, f: Val, x: Val, fs: List<&2, Frame>) -> Step:
  match dead t:
    case True{} _:
      Step.app(bs, True{}, f, x, fs)
    case False{} False{}:
      Step.app(bs, False{}, f, x, fs)
    case False{} True{}:
      Step.next{State{Code.eval{Atom.loc{0n}}, Val.con{x, Val.nil{}}, Con{Frame{Rt.app(), Val.con{f, Val.nil{}}}, fs}}}

# call f with the list xs of its arguments
def Step.apply(+bs: List<&2, Block>, +t: Bool, f: Val, xs: Val, fs: List<&2, Frame>) -> Step:
  match xs:
    case Val.nil{}:
      Step.ret(bs, f, fs)
    case Val.con{Val.lab{q}, Val.con{x, rest}}:
      Step.apply.if(Sd.Name.is_eq(q, Cd.Name.quan(True{})), t, bs, f, x, Step.apply.rest(t, rest, fs))
    case _:
      Step.wrong{}

def Step.more(v: Val, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.con{_, _}:
      Step.next{State{h, e, fs}}
    case Val.nil{}:
      Step.next{State{m, e, fs}}
    case _:
      Step.wrong{}

def Step.open(v: Val, c: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.con{a, b}:
      Step.next{State{c, Val.snoc(Val.snoc(e, a), b), fs}}
    case _:
      Step.wrong{}

def Step.split(d: Bool, t: Maybe<&2, Two>, c: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match t:
    case Some{Two{q, a, b}}:
      Step.if(Nt.Bool.is_eq(d, Cd.Quan.is_dead(q)), State{c, Val.snoc(Val.snoc(e, a), b), fs})
    case None{}:
      Step.stuck{}

def Step.unpair(t: Maybe<&2, Two>, c: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match t:
    case Some{Two{q, a, b}}:
      Step.next{State{c, Val.snoc(Val.snoc(Val.snoc(e, Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}), a), b), fs}}
    case None{}:
      Step.stuck{}

def Step.pick(hit: Bool, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match hit:
    case True{}:
      Step.next{State{h, e, fs}}
    case False{}:
      Step.next{State{m, e, fs}}

def Step.mat(v: Val, k: List<&2, Word(8n)>, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.lab{j}:
      Step.pick(Sd.Name.is_eq(j, k), h, m, e, fs)
    case _:
      Step.stuck{}

def Step.bind(v: Maybe<&2, Val>, c: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Some{x}:
      Step.next{State{c, Val.snoc(e, x), fs}}
    case None{}:
      Step.stuck{}

def Step.arm.hit(ok: Bool, vs: Val, h: Code, o: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match ok:
    case True{}:
      Step.next{State{h, Val.append(e, vs), fs}}
    case False{}:
      Step.next{State{o, e, fs}}

def Step.arm.if(hit: Bool, n: Nat, +vs: Val, h: Code, o: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match hit:
    case True{}:
      Step.arm.hit(Nat.is_eq(n, Val.length(vs)), vs, h, o, e, fs)
    case False{}:
      Step.next{State{m, e, fs}}

def Step.arm.of(v: Maybe<&2, View>, k: List<&2, Word(8n)>, n: Nat, h: Code, o: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Some{View{j, vs}}:
      Step.arm.if(Sd.Name.is_eq(j, k), n, vs, h, o, m, e, fs)
    case None{}:
      Step.wrong{}

def Step.arm(v: Val, k: List<&2, Word(8n)>, n: Nat, h: Code, o: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.odd{j}:
      Step.pick(Sd.Name.is_eq(j, k), o, m, e, fs)
    case v0:
      Step.arm.of(Val.view(v0), k, n, h, o, m, e, fs)

def Step.test(r: Maybe<&2, Bool>, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match r:
    case Some{b}:
      Step.pick(b, h, m, e, fs)
    case None{}:
      Step.wrong{}

def Step.rfl(v: Val, s: State) -> Step:
  match v:
    case Val.rfl{}:
      Step.next{s}
    case _:
      Step.stuck{}

def Step.min.of(m: Maybe<Bk.Term>, +bs: List<&2, Block>, fs: List<&2, Frame>) -> Step:
  match m:
    case Some{Bk.Term.Lab{k}}:
      Step.ret(bs, Val.lab{k}, fs)
    case _:
      Step.stuck{}

def Step.min(a: Val, b: Val, +bs: List<&2, Block>, fs: List<&2, Frame>) -> Step:
  match a b:
    case Val.lab{i} Val.lab{j}:
      Step.min.of(El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}), bs, fs)
    case _ _:
      Step.stuck{}

def Step.with(v: Maybe<&2, Val>, f: Val -> Step) -> Step:
  match v:
    case Some{x}:
      f(x)
    case None{}:
      Step.wrong{}

def Step.with2(v: Maybe<&2, Val>, w: Maybe<&2, Val>, f: Val -> Val -> Step) -> Step:
  match v w:
    case Some{x} Some{y}:
      f(x, y)
    case _ _:
      Step.wrong{}

def Step.found(v: Maybe<&2, Val>, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Some{x}:
      Step.next{State{h, Val.snoc(e, x), fs}}
    case None{}:
      Step.next{State{m, e, fs}}

def Step.array(v: Maybe<&2, Maybe<&2, Val>>, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Some{x}:
      Step.found(x, h, m, e, fs)
    case None{}:
      Step.wrong{}

# what the next instruction of s does
def State.step.of(+bs: List<&2, Block>, s: State) -> Step:
  match s:
    case State{c, +e, fs}:
      match c:
        case Code.op{o, c2}:
          Step.with(Op.run(o, e), v => Step.next{State{c2, Val.snoc(e, v), fs}})
        case Code.push{f, as, c2}:
          Step.with(Atom.vals(e, as), vs => Step.next{State{c2, e, Con{Frame{f, vs}, fs}}})
        case Code.open{a, c2}:
          Step.with(Atom.val(e, a), v => Step.open(v, c2, e, fs))
        case Code.split{d, a, c2}:
          Step.with(Atom.val(e, a), v => Step.split(d, Val.two(v), c2, e, fs))
        case Code.unpair{a, c2}:
          Step.with(Atom.val(e, a), v => Step.unpair(Val.two(v), c2, e, fs))
        case Code.pair{d, a, c2}:
          Step.with(Atom.val(e, a), v => Step.split(d, Val.pair(v), c2, e, fs))
        case Code.data{a, c2}:
          Step.with(Atom.val(e, a), v => Step.if(Val.is_data(v), State{c2, e, fs}))
        case Code.rfl{a, c2}:
          Step.with(Atom.val(e, a), v => Step.rfl(v, State{c2, e, fs}))
        case Code.mat{a, k, h, m}:
          Step.with(Atom.val(e, a), v => Step.mat(v, k, h, m, e, fs))
        case Code.norm{a, c2}:
          Step.with(Atom.val(e, a), v => Step.bind(Val.norm(v), c2, e, fs))
        case Code.more{a, h, m}:
          Step.with(Atom.val(e, a), v => Step.more(v, h, m, e, fs))
        case Code.arm{a, k, n, h, o, m}:
          Step.with(Atom.val(e, a), v => Step.arm(v, k, n, h, o, m, e, fs))
        case Code.num{t, a, h, m}:
          Step.with(Atom.val(e, a), v => Step.pick(Val.is_num(t, v), h, m, e, fs))
        case Code.test{r, a, b, h, m}:
          Step.with2(Atom.val(e, a), Atom.val(e, b), x => y => Step.test(Rel.run(r, x, y), h, m, e, fs))
        case Code.len{a, h, m}:
          Step.with(Atom.val(e, a), v => Step.found(Val.size(v), h, m, e, fs))
        case Code.at{a, +n, i, h, m}:
          Step.with(Atom.val(e, a), +v => Step.with2(Atom.val(e, n), Atom.val(e, i), y => z => Step.array(Val.index(Atom.is_nil(n), v, y, z, n0 => i0 => Val.look(v, n0, i0)), h, m, e, fs)))
        case Code.put{a, +n, i, x, h, m}:
          Step.with2(Atom.val(e, a), Atom.val(e, x), +v => w => Step.with2(Atom.val(e, n), Atom.val(e, i), y => z => Step.array(Val.index(Atom.is_nil(n), v, y, z, n0 => i0 => Val.write(v, n0, i0, w)), h, m, e, fs)))
        case Code.ret{a}:
          Step.with(Atom.val(e, a), v => Step.ret(bs, v, fs))
        case Code.eval{a}:
          Step.with(Atom.val(e, a), v => Step.eval(bs, v, fs))
        case Code.app{d, f, x}:
          Step.with2(Atom.val(e, f), Atom.val(e, x), g => y => Step.app(bs, d, g, y, fs))
        case Code.apply{t, f, p}:
          Step.with2(Atom.val(e, f), Atom.val(e, p), g => xs => Step.apply(bs, t, g, xs, fs))
        case Code.jump{f, as}:
          Step.with(Atom.vals(e, as), vs => Step.enter(Block.find(bs, f), Way.run{}, vs, fs))
        case Code.min{a, b}:
          Step.with2(Atom.val(e, a), Atom.val(e, b), x => y => Step.min(x, y, bs, fs))
        case Code.stuck{}:
          Step.stuck{}

def State.step.if(fine: Bool, bs: List<&2, Block>, s: State) -> Step:
  match fine:
    case True{}:
      State.step.of(bs, s)
    case False{}:
      Step.wrong{}

# one step of the program bs
def State.step(bs: List<&2, Block>, +s: State) -> Step:
  State.step.if(State.is_fine(s), bs, s)

# what the step s gives after at most n more steps
def State.run(n: Nat, +bs: List<&2, Block>, s: Step) -> Step:
  match n s:
    case 1n+m Step.next{t}:
      State.run(m, bs, State.step(bs, t))
    case _ s2:
      s2

# Room
# ----
#
# Select asks at the start of a block for the words of all cells that it makes.

# the words that the cell of o takes
def Op.room(o: Op) -> Nat:
  match o:
    case Op.tup{_, _, _}:
      2n
    case Op.con{_, _}:
      2n
    case Op.ctor{_, as}:
      List.length(&2, Atom, as)
    case Op.fun{_, as}:
      1n+List.length(&2, Atom, as)
    case Op.exp{_, as}:
      1n+List.length(&2, Atom, as)
    case Op.whole{_}:
      2n
    case _:
      0n

# the words of a frame that holds the values as
def Frame.room(as: List<&2, Atom>) -> Nat:
  2n+List.length(&2, Atom, as)

# the words that the runtime may take for Code.norm; and for Code.split and Code.unpair
def Norm.room() -> Nat:
  24n

def Split.room() -> Nat:
  32n

# the words that the runtime may take for Code.put: a cell of 2 words for each half on the way down,
# at most 31 of them, and one on the way back; the cell of a leaf, 8 words for a new version of
# a flat array, and 8 for the old element
def Put.room() -> Nat:
  144n

# the words of the cell that the runtime may make for an element of a flat array
def Row.room() -> Nat:
  8n

def Arm.room.if(leaf: Bool) -> Nat:
  match leaf:
    case True{}:
      Row.room()
    case False{}:
      0n

# the words that the runtime may take to open the constructor k of r fields
def Arm.room(k: List<&2, Word(8n)>, r: Nat) -> Nat:
  match r:
    case 1n:
      Arm.room.if(Nm.Name.same(k, Name.leaf()))
    case _:
      0n

# the words of the cells of c, on the path that takes the most
def Code.room(c: Code) -> Nat:
  match c:
    case Code.op{o, d}:
      Nat.add(Op.room(o), Code.room(d))
    case Code.push{_, as, d}:
      Nat.add(Frame.room(as), Code.room(d))
    case Code.open{_, d}:
      Code.room(d)
    case Code.split{_, _, d}:
      Nat.add(Split.room(), Code.room(d))
    case Code.unpair{_, d}:
      Nat.add(Split.room(), Code.room(d))
    case Code.pair{_, _, d}:
      Code.room(d)
    case Code.data{_, d}:
      Code.room(d)
    case Code.rfl{_, d}:
      Code.room(d)
    case Code.mat{_, _, h, m}:
      Nat.max(Code.room(h), Code.room(m))
    case Code.norm{_, d}:
      Nat.add(Norm.room(), Code.room(d))
    case Code.arm{_, k, r, h, o, m}:
      Nat.max(Nat.add(Arm.room(k, r), Code.room(h)), Nat.max(Code.room(o), Code.room(m)))
    case Code.more{_, h, m}:
      Nat.max(Code.room(h), Code.room(m))
    case Code.num{_, _, h, m}:
      Nat.max(Code.room(h), Code.room(m))
    case Code.test{_, _, _, h, m}:
      Nat.max(Code.room(h), Code.room(m))
    case Code.len{_, h, m}:
      Nat.max(Code.room(h), Code.room(m))
    case Code.at{_, _, _, h, m}:
      Nat.add(Row.room(), Nat.max(Code.room(h), Code.room(m)))
    case Code.put{_, _, _, _, h, m}:
      Nat.add(Put.room(), Nat.max(Code.room(h), Code.room(m)))
    case _:
      0n

# Blocks that fit
# ---------------
#
# What a block must be so that Select can write it: a word holds each constant, and a cell
# the values of each constructor, function, thunk and frame. The rest depends on other
# blocks (spec.bend: Block.is_ok).

def Val.is_nil(vs: Val) -> Bool:
  match vs:
    case Val.nil{}:
      True{}
    case _:
      False{}

# a word holds v: it has no cell, and its number fits
def Val.is_flat(v: Val) -> Bool:
  match v:
    case Val.tup{_, _, _}:
      False{}
    case Val.con{_, _}:
      False{}
    case Val.ctor{_, vs}:
      Val.is_nil(vs)
    case Val.fun{_, vs}:
      Val.is_nil(vs)
    case Val.exp{_, vs}:
      Val.is_nil(vs)
    case Val.nat{n}:
      Nt.Nat.fits(n)
    case Val.word{n, _}:
      Nat.is_le(n, 32n)
    case _:
      True{}

def Atom.fits(a: Atom) -> Bool:
  match a:
    case Atom.loc{_}:
      True{}
    case Atom.imm{v}:
      Val.is_flat(v)

def Atoms.fit(as: List<&2, Atom>) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, rest}:
      Atom.fits(a) && Atoms.fit(rest)

# the same for the values of a cell with i words more, which its first word can count
def Atoms.hold(as: List<&2, Atom>, i: Nat) -> Bool:
  match as:
    case Nil{}:
      True{}
    case Con{a, +rest}:
      Atom.fits(a) && Atoms.fit(rest) && Nat.is_le(Nat.add(i, 1n+List.length(&2, Atom, rest)), Nt.Cell.limit())

# a constructor with a cell has 1 to 15 fields
def Fields.fit(+n: Nat) -> Bool:
  Nat.is_lt(0n, n) && Nat.is_lt(n, 16n)

def Op.fits(o: Op) -> Bool:
  match o:
    case Op.tup{_, a, b}:
      Atom.fits(a) && Atom.fits(b)
    case Op.con{a, b}:
      Atom.fits(a) && Atom.fits(b)
    case Op.ctor{_, +as}:
      Atoms.fit(as) && Fields.fit(List.length(&2, Atom, as))
    case Op.fun{_, as}:
      Atoms.hold(as, 1n)
    case Op.exp{_, as}:
      Atoms.hold(as, 1n)
    case Op.prim{p, a, b}:
      Nt.Op.is_valid(Nt.Op.prim{p}) && Atom.fits(a) && Atom.fits(b)
    case Op.pick{_, a, b, x, y}:
      Atom.fits(a) && Atom.fits(b) && Atom.fits(x) && Atom.fits(y)
    case Op.whole{x}:
      Atom.fits(x)

# the code c, whose cells take at most left words
def Code.fits(c: Code, +left: Nat) -> Bool:
  match c:
    case Code.op{+o, d}:
      +n = Op.room(o)
      Op.fits(o) && Nat.is_le(n, left) && Code.fits(d, Nat.sub(left, n))
    case Code.push{_, +as, d}:
      +n = Frame.room(as)
      Atoms.hold(as, 2n) && Nat.is_le(n, left) && Code.fits(d, Nat.sub(left, n))
    case Code.open{a, d}:
      Atom.fits(a) && Code.fits(d, left)
    case Code.split{_, a, d}:
      Atom.fits(a) && Nat.is_le(Split.room(), left) && Code.fits(d, Nat.sub(left, Split.room()))
    case Code.unpair{a, d}:
      Atom.fits(a) && Nat.is_le(Split.room(), left) && Code.fits(d, Nat.sub(left, Split.room()))
    case Code.pair{_, a, d}:
      Atom.fits(a) && Code.fits(d, left)
    case Code.data{a, d}:
      Atom.fits(a) && Code.fits(d, left)
    case Code.rfl{a, d}:
      Atom.fits(a) && Code.fits(d, left)
    case Code.mat{a, _, h, m}:
      Atom.fits(a) && Code.fits(h, left) && Code.fits(m, left)
    case Code.norm{a, d}:
      Atom.fits(a) && Nat.is_le(Norm.room(), left) && Code.fits(d, Nat.sub(left, Norm.room()))
    case Code.arm{a, k, r, h, o, m}:
      +n = Arm.room(k, r)
      Atom.fits(a) && Nat.is_le(n, left) && Code.fits(h, Nat.sub(left, n)) && Code.fits(o, left) && Code.fits(m, left)
    case Code.more{a, h, m}:
      Atom.fits(a) && Code.fits(h, left) && Code.fits(m, left)
    case Code.num{t, a, h, m}:
      Nt.Num.is_valid(t) && Atom.fits(a) && Code.fits(h, left) && Code.fits(m, left)
    case Code.test{_, a, b, h, m}:
      Atom.fits(a) && Atom.fits(b) && Code.fits(h, left) && Code.fits(m, left)
    case Code.len{a, h, m}:
      Atom.fits(a) && Code.fits(h, left) && Code.fits(m, left)
    case Code.at{a, n, i, h, m}:
      +rest = Nat.sub(left, Row.room())
      Atom.fits(a) && Atom.fits(n) && Atom.fits(i) && Nat.is_le(Row.room(), left) && Code.fits(h, rest) && Code.fits(m, rest)
    case Code.put{a, n, i, x, h, m}:
      +rest = Nat.sub(left, Put.room())
      Atom.fits(a) && Atom.fits(n) && Atom.fits(i) && Atom.fits(x) && Nat.is_le(Put.room(), left) && Code.fits(h, rest) && Code.fits(m, rest)
    case Code.ret{a}:
      Atom.fits(a)
    case Code.eval{a}:
      Atom.fits(a)
    case Code.app{_, f, x}:
      Atom.fits(f) && Atom.fits(x)
    case Code.apply{_, f, p}:
      Atom.fits(f) && Atom.fits(p)
    case Code.jump{_, as}:
      Atoms.fit(as)
    case Code.min{a, b}:
      Atom.fits(a) && Atom.fits(b)
    case Code.stuck{}:
      True{}

# a cell can hold n captured values, and the first word that counts them
def Held.fits(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      Nat.is_le(2n+p, Nt.Cell.limit())

# how many values a block may get in the way w. From a jump: with the frame, these are
# the most words that a collection keeps. Else: as many as a cell holds
def Way.fits(w: Way, n: Nat) -> Bool:
  match w:
    case Way.run{}:
      Nat.is_le(n, 39n)
    case _:
      Held.fits(n)

# the block b fits, and its cells take at most most words
def Block.fits(b: Block, most: U32) -> Bool:
  match b:
    case Block{_, w, n, c}:
      Way.fits(w, n) && Code.fits(c, U32.to_nat(most))
