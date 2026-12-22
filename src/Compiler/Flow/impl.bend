import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Code/impl.bend as Cd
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

# a kind of number
type Num is Data:
  Num.nat{}
  Num.u32{}
  Num.word{n: Nat}

# a primitive: what a def of Base does, on numbers
type Prim is Data:
  Prim.nat_add{}
  Prim.nat_sub{}
  Prim.nat_double{}
  Prim.u32_inc{}
  Prim.u32_add{}
  Prim.u32_sub{}
  Prim.u32_not{}
  Prim.u32_and{}
  Prim.u32_or{}
  Prim.u32_xor{}
  Prim.u32_shl{}
  Prim.u32_shr{}
  Prim.u32_shln{}
  Prim.u32_shrn{}
  Prim.u32_to_nat{}
  Prim.u32_from_nat{}

# a test of two numbers of one kind
type Test is Data:
  Test.eq{}
  Test.lt{}

# what a code can bind
type Op is Data:
  Op.tup{q: Bk.Quan, a: Atom, b: Atom}
  Op.con{a: Atom, b: Atom}
  # a constructor with a field
  Op.ctor{k: List<&2, Word(8n)>, as: List<&2, Atom>}
  Op.fun{f: Nt.Fn, as: List<&2, Atom>}
  Op.exp{f: Nt.Fn, as: List<&2, Atom>}
  # a primitive of one argument does not look at b
  Op.prim{p: Prim, a: Atom, b: Atom}
  # the Bool of a test
  Op.test{o: Test, a: Atom, b: Atom}

type Code is Data:
  Code.op{o: Op, c: Code}
  # run c with a frame of the block f, which has the values as
  Code.push{f: Nt.Fn, as: List<&2, Atom>, c: Code}
  # the codes below do what those of Code do
  Code.open{a: Atom, c: Code}
  Code.split{d: Bool, a: Atom, c: Code}
  Code.unpair{a: Atom, c: Code}
  Code.data{a: Atom, c: Code}
  Code.rfl{a: Atom, c: Code}
  Code.mat{a: Atom, k: List<&2, Word(8n)>, h: Code, m: Code}
  # bind a as a constructor: the pairs of its fields get the quantity Q1
  Code.norm{a: Atom, c: Code}
  # a comes from Code.norm: h, which binds the n fields, when a is the
  # constructor k, else m
  Code.arm{a: Atom, k: List<&2, Word(8n)>, n: Nat, h: Code, m: Code}
  # h when a is a number of the kind t, else m
  Code.num{t: Num, a: Atom, h: Code, m: Code}
  Code.test{o: Test, a: Atom, b: Atom, h: Code, m: Code}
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

# the constructor k, when it is Succ, WCon or U32 as they say
def Val.pack.of(succ: Bool, wcon: Bool, u32: Bool, k: List<&2, Word(8n)>, +vs: Val) -> Val:
  match succ wcon u32 vs:
    case True{} _ _ Val.con{Val.nat{+n}, Val.nil{}}:
      Pack.nat(Nt.Nat.is_top(n), n, k, vs)
    case False{} True{} _ Val.con{Val.ctor{h, Val.nil{}}, Val.con{Val.word{+n, w}, Val.nil{}}}:
      Pack.con(Nat.is_lt(n, 32n), h, n, w, k, vs)
    case False{} False{} True{} Val.con{Val.word{n, w}, Val.nil{}}:
      Pack.u32(n, w, k, vs)
    case _ _ _ _:
      Val.ctor{k, vs}

# the constructor k with the fields vs: a number when it can be one
def Val.pack(+k: List<&2, Word(8n)>, vs: Val) -> Val:
  Val.pack.of(Sd.Name.is_eq(k, Nt.Name.succ()), Sd.Name.is_eq(k, Pg.Program.name.wcon()), Sd.Name.is_eq(k, Nt.Name.u32()), k, vs)

def Val.is_num(t: Num, v: Val) -> Bool:
  match t v:
    case Num.nat{} Val.nat{_}:
      True{}
    case Num.u32{} Val.u32{_}:
      True{}
    case Num.word{n} Val.word{m, _}:
      Nat.is_eq(m, n)
    case _ _:
      False{}

def Prim.run(p: Prim, a: Val, b: Val) -> Maybe<&2, Val>:
  match p a b:
    case Prim.nat_add{} Val.nat{x} Val.nat{y}:
      Some{Val.nat{Nat.add(x, y)}}
    case Prim.nat_sub{} Val.nat{x} Val.nat{y}:
      Some{Val.nat{Nat.sub(x, y)}}
    case Prim.nat_double{} Val.nat{x} _:
      Some{Val.nat{Nat.double(x)}}
    case Prim.u32_inc{} Val.u32{x} _:
      Some{Val.u32{U32.inc(x)}}
    case Prim.u32_add{} Val.u32{x} Val.u32{y}:
      Some{Val.u32{U32.add(x, y)}}
    case Prim.u32_sub{} Val.u32{x} Val.u32{y}:
      Some{Val.u32{U32.sub(x, y)}}
    case Prim.u32_not{} Val.u32{x} _:
      Some{Val.u32{U32.not(x)}}
    case Prim.u32_and{} Val.u32{x} Val.u32{y}:
      Some{Val.u32{U32.and(x, y)}}
    case Prim.u32_or{} Val.u32{x} Val.u32{y}:
      Some{Val.u32{U32.or(x, y)}}
    case Prim.u32_xor{} Val.u32{x} Val.u32{y}:
      Some{Val.u32{U32.xor(x, y)}}
    case Prim.u32_shl{} Val.u32{x} _:
      Some{Val.u32{U32.shl(x)}}
    case Prim.u32_shr{} Val.u32{x} _:
      Some{Val.u32{U32.shr(x)}}
    case Prim.u32_shln{} Val.u32{x} Val.nat{n}:
      Some{Val.u32{U32.shln(x, n)}}
    case Prim.u32_shrn{} Val.u32{x} Val.nat{n}:
      Some{Val.u32{U32.shrn(x, n)}}
    case Prim.u32_to_nat{} Val.u32{x} _:
      Some{Val.nat{U32.to_nat(x)}}
    case Prim.u32_from_nat{} Val.nat{x} _:
      Some{Val.u32{U32.from_nat(x)}}
    case _ _ _:
      None{}

def Test.nat(o: Test, a: Nat, b: Nat) -> Bool:
  match o:
    case Test.eq{}:
      Nat.is_eq(a, b)
    case Test.lt{}:
      Nat.is_lt(a, b)

def Test.u32(o: Test, a: U32, b: U32) -> Bool:
  match o:
    case Test.eq{}:
      U32.is_eq(a, b)
    case Test.lt{}:
      U32.is_lt(a, b)

def Test.word(ok: Bool, o: Test, a: Nat, b: Nat) -> Maybe<&2, Bool>:
  match ok:
    case True{}:
      Some{Test.nat(o, a, b)}
    case False{}:
      None{}

def Test.run(o: Test, a: Val, b: Val) -> Maybe<&2, Bool>:
  match a b:
    case Val.nat{x} Val.nat{y}:
      Some{Test.nat(o, x, y)}
    case Val.u32{x} Val.u32{y}:
      Some{Test.u32(o, x, y)}
    case Val.word{+n, w} Val.word{+m, v}:
      Test.word(Nat.is_eq(n, m), o, Word.to_nat(n, w), Word.to_nat(m, v))
    case _ _:
      None{}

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

def Atom.val2(+e: Val, a: Atom, b: Atom, f: Val -> Val -> Maybe<&2, Val>) -> Maybe<&2, Val>:
  Maybe.bind(&2, Val, Val, Atom.val(e, a), x => Maybe.bind(&2, Val, Val, Atom.val(e, b), y => f(x, y)))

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
    case Op.test{o2, a, b}:
      Atom.val2(e, a, b, x => y => Maybe.map(&2, Bool, Val, c => Val.bool(c), Test.run(o2, x, y)))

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

# fs, with a frame that calls the function it waits for with the list xs
def Step.apply.rest(t: Bool, xs: Val, fs: List<&2, Frame>) -> List<&2, Frame>:
  match xs:
    case Val.con{a, b}:
      Con{Frame{Rt.apply(t), Val.con{Val.con{a, b}, Val.nil{}}}, fs}
    case _:
      fs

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

def Step.arm.hit(ok: Bool, vs: Val, h: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match ok:
    case True{}:
      Step.next{State{h, Val.append(e, vs), fs}}
    case False{}:
      Step.stuck{}

def Step.arm.if(hit: Bool, n: Nat, +vs: Val, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match hit:
    case True{}:
      Step.arm.hit(Nat.is_eq(n, Val.length(vs)), vs, h, e, fs)
    case False{}:
      Step.next{State{m, e, fs}}

def Step.arm.odd(hit: Bool, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match hit:
    case True{}:
      Step.stuck{}
    case False{}:
      Step.next{State{m, e, fs}}

def Step.arm.of(v: Maybe<&2, View>, k: List<&2, Word(8n)>, n: Nat, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Some{View{j, vs}}:
      Step.arm.if(Sd.Name.is_eq(j, k), n, vs, h, m, e, fs)
    case None{}:
      Step.wrong{}

def Step.arm(v: Val, k: List<&2, Word(8n)>, n: Nat, h: Code, m: Code, e: Val, fs: List<&2, Frame>) -> Step:
  match v:
    case Val.odd{j}:
      Step.arm.odd(Sd.Name.is_eq(j, k), m, e, fs)
    case v0:
      Step.arm.of(Val.view(v0), k, n, h, m, e, fs)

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

# one step of the program bs
def State.step(+bs: List<&2, Block>, s: State) -> Step:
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
        case Code.data{a, c2}:
          Step.with(Atom.val(e, a), v => Step.if(Val.is_data(v), State{c2, e, fs}))
        case Code.rfl{a, c2}:
          Step.with(Atom.val(e, a), v => Step.rfl(v, State{c2, e, fs}))
        case Code.mat{a, k, h, m}:
          Step.with(Atom.val(e, a), v => Step.mat(v, k, h, m, e, fs))
        case Code.norm{a, c2}:
          Step.with(Atom.val(e, a), v => Step.bind(Val.norm(v), c2, e, fs))
        case Code.arm{a, k, n, h, m}:
          Step.with(Atom.val(e, a), v => Step.arm(v, k, n, h, m, e, fs))
        case Code.num{t, a, h, m}:
          Step.with(Atom.val(e, a), v => Step.pick(Val.is_num(t, v), h, m, e, fs))
        case Code.test{o, a, b, h, m}:
          Step.with2(Atom.val(e, a), Atom.val(e, b), x => y => Step.test(Test.run(o, x, y), h, m, e, fs))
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

# what the step s gives after at most n more steps
def State.run(n: Nat, +bs: List<&2, Block>, s: Step) -> Step:
  match n s:
    case 1n+m Step.next{t}:
      State.run(m, bs, State.step(bs, t))
    case _ s2:
      s2
