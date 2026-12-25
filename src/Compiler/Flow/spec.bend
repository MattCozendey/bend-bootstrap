# flow: programs of blocks, and what their runs give
# ==================================================
#
# How the blocks of a program are put together, when they are well formed, how a run of
# them goes turn by turn, and how many words it holds. The laws of the optimizer, which
# writes the blocks, and those of the selection, which reads them, both speak of this.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Session/impl.bend as Sn
import ../Native/impl.bend as Nt
import ./impl.bend as Fl

# Programs
# --------

# the blocks that come from h, in the order of their numbers
type Part is Data:
  Part{h: Nt.Home, bs: List<&2, Fl.Block>}

type Prog is Data:
  Prog{
    # the blocks that start it: the first one takes the input. Their numbers are
    # those of the runtime from Prog.start() on
    st: List<&2, Fl.Block>,
    ps: List<&2, Part>}

# the first number that the runtime does not have (Runtime: Rt.start)
def Prog.start() -> Nat:
  109n

def Parts.blocks(ps: List<&2, Part>) -> List<&2, Fl.Block>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Part{_, bs}, rest}:
      List.append(&2, Fl.Block, bs, Parts.blocks(rest))

# all blocks of p, with those that every program has
def Prog.blocks(p: Prog) -> List<&2, Fl.Block>:
  match p:
    case Prog{st, ps}:
      List.append(&2, Fl.Block, Fl.Rt.blocks(), List.append(&2, Fl.Block, Fl.Rt.lists(), Con{Fl.Rt.thunk(), List.append(&2, Fl.Block, st, Parts.blocks(ps))}))

# Bytes
# -----

# the constructor k of the fields fs, as a term
def Fields.term(fs: Bk.Term, k: List<&2, Word(8n)>) -> Bk.Term:
  Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, fs}

def Nat.term(n: Nat) -> Bk.Term:
  match n:
    case 0n:
      Pg.Program.ctor(Nt.Name.zero(), [])
    case 1n+p:
      Pg.Program.ctor(Nt.Name.succ(), [Nat.term(p)])

# the term of the value v; Efq{} for one that no list of bytes holds. in: v is the
# list of a constructor's fields
def Val.term(v: Fl.Val, in: Bool) -> Bk.Term:
  match v in:
    case Fl.Val.con{a, b} True{}:
      Bk.Term.Tup{Bk.Quan.Q1{}, Val.term(a, False{}), Val.term(b, True{})}
    case Fl.Val.nil{} True{}:
      Bk.Term.Lab{Pg.Program.name.unit()}
    case Fl.Val.lab{k} False{}:
      Bk.Term.Lab{k}
    case Fl.Val.rfl{} False{}:
      Bk.Term.Rfl{}
    case Fl.Val.tup{q, a, b} False{}:
      Bk.Term.Tup{q, Val.term(a, False{}), Val.term(b, False{})}
    case Fl.Val.ctor{k, vs} False{}:
      Fields.term(Val.term(vs, True{}), k)
    case Fl.Val.nat{n} False{}:
      Nat.term(n)
    case Fl.Val.u32{U32{w}} False{}:
      Pg.Program.ctor(Nt.Name.u32(), [Pg.Program.word(32n, w)])
    case Fl.Val.word{n, w} False{}:
      Pg.Program.word(n, w)
    case _ _:
      Bk.Term.Efq{}

# the list of bytes that a value is
def Val.bytes(v: Fl.Val) -> Maybe<&2, List<&2, Word(8n)>>:
  Pg.Program.unbytes(Val.term(v, False{}))

def Bytes.fields(b: Word(8n), rest: Fl.Val) -> Fl.Val:
  Fl.Val.con{Fl.Val.word{8n, b}, Fl.Val.con{rest, Fl.Val.nil{}}}

# the value of a list of bytes that the host gives
def Bytes.val(i: List<&2, Word(8n)>) -> Fl.Val:
  match i:
    case Nil{}:
      Fl.Val.nullary(Pg.Program.name.nil())
    case Con{b, rest}:
      Fl.Val.ctor{Pg.Program.name.con(), Bytes.fields(b, Bytes.val(rest))}

# Turns
# -----

type Turn is Data:
  # the bytes of a result
  Turn.halt{out: List<&2, Word(8n)>}
  # those of a request, and the function that takes the answer
  Turn.ask{req: List<&2, Word(8n)>, k: Fl.Val}
  # the program is stuck, or its value is neither
  Turn.none{}
  Turn.wrong{}
  # it takes more steps
  Turn.more{}

# a pair of the quantity Q1
type Live is Data:
  Live{a: Fl.Val, b: Fl.Val}

def Two.live(t: Maybe<&2, Fl.Two>) -> Maybe<&2, Live>:
  match t:
    case Some{Fl.Two{Bk.Quan.Q1{}, a, b}}:
      Some{Live{a, b}}
    case _:
      None{}

def Val.live(v: Fl.Val) -> Maybe<&2, Live>:
  Two.live(Fl.Val.two(v))

def Ask.if(ok: Bool, req: Maybe<&2, List<&2, Word(8n)>>, k: Fl.Val) -> Turn:
  match ok req:
    case True{} Some{bs}:
      Turn.ask{bs, k}
    case _ _:
      Turn.none{}

# req: the first field; r: the second one and the end
def Ask.end(is_do: Bool, req: Fl.Val, r: Maybe<&2, Live>) -> Turn:
  match r:
    case Some{Live{k, Fl.Val.lab{u}}}:
      Ask.if(is_do && Sd.Name.is_eq(u, Pg.Program.name.unit()), Val.bytes(req), k)
    case _:
      Turn.none{}

def Ask.fields(is_do: Bool, r: Maybe<&2, Live>) -> Turn:
  match r:
    case Some{Live{req, b}}:
      Ask.end(is_do, req, Val.live(b))
    case None{}:
      Turn.none{}

# the request that a value is: Do{req, k}, as Session.unstep reads its term
def Val.ask(r: Maybe<&2, Live>) -> Turn:
  match r:
    case Some{Live{Fl.Val.lab{j}, b}}:
      Ask.fields(Sd.Name.is_eq(j, Sn.Session.name.do()), Val.live(b))
    case _:
      Turn.none{}

def Val.turn.of(bs: Maybe<&2, List<&2, Word(8n)>>, v: Fl.Val) -> Turn:
  match bs:
    case Some{out}:
      Turn.halt{out}
    case None{}:
      Val.ask(Val.live(v))

# how a turn ends whose last value is v
def Val.turn(+v: Fl.Val) -> Turn:
  Val.turn.of(Val.bytes(v), v)

def Step.turn(s: Fl.Step) -> Turn:
  match s:
    case Fl.Step.next{_}:
      Turn.more{}
    case Fl.Step.done{v}:
      Val.turn(v)
    case Fl.Step.stuck{}:
      Turn.none{}
    case Fl.Step.wrong{}:
      Turn.wrong{}

# the start of a turn with the input i. k: the function that waits for it; None{}: it
# is the first turn
def Turn.start(k: Maybe<&2, Fl.Val>, i: List<&2, Word(8n)>) -> Fl.State:
  match k:
    case None{}:
      Fl.State{Fl.Code.jump{Nt.Fn.rt{Prog.start()}, [Fl.Atom.loc{0n}]}, Fl.Val.con{Bytes.val(i), Fl.Val.nil{}}, Nil{}}
    case Some{f}:
      Fl.State{Fl.Code.app{False{}, Fl.Atom.loc{0n}, Fl.Atom.loc{1n}}, Fl.Val.con{f, Fl.Val.con{Bytes.val(i), Fl.Val.nil{}}}, Nil{}}

# a turn, in at most n steps
def Flow.turn(n: Nat, bs: List<&2, Fl.Block>, k: Maybe<&2, Fl.Val>, i: List<&2, Word(8n)>) -> Turn:
  Step.turn(Fl.State.run(n, bs, Fl.Step.next{Turn.start(k, i)}))

# how a run ends whose turn ended with t. rs: the answers that the host still has
def Flow.turns(rs: List<&2, List<&2, Word(8n)>>, t: Turn, +n: Nat, +bs: List<&2, Fl.Block>) -> Nt.End:
  match rs t:
    case _ Turn.halt{out}:
      Nt.End.halt{Nil{}, out}
    case Nil{} Turn.ask{req, _}:
      Nt.End.yield{[req]}
    case Con{r, rest} Turn.ask{req, k}:
      Nt.End.after(req, Flow.turns(rest, Flow.turn(n, bs, Some{k}, r), n, bs))
    case _ Turn.none{}:
      Nt.End.none{}
    case _ Turn.wrong{}:
      Nt.End.wrong{}
    case _ Turn.more{}:
      Nt.End.more{}

def Flow.run.of(+n: Nat, +bs: List<&2, Fl.Block>, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Nt.End:
  Flow.turns(rs, Flow.turn(n, bs, None{}, i), n, bs)

# the run of p with the input i and the answers rs to its requests, in at most n steps
# for each turn. It never ends with memory or trap
def Flow.run(n: Nat, p: Prog, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Nt.End:
  Flow.run.of(n, Prog.blocks(p), i, rs)

# no run of p on this input and these answers is wrong, whatever its number of steps
def Safe(p: Prog, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Type:
  @+n: Nat -> {Flow.run(n, p, i, rs) != Nt.End.wrong{} : Nt.End}

# Memory
# ------
#
# The words that a run holds where a block ends: the values that the block hands on,
# and the frames. The heap can only be collected there. A value is a tree here; the heap
# shares its parts, so this is an upper bound.

# a Nat that no word holds counts as so many words, which no memory has: a run in the low
# language ends there for want of memory
def Nat.words(fits: Bool, n: Nat) -> Nat:
  match fits:
    case True{}:
      0n
    case False{}:
      n

# the cell of a function or a thunk for n values with the words r
def Held.words(n: Nat, r: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      2n+Nat.add(p, r)

# a list of a value with the words n, then the list b with the words r: the last
# value has no cell
def List.words(b: Fl.Val, n: Nat, r: Nat) -> Nat:
  match b:
    case Fl.Val.nil{}:
      n
    case _:
      2n+Nat.add(n, r)

# the words of v; in: the sum of those of the values of the list v
def Val.words(v: Fl.Val, in: Bool) -> Nat:
  match v in:
    case Fl.Val.con{a, b} True{}:
      Nat.add(Val.words(a, False{}), Val.words(b, True{}))
    case Fl.Val.con{a, +b} False{}:
      List.words(b, Val.words(a, False{}), Val.words(b, False{}))
    case Fl.Val.tup{_, a, b} _:
      2n+Nat.add(Val.words(a, False{}), Val.words(b, False{}))
    case Fl.Val.ctor{_, +vs} _:
      Nat.add(Fl.Val.length(vs), Val.words(vs, True{}))
    case Fl.Val.fun{_, +vs} _:
      Held.words(Fl.Val.length(vs), Val.words(vs, True{}))
    case Fl.Val.exp{_, +vs} _:
      Held.words(Fl.Val.length(vs), Val.words(vs, True{}))
    case Fl.Val.nat{+n} _:
      Nat.words(Nt.Nat.fits(n), n)
    case _ _:
      0n

def Frames.words(fs: List<&2, Fl.Frame>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{Fl.Frame{_, +vs}, rest}:
      2n+Nat.add(Nat.add(Fl.Val.length(vs), Val.words(vs, True{})), Frames.words(rest))

def Maybe.words(v: Maybe<&2, Fl.Val>, in: Bool) -> Nat:
  match v:
    case Some{x}:
      Val.words(x, in)
    case None{}:
      0n

def Atom.words(+e: Fl.Val, a: Fl.Atom) -> Nat:
  Maybe.words(Fl.Atom.val(e, a), False{})

# where a block ends: the values that it hands on, and the frames; where an operation
# makes a number: this number; else 0
def State.words(s: Fl.State) -> Nat:
  match s:
    case Fl.State{c, +e, fs}:
      match c:
        case Fl.Code.op{Fl.Op.prim{p, a, b}, _}:
          Maybe.words(Fl.Op.run(Fl.Op.prim{p, a, b}, e), False{})
        case Fl.Code.ret{a}:
          Nat.add(Atom.words(e, a), Frames.words(fs))
        case Fl.Code.eval{a}:
          Nat.add(Atom.words(e, a), Frames.words(fs))
        case Fl.Code.app{_, f, x}:
          Nat.add(Nat.add(Atom.words(e, f), Atom.words(e, x)), Frames.words(fs))
        case Fl.Code.apply{_, f, p}:
          Nat.add(Nat.add(Atom.words(e, f), Atom.words(e, p)), Frames.words(fs))
        case Fl.Code.jump{_, as}:
          Nat.add(Maybe.words(Fl.Atom.vals(e, as), True{}), Frames.words(fs))
        case Fl.Code.min{a, b}:
          Nat.add(Nat.add(Atom.words(e, a), Atom.words(e, b)), Frames.words(fs))
        case _:
          0n

# the most words in the states of the first n steps from s on
def Run.words(n: Nat, +bs: List<&2, Fl.Block>, s: Fl.Step) -> Nat:
  match n s:
    case 1n+m Fl.Step.next{+t}:
      Nat.max(State.words(t), Run.words(m, bs, Fl.State.step(bs, t)))
    case _ _:
      0n

def Turn.words(n: Nat, bs: List<&2, Fl.Block>, k: Maybe<&2, Fl.Val>, i: List<&2, Word(8n)>) -> Nat:
  Run.words(n, bs, Fl.Step.next{Turn.start(k, i)})

# the same for the turns after one that ended with t
def Flow.turns.words(rs: List<&2, List<&2, Word(8n)>>, t: Turn, +n: Nat, +bs: List<&2, Fl.Block>) -> Nat:
  match rs t:
    case Con{+r, rest} Turn.ask{_, +k}:
      Nat.max(Turn.words(n, bs, Some{k}, r), Flow.turns.words(rest, Flow.turn(n, bs, Some{k}, r), n, bs))
    case _ _:
      0n

def Flow.words.of(+n: Nat, +bs: List<&2, Fl.Block>, +i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Nat:
  Nat.max(Turn.words(n, bs, None{}, i), Flow.turns.words(rs, Flow.turn(n, bs, None{}, i), n, bs))

# the most words that the run of p holds in the first n steps of its turns
def Flow.words(n: Nat, p: Prog, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Nat:
  Flow.words.of(n, Prog.blocks(p), i, rs)

# Room
# ----

def Block.room(b: Fl.Block) -> Nat:
  match b:
    case Fl.Block{_, _, _, c}:
      Fl.Code.room(c)

def Blocks.room(bs: List<&2, Fl.Block>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.max(Block.room(b), Blocks.room(rest))

# the room for the input i: its bytes, and a cell for each of them
def Input.room(i: List<&2, Word(8n)>) -> Nat:
  +n = List.length(&2, Word(8n), i)
  Nat.add(Nat.double(n), Nt.Byte.words(n))

def Inputs.room(rs: List<&2, List<&2, Word(8n)>>) -> Nat:
  match rs:
    case Nil{}:
      0n
    case Con{r, rest}:
      Nat.max(Input.room(r), Inputs.room(rest))

# the most words that a block of p asks for, or the host for an input
def Prog.room(p: Prog, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Nat:
  Nat.max(Blocks.room(Prog.blocks(p)), Inputs.room(Con{i, rs}))

# Well formed programs
# --------------------
#
# What Select needs so that its functions make a valid program (Nt.Program.is_valid).
# The rest is a matter of the run: a step that names no block, or that gives a block
# other values than it takes, is wrong.

# the most words that a block may ask for: a sum of addresses and of these has 32 bits
def Room.most() -> U32:
  1073741824

# b takes n values from a jump
def Block.takes(b: Maybe<&2, Fl.Block>, n: Nat) -> Bool:
  match b:
    case Some{Fl.Block{_, Fl.Way.run{}, m, _}}:
      Nat.is_eq(m, n)
    case _:
      False{}

# the jumps of c go to blocks of bs that take so many values
def Code.jumps(c: Fl.Code, +bs: List<&2, Fl.Block>) -> Bool:
  match c:
    case Fl.Code.op{_, d}:
      Code.jumps(d, bs)
    case Fl.Code.push{_, _, d}:
      Code.jumps(d, bs)
    case Fl.Code.open{_, d}:
      Code.jumps(d, bs)
    case Fl.Code.split{_, _, d}:
      Code.jumps(d, bs)
    case Fl.Code.unpair{_, d}:
      Code.jumps(d, bs)
    case Fl.Code.pair{_, _, d}:
      Code.jumps(d, bs)
    case Fl.Code.data{_, d}:
      Code.jumps(d, bs)
    case Fl.Code.rfl{_, d}:
      Code.jumps(d, bs)
    case Fl.Code.mat{_, _, h, m}:
      Code.jumps(h, bs) && Code.jumps(m, bs)
    case Fl.Code.norm{_, d}:
      Code.jumps(d, bs)
    case Fl.Code.arm{_, _, _, h, o, m}:
      Code.jumps(h, bs) && Code.jumps(o, bs) && Code.jumps(m, bs)
    case Fl.Code.more{_, h, m}:
      Code.jumps(h, bs) && Code.jumps(m, bs)
    case Fl.Code.num{_, _, h, m}:
      Code.jumps(h, bs) && Code.jumps(m, bs)
    case Fl.Code.test{_, _, _, h, m}:
      Code.jumps(h, bs) && Code.jumps(m, bs)
    case Fl.Code.len{_, h, m}:
      Code.jumps(h, bs) && Code.jumps(m, bs)
    case Fl.Code.at{_, _, _, h, m}:
      Code.jumps(h, bs) && Code.jumps(m, bs)
    case Fl.Code.put{_, _, _, _, h, m}:
      Code.jumps(h, bs) && Code.jumps(m, bs)
    case Fl.Code.jump{f, as}:
      Block.takes(Fl.Block.find(bs, f), List.length(&2, Fl.Atom, as))
    case _:
      True{}

def Block.jumps(b: Fl.Block, bs: List<&2, Fl.Block>) -> Bool:
  match b:
    case Fl.Block{_, _, _, c}:
      Code.jumps(c, bs)

# the block b of a program with the blocks bs
def Block.is_ok(+b: Fl.Block, bs: List<&2, Fl.Block>) -> Bool:
  Fl.Block.fits(b, Room.most()) && Block.jumps(b, bs)

def Blocks.are_ok(cs: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Block.is_ok(b, bs) && Blocks.are_ok(rest, bs)

# the blocks bs are those of h from the number u on
def Blocks.are_of(bs: List<&2, Fl.Block>, +h: Nt.Home, +u: Nat) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Fl.Block.is_at(b, Nt.Home.fn(h, u)) && Blocks.are_of(rest, h, 1n+u)

def Parts.has(ps: List<&2, Part>, +h: Nt.Home) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{Part{g, _}, rest}:
      Bool.or(Nt.Home.is_eq(g, h), Parts.has(rest, h))

# each home is there once, and each block has the name of its place
def Parts.are_named(ps: List<&2, Part>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Part{+h, bs}, +rest}:
      Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})) && Bool.not(Parts.has(rest, h)) && Blocks.are_of(bs, h, 0n) && Parts.are_named(rest)

def Prog.is_ok.of(+st: List<&2, Fl.Block>, +ps: List<&2, Part>, +bs: List<&2, Fl.Block>) -> Bool:
  Blocks.are_of(st, Nt.Home.rt{}, Prog.start()) && Parts.are_named(ps) && Block.takes(Fl.Block.find(bs, Nt.Fn.rt{Prog.start()}), 1n) &&
    Blocks.are_ok(List.append(&2, Fl.Block, st, Parts.blocks(ps)), bs)

# the program p is well formed: its blocks are, they have the names of their places, and
# the first one takes the input
def Prog.is_ok(+p: Prog) -> Bool:
  match p:
    case Prog{+st, +ps}:
      Prog.is_ok.of(st, ps, Prog.blocks(Prog{st, ps}))

# Laws
# ----

# LAW: a block that fits in so many words asks for no more
law a_block_asks_for_what_it_fits_in:
  for +b: Fl.Block
  for +m: U32
  for fits: {Fl.Block.fits(b, m) == True{} : Bool}
  {Nat.is_le(Block.room(b), U32.to_nat(m)) == True{} : Bool}

# LAW: it fits in more words too
law a_block_fits_in_more:
  for +b: Fl.Block
  for +m: U32
  for +n: U32
  for fits: {Fl.Block.fits(b, m) == True{} : Bool}
  for more: {U32.is_le(m, n) == True{} : Bool}
  {Fl.Block.fits(b, n) == True{} : Bool}
