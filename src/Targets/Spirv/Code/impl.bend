import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/f32.bend as F32
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../shared/word.bend as Wo
import ../Machine/impl.bend as Ma

# Code
# ====
#
# The machine's code for a function of the low language (Native). A label and a function get their
# numbers from the whole program, so a word has their names here: the linker puts the numbers.

# a word of 32 bits: x; the number of the label k; the high half of a word of the constructor k with
# these flags; the place of the function f
type Word32 is Data:
  Word32.k{x: U32}
  Word32.label{k: List<&2, Word(8n)>}
  Word32.high{k: List<&2, Word(8n)>, flags: U32}
  Word32.fn{f: Nt.Fn}

# where an operand is: a local, a constant, the word i of the cell that the local j points to, a
# register
type Ref is Data:
  Ref.local{i: Nat}
  Ref.const{lo: Word32, hi: Word32}
  Ref.cell{j: Nat, i: Nat}
  Ref.reg{i: U32}
  # any word: the instruction does not look at it
  Ref.any{}

type Instr is Data:
  Instr{o: Ma.Op, x: Ref, y: Ref, e: U32, d: Word32}

# code, from its first instruction: how many these are, and how many locals they use. What is
# before it goes to an instruction in it by the number of those from there on
type Out is Data:
  Out{n: U32, top: Nat, xs: List<&2, Instr>}

def Out.count(o: Out) -> U32:
  match o:
    case Out{n, _, _}:
      n

def Out.ins(o: Out, i: Instr) -> Out:
  match o:
    case Out{n, top, xs}:
      Out{U32.inc(n), top, Con{i, xs}}

# o, then r: parts of code that were made apart. Each def here that puts code before r gives the same as this join with
# what it puts before nothing (./proofs/join.bend), so Out.ins and Out.uses are joins where the first part is one thing
def Out.join(o: Out, r: Out) -> Out:
  match o r:
    case Out{n, a, xs} Out{m, b, ys}:
      Out{U32.add(n, m), Nat.max(a, b), List.append(&2, Instr, xs, ys)}

# o uses the local i too
def Out.uses(o: Out, i: Nat) -> Out:
  match o:
    case Out{n, top, xs}:
      Out{n, Nat.max(1n+i, top), xs}

# Constants
# ---------

def Const(lo: U32, hi: U32) -> Ref:
  Ref.const{Word32.k{lo}, Word32.k{hi}}

def Zero() -> Ref:
  Const(0, 0)

def Local(i: Nat) -> Ref:
  Ref.local{i}

def None64() -> Ref:
  Const(4294967295, 4294967295)

def Num(n: Nat) -> Ref:
  Const(U32.from_nat(n), 0)

def Ptr.flags(d: Bool, u: Bool, n: Nat) -> U32:
  U32.or(32, U32.or(Bool.pick(U32, d, 16, 0), U32.or(Bool.pick(U32, u, 64, 0), U32.from_nat(n))))

# the high half of a pointer to a cell of the kind t: of Data, with the bit of one owner
def Ptr.high(t: Nt.Cell, d: Bool, u: Bool) -> Word32:
  match t:
    case Nt.Cell.ctor{k, n}:
      Word32.high{k, Ptr.flags(d, u, n)}
    case Nt.Cell.pair{q}:
      Word32.k{Wo.High(Wo.Kind.pair(q), Ptr.flags(d, u, 2n))}
    case Nt.Cell.con{}:
      Word32.k{Wo.High(Wo.Kind.con(), Ptr.flags(d, u, 2n))}
    case Nt.Cell.fun{}:
      Word32.k{Wo.High(Wo.Kind.fun(), Ptr.flags(d, u, 0n))}
    case Nt.Cell.exp{}:
      Word32.k{Wo.High(Wo.Kind.exp(), Ptr.flags(d, u, 0n))}
    case Nt.Cell.frame{}:
      Word32.k{Wo.High(Wo.Kind.frame(), Ptr.flags(d, u, 0n))}

# 8 times n, in both halves
def Address(n: Nat) -> Ref:
  +x = U32.from_nat(n)
  Const(U32.shln(x, 3n), U32.shrn(x, 29n))

def Low8(n: Nat) -> U32:
  U32.shln(U32.from_nat(n), 3n)

def Wd.ref(w: Nt.Wd) -> Ref:
  match w:
    case Nt.Wd.ptr{t, d, a, u}:
      Ref.const{Word32.k{Low8(a)}, Ptr.high(t, d, u)}
    case Nt.Wd.ctor{k}:
      Ref.const{Word32.k{0}, Word32.high{k, 16}}
    case Nt.Wd.odd{k}:
      Ref.const{Word32.k{0}, Word32.high{k, 0}}
    case Nt.Wd.lab{k}:
      Ref.const{Word32.label{k}, Word32.k{Wo.High(Wo.Kind.lab(), 16)}}
    case Nt.Wd.rfl{}:
      Const(0, Wo.High(Wo.Kind.rfl(), 16))
    case Nt.Wd.opq{}:
      Const(0, Wo.High(Wo.Kind.opq(), 0))
    case Nt.Wd.nil{}:
      Const(0, Wo.High(Wo.Kind.nil(), 0))
    case Nt.Wd.nat{n}:
      Const(U32.from_nat(n), Wo.High(Wo.Kind.nat(), 16))
    case Nt.Wd.word{+n, w0}:
      Const(U32{Sd.Word.resize(n, 32n, w0)}, Wo.High(Wo.Kind.word(n), 16))
    case Nt.Wd.u32{w0}:
      Const(U32{w0}, Wo.High(Wo.Kind.u32(), 16))
    case Nt.Wd.fun{f}:
      Ref.const{Word32.fn{f}, Word32.k{Wo.High(Wo.Kind.fun(), 0)}}
    case Nt.Wd.exp{f}:
      Ref.const{Word32.fn{f}, Word32.k{Wo.High(Wo.Kind.exp(), 0)}}
    case Nt.Wd.none{}:
      None64()
    case Nt.Wd.hdr{n, f}:
      Ref.const{Word32.fn{f}, Word32.k{Wo.High.hdr(n)}}
    case Nt.Wd.fwd{a}:
      Const(Low8(a), Wo.High(Wo.Kind.fwd(), 0))
    case Nt.Wd.adr{a}:
      Address(a)
    case Nt.Wd.num{n}:
      Num(n)
    case Nt.Wd.slot{a, n}:
      Const(Low8(a), U32.from_nat(n))
    case Nt.Wd.arr{a, s, k, u}:
      Const(Low8(a), Wo.High(U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k))), Bool.pick(U32, u, 80, 16)))
    case _:
      Zero()

# Instructions
# ------------

def Put(o: Ma.Op, x: Ref, y: Ref, d: Nat, r: Out) -> Out:
  Out.ins(r, Instr{o, x, y, 0, Word32.k{U32.from_nat(d)}})

# the same, with a result in the local d
def Give(o: Ma.Op, x: Ref, y: Ref, +d: Nat, r: Out) -> Out:
  Out.uses(Put(o, x, y, d, r), d)

# how many words are from an instruction before r to the one that has the last k instructions from
# it on
def Far(k: U32, r: Out) -> Word32:
  Word32.k{U32.shln(U32.sub(U32.inc(Out.count(r)), k), 2n)}

# go on with r when the test o holds, else with the last k instructions; or go there
def Test(o: Ma.Op, x: Ref, y: Ref, +k: U32, +r: Out) -> Out:
  Out.ins(r, Instr{o, x, y, 0, Far(k, r)})

def Go(+k: U32, +r: Out) -> Out:
  Out.ins(r, Instr{Ma.Op.go{}, Ref.any{}, Ref.any{}, 0, Far(k, r)})

# Tests
# -----
#
# A test of Native is a few of the machine. Each step goes on with the next one, but goes to the end
# of them when it says yes: the test holds; or no: it does not. When all go on, it holds.

type Step is Data:
  # no when o does not hold; yes when o holds
  Step.need{o: Ma.Op, x: Ref, y: Ref}
  Step.hit{o: Ma.Op, x: Ref, y: Ref}

# the kind of x is one of n from the kind k on; it is the label k
def Kinds(k: U32, n: U32) -> Ref:
  Const(k, n)

def Label(k: List<&2, Word(8n)>) -> Ref:
  Ref.const{Word32.label{k}, Word32.k{1}}

def Kind.is(k: U32, x: Ref) -> List<&2, Step>:
  [Step.need{Ma.Op.kind{}, x, Kinds(k, 1)}]

def Never(x: Ref) -> List<&2, Step>:
  [Step.need{Ma.Op.lt{}, x, Zero()}]

# the number that a special constructor is, with no cell
def Special.is(s: Nt.Special, x: Ref) -> List<&2, Step>:
  match s:
    case Nt.Special.zero{}:
      [Step.hit{Ma.Op.eq{}, x, Const(0, Wo.High(Wo.Kind.nat(), 16))}]
    case Nt.Special.succ{}:
      [Step.hit{Ma.Op.near{}, x, Const(1, Wo.High(Wo.Kind.nat(), 16))}]
    case Nt.Special.wnil{}:
      [Step.hit{Ma.Op.kind{}, x, Kinds(Wo.Kind.word(0n), 1)}]
    case Nt.Special.wcon{}:
      [Step.hit{Ma.Op.kind{}, x, Kinds(Wo.Kind.word(1n), 32)}]
    case Nt.Special.u32{}:
      [Step.hit{Ma.Op.kind{}, x, Kinds(Wo.Kind.u32(), 1)}]
    case Nt.Special.none{}:
      Nil{}

def Special.count(s: Nt.Special) -> Nat:
  match s:
    case Nt.Special.succ{}:
      1n
    case Nt.Special.wcon{}:
      2n
    case Nt.Special.u32{}:
      1n
    case _:
      0n

def Special.is_none(s: Nt.Special) -> Bool:
  match s:
    case Nt.Special.none{}:
      True{}
    case _:
      False{}

def Steps.join(xs: List<&2, Step>, ys: List<&2, Step>) -> List<&2, Step>:
  List.append(&2, Step, xs, ys)

# whether the constructor x has n fields in a cell, or none
def Count.is(n: Nat, +x: Ref) -> List<&2, Step>:
  match n:
    case 0n:
      [Step.need{Ma.Op.high{}, x, Const(63, 16)}]
    case 1n+(+p):
      Bool.pick(List<&2, Step>, Nat.is_lt(p, 15n), [Step.need{Ma.Op.high{}, x, Const(47, U32.or(32, U32.from_nat(1n+p)))}], Never(x))

# x has no cell, though it has fields
def Packed() -> Ref:
  Kinds(0, Wo.Kind.label())

def Fields.is(s: Nt.Special, +n: Nat, +x: Ref) -> List<&2, Step>:
  match s:
    case Nt.Special.none{}:
      Count.is(n, x)
    case +s0:
      Con{Bool.pick(Step, Nat.is_eq(Special.count(s0), n), Step.hit{Ma.Op.kind{}, x, Packed()}, Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Packed()}), Count.is(n, x)}

# whether x is the constructor k with n fields in a cell, or none
def Cell.is(n: Nat, +k: List<&2, Word(8n)>, +x: Ref) -> List<&2, Step>:
  match n:
    case 0n:
      [Step.need{Ma.Op.eq{}, x, Ref.const{Word32.k{0}, Word32.high{k, 16}}}]
    case 1n+(+p):
      Bool.pick(List<&2, Step>, Nat.is_lt(p, 15n), [Step.need{Ma.Op.high{}, x, Ref.const{Word32.k{4294967215}, Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}], Never(x))

def Exact.is(+s: Nt.Special, +n: Nat, k: List<&2, Word(8n)>, +x: Ref) -> List<&2, Step>:
  Steps.join(Bool.pick(List<&2, Step>, Nat.is_eq(Special.count(s), n), Special.is(s, x), Nil{}), Cell.is(n, k, x))

def Rel.steps(r: Nt.Rel, x: Ref, y: Ref) -> List<&2, Step>:
  match r:
    case Nt.Rel.eq{}:
      [Step.need{Ma.Op.eq{}, x, y}]
    case Nt.Rel.lt{}:
      [Step.need{Ma.Op.lt{}, x, y}]
    case Nt.Rel.bit{}:
      [Step.need{Ma.Op.low{}, x, Const(1, 1)}]

def Test.steps(o: Nt.Test, +x: Ref, y: Ref) -> List<&2, Step>:
  match o:
    case Nt.Test.eq{}:
      [Step.need{Ma.Op.eq{}, x, y}]
    case Nt.Test.lt{}:
      [Step.need{Ma.Op.lt{}, x, y}]
    case Nt.Test.is_ctor{}:
      [Step.need{Ma.Op.kind{}, x, Kinds(Wo.Kind.nat(), 33554416)}]
    case Nt.Test.ctor{+k}:
      Steps.join(Special.is(Nt.Special.of(k), x), [Step.need{Ma.Op.kind{}, x, Label(k)}])
    case Nt.Test.count{k, n}:
      Fields.is(Nt.Special.of(k), n, x)
    case Nt.Test.exact{+k, n}:
      Exact.is(Nt.Special.of(k), n, k, x)
    case Nt.Test.is_pair{}:
      [Step.need{Ma.Op.kind{}, x, Kinds(6, 3)}]
    case Nt.Test.pair{q}:
      Kind.is(Wo.Kind.pair(q), x)
    case Nt.Test.live{}:
      [Step.need{Ma.Op.kind{}, x, Kinds(7, 2)}]
    case Nt.Test.fun{}:
      Kind.is(Wo.Kind.fun(), x)
    case Nt.Test.exp{}:
      Kind.is(Wo.Kind.exp(), x)
    case Nt.Test.is_lab{}:
      Kind.is(Wo.Kind.lab(), x)
    case Nt.Test.lab{k}:
      [Step.need{Ma.Op.eq{}, x, Wd.ref(Nt.Wd.lab{k})}]
    case Nt.Test.same{}:
      [Step.need{Ma.Op.eq{}, x, y}]
    case Nt.Test.rfl{}:
      [Step.need{Ma.Op.eq{}, x, Wd.ref(Nt.Wd.rfl{})}]
    case Nt.Test.nil{}:
      [Step.need{Ma.Op.eq{}, x, Wd.ref(Nt.Wd.nil{})}]
    case Nt.Test.con{}:
      Kind.is(Wo.Kind.con(), x)
    case Nt.Test.none{}:
      [Step.need{Ma.Op.eq{}, x, None64()}]
    case Nt.Test.small{}:
      [Step.need{Ma.Op.near{}, x, Const(0, Wo.High(Wo.Kind.nat(), 16))}]
    case Nt.Test.bits{}:
      # the high halves of False and True have one bit that is not the same
      [Step.need{Ma.Op.high{}, x, Const(4294967167, Wo.Word.false())}, Step.need{Ma.Op.kind{}, y, Kinds(Wo.Kind.word(0n), 32)}]
    case Nt.Test.num{t}:
      Kind.is(Wo.Num.kind(t), x)
    case Nt.Test.rel{r}:
      Rel.steps(r, x, y)
    case Nt.Test.ptr{}:
      [Step.need{Ma.Op.high{}, x, Const(32, 32)}]
    case Nt.Test.data{}:
      [Step.need{Ma.Op.high{}, x, Const(16, 16)}]
    case Nt.Test.fwd{}:
      Kind.is(Wo.Kind.fwd(), x)
    case Nt.Test.arr{}:
      [Step.need{Ma.Op.high{}, x, Const(2147483648, 2147483648)}]
    case Nt.Test.unique{}:
      [Step.need{Ma.Op.high{}, x, Const(64, 64)}]

# the steps, before r, which is where they go when the test holds; else to the last k instructions.
# h: how many r has
def Steps.put(ss: List<&2, Step>, +h: U32, +k: U32, r: Out) -> Out:
  match ss:
    case Nil{}:
      r
    case Con{Step.need{o, x, y}, rest}:
      Test(o, x, y, k, Steps.put(rest, h, k, r))
    case Con{Step.hit{o, x, y}, rest}:
      Test(Ma.Op.no{o}, x, y, h, Steps.put(rest, h, k, r))

# Expressions
# -----------
#
# An operand of an instruction is an expression with a place: a local, a constant, a register, or a
# word of a cell when the instruction can take it (ok). Any other one goes to a local first, from
# the local t on, which nothing uses yet.

def Load.ref(ok: Bool, e: Nt.Exp, i: Nat) -> Maybe<&2, Ref>:
  match ok e:
    case True{} Nt.Exp.loc{j}:
      Some{Ref.cell{j, i}}
    case _ _:
      None{}

# the place of e, when it has one
def Exp.place(e: Nt.Exp, ok: Bool) -> Maybe<&2, Ref>:
  match e:
    case Nt.Exp.loc{i}:
      Some{Ref.local{i}}
    case Nt.Exp.imm{w}:
      Some{Wd.ref(w)}
    case Nt.Exp.reg{i}:
      Some{Ref.reg{U32.add(8, U32.from_nat(i))}}
    case Nt.Exp.load{x, +i}:
      Load.ref(ok && Nat.is_lt(i, 1000n), x, i)
    case _:
      None{}

def Exp.ref(e: Nt.Exp, ok: Bool, t: Nat) -> Ref:
  Maybe.default(&2, Ref, Exp.place(e, ok), Ref.local{t})

# the first local that nothing uses once e has a place
def Exp.next(e: Nt.Exp, ok: Bool, +t: Nat) -> Nat:
  Bool.pick(Nat, Maybe.is_some(&2, Ref, Exp.place(e, ok)), t, 1n+t)

# whether the next operand may be a word of a cell: an instruction has room for one place in a cell
def Ref.leaves(r: Ref) -> Bool:
  match r:
    case Ref.cell{_, _}:
      False{}
    case _:
      True{}

# an operation of the machine for one of Native on x and y; a second one on what this gives
type Calc is Data:
  Calc{o: Ma.Op, x: Ref, y: Ref}
  Calc.two{o: Ma.Op, x: Ref, y: Ref, p: Ma.Op, z: Ref}

# x with the high half h
def Tag(x: Ref, h: U32) -> Calc:
  Calc{Ma.Op.tag{}, x, Const(0, h)}

def Number(x: Ref, k: U32) -> Calc:
  Tag(x, Wo.High(k, 16))

def Counts.op(c: Nt.Count) -> Ma.Op:
  match c:
    case Nt.Count.ones{}:
      Ma.Op.ones{}
    case Nt.Count.zeros{}:
      Ma.Op.zeros{}
    case Nt.Count.log{}:
      Ma.Op.log{}

def Prim.calc(p: Nt.Prim, +x: Ref, y: Ref) -> Calc:
  match p:
    case Nt.Prim.nat_add{}:
      Calc{Ma.Op.nat_add{}, x, y}
    case Nt.Prim.nat_sub{}:
      Calc{Ma.Op.nat_sub{}, x, y}
    case Nt.Prim.nat_mul{}:
      Calc{Ma.Op.nat_mul{}, x, y}
    case Nt.Prim.nat_double{}:
      Calc{Ma.Op.nat_add{}, x, x}
    case Nt.Prim.nat_pred{}:
      Calc{Ma.Op.sub{}, x, Const(1, 0)}
    case Nt.Prim.nat_div{}:
      Calc{Ma.Op.div{}, x, y}
    case Nt.Prim.nat_mod{}:
      Calc{Ma.Op.mod{}, x, y}
    case Nt.Prim.u32_add{}:
      Calc{Ma.Op.add{}, x, y}
    case Nt.Prim.u32_sub{}:
      Calc{Ma.Op.sub{}, x, y}
    case Nt.Prim.u32_mul{}:
      Calc{Ma.Op.mul{}, x, y}
    case Nt.Prim.u32_div{}:
      Calc{Ma.Op.div{}, x, y}
    case Nt.Prim.u32_mod{}:
      Calc{Ma.Op.mod{}, x, y}
    case Nt.Prim.u32_and{}:
      Calc{Ma.Op.and{}, x, y}
    case Nt.Prim.u32_or{}:
      Calc{Ma.Op.or{}, x, y}
    case Nt.Prim.u32_xor{}:
      Calc{Ma.Op.xor{}, x, y}
    case Nt.Prim.u32_not{}:
      Calc{Ma.Op.xor{}, x, Const(4294967295, 0)}
    case Nt.Prim.u32_inc{}:
      Calc{Ma.Op.add{}, x, Const(1, 0)}
    case Nt.Prim.u32_shl{}:
      Calc{Ma.Op.shl{}, x, Const(1, 0)}
    case Nt.Prim.u32_shr{}:
      Calc{Ma.Op.shr{}, x, Const(1, 0)}
    case Nt.Prim.u32_shln{}:
      Calc{Ma.Op.shl{}, x, y}
    case Nt.Prim.u32_shrn{}:
      Calc{Ma.Op.shr{}, x, y}
    case Nt.Prim.u32_to_nat{}:
      Number(x, Wo.Kind.nat())
    case Nt.Prim.u32_count{c}:
      Calc{Counts.op(c), x, Const(0, Wo.High(Wo.Kind.nat(), 16))}
    case Nt.Prim.u32_from_nat{}:
      Number(x, Wo.Kind.u32())
    case Nt.Prim.u32_fit{+n}:
      Calc.two{Ma.Op.and{}, x, Const(U32{Sd.Word.resize(n, 32n, Sd.Word.fill(n, True{}))}, 0), Ma.Op.tag{}, Const(0, Wo.High(Wo.Kind.word(n), 16))}
    case Nt.Prim.word_u32{_}:
      Number(x, Wo.Kind.u32())
    case Nt.Prim.word_nat{_}:
      Number(x, Wo.Kind.nat())
    case Nt.Prim.u32_word{}:
      Number(x, Wo.Kind.word(32n))
    case Nt.Prim.word_tail{n}:
      Calc{Ma.Op.half{}, x, Const(0, Wo.High(Wo.Kind.word(n), 16))}
    case Nt.Prim.f32{o}:
      Calc{Ma.Op.flo{o}, x, y}

def Op.calc(o: Nt.Op, x: Ref, y: Ref) -> Calc:
  match o:
    case Nt.Op.q1{}:
      Calc{Ma.Op.tag{}, x, Const(63, Wo.High(Wo.Kind.pair(Bk.Quan.Q1{}), 0))}
    case Nt.Op.succ{}:
      Calc{Ma.Op.add{}, x, Const(1, 0)}
    case Nt.Op.cons{}:
      Calc{Ma.Op.cons{}, x, y}
    case Nt.Op.snoc{}:
      Calc{Ma.Op.snoc{}, x, y}
    case Nt.Op.to_u32{}:
      Number(x, Wo.Kind.u32())
    case Nt.Op.label{}:
      Calc{Ma.Op.label{}, x, Ref.any{}}
    case Nt.Op.build{}:
      Calc{Ma.Op.build{}, x, y}
    case Nt.Op.odd{}:
      Calc{Ma.Op.odd{}, x, Ref.any{}}
    case Nt.Op.data{}:
      Calc{Ma.Op.tag{}, x, Const(4294967279, 16)}
    case Nt.Op.prim{p}:
      Prim.calc(p, x, y)
    case Nt.Op.move{}:
      Calc{Ma.Op.with_low{}, x, y}
    case Nt.Op.adr{}:
      Tag(x, 0)
    case Nt.Op.fwd{}:
      Tag(x, Wo.High(Wo.Kind.fwd(), 0))
    case Nt.Op.size{}:
      Calc{Ma.Op.size{}, x, y}
    case Nt.Op.plus{}:
      Calc{Ma.Op.plus{}, x, y}
    case Nt.Op.minus{}:
      Calc{Ma.Op.minus{}, x, y}
    case Nt.Op.at{}:
      Calc{Ma.Op.at{}, x, y}
    case Nt.Op.span{}:
      Calc{Ma.Op.span{}, x, y}
    case Nt.Op.add{}:
      Calc{Ma.Op.add{}, x, y}
    case Nt.Op.sub{}:
      Calc{Ma.Op.sub{}, x, y}
    case Nt.Op.half{}:
      Calc{Ma.Op.shr{}, x, Const(1, 0)}
    case Nt.Op.words{}:
      Calc{Ma.Op.words{}, x, Ref.any{}}
    case Nt.Op.slot{}:
      Calc{Ma.Op.slot{}, x, y}
    case Nt.Op.left{}:
      Calc{Ma.Op.left{}, x, Ref.any{}}
    case Nt.Op.right{}:
      Calc{Ma.Op.right{}, x, Ref.any{}}
    case Nt.Op.from{}:
      Calc{Ma.Op.from{}, x, Ref.any{}}
    case Nt.Op.count{}:
      Calc{Ma.Op.count{}, x, Ref.any{}}
    case Nt.Op.arr{}:
      Calc{Ma.Op.arr{}, x, y}
    case Nt.Op.num{}:
      Tag(x, 0)
    case Nt.Op.mul{}:
      Calc{Ma.Op.mul{}, x, y}
    case Nt.Op.u32_of_num{}:
      Number(x, Wo.Kind.u32())
    case Nt.Op.share{}:
      Calc{Ma.Op.keep{}, x, Zero()}
    case Nt.Op.keep{}:
      Calc{Ma.Op.keep{}, x, y}
    case Nt.Op.own{}:
      Calc{Ma.Op.own{}, x, y}
    case Nt.Op.fresh{}:
      Calc{Ma.Op.tag{}, x, Const(4294967231, 64)}

def Calc.put(c: Calc, +d: Nat, r: Out) -> Out:
  match c:
    case Calc{o, x, y}:
      Give(o, x, y, d, r)
    case Calc.two{o, x, y, p, z}:
      Give(o, x, y, d, Give(p, Ref.local{d}, z, d, r))

# the field i of the number or the Word x
def Special.field(s: Nt.Special, i: Nat, x: Ref) -> Calc:
  match s i:
    case Nt.Special.succ{} _:
      Calc{Ma.Op.sub{}, x, Const(1, 0)}
    case Nt.Special.wcon{} 0n:
      Calc{Ma.Op.bool{}, x, Ref.any{}}
    case Nt.Special.wcon{} _:
      Calc{Ma.Op.half{}, x, Const(4294967295, 4294967168)}
    case _ _:
      Number(x, Wo.Kind.word(32n))

# the word i of the cell x, in the local d
def Load.put(x: Ref, i: Nat, +d: Nat, r: Out) -> Out:
  Give(Ma.Op.load{}, x, Num(i), d, r)

# r is what comes next
def Field.put(s: Nt.Special, +i: Nat, +x: Ref, +d: Nat, +r: Out) -> Out:
  match s:
    case Nt.Special.none{}:
      Load.put(x, i, d, r)
    case +s0:
      +cell = Load.put(x, i, d, r)
      Test(Ma.Op.kind{}, x, Packed(), Out.count(cell), Calc.put(Special.field(s0, i, x), d, Go(Out.count(r), cell)))

# whether e has a place, to give it to an instruction that takes no word of a cell twice
def Exp.ok2(e: Nt.Exp, ok: Bool, t: Nat) -> Bool:
  Ref.leaves(Exp.ref(e, ok, t))

# the code of e, whose word goes to the local d, before r. The locals from t on are free, and d may
# be the first one of them
def Exp.put(e: Nt.Exp, +d: Nat, +t: Nat, +r: Out) -> Out:
  match e:
    case Nt.Exp.loc{i}:
      Give(Ma.Op.move{}, Ref.local{i}, Ref.any{}, d, r)
    case Nt.Exp.imm{w}:
      Give(Ma.Op.move{}, Wd.ref(w), Ref.any{}, d, r)
    case Nt.Exp.reg{i}:
      Give(Ma.Op.move{}, Ref.reg{U32.add(8, U32.from_nat(i))}, Ref.any{}, d, r)
    case Nt.Exp.load{+x, +i}:
      Bool.pick(Out, Maybe.is_some(&2, Ref, Exp.place(Nt.Exp.load{x, i}, True{})),
        Give(Ma.Op.move{}, Exp.ref(Nt.Exp.load{x, i}, True{}, t), Ref.any{}, d, r),
        Bool.pick(Out, Maybe.is_some(&2, Ref, Exp.place(x, False{})), Load.put(Exp.ref(x, False{}, t), i, d, r),
          Exp.put(x, t, t, Load.put(Ref.local{t}, i, d, r))))
    case Nt.Exp.field{k, +x, +i}:
      +o = Field.put(Nt.Special.of(k), i, Exp.ref(x, False{}, t), d, r)
      Bool.pick(Out, Maybe.is_some(&2, Ref, Exp.place(x, False{})), o, Exp.put(x, t, t, o))
    case Nt.Exp.byte{+x, +y}:
      +u = Exp.next(x, True{}, t)
      +ok = Exp.ok2(x, True{}, t)
      +o = Give(Ma.Op.byte{}, Exp.ref(x, True{}, t), Exp.ref(y, ok, u), d, r)
      +p = Bool.pick(Out, Maybe.is_some(&2, Ref, Exp.place(y, ok)), o, Exp.put(y, u, u, o))
      Bool.pick(Out, Maybe.is_some(&2, Ref, Exp.place(x, True{})), p, Exp.put(x, t, t, p))
    case Nt.Exp.op{o, +x, +y}:
      +u = Exp.next(x, True{}, t)
      +ok = Exp.ok2(x, True{}, t)
      +q = Calc.put(Op.calc(o, Exp.ref(x, True{}, t), Exp.ref(y, ok, u)), d, r)
      +p = Bool.pick(Out, Maybe.is_some(&2, Ref, Exp.place(y, ok)), q, Exp.put(y, u, u, q))
      Bool.pick(Out, Maybe.is_some(&2, Ref, Exp.place(x, True{})), p, Exp.put(x, t, t, p))
    case Nt.Exp.if{o, +x, +y, a, b}:
      +u = Exp.next(x, True{}, t)
      +ok = Exp.ok2(x, True{}, t)
      +m = Exp.put(b, d, t, r)
      +h = Exp.put(a, d, t, Go(Out.count(r), m))
      +q = Steps.put(Test.steps(o, Exp.ref(x, True{}, t), Exp.ref(y, ok, u)), Out.count(h), Out.count(m), h)
      +p = Bool.pick(Out, Maybe.is_some(&2, Ref, Exp.place(y, ok)), q, Exp.put(y, u, u, q))
      Bool.pick(Out, Maybe.is_some(&2, Ref, Exp.place(x, True{})), p, Exp.put(x, t, t, p))

# e in the local t, when it has no place, before r
def Exp.need(+e: Nt.Exp, ok: Bool, +t: Nat, +r: Out) -> Out:
  Bool.pick(Out, Maybe.is_some(&2, Ref, Exp.place(e, ok)), r, Exp.put(e, t, t, r))

# Words of calls
# --------------
#
# The words es of a jump or a call go to the frame that it goes to, two in an instruction, but the
# last ones, which the instruction that goes there takes itself. A jump does not go on with r, which
# only comes after it.

# e in a frame at the place e of its words, by the last instruction o: it goes on at d
def Last(o: Ma.Op, x: Ref, y: Ref, i: Nat, d: Word32, r: Out) -> Out:
  Out.ins(r, Instr{o, x, y, U32.from_nat(i), d})

# one word, or two, in the words from i on: one and two are the operations
def Args.one(one: Ma.Op, +x: Nt.Exp, i: Nat, +t: Nat, r: Out) -> Out:
  Exp.need(x, True{}, t, Put(one, Exp.ref(x, True{}, t), Ref.any{}, i, r))

def Args.two(two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, i: Nat, +t: Nat, r: Out) -> Out:
  +u = Exp.next(x, True{}, t)
  +ok = Exp.ok2(x, True{}, t)
  Exp.need(x, True{}, t, Exp.need(y, ok, u, Put(two, Exp.ref(x, True{}, t), Exp.ref(y, ok, u), i, r)))

# all the words es but the last one, or the last two, before what last gives for the others
def Jump.put(es: List<&2, Nt.Exp>, +f: Word32, +i: Nat, +t: Nat, r: Out) -> Out:
  match es:
    case Nil{}:
      Last(Ma.Op.jump{}, Ref.any{}, Ref.any{}, 0n, f, r)
    case Con{+x, Nil{}}:
      Exp.need(x, False{}, t, Last(Ma.Op.jump_one{}, Exp.ref(x, False{}, t), Ref.any{}, i, f, r))
    case Con{+x, Con{+y, Nil{}}}:
      +u = Exp.next(x, False{}, t)
      Exp.need(x, False{}, t, Exp.need(y, False{}, u, Last(Ma.Op.jump_two{}, Exp.ref(x, False{}, t), Exp.ref(y, False{}, u), i, f, r)))
    case Con{x, Con{y, Con{z, rest}}}:
      Args.two(Ma.Op.arg_two{}, x, y, i, t, Jump.put(Con{z, rest}, f, 2n+i, t, r))

# g: the word that names the function; n: how many words there are
def Goto.put(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Word32, +i: Nat, +t: Nat, r: Out) -> Out:
  match es:
    case Nil{}:
      Exp.need(g, False{}, t, Last(Ma.Op.goto{}, Exp.ref(g, False{}, t), Ref.any{}, 0n, n, r))
    case Con{+y, Nil{}}:
      +u = Exp.next(g, False{}, t)
      Exp.need(g, False{}, t, Exp.need(y, False{}, u, Last(Ma.Op.goto_one{}, Exp.ref(g, False{}, t), Exp.ref(y, False{}, u), i, n, r)))
    case Con{x, Con{y, Nil{}}}:
      Args.one(Ma.Op.arg{}, x, i, t, Goto.put(Con{y, Nil{}}, g, n, 1n+i, t, r))
    case Con{x, Con{y, Con{z, rest}}}:
      Args.two(Ma.Op.arg_two{}, x, y, i, t, Goto.put(Con{z, rest}, g, n, 2n+i, t, r))

# the function f of the runtime gives the word d, and then comes r
def Call.put(es: List<&2, Nt.Exp>, +f: Ref, +d: Nat, +i: Nat, +t: Nat, r: Out) -> Out:
  match es:
    case Nil{}:
      Out.uses(Last(Ma.Op.call{}, Ref.any{}, f, 0n, Word32.k{U32.from_nat(d)}, r), d)
    case Con{+x, Nil{}}:
      Exp.need(x, False{}, t, Out.uses(Last(Ma.Op.call_one{}, Exp.ref(x, False{}, t), f, i, Word32.k{U32.from_nat(d)}, r), d))
    case Con{x, Con{y, Nil{}}}:
      Args.one(Ma.Op.call_arg{}, x, i, t, Call.put(Con{y, Nil{}}, f, d, 1n+i, t, r))
    case Con{x, Con{y, Con{z, rest}}}:
      Args.two(Ma.Op.call_arg_two{}, x, y, i, t, Call.put(Con{z, rest}, f, d, 2n+i, t, r))

# Cells
# -----
#
# The words of a new cell go to memory two in an instruction. Those that have no place, or that
# are in memory, get a local before the first one goes there, but for the first two.

def Exps.need(es: List<&2, Nt.Exp>, +t: Nat, r: Out) -> Out:
  match es:
    case Nil{}:
      r
    case Con{+e, rest}:
      Exp.need(e, False{}, t, Exps.need(rest, Exp.next(e, False{}, t), r))

def Fields.put(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, r: Out) -> Out:
  match es:
    case Nil{}:
      r
    case Con{x, Nil{}}:
      Put(Ma.Op.cell{}, Exp.ref(x, False{}, t), Ref.any{}, i, r)
    case Con{+x, Con{+y, rest}}:
      +u = Exp.next(x, False{}, t)
      +v = Exp.next(y, False{}, u)
      Put(Ma.Op.cell_two{}, Exp.ref(x, False{}, t), Exp.ref(y, False{}, u), i, Fields.put(rest, 2n+i, v, r))

# whether the cell of the kind t is Data when all its words are, which the machine finds; and its
# first word, when that does not count
def Cell.asks(t: Nt.Cell) -> U32:
  match t:
    case Nt.Cell.ctor{_, _}:
      16
    case Nt.Cell.pair{_}:
      16
    case _:
      0

def Cell.fields(t: Nt.Cell, +es: List<&2, Nt.Exp>, +i: Nat, r: Out) -> Out:
  match t es:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Nil{}}}:
      +u = Exp.next(x, False{}, i)
      Exp.need(x, False{}, i, Exp.need(y, True{}, u, Put(Ma.Op.cell{}, Exp.ref(y, True{}, u), Ref.any{}, 1n, Put(Ma.Op.store{}, Ref.reg{8}, Exp.ref(x, False{}, i), 0n, r))))
    case _ Con{+x, Con{+y, Nil{}}}:
      +u = Exp.next(x, True{}, i)
      +ok = Exp.ok2(x, True{}, i)
      Exp.need(x, True{}, i, Exp.need(y, ok, u, Put(Ma.Op.cell_two{}, Exp.ref(x, True{}, i), Exp.ref(y, ok, u), 0n, r)))
    case _ +es0:
      Exps.need(es0, i, Fields.put(es0, 0n, i, r))

# the pointer to a new cell of the kind t with the words es, in the local n, before r
def Cell.put(+t: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, r: Out) -> Out:
  Cell.fields(t, es, n, Give(Ma.Op.new{}, Const(Cell.asks(t), 0), Ref.const{Word32.k{Low8(List.length(&2, Nt.Exp, es))}, Ptr.high(t, False{}, True{})}, n, r))

# Pages
# -----
#
# The pages that a memory of Native has, and those that the host gave, are in two registers for each
# memory: from 16 on for the cells, and from 18 on for the arrays. The word 2 of control has the
# answer of the host.

def Status.pages() -> U32:
  4

def Host.put(s: U32, x: Ref, y: Ref, r: Out) -> Out:
  Out.ins(r, Instr{Ma.Op.host{}, x, y, 0, Word32.k{s}})

def Reg.put(i: U32, x: Ref, r: Out) -> Out:
  Out.ins(r, Instr{Ma.Op.set{}, x, Ref.any{}, 0, Word32.k{i}})

# the pages that the buffer b had, in the local d, once it has the number in x more, or none. No
# buffer has more than 65535. The locals from t on are free
def Grow.put(+b: U32, +x: Ref, +d: Nat, +t: Nat, +r: Out) -> Out:
  +p = U32.add(14, U32.shln(b, 1n))
  +q = U32.inc(p)
  +l = Local(t)
  +no = Give(Ma.Op.move{}, None64(), Ref.any{}, d, r)
  +yes = Give(Ma.Op.move{}, Ref.reg{p}, Ref.any{}, d, Reg.put(p, l, Go(Out.count(r), no)))
  +n = Out.count(no)
  +ask = Host.put(Status.pages(), Const(b, 0), Ref.local{1n+t}, Reg.put(q, Ref.reg{2}, Test(Ma.Op.no{Ma.Op.lt{}}, Ref.reg{q}, l, n, yes)))
  Test(Ma.Op.lt{}, x, Const(65536, 0), n, Give(Ma.Op.add{}, Ref.reg{p}, x, t, Test(Ma.Op.lt{}, l, Const(65536, 0), n,
    Test(Ma.Op.lt{}, Ref.reg{q}, l, Out.count(yes), Give(Ma.Op.sub{}, l, Ref.reg{q}, 1n+t, ask)))))

# Code
# ----

# the code c, whose next local is n, before r, which it does not go on with
def Ins.code(c: Nt.Ins, +n: Nat, r: Out) -> Out:
  match c:
    case Nt.Ins.let{e, d}:
      Exp.put(e, n, n, Ins.code(d, 1n+n, r))
    case Nt.Ins.if{o, +x, +y, a, b}:
      +u = Exp.next(x, True{}, n)
      +ok = Exp.ok2(x, True{}, n)
      +m = Ins.code(b, n, r)
      +h = Ins.code(a, n, m)
      Exp.need(x, True{}, n, Exp.need(y, ok, u, Steps.put(Test.steps(o, Exp.ref(x, True{}, n), Exp.ref(y, ok, u)), Out.count(h), Out.count(m), h)))
    case Nt.Ins.cell{t, es, d}:
      Cell.put(t, es, n, Ins.code(d, 1n+n, r))
    case Nt.Ins.call{u, es, d}:
      Call.put(es, Ref.const{Word32.fn{Nt.Fn.rt{u}}, Word32.k{0}}, n, 0n, n, Ins.code(d, 1n+n, r))
    case Nt.Ins.fix{o, +x, +y, a, f, es, d}:
      +u = Exp.next(x, True{}, n)
      +ok = Exp.ok2(x, True{}, n)
      +q = Ins.code(d, 1n+n, r)
      +m = Call.put(es, Ref.const{Word32.fn{Nt.Fn.rt{f}}, Word32.k{0}}, n, 0n, n, Test(Ma.Op.eq{}, Ref.local{n}, None64(), Out.count(q),
        Put(Ma.Op.return{}, Wd.ref(Nt.Status.none()), Ref.any{}, 0n, q)))
      +h = Exp.put(a, n, n, Go(Out.count(q), m))
      Exp.need(x, True{}, n, Exp.need(y, ok, u, Steps.put(Test.steps(o, Exp.ref(x, True{}, n), Exp.ref(y, ok, u)), Out.count(h), Out.count(m), h)))
    case Nt.Ins.store{+a, i, +e, d}:
      +u = Exp.next(a, False{}, n)
      Exp.need(a, False{}, n, Exp.need(e, True{}, u, Put(Ma.Op.store{}, Exp.ref(a, False{}, n), Exp.ref(e, True{}, u), i, Ins.code(d, n, r))))
    case Nt.Ins.set{i, +e, d}:
      Exp.need(e, True{}, n, Reg.put(U32.add(8, U32.from_nat(i)), Exp.ref(e, True{}, n), Ins.code(d, n, r)))
    case Nt.Ins.put{+a, +x, +e, d}:
      +u = Exp.next(a, True{}, n)
      +ok = Exp.ok2(a, True{}, n)
      Exp.need(a, True{}, n, Exp.need(x, ok, u, Give(Ma.Op.add{}, Exp.ref(a, True{}, n), Exp.ref(x, ok, u), n,
        Exp.need(e, True{}, 1n+n, Put(Ma.Op.put{}, Ref.local{n}, Exp.ref(e, True{}, 1n+n), 0n, Ins.code(d, n, r))))))
    case Nt.Ins.grow{+e, d}:
      Exp.need(e, False{}, n, Grow.put(1, Exp.ref(e, False{}, n), n, 1n+n, Ins.code(d, 1n+n, r)))
    case Nt.Ins.flat_get{+e, d}:
      Exp.need(e, True{}, n, Give(Ma.Op.flat_get{}, Exp.ref(e, True{}, n), Ref.any{}, n, Ins.code(d, 1n+n, r)))
    case Nt.Ins.flat_set{+a, +e, d}:
      +u = Exp.next(a, True{}, n)
      +ok = Exp.ok2(a, True{}, n)
      Exp.need(a, True{}, n, Exp.need(e, ok, u, Put(Ma.Op.flat_set{}, Exp.ref(a, True{}, n), Exp.ref(e, ok, u), 0n, Ins.code(d, n, r))))
    case Nt.Ins.flat_grow{+e, d}:
      Exp.need(e, False{}, n, Grow.put(2, Exp.ref(e, False{}, n), n, 1n+n, Ins.code(d, 1n+n, r)))
    case Nt.Ins.jump{f, es}:
      Jump.put(es, Word32.fn{f}, 0n, n, r)
    case Nt.Ins.goto{e, +es}:
      Goto.put(es, e, Word32.k{U32.from_nat(List.length(&2, Nt.Exp, es))}, 0n, n, r)
    case Nt.Ins.ret{+e}:
      Exp.need(e, True{}, n, Put(Ma.Op.return{}, Exp.ref(e, True{}, n), Ref.any{}, 0n, r))
    case Nt.Ins.trap{}:
      Host.put(6, Ref.any{}, Ref.any{}, r)

# Functions
# ---------

# a function: its name, how many locals it uses, its words and how many they are
type Body is Data:
  Body{f: Nt.Fn, top: Nat, n: U32, ws: List<&2, Word32>}

# how an operand is in an instruction whose next constant is at words after it: the two bits that say
# where it is, its word, its part of e, and its constant
type Mode is Data:
  Mode{m: U32, a: U32, e: U32, ks: List<&2, Word32>}

def Ref.mode(r: Ref, at: U32) -> Mode:
  match r:
    case Ref.local{i}:
      Mode{0, U32.from_nat(i), 0, Nil{}}
    case Ref.const{l, h}:
      Mode{1, at, 0, [l, h]}
    case Ref.cell{j, i}:
      Mode{2, U32.from_nat(j), U32.from_nat(i), Nil{}}
    case Ref.reg{i}:
      Mode{3, i, 0, Nil{}}
    case Ref.any{}:
      Mode{1, 0, 0, Nil{}}

def Mode.size(m: Mode) -> U32:
  match m:
    case Mode{_, _, _, Nil{}}:
      0
    case Mode{_, _, _, _}:
      2

def Mode.words(m: Mode, r: List<&2, Word32>) -> List<&2, Word32>:
  match m:
    case Mode{_, _, _, ks}:
      List.append(&2, Word32, ks, r)

def Modes.instr(x: Mode, y: Mode, o: U32, e: U32, d: Word32, r: List<&2, Word32>) -> List<&2, Word32>:
  match x y:
    case Mode{m, a, i, _} Mode{l, b, j, _}:
      Con{Word32.k{U32.or(U32.or(o, U32.shln(m, 8n)), U32.or(U32.shln(l, 10n), U32.shln(U32.or(e, U32.or(i, j)), 12n)))},
        Con{Word32.k{a}, Con{Word32.k{b}, Con{d, r}}}}

# the words of the instructions, then their constants. at: how far the next constant is from the first
# instruction; ks: the constants before it, the last word first
def Instrs.words(xs: List<&2, Instr>, +at: U32, ks: List<&2, Word32>) -> List<&2, Word32>:
  match xs:
    case Nil{}:
      List.reverse(&2, Word32, ks)
    case Con{Instr{o, x, y, e, d}, rest}:
      +m = Ref.mode(x, at)
      +a2 = U32.add(at, Mode.size(m))
      +l = Ref.mode(y, a2)
      Modes.instr(m, l, Ma.Op.number(o), e, d, Instrs.words(rest, U32.sub(U32.add(a2, Mode.size(l)), 4),
        List.reverse.go(&2, Word32, Mode.words(m, Mode.words(l, Nil{})), ks)))

def Words.count(ws: List<&2, Word32>) -> U32:
  U32.from_nat(List.length(&2, Word32, ws))

def Body.of(f: Nt.Fn, top: Nat, +ws: List<&2, Word32>) -> Body:
  Body{f, top, Words.count(ws), ws}

# the code o of the function f of k words
def Out.body(o: Out, f: Nt.Fn, k: Nat) -> Body:
  match o:
    case Out{n, top, xs}:
      Body.of(f, top, Con{Word32.k{U32.from_nat(k)}, Instrs.words(xs, U32.shln(n, 2n), Nil{})})

def Fun.body(f: Nt.Fun) -> Body:
  match f:
    case Nt.Fun{g, +n, c}:
      Out.body(Ins.code(c, n, Out{0, n, Nil{}}), g, n)
