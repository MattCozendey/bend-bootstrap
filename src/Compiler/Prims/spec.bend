# prims: what Eval gives for a call of a primitive
# =================================================
#
# In a book whose def k is recognized as a primitive, Eval takes a call of k on
# numbers to the number that the function of Base gives (or the one of
# src/Shared/shared.bend, for bytes), at every live quantity of each argument.
#
# And what a def is recognized as comes from its body and from what the defs that
# it names are recognized as: this is at_same, for a book that changes.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ./impl.bend as Pm

# Numbers as terms
# ----------------
#
# The value that `bend -o` writes for each of them.

def Name.zero() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(90), Sd.Byte.from_u32(101), Sd.Byte.from_u32(114), Sd.Byte.from_u32(111)]

def Name.succ() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(83), Sd.Byte.from_u32(117), Sd.Byte.from_u32(99), Sd.Byte.from_u32(99)]

def Name.u32() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(85), Sd.Byte.from_u32(51), Sd.Byte.from_u32(50)]

def Name.cmp(c: Cmp) -> List<&2, Word(8n)>:
  match c:
    case LT{}:
      [Sd.Byte.from_u32(76), Sd.Byte.from_u32(84)]
    case EQ{}:
      [Sd.Byte.from_u32(69), Sd.Byte.from_u32(81)]
    case GT{}:
      [Sd.Byte.from_u32(71), Sd.Byte.from_u32(84)]

def Name.tuple() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(84), Sd.Byte.from_u32(117), Sd.Byte.from_u32(112), Sd.Byte.from_u32(108), Sd.Byte.from_u32(101)]

def T.nat(n: Nat) -> Bk.Term:
  match n:
    case 0n:
      Pg.Program.ctor(Name.zero(), [])
    case 1n+p:
      Pg.Program.ctor(Name.succ(), [T.nat(p)])

def T.word(n: Nat, w: Word(n)) -> Bk.Term:
  Pg.Program.word(n, w)

def T.byte(b: Word(8n)) -> Bk.Term:
  T.word(8n, b)

def T.u32(x: U32) -> Bk.Term:
  match x:
    case U32{w}:
      Pg.Program.ctor(Name.u32(), [T.word(32n, w)])

def T.bool(b: Bool) -> Bk.Term:
  Pg.Program.bit(b)

def T.cmp(c: Cmp) -> Bk.Term:
  Pg.Program.ctor(Name.cmp(c), [])

# the pair of a and b
def T.both(a: Bk.Term, b: Bk.Term) -> Bk.Term:
  Pg.Program.ctor(Name.tuple(), [a, b])

# Calls
# -----

def Defs.first(d: Maybe<&2, Bk.Def>) -> Maybe<Bk.Def>:
  match d:
    case Some{d0}:
      Some{d0}
    case None{}:
      None{}

# for each name of ks, the trie t has the first def of this name in the book ds
def Holds.at(-t: Nm.Trie<Bk.Def>, -ds: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<&2, &2, {Defs.first(Nm.Trie.get(Bk.Def, k, t)) == El.Book.get(ds, k) : Maybe<Bk.Def>}, _ => Holds.at(t, ds, rest)>

# the trie t has the first def of each name in the book ds. A list of names is
# asked for at once, because a proof can use a function only once
def Holds(-t: Nm.Trie<Bk.Def>, -ds: List<&2, Bk.Def>) -> Type:
  @+ks: List<&2, List<&2, Word(8n)>> -> Holds.at(t, ds, ks)

# the def k of the defs t is recognized as p
def Is(-t: Nm.Trie<Bk.Def>, -k: List<&2, Word(8n)>, -p: Pm.Prim) -> Data:
  {Pm.Prims.at(t, k) == Some{p} : Maybe<&2, Pm.Prim>}

def Live(-q: Bk.Quan) -> Data:
  {El.Quan.live(q) == True{} : Bool}

# in the book ds, the call of the def k with the arguments xs evaluates to v
def Gives(-ds: List<&2, Bk.Def>, -k: List<&2, Word(8n)>, -xs: List<&2, El.Arg>, -v: Bk.Term) -> Data:
  Sigma<&2, &2, Nat, m => {El.Eval.run(m, ds, Some{El.Term.spine(xs, Bk.Term.Ref{k})}) == Some{v} : Maybe<Bk.Term>}>

# a def that is recognized as p takes the term of each x: A to r(x)
def One(-p: Pm.Prim, -A: Data, -a: A -> Bk.Term, -r: A -> Bk.Term) -> Type:
  @+ds: List<&2, Bk.Def> -> @+t: Nm.Trie<Bk.Def> -> Holds(t, ds) -> @+k: List<&2, Word(8n)> -> Is(t, k, p) ->
    @+q: Bk.Quan -> @+hq: Live(q) -> @+x: A -> Gives(ds, k, [El.Arg{q, a(x)}], r(x))

# a def that is recognized as p takes the terms of each x: A and y: B to r(x, y)
def Two(-p: Pm.Prim, -A: Data, -B: Data, -a: A -> Bk.Term, -b: B -> Bk.Term, -r: A -> B -> Bk.Term) -> Type:
  @+ds: List<&2, Bk.Def> -> @+t: Nm.Trie<Bk.Def> -> Holds(t, ds) -> @+k: List<&2, Word(8n)> -> Is(t, k, p) ->
    @+q1: Bk.Quan -> @+h1: Live(q1) -> @+q2: Bk.Quan -> @+h2: Live(q2) ->
      @+x: A -> @+y: B -> Gives(ds, k, [El.Arg{q1, a(x)}, El.Arg{q2, b(y)}], r(x, y))

# a def that is recognized as p takes n and a word w of n bits to r(n, w)
def OneWord(-p: Pm.Prim, -r: @n: Nat -> Word(n) -> Bk.Term) -> Type:
  @+ds: List<&2, Bk.Def> -> @+t: Nm.Trie<Bk.Def> -> Holds(t, ds) -> @+k: List<&2, Word(8n)> -> Is(t, k, p) ->
    @+q1: Bk.Quan -> @+h1: Live(q1) -> @+q2: Bk.Quan -> @+h2: Live(q2) ->
      @+n: Nat -> @+w: Word(n) -> Gives(ds, k, [El.Arg{q1, T.nat(n)}, El.Arg{q2, T.word(n, w)}], r(n, w))

# a def that is recognized as p takes n and two words of n bits to r(n, v, w)
def TwoWords(-p: Pm.Prim, -r: @n: Nat -> Word(n) -> Word(n) -> Bk.Term) -> Type:
  @+ds: List<&2, Bk.Def> -> @+t: Nm.Trie<Bk.Def> -> Holds(t, ds) -> @+k: List<&2, Word(8n)> -> Is(t, k, p) ->
    @+q1: Bk.Quan -> @+h1: Live(q1) -> @+q2: Bk.Quan -> @+h2: Live(q2) -> @+q3: Bk.Quan -> @+h3: Live(q3) ->
      @+n: Nat -> @+v: Word(n) -> @+w: Word(n) ->
        Gives(ds, k, [El.Arg{q1, T.nat(n)}, El.Arg{q2, T.word(n, v)}, El.Arg{q3, T.word(n, w)}], r(n, v, w))

# Nat
# ---

law nat_add:
  Two(Pm.Prim.nat_add{}, Nat, Nat, T.nat, T.nat, a => b => T.nat(Nat.add(a, b)))

law nat_sub:
  Two(Pm.Prim.nat_sub{}, Nat, Nat, T.nat, T.nat, a => b => T.nat(Nat.sub(a, b)))

law nat_mul:
  Two(Pm.Prim.nat_mul{}, Nat, Nat, T.nat, T.nat, a => b => T.nat(Nat.mul(a, b)))

law nat_double:
  One(Pm.Prim.nat_double{}, Nat, T.nat, a => T.nat(Nat.double(a)))

law nat_cmp:
  Two(Pm.Prim.nat_cmp{}, Nat, Nat, T.nat, T.nat, a => b => T.cmp(Nat.cmp(a, b)))

law nat_is_eq:
  Two(Pm.Prim.nat_is_eq{}, Nat, Nat, T.nat, T.nat, a => b => T.bool(Nat.is_eq(a, b)))

law nat_is_ne:
  Two(Pm.Prim.nat_is_ne{}, Nat, Nat, T.nat, T.nat, a => b => T.bool(Nat.is_ne(a, b)))

law nat_is_lt:
  Two(Pm.Prim.nat_is_lt{}, Nat, Nat, T.nat, T.nat, a => b => T.bool(Nat.is_lt(a, b)))

law nat_is_le:
  Two(Pm.Prim.nat_is_le{}, Nat, Nat, T.nat, T.nat, a => b => T.bool(Nat.is_le(a, b)))

law nat_is_gt:
  Two(Pm.Prim.nat_is_gt{}, Nat, Nat, T.nat, T.nat, a => b => T.bool(Nat.is_gt(a, b)))

law nat_is_ge:
  Two(Pm.Prim.nat_is_ge{}, Nat, Nat, T.nat, T.nat, a => b => T.bool(Nat.is_ge(a, b)))

law nat_min:
  Two(Pm.Prim.nat_min{}, Nat, Nat, T.nat, T.nat, a => b => T.nat(Nat.min(a, b)))

law nat_max:
  Two(Pm.Prim.nat_max{}, Nat, Nat, T.nat, T.nat, a => b => T.nat(Nat.max(a, b)))

law nat_divmod:
  Two(Pm.Prim.nat_divmod{}, Nat, Nat, T.nat, T.nat, a => b => T.both(T.nat(Nat.div(a, b)), T.nat(Nat.mod(a, b))))

# Word
# ----

law word_cmp:
  TwoWords(Pm.Prim.word_cmp{}, n => v => w => T.cmp(Word.cmp(n, v, w)))

law word_to_nat:
  OneWord(Pm.Prim.word_to_nat{}, n => w => T.nat(Word.to_nat(n, w)))

law word_and:
  TwoWords(Pm.Prim.word_and{}, n => v => w => T.word(n, Word.and(n, v, w)))

law word_or:
  TwoWords(Pm.Prim.word_or{}, n => v => w => T.word(n, Word.or(n, v, w)))

law word_xor:
  TwoWords(Pm.Prim.word_xor{}, n => v => w => T.word(n, Word.xor(n, v, w)))

law word_add:
  TwoWords(Pm.Prim.word_add{}, n => v => w => T.word(n, Word.add(n, v, w)))

law word_sub:
  TwoWords(Pm.Prim.word_sub{}, n => v => w => T.word(n, Word.sub(n, v, w)))

law word_mul:
  TwoWords(Pm.Prim.word_mul{}, n => v => w => T.word(n, Word.mul(n, v, w)))

law word_not:
  OneWord(Pm.Prim.word_not{}, n => w => T.word(n, Word.not(n, w)))

law word_inc:
  OneWord(Pm.Prim.word_inc{}, n => w => T.word(n, Word.inc(n, w)))

law word_shl:
  OneWord(Pm.Prim.word_shl{}, n => w => T.word(n, Word.shl(n, w)))

law word_shr:
  OneWord(Pm.Prim.word_shr{}, n => w => T.word(n, Word.shr(n, w)))

# Loops
# -----
#
# What Bend leaves of a call in a template, where it unfolds a function that starts without a match.

def On(a: Bk.Term) -> El.Arg:
  El.Arg{Bk.Quan.Q1{}, a}

# Word.adc and Word.adc.con are one def: this argument says that Word.adc is meant
def T.adc() -> Bk.Term:
  Pg.Program.ctor(Pm.Name.adc(), [])

law word_adc:
  for +ds: List<&2, Bk.Def>
  for +t: Nm.Trie<Bk.Def>
  for h: Holds(t, ds)
  for +k: List<&2, Word(8n)>
  for hp: Is(t, k, Pm.Prim.word_adc{})
  for +n: Nat
  for +v: Word(n)
  for +w: Word(n)
  for +f: Bool
  for +c: Bool
  Gives(ds, k, [On(T.nat(n)), On(T.word(n, v)), On(T.word(n, w)), On(T.bool(f)), On(T.adc()), On(T.bool(c))], T.word(n, Word.adc(n, v, w, f, c)))

law word_mul_go:
  for +ds: List<&2, Bk.Def>
  for +t: Nm.Trie<Bk.Def>
  for h: Holds(t, ds)
  for +k: List<&2, Word(8n)>
  for hp: Is(t, k, Pm.Prim.word_mul_go{})
  for +n: Nat
  for +m: Nat
  for +v: Word(m)
  for +w: Word(n)
  for +c: Word(n)
  Gives(ds, k, [On(T.nat(n)), On(T.nat(m)), On(T.word(m, v)), On(T.word(n, w)), On(T.word(n, c))], T.word(n, Word.mul.go(n, m, v, w, c)))

law word_pad:
  for +ds: List<&2, Bk.Def>
  for +t: Nm.Trie<Bk.Def>
  for h: Holds(t, ds)
  for +k: List<&2, Word(8n)>
  for hp: Is(t, k, Pm.Prim.word_pad{})
  for +n: Nat
  for +m: Nat
  for +w: Word(n)
  Gives(ds, k, [On(T.nat(n)), On(T.nat(m)), On(T.word(n, w))], T.word(Nat.add(n, m), Sd.Word.pad(n, m, w)))

law word_low:
  for +ds: List<&2, Bk.Def>
  for +t: Nm.Trie<Bk.Def>
  for h: Holds(t, ds)
  for +k: List<&2, Word(8n)>
  for hp: Is(t, k, Pm.Prim.word_low{})
  for +n: Nat
  for +m: Nat
  for +w: Word(Nat.add(n, m))
  Gives(ds, k, [On(T.nat(n)), On(T.nat(m)), On(T.word(Nat.add(n, m), w))], T.word(n, Sd.Word.low(n, m, w)))

# from 0n and 0n on, the loop divides by one more than its second argument
law nat_divmod_go:
  for +ds: List<&2, Bk.Def>
  for +t: Nm.Trie<Bk.Def>
  for h: Holds(t, ds)
  for +k: List<&2, Word(8n)>
  for hp: Is(t, k, Pm.Prim.nat_divmod_go{})
  for +a: Nat
  for +b: Nat
  Gives(ds, k, [On(T.nat(a)), On(T.nat(b)), On(T.nat(0n)), On(T.nat(0n))], T.both(T.nat(Nat.div(a, 1n+b)), T.nat(Nat.mod(a, 1n+b))))

def Bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

# from 32 bits on, by a number that is not 0
law u32_divmod_go:
  for +ds: List<&2, Bk.Def>
  for +t: Nm.Trie<Bk.Def>
  for h: Holds(t, ds)
  for +k: List<&2, Word(8n)>
  for hp: Is(t, k, Pm.Prim.u32_divmod_go{})
  for +v: Word(32n)
  for +b: U32
  for h0: {U32.is_zero(b) == False{} : Bool}
  Gives(ds, k, [On(T.nat(32n)), On(T.word(32n, v)), On(T.u32(b))], T.both(T.word(32n, Bits(U32.div(U32{v}, b))), T.u32(U32.mod(U32{v}, b))))

# U32
# ---

law u32_add:
  Two(Pm.Prim.u32_add{}, U32, U32, T.u32, T.u32, a => b => T.u32(U32.add(a, b)))

law u32_sub:
  Two(Pm.Prim.u32_sub{}, U32, U32, T.u32, T.u32, a => b => T.u32(U32.sub(a, b)))

law u32_mul:
  Two(Pm.Prim.u32_mul{}, U32, U32, T.u32, T.u32, a => b => T.u32(U32.mul(a, b)))

law u32_div:
  Two(Pm.Prim.u32_div{}, U32, U32, T.u32, T.u32, a => b => T.u32(U32.div(a, b)))

law u32_mod:
  Two(Pm.Prim.u32_mod{}, U32, U32, T.u32, T.u32, a => b => T.u32(U32.mod(a, b)))

law u32_and:
  Two(Pm.Prim.u32_and{}, U32, U32, T.u32, T.u32, a => b => T.u32(U32.and(a, b)))

law u32_or:
  Two(Pm.Prim.u32_or{}, U32, U32, T.u32, T.u32, a => b => T.u32(U32.or(a, b)))

law u32_xor:
  Two(Pm.Prim.u32_xor{}, U32, U32, T.u32, T.u32, a => b => T.u32(U32.xor(a, b)))

law u32_not:
  One(Pm.Prim.u32_not{}, U32, T.u32, a => T.u32(U32.not(a)))

law u32_inc:
  One(Pm.Prim.u32_inc{}, U32, T.u32, a => T.u32(U32.inc(a)))

law u32_shl:
  One(Pm.Prim.u32_shl{}, U32, T.u32, a => T.u32(U32.shl(a)))

law u32_shr:
  One(Pm.Prim.u32_shr{}, U32, T.u32, a => T.u32(U32.shr(a)))

law u32_shln:
  Two(Pm.Prim.u32_shln{}, U32, Nat, T.u32, T.nat, a => n => T.u32(U32.shln(a, n)))

law u32_shrn:
  Two(Pm.Prim.u32_shrn{}, U32, Nat, T.u32, T.nat, a => n => T.u32(U32.shrn(a, n)))

law u32_cmp:
  Two(Pm.Prim.u32_cmp{}, U32, U32, T.u32, T.u32, a => b => T.cmp(U32.cmp(a, b)))

law u32_is_eq:
  Two(Pm.Prim.u32_is_eq{}, U32, U32, T.u32, T.u32, a => b => T.bool(U32.is_eq(a, b)))

law u32_is_ne:
  Two(Pm.Prim.u32_is_ne{}, U32, U32, T.u32, T.u32, a => b => T.bool(U32.is_ne(a, b)))

law u32_is_lt:
  Two(Pm.Prim.u32_is_lt{}, U32, U32, T.u32, T.u32, a => b => T.bool(U32.is_lt(a, b)))

law u32_is_le:
  Two(Pm.Prim.u32_is_le{}, U32, U32, T.u32, T.u32, a => b => T.bool(U32.is_le(a, b)))

law u32_is_gt:
  Two(Pm.Prim.u32_is_gt{}, U32, U32, T.u32, T.u32, a => b => T.bool(U32.is_gt(a, b)))

law u32_is_ge:
  Two(Pm.Prim.u32_is_ge{}, U32, U32, T.u32, T.u32, a => b => T.bool(U32.is_ge(a, b)))

law u32_is_zero:
  One(Pm.Prim.u32_is_zero{}, U32, T.u32, a => T.bool(U32.is_zero(a)))

law u32_min:
  Two(Pm.Prim.u32_min{}, U32, U32, T.u32, T.u32, a => b => T.u32(U32.min(a, b)))

law u32_max:
  Two(Pm.Prim.u32_max{}, U32, U32, T.u32, T.u32, a => b => T.u32(U32.max(a, b)))

law u32_to_nat:
  One(Pm.Prim.u32_to_nat{}, U32, T.u32, a => T.nat(U32.to_nat(a)))

law u32_from_nat:
  One(Pm.Prim.u32_from_nat{}, Nat, T.nat, n => T.u32(U32.from_nat(n)))

law u32_popcount:
  One(Pm.Prim.u32_popcount{}, U32, T.u32, a => T.nat(U32.popcount(a)))

law u32_ctz:
  One(Pm.Prim.u32_ctz{}, U32, T.u32, a => T.nat(U32.ctz(a)))

law u32_log2:
  One(Pm.Prim.u32_log2{}, U32, T.u32, a => T.nat(U32.log2(a)))

# Byte
# ----

law byte_is_eq:
  Two(Pm.Prim.byte_is_eq{}, Word(8n), Word(8n), T.byte, T.byte, a => b => T.bool(Sd.Byte.is_eq(a, b)))

law byte_from_u32:
  One(Pm.Prim.byte_from_u32{}, U32, T.u32, a => T.byte(Sd.Byte.from_u32(a)))

law byte_to_u32:
  One(Pm.Prim.byte_to_u32{}, Word(8n), T.byte, a => T.u32(Sd.Byte.to_u32(a)))

# A book that changes
# -------------------

# the names in the parts of the body of d that run
def Def.names(d: Maybe<&2, Bk.Def>) -> List<&2, List<&2, Word(8n)>>:
  match d:
    case Some{Bk.Def{_, _, b, _}}:
      Pm.Term.names(b, Nil{})
    case None{}:
      Nil{}

# for each name of ks: the defs t and u say the same of what it is through the
# Ren of px; or they have the same def for it, and all this holds for the names in
# this def. n: how deep
def Same(n: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match n ks:
    case 1n++m Con{k, rest}:
      Sigma<&2, &2,
        Either<&2, &2, {Pm.Prims.at.px(px, t, k) == Pm.Prims.at.px(px, u, k) : Maybe<&2, Pm.Prim>},
          Sigma<&2, &2, {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}, _ => Same(m, px, t, u, Def.names(Nm.Trie.get(Bk.Def, k, t)))>>,
        _ => Same(1n+m, px, t, u, rest)>
    case _ _:
      Unit

# the def k is read through the Ren of the prefix of its name
law at_same:
  @+t: Nm.Trie<Bk.Def> -> @+u: Nm.Trie<Bk.Def> -> @+k: List<&2, Word(8n)> -> @+h: Same(1n+Pm.Prims.depth(), Pm.Px.of(k), t, u, [k]) -> {Pm.Prims.at(t, k) == Pm.Prims.at(u, k) : Maybe<&2, Pm.Prim>}
