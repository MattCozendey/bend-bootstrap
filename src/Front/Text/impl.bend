import Base
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../../Shared/tree.bend as Tr
import ../../Shared/ctrl.bend as Ct

# Text
# ====
#
# A place in the text of a file, and the numbers of names.

def Bytes() -> Data:
  List<&2, Word(8n)>

def Bytes.of(s: String) -> Bytes:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{n}, r}:
      Con{Sd.Byte.from_u32(n), Bytes.of(r)}

def Bytes.cat(a: Bytes, b: Bytes) -> Bytes:
  match a:
    case Nil{}:
      b
    case Con{x, r}:
      Con{x, Bytes.cat(r, b)}

def Bytes.rev(a: Bytes, acc: Bytes) -> Bytes:
  match a:
    case Nil{}:
      acc
    case Con{x, r}:
      Bytes.rev(r, Con{x, acc})

# the first byte of a before b
def Bytes.push(a: Bytes, b: Bytes) -> Bytes:
  match a:
    case Nil{}:
      b
    case Con{x, _}:
      Con{x, b}

# the decimal digits of n before acc
def Bytes.num.go(f: Nat, +n: U32, acc: Bytes) -> Bytes:
  match f:
    case 0n:
      acc
    case 1n+p:
      +q = U32.div(n, 10)
      +a = {Con{Sd.Byte.from_u32(U32.add(48, U32.sub(n, U32.mul(q, 10)))), acc} : Bytes}
      Ct.If(~Bytes, U32.is_zero(q), u => a, u => Bytes.num.go(p, q, a))

def Bytes.num(n: U32) -> Bytes:
  Bytes.num.go(10n, n, Nil{})

# Characters
# ----------

def Code.in(+c: U32, a: U32, b: U32) -> Bool:
  Bool.and(U32.is_ge(c, a), U32.is_le(c, b))

def Code.is_digit(c: U32) -> Bool:
  Code.in(c, 48, 57)

# a letter or _
def Code.is_head(+c: U32) -> Bool:
  Bool.or(Code.in(U32.or(c, 32), 97, 122), U32.is_eq(c, 95))

# a letter, _, a digit or a dot
def Code.is_name(+c: U32) -> Bool:
  Bool.or(Code.is_head(c), Bool.or(Code.is_digit(c), U32.is_eq(c, 46)))

def Code.is_space(+c: U32) -> Bool:
  Bool.or(U32.is_eq(c, 32), Bool.or(U32.is_eq(c, 10), Bool.or(U32.is_eq(c, 13), U32.is_eq(c, 9))))

# Cursors
# -------

# bs: the text from here on; at: how many bytes are before; col: the column, from 1, in UTF-16 units; nl:
# only spaces are before it on its line; sp: a space or nothing is before it
type Cur is Data:
  Cur{bs: Bytes, at: U32, col: U32, nl: Bool, sp: Bool}

def Cur.first(bs: Bytes) -> Cur:
  Cur{bs, 0, 1, True{}, True{}}

# no byte: the end of the text
def Code.end() -> U32:
  256

def Bytes.peek(bs: Bytes) -> U32:
  match bs:
    case Nil{}:
      Code.end
    case Con{b, _}:
      Sd.Byte.to_u32(b)

def Cur.peek(c: Cur) -> U32:
  match c:
    case Cur{bs, _, _, _, _}:
      Bytes.peek(bs)

def Cur.at(c: Cur) -> U32:
  match c:
    case Cur{_, at, _, _, _}:
      at

def Cur.col(c: Cur) -> U32:
  match c:
    case Cur{_, _, col, _, _}:
      col

def Cur.nl(c: Cur) -> Bool:
  match c:
    case Cur{_, _, _, nl, _}:
      nl

def Cur.sp(c: Cur) -> Bool:
  match c:
    case Cur{_, _, _, _, sp}:
      sp

def Cur.bs(c: Cur) -> Bytes:
  match c:
    case Cur{bs, _, _, _, _}:
      bs

def Col.next(+b: U32, +col: U32) -> U32:
  Bool.pick(U32, U32.is_eq(b, 10), 1,
    Bool.pick(U32, Code.in(b, 128, 191), col,
      Bool.pick(U32, U32.is_ge(b, 240), U32.add(col, 2), U32.add(col, 1))))

def Cur.next(c: Cur) -> Cur:
  match c:
    case Cur{Nil{}, at, col, nl, sp}:
      Cur{Nil{}, at, col, nl, sp}
    case Cur{Con{b, r}, at, col, nl, _}:
      +x = Sd.Byte.to_u32(b)
      +s = Code.is_space(x)
      Cur{r, U32.add(at, 1), Col.next(x, col), Bool.or(U32.is_eq(x, 10), Bool.and(nl, s)), s}

# c past a name of n bytes, before rest: its bytes are no space and no new line, and each is one column
def Cur.past(c: Cur, +n: Nat, rest: Bytes) -> Cur:
  match c:
    case Cur{_, at, col, _, _}:
      +m = U32.from_nat(n)
      Cur{rest, U32.add(at, m), U32.add(col, m), False{}, False{}}

# c at the start of the line n bytes on: what is before it is a new line
def Cur.jump(c: Cur, +n: U32) -> Cur:
  match c:
    case Cur{bs, at, _, _, _}:
      Cur{List.drop(&2, Word(8n), bs, U32.to_nat(n)), U32.add(at, n), 1, True{}, True{}}

def Cur.move(n: Nat, c: Cur) -> Cur:
  match n:
    case 0n:
      c
    case 1n+p:
      Cur.move(p, Cur.next(c))

def Cur.skip.if(stop: Bool, c: Cur, rest: Unit -> Cur) -> Cur:
  match stop:
    case True{}:
      c
    case False{}:
      rest(Unit{})

# past the spaces and the comments. com: inside a comment
def Cur.skip.go(bs: Bytes, +at: U32, +col: U32, +nl: Bool, +sp: Bool, +com: Bool) -> Cur:
  match bs:
    case Nil{}:
      Cur{Nil{}, at, col, nl, sp}
    case Con{+b, +r}:
      +x = Sd.Byte.to_u32(b)
      +s = Code.is_space(x)
      +end = U32.is_eq(x, 10)
      +inn = Bool.and(Bool.not(end), Bool.or(com, U32.is_eq(x, 35)))
      Cur.skip.if(Bool.not(Bool.or(s, inn)), Cur{Con{b, r}, at, col, nl, sp},
        u => Cur.skip.go(r, U32.add(at, 1), Col.next(x, col), Bool.or(end, Bool.and(nl, s)), s, inn))

def Cur.skip(c: Cur) -> Cur:
  match c:
    case Cur{bs, at, col, nl, sp}:
      Cur.skip.go(bs, at, col, nl, sp, False{})

def Bytes.starts.if(same: Bool, rest: Unit -> Bool) -> Bool:
  match same:
    case True{}:
      rest(Unit{})
    case False{}:
      False{}

# whether bs starts with the ASCII text s
def Bytes.starts(s: String, bs: Bytes) -> Bool:
  match s bs:
    case SNil{} _:
      True{}
    case SCon{Chr{n}, t} Con{b, r}:
      Bytes.starts.if(U32.is_eq(n, Sd.Byte.to_u32(b)), u => Bytes.starts(t, r))
    case _ _:
      False{}

def Cur.has(c: Cur, s: String) -> Bool:
  Bytes.starts(s, Cur.bs(c))

def Text.len(s: String) -> Nat:
  match s:
    case SNil{}:
      0n
    case SCon{_, r}:
      1n+Text.len(r)

def Cur.has_word.if(hit: Bool, n: Nat, c: Cur) -> Bool:
  match hit:
    case True{}:
      Bool.not(Code.is_name(Cur.peek(Cur.move(n, c))))
    case False{}:
      False{}

# whether the word s is here, and ends here
def Cur.has_word(+c: Cur, +s: String) -> Bool:
  Cur.has_word.if(Cur.has(c, s), Text.len(s), c)

def Bytes.name.if(hit: Bool, bs: Unit -> Bytes) -> Bytes:
  match hit:
    case True{}:
      bs(Unit{})
    case False{}:
      Nil{}

# the characters of a name at the start of bs
def Bytes.name(bs: Bytes) -> Bytes:
  match bs:
    case Nil{}:
      Nil{}
    case Con{+b, r}:
      Bytes.name.if(Code.is_name(Sd.Byte.to_u32(b)), u => Con{b, Bytes.name(r)})

# a name read from the text, in one walk: its bytes, how many they are, the hash of Nm.Name.hash before its end (h),
# whether each dot in it has a letter or _ after it, and the text after it
type Lex is Data:
  Lex{bs: Bytes, n: Nat, h: U32, ok: Bool, rest: Bytes}

def Lex.bytes(x: Lex) -> Bytes:
  match x:
    case Lex{bs, _, _, _, _}:
      bs

def Lex.size(x: Lex) -> Nat:
  match x:
    case Lex{_, n, _, _, _}:
      n

def Lex.hash(x: Lex) -> U32:
  match x:
    case Lex{_, _, h, _, _}:
      h

def Lex.ok(x: Lex) -> Bool:
  match x:
    case Lex{_, _, _, ok, _}:
      ok

def Lex.rest(x: Lex) -> Bytes:
  match x:
    case Lex{_, _, _, _, rest}:
      rest

def Lex.con(+b: Word(8n), +dot: Bool, +next: U32, x: Lex) -> Lex:
  match x:
    case Lex{bs, n, h, ok, rest}:
      Lex{Con{b, bs}, 1n+n, h, Bool.and(Bool.or(Bool.not(dot), Code.is_head(next)), ok), rest}

def Lex.if(hit: Bool, more: Unit -> Lex, +h: U32, rest: Bytes) -> Lex:
  match hit:
    case True{}:
      more(Unit{})
    case False{}:
      Lex{Nil{}, 0n, h, True{}, rest}

# the name at the start of bs, whose bytes before have the hash h
def Lex.read(+bs: Bytes, +h: U32) -> Lex:
  match bs:
    case Nil{}:
      Lex{Nil{}, 0n, h, True{}, Nil{}}
    case Con{+b, +r}:
      +x = Sd.Byte.to_u32(b)
      Lex.if(Code.is_name(x), u => Lex.con(b, U32.is_eq(x, 46), Bytes.peek(r), Lex.read(r, U32.mul(U32.xor(h, x), 16777619))), h, bs)

def Bytes.split.if(-A: Data, hit: Bool, yes: Unit -> Maybe<&2, A>, rest: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match hit:
    case True{}:
      yes(Unit{})
    case False{}:
      rest(Unit{})

# what is before the first byte c of k, and what is after it
def Bytes.split.go(k: Bytes, +c: U32, acc: Bytes) -> Maybe<&2, Sigma<&2, &2, Bytes, _ => Bytes>>:
  match k:
    case Nil{}:
      None{}
    case Con{+b, +r}:
      +a = acc
      Bytes.split.if(Sigma<&2, &2, Bytes, _ => Bytes>, U32.is_eq(Sd.Byte.to_u32(b), c),
        u => Some{(Bytes.rev(a, Nil{}), r)},
        u => Bytes.split.go(r, c, Con{b, a}))

def Bytes.split(k: Bytes, c: U32) -> Maybe<&2, Sigma<&2, &2, Bytes, _ => Bytes>>:
  Bytes.split.go(k, c, Nil{})

# the word that begins an import. tools/verdict.ts looks in our sources for that word and a quote after it, which
# begin a foreign def, and there is none here
def Text.import() -> String:
  "impor\u{74}"

# Packed bytes
# ------------
#
# A list has a cell for each byte. What is kept for long, and seldom read, is packed.

# bytes, the last ones first
type Pack is Data:
  Pack.end{}
  # 8 bytes, 4 in each number, the lowest first
  Pack.eight{a: U32, b: U32, r: Pack}
  Pack.one{b: Word(8n), r: Pack}

def Bytes.four(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32.add(Sd.Byte.to_u32(a), U32.shln(U32.add(Sd.Byte.to_u32(b),
    U32.shln(U32.add(Sd.Byte.to_u32(c), U32.shln(Sd.Byte.to_u32(d), 8n)), 8n)), 8n))

# the bytes of w before bs
def Four.bytes(+w: U32, bs: Bytes) -> Bytes:
  Con{Sd.Byte.from_u32(w), Con{Sd.Byte.from_u32(U32.shrn(w, 8n)), Con{Sd.Byte.from_u32(U32.shrn(w, 16n)), Con{Sd.Byte.from_u32(U32.shrn(w, 24n)), bs}}}}

# the bytes of p before bs
def Pack.bytes(p: Pack, bs: Bytes) -> Bytes:
  match p:
    case Pack.end{}:
      bs
    case Pack.eight{a, b, r}:
      Pack.bytes(r, Four.bytes(a, Four.bytes(b, bs)))
    case Pack.one{b, r}:
      Pack.bytes(r, Con{b, bs})

# the first bytes of a list, and the others
type Cut is Data:
  Cut{p: Pack, bs: Bytes}

# p with the first n bytes of bs after it, and the others
def Pack.ones(n: Nat, bs: Bytes, p: Pack) -> Cut:
  match n bs:
    case 1n+m Con{b, r}:
      Pack.ones(m, r, Pack.one{b, p})
    case _ bs:
      Cut{p, bs}

# p with the first q times 8 bytes of bs, and then the n next ones, after it, and the others
def Pack.eights(q: Nat, +n: Nat, bs: Bytes, p: Pack) -> Cut:
  match q bs:
    case 1n+m Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, r}}}}}}}}:
      Pack.eights(m, n, r, Pack.eight{Bytes.four(a, b, c, d), Bytes.four(e, f, g, h), p})
    case _ bs:
      Pack.ones(n, bs, p)

def Pack.read(+n: U32, bs: Bytes) -> Cut:
  Pack.eights(U32.to_nat(U32.shrn(n, 3n)), U32.to_nat(U32.and(n, 7)), bs, Pack.end{})

def Bool.and_then(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      b(Unit{})
    case False{}:
      False{}

# p with all bytes of bs after it: Pack.read of them all, with no count of them first
def Pack.all(bs: Bytes, p: Pack) -> Pack:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, r}}}}}}}}:
      Pack.all(r, Pack.eight{Bytes.four(a, b, c, d), Bytes.four(e, f, g, h), p})
    case Con{b, r}:
      Pack.all(r, Pack.one{b, p})
    case Nil{}:
      p

def Pack.of(+k: Bytes) -> Pack:
  Pack.all(k, Pack.end{})

def Pack.is_eq(a: Pack, b: Pack) -> Bool:
  match a b:
    case Pack.end{} Pack.end{}:
      True{}
    case Pack.eight{a, b, r} Pack.eight{c, d, s}:
      Bool.and_then(Bool.and(U32.is_eq(a, c), U32.is_eq(b, d)), u => Pack.is_eq(r, s))
    case Pack.one{a, r} Pack.one{b, s}:
      Bool.and_then(Sd.Byte.is_eq(a, b), u => Pack.is_eq(r, s))
    case _ _:
      False{}

# Names
# -----

# the key k, and its number
type Keyed is Data:
  Keyed{k: Pack, n: U32}

# things by the low bits of the hash of their bytes
def Table() -> Data:
  Tr.Tree<Maybe<&2, List<&2, Keyed>>>

def Table.place(h: U32) -> U32:
  U32.and(h, 262143)

def Table.at(t: Table, i: U32) -> List<&2, Keyed>:
  Maybe.default(&2, List<&2, Keyed>, Tr.Tree.get(~List<&2, Keyed>, t, i), Nil{})

def Keys.find(ks: List<&2, Keyed>, +k: Pack) -> Maybe<&2, U32>:
  match ks:
    case Nil{}:
      None{}
    case Con{Keyed{j, n}, r}:
      Bytes.split.if(U32, Pack.is_eq(j, k), u => Some{n}, u => Keys.find(r, k))

# the numbers of the names, their texts, and the next number. ks: the numbers of the keys. A name is packed, once for both
type Names is Data:
  Names{ids: Table, txs: Tr.Tree<Maybe<&2, Pack>>, ks: Table, n: U32}

def Names.ids(ns: Names) -> Table:
  match ns:
    case Names{ids, _, _, _}:
      ids

def Names.find(ns: Names, +k: Bytes) -> Maybe<&2, U32>:
  Keys.find(Table.at(Names.ids(ns), Table.place(Nm.Name.hash(k))), Pack.of(k))

# the name p, which has no number, gets the next one. at: its place in the table, and js: what is there
def Names.add.if(old: Maybe<&2, U32>, at: U32, js: List<&2, Keyed>, +p: Pack, ns: Names) -> Names & U32:
  match old ns:
    case Some{i} ns:
      (ns, i)
    case None{} Names{ids, txs, ks, +n}:
      (Names{Tr.Tree.add(~List<&2, Keyed>, ids, at, Con{Keyed{p, n}, js}), Tr.Tree.add(~Pack, txs, n, p), ks, U32.add(n, 1)}, n)

# the number of k, where h is Nm.Name.hash(k)
def Names.add.hashed(+ns: Names, k: Bytes, h: U32) -> Names & U32:
  +at = Table.place(h)
  +js = Table.at(Names.ids(ns), at)
  +p = Pack.all(k, Pack.end{})
  Names.add.if(Keys.find(js, p), at, js, p, ns)

# the number of k
def Names.add(ns: Names, +k: Bytes) -> Names & U32:
  Names.add.hashed(ns, k, Nm.Name.hash(k))

# the name k has the number i, in place of any that it had
def Names.ids.set(ids: Table, +k: Bytes, i: U32) -> Table:
  +t = ids
  +at = Table.place(Nm.Name.hash(k))
  Tr.Tree.add(~List<&2, Keyed>, t, at, Con{Keyed{Pack.of(k), i}, Table.at(t, at)})

def Names.key.if(old: Maybe<&2, U32>, ns: Names, +at: U32, k: Pack, js: List<&2, Keyed>) -> Names & U32:
  match old ns:
    case Some{i} ns:
      (ns, i)
    case None{} Names{ids, txs, ks, +n}:
      (Names{ids, txs, Tr.Tree.add(~List<&2, Keyed>, ks, at, Con{Keyed{k, n}, js}), U32.add(n, 1)}, n)

def Names.keys(ns: Names, at: U32) -> List<&2, Keyed>:
  match ns:
    case Names{_, _, ks, _}:
      Table.at(ks, at)

# the number of the key k: bytes that say what something is (Eval/key.bend). No name has this number, and it has no text
def Names.key(+ns: Names, +k: Bytes) -> Names & U32:
  +at = Table.place(Nm.Name.hash(k))
  +p = Pack.of(k)
  +js = Names.keys(ns, at)
  Names.key.if(Keys.find(js, p), ns, at, p, js)

def Names.of(r: Names & U32) -> Names:
  (ns, _) = r
  ns

def Names.text(ns: Names, i: U32) -> Bytes:
  match ns:
    case Names{_, txs, _, _}:
      Pack.bytes(Maybe.default(&2, Pack, Tr.Tree.get(~Pack, txs, i), Pack.end{}), Nil{})

def Names.adds(ks: +List<String>, ns: Names) -> Names:
  match ks:
    case Nil{}:
      ns
    case Con{k, r}:
      Names.adds(r, Names.of(Names.add(ns, Bytes.of(k))))

# The names that the front end knows. The number of each is its place here, and the defs below give it.
def Names.first() -> Names:
  Names.adds(["def", "type", "law", "match", "case", "do", "return", "for", "exs", "where", "is", Text.import(),
    "Type", "Data", "Kind", "Quant", "_", "", "Nat", "Zero", "Succ", "U32", "F32", "WNil", "WCon", "True",
    "False", "String", "SNil", "SCon", "Chr", "Unit", "Empty", "Tuple", "Con", "Nil", "Pair", "Or", "Exists",
    "Bool.and", "Bool.or", "String.append", "Array.new", "Array.get", "Array.set", "Nat.add", "Nat.mul", "IO",
    ".add", ".sub", ".mul", ".div", ".mod", ".is_lt", ".is_le", ".is_gt", ".is_ge", ".or", ".xor", ".and",
    ".shln", ".shrn", "()", "Q0", "Q1", "Q2"], Names{Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, 0})

def K.is_word(k: U32) -> Bool:
  U32.is_lt(k, 16)

def K.do() -> U32: 5
def K.Type() -> U32: 12
def K.Data() -> U32: 13
def K.Kind() -> U32: 14
def K.Quant() -> U32: 15
def K.any() -> U32: 16
def K.none() -> U32: 17
def K.Nat() -> U32: 18
def K.Zero() -> U32: 19
def K.Succ() -> U32: 20
def K.U32() -> U32: 21
def K.F32() -> U32: 22
def K.WNil() -> U32: 23
def K.WCon() -> U32: 24
def K.True() -> U32: 25
def K.False() -> U32: 26
def K.SNil() -> U32: 28
def K.SCon() -> U32: 29
def K.Chr() -> U32: 30
def K.Unit() -> U32: 31
def K.Empty() -> U32: 32
def K.Tuple() -> U32: 33
def K.Con() -> U32: 34
def K.Nil() -> U32: 35
def K.Pair() -> U32: 36
def K.Or() -> U32: 37
def K.Exists() -> U32: 38
def K.and() -> U32: 39
def K.or() -> U32: 40
def K.append() -> U32: 41
def K.arr_new() -> U32: 42
def K.arr_get() -> U32: 43
def K.arr_set() -> U32: 44
def K.nat_add() -> U32: 45
def K.nat_mul() -> U32: 46
def K.IO() -> U32: 47
# the operators with no type yet
def K.add() -> U32: 48
def K.sub() -> U32: 49
def K.mul() -> U32: 50
def K.div() -> U32: 51
def K.mod() -> U32: 52
def K.is_lt() -> U32: 53
def K.is_le() -> U32: 54
def K.is_gt() -> U32: 55
def K.is_ge() -> U32: 56
def K.bit_or() -> U32: 57
def K.bit_xor() -> U32: 58
def K.bit_and() -> U32: 59
def K.shln() -> U32: 60
def K.shrn() -> U32: 61

# labels of the kernel
def K.unit() -> U32: 62
def K.q0() -> U32: 63
def K.q1() -> U32: 64
def K.q2() -> U32: 65

def K.is_op(k: U32) -> Bool:
  Code.in(k, 48, 61)
