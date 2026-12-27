import Base
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Emit/kernel.bend as Kr

# Compact
# =======
#
# The compact bytes of the book of the kernel's defs (../../Solver/Program/compact.bend reads them, and Compact.pack of
# ../../Solver/Compact.lean writes the same). One walk goes over the defs, the last one first, and in each def over its name,
# its type and its body. A name, or a term but Efq and Rfl, that the walk met before goes out as the number that it got there;
# else it goes out in full, and gets the next number at its end. A term is known by its tag, its quantity, the numbers of its
# parts and its names, so its number is the one that the table of terms gives it.

# Bytes
# -----

# the token of a letter, and the first byte of the longest number and of a name
def Tag.letter() -> U32: 6
def Byte.ref4() -> U32: 33
def Byte.name() -> U32: 34

def Bytes() -> Data:
  List<&2, Word(8n)>

def Put(+b: U32, out: Bytes()) -> Bytes():
  Con{Sd.Byte.from_u32(b), out}

def Put.ref.if(one: Bool, two: Bool, three: Bool, +i: U32, +lo: U32, +mid: U32, +hi: U32, out: Bytes()) -> Bytes():
  match one two three:
    case True{} _ _:
      Put(U32.add(64, i), out)
    case False{} True{} _:
      Put(lo, Put(U32.add(128, mid), out))
    case False{} False{} True{}:
      Put(lo, Put(mid, Put(U32.add(192, hi), out)))
    case False{} False{} False{}:
      Put(lo, Put(mid, Put(hi, Put(Byte.ref4, out))))

# the number i, in the fewest bytes, before out (which has the last byte first)
def Put.ref(+i: U32, out: Bytes()) -> Bytes():
  +lo = U32.and(i, 255)
  +mid = U32.and(U32.shrn(i, 8n), 255)
  +hi = U32.shrn(i, 16n)
  Put.ref.if(U32.is_lt(i, 64), U32.is_lt(i, 16384), U32.is_lt(i, 4194304), i, lo, mid, hi, out)

# the bytes bs, the first one first, before out
def Put.all(bs: Bytes(), out: Bytes()) -> Bytes():
  match bs:
    case Nil{}:
      out
    case Con{+b, r}:
      Put.all(r, Con{b, out})

# a letter token for each byte of bs, the first one first, before out
def Put.letters(bs: Bytes(), out: Bytes()) -> Bytes():
  match bs:
    case Nil{}:
      out
    case Con{+b, r}:
      Put.letters(r, Con{b, Put(Tag.letter, out)})

# State
# -----

# a key of the table of terms, and its number
type Entry is Data:
  Entry{key: List<&2, U32>, id: U32}

# tab: the keys by the low bits of their hashes; n: how many numbers there are; names: the number of each name of the front end
# that has one; out: the bytes, the last one first
type St is Data:
  St{tab: T.Tab<List<&2, Entry>>, n: U32, names: T.Tab<U32>, out: Bytes()}

def St.first() -> St:
  St{T.Tip{}, 0, T.Tip{}, [Sd.Byte.from_u32(11)]}

def St.out(s: St) -> Bytes():
  match s:
    case St{_, _, _, out}:
      out

def St.tab(s: St) -> T.Tab<List<&2, Entry>>:
  match s:
    case St{tab, _, _, _}:
      tab

def St.names(s: St) -> T.Tab<U32>:
  match s:
    case St{_, _, names, _}:
      names

def St.put(+b: U32, s: St) -> St:
  match s:
    case St{tab, n, names, out}:
      St{tab, n, names, Put(b, out)}

# Names
# -----

def Name.out.if(none: Bool, long: Bool, +k: U32, +L: U32, bs: Bytes(), s: St) -> St:
  match none long s:
    case True{} _ St{tab, n, names, out}:
      St{tab, n, names, Put.letters(bs, Put(5, out))}
    case False{} True{} St{tab, n, names, out}:
      St{tab, n, names, Put.letters(bs, Put(5, out))}
    case False{} False{} St{tab, +n, names, out}:
      St{tab, U32.add(n, 1), T.Tab.put(U32, names, k, n), Put.all(bs, Put(L, Put(Byte.name, out)))}

# the name k in full, whose bytes, the last one first, are bs: it gets a number when it has from 1 to 255 bytes
def Name.out(+k: U32, +bs: Bytes(), s: St) -> St:
  +L = U32.from_nat(List.length(&2, Word(8n), bs))
  Name.out.if(U32.is_zero(L), U32.is_gt(L, 255), k, L, bs, s)

def Name.of(m: Maybe<&2, U32>, +k: U32, +ns: X.Names, s: St) -> St:
  match m s:
    case Some{+i} St{tab, n, names, out}:
      St{tab, n, names, Put.ref(i, out)}
    case None{} s:
      Name.out(k, List.reverse(&2, Word(8n), X.Names.text(ns, k)), s)

# the name k: its number, or itself
def Name.put(+k: U32, +ns: X.Names, +s: St) -> St:
  Name.of(T.Tab.get(U32, St.names(s), k), k, ns, s)

# Terms
# -----

def Key.hash(ks: List<&2, U32>, +h: U32) -> U32:
  match ks:
    case Nil{}:
      U32.xor(h, U32.shrn(h, 15n))
    case Con{+k, r}:
      Key.hash(r, U32.mul(U32.xor(h, k), 16777619))

def Key.same.if(hit: Bool, rest: Unit -> Bool) -> Bool:
  match hit:
    case True{}:
      rest(Unit{})
    case False{}:
      False{}

def Key.same(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, r} Con{y, s}:
      Key.same.if(U32.is_eq(x, y), u => Key.same(r, s))
    case _ _:
      False{}

def Entries.find.if(hit: Bool, i: U32, rest: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      Some{i}
    case False{}:
      rest(Unit{})

def Entries.find(es: List<&2, Entry>, +k: List<&2, U32>) -> Maybe<&2, U32>:
  match es:
    case Nil{}:
      None{}
    case Con{Entry{j, i}, r}:
      Entries.find.if(Key.same(j, k), i, u => Entries.find(r, k))

# what the walk gives: the state, and the number of the term
type Got is Data:
  Got{s: St, id: U32}

def Got.state(g: Got) -> St:
  match g:
    case Got{s, _}:
      s

def Got.id(g: Got) -> U32:
  match g:
    case Got{_, id}:
      id

# the end of a term whose key is k and whose tag is tag. before: the bytes before its parts. A term met before goes out as its
# number, in place of what its parts wrote
def Got.end.at(m: Maybe<&2, U32>, +k: List<&2, U32>, +h: U32, es: List<&2, Entry>, +tag: U32, before: Bytes(), s: St) -> Got:
  match m s:
    case Some{+i} St{tab, n, names, _}:
      Got{St{tab, n, names, Put.ref(i, before)}, i}
    case None{} St{tab, +n, names, out}:
      Got{St{T.Tab.put(List<&2, Entry>, tab, h, Con{Entry{k, n}, es}), U32.add(n, 1), names, Put(tag, out)}, n}

def Got.end.of(+es: List<&2, Entry>, +k: List<&2, U32>, +h: U32, +tag: U32, before: Bytes(), s: St) -> Got:
  Got.end.at(Entries.find(es, k), k, h, es, tag, before, s)

# a bucket of the table goes by the low 22 bits of the hash of the key
def Got.end(+k: List<&2, U32>, +tag: U32, before: Bytes(), +s: St) -> Got:
  +h = U32.and(Key.hash(k, 2166136261), 4194303)
  Got.end.of(Maybe.default(&2, List<&2, Entry>, T.Tab.get(List<&2, Entry>, St.tab(s), h), Nil{}), k, h, tag, before, s)

# what Efq and Rfl stand for in a key: they have no number
def Leaf.efq() -> U32: 4294967294
def Leaf.rfl() -> U32: 4294967295

def Quan.num(q: T.Quan) -> U32:
  match q:
    case T.Q0{}:
      0
    case T.Q1{}:
      1
    case T.Q2{}:
      2

# n succ tokens
def Put.succs(n: Nat, s: St) -> St:
  match n:
    case 0n:
      s
    case 1n+p:
      Put.succs(p, St.put(4, s))

# the names ks of an Enu, the last one first, each with the token after it
def Enu.put(ks: List<&2, U32>, +ns: X.Names, s: St) -> St:
  match ks:
    case Nil{}:
      s
    case Con{+k, r}:
      St.put(8, Name.put(k, ns, Enu.put(r, ns, s)))

def Enu.key(+ks: List<&2, U32>) -> List<&2, U32>:
  Con{26, Con{U32.from_nat(List.length(&2, U32, ks)), ks}}

# the place of the variable that has at binders around it, where d are around its use (Kr.Index.book)
def Index.of(at: Maybe<&2, U32>, d: U32) -> U32:
  match at:
    case Some{at}:
      U32.sub(U32.sub(d, 1), at)
    case None{}:
      0

# the term t of the kernel, as Kr.Ker.book(t, ns, e, d) gives it, after the bytes of s, whose out is o
def Got.ker(t: Kr.Ker, +ns: X.Names, +e: T.Tab<U32>, +d: U32, o: Bytes(), +s: St) -> Got:
  match t:
    case Kr.Ker.use{_, x}:
      Got.ker(x, ns, e, d, o, s)
    case Kr.Ker.var{l}:
      +i = Index.of(T.Tab.get(U32, e, l), d)
      Got.end([14, i], 14, o, Put.succs(U32.to_nat(i), St.put(3, s)))
    case Kr.Ker.ref{+k}:
      Got.end([15, k], 15, o, Name.put(k, ns, s))
    case Kr.Ker.ann{x, X}:
      +g = Got.ker(x, ns, e, d, St.out(s), s)
      +s1 = Got.state(g)
      +h = Got.ker(X, ns, e, d, St.out(s1), s1)
      Got.end([16, Got.id(g), Got.id(h)], 16, o, Got.state(h))
    case Kr.Ker.let{+q, l, v, f}:
      +s2 = St.put(Quan.num(q), s)
      +g = Got.ker(v, ns, e, d, St.out(s2), s2)
      +s3 = Got.state(g)
      +h = Got.ker(f, ns, T.Tab.put(U32, e, l, d), U32.add(d, 1), St.out(s3), s3)
      Got.end([17, Quan.num(q), Got.id(g), Got.id(h)], 17, o, Got.state(h))
    case Kr.Ker.typ{q}:
      +g = Got.ker(q, ns, e, d, St.out(s), s)
      Got.end([18, Got.id(g)], 18, o, Got.state(g))
    case Kr.Ker.min{a, b}:
      +g = Got.ker(a, ns, e, d, St.out(s), s)
      +s4 = Got.state(g)
      +h = Got.ker(b, ns, e, d, St.out(s4), s4)
      Got.end([19, Got.id(g), Got.id(h)], 19, o, Got.state(h))
    case Kr.Ker.all{+q, l, A, B}:
      +s5 = St.put(Quan.num(q), s)
      +g = Got.ker(A, ns, e, d, St.out(s5), s5)
      +s6 = Got.state(g)
      +h = Got.ker(B, ns, T.Tab.put(U32, e, l, d), U32.add(d, 1), St.out(s6), s6)
      Got.end([20, Quan.num(q), Got.id(g), Got.id(h)], 20, o, Got.state(h))
    case Kr.Ker.lam{+q, l, f}:
      +s7 = St.put(Quan.num(q), s)
      +g = Got.ker(f, ns, T.Tab.put(U32, e, l, d), U32.add(d, 1), St.out(s7), s7)
      Got.end([21, Quan.num(q), Got.id(g)], 21, o, Got.state(g))
    case Kr.Ker.app{+q, f, x}:
      +s8 = St.put(Quan.num(q), s)
      +g = Got.ker(f, ns, e, d, St.out(s8), s8)
      +s9 = Got.state(g)
      +h = Got.ker(x, ns, e, d, St.out(s9), s9)
      Got.end([22, Quan.num(q), Got.id(g), Got.id(h)], 22, o, Got.state(h))
    case Kr.Ker.sig{+q, l, A, B}:
      +s10 = St.put(Quan.num(q), s)
      +g = Got.ker(A, ns, e, d, St.out(s10), s10)
      +s11 = Got.state(g)
      +h = Got.ker(B, ns, T.Tab.put(U32, e, l, d), U32.add(d, 1), St.out(s11), s11)
      Got.end([23, Quan.num(q), Got.id(g), Got.id(h)], 23, o, Got.state(h))
    case Kr.Ker.tup{+q, a, b}:
      +s12 = St.put(Quan.num(q), s)
      +g = Got.ker(a, ns, e, d, St.out(s12), s12)
      +s13 = Got.state(g)
      +h = Got.ker(b, ns, e, d, St.out(s13), s13)
      Got.end([24, Quan.num(q), Got.id(g), Got.id(h)], 24, o, Got.state(h))
    case Kr.Ker.prj{h}:
      +g = Got.ker(h, ns, e, d, St.out(s), s)
      Got.end([25, Got.id(g)], 25, o, Got.state(g))
    case Kr.Ker.enu{+ks}:
      Got.end(Enu.key(ks), 26, o, Enu.put(ks, ns, St.put(7, s)))
    case Kr.Ker.lab{+k}:
      Got.end([27, k], 27, o, Name.put(k, ns, s))
    case Kr.Ker.mat{+k, h, m}:
      +s14 = Name.put(k, ns, s)
      +g = Got.ker(h, ns, e, d, St.out(s14), s14)
      +s15 = Got.state(g)
      +r = Got.ker(m, ns, e, d, St.out(s15), s15)
      Got.end([28, k, Got.id(g), Got.id(r)], 28, o, Got.state(r))
    case Kr.Ker.efq{}:
      Got{St.put(29, s), Leaf.efq}
    case Kr.Ker.eql{a, b, X}:
      +g = Got.ker(a, ns, e, d, St.out(s), s)
      +s16 = Got.state(g)
      +h = Got.ker(b, ns, e, d, St.out(s16), s16)
      +s17 = Got.state(h)
      +r = Got.ker(X, ns, e, d, St.out(s17), s17)
      Got.end([30, Got.id(g), Got.id(h), Got.id(r)], 30, o, Got.state(r))
    case Kr.Ker.rfl{}:
      Got{St.put(31, s), Leaf.rfl}
    case Kr.Ker.rwt{a, +l, P, f}:
      +g = Got.ker(a, ns, e, d, St.out(s), s)
      +s18 = Got.state(g)
      +h = Got.ker(P, ns, T.Tab.put(U32, T.Tab.put(U32, e, l, d), U32.add(l, 1), U32.add(d, 1)), U32.add(d, 2), St.out(s18), s18)
      +s19 = Got.state(h)
      +r = Got.ker(f, ns, e, d, St.out(s19), s19)
      Got.end([32, Got.id(g), Got.id(h), Got.id(r)], 32, o, Got.state(r))

# The book
# --------

def Def.flag(o: Bool) -> U32:
  match o:
    case True{}:
      10
    case False{}:
      9

# the defs ds, the last one first: each its name, its type, its body, its flag, and the tokens that put it into the list
def Defs.put(ds: List<&2, Kr.Def>, +ns: X.Names, s: St) -> St:
  match ds:
    case Nil{}:
      s
    case Con{Kr.Def{+k, A, v, o}, more}:
      +s0 = Name.put(k, ns, s)
      +g = Got.ker(A, ns, T.Tip{}, 0, St.out(s0), s0)
      +s1 = Got.state(g)
      +h = Got.ker(v, ns, T.Tip{}, 0, St.out(s1), s1)
      Defs.put(more, ns, St.put(12, St.put(13, St.put(Def.flag(o), Got.state(h)))))

# the compact bytes of the book of ds, whose last def is first
def Compact.book(+ds: List<&2, Kr.Def>, +ns: X.Names) -> Bytes():
  List.reverse(&2, Word(8n), St.out(Defs.put(ds, ns, St.first)))
