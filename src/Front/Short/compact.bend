import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Emit/kernel.bend as Kr
import ../../Shared/tree.bend as Tr

# Compact
# =======
#
# The compact bytes of the book of the kernel's defs (../../Solver/Program/compact.bend reads them): the bytes of Write.book
# with one byte for a token whose argument is 0, where a name or a term that comes again is a part where it first comes,
# and the number of that part where it comes after. They are what Compact.pack (../../Solver/Compact.lean) gives.
#
# A term is first numbered by what it is, so two terms that are the same have one number. Then two walks go over the defs,
# the last one first, and in each def over its name, its type and its body, a term before its parts. The first one finds the
# names and the terms that come again where the walk meets them; the second one writes.

# Terms
# -----

# a term of the kernel's book, by the numbers of its parts. A name is its number among the names of the front end
type An is Data:
  An.var{i: U32}
  An.ref{k: U32}
  An.lab{k: U32}
  # Efq and Rfl
  An.leaf{tag: U32}
  # Typ and Prj
  An.one{tag: U32, x: Node}
  # Ann and Min
  An.two{tag: U32, a: Node, b: Node}
  # Eql and Rwt
  An.three{tag: U32, a: Node, b: Node, c: Node}
  An.lam{q: U32, f: Node}
  # Let, All, App, Sig and Tup, with their quantity
  An.quan{tag: U32, q: U32, a: Node, b: Node}
  An.mat{k: U32, h: Node, m: Node}
  An.enu{ks: List<&2, U32>}

# id: the number of the term; size: how many bytes it has without parts
type Node is Data:
  Node{id: U32, size: U32, a: An}

def Node.id(x: Node) -> U32:
  match x:
    case Node{id, _, _}:
      id

def Node.size(x: Node) -> U32:
  match x:
    case Node{_, size, _}:
      size

# a key of the table of terms, and its number
type Entry is Data:
  Entry{key: List<&2, U32>, id: U32}

# tab: the keys by their hashes; n: how many terms there are; lens: the size of each name; cand, shared: the terms that the
# first walk met (and that came again); ncand, nshared: the same for names; parts, nparts: the number of the part of a term
# and of a name, once it is written; begun, ended: the parts begun and ended in this walk; out: the bytes, the last one first
type St is Data:
  St{tab: Tr.Tree<Maybe<&2, List<&2, Entry>>>, n: U32, lens: Tr.Tree<Maybe<&2, U32>>, cand: Tr.Tree<Maybe<&2, Bool>>, shared: Tr.Tree<Maybe<&2, Bool>>, ncand: Tr.Tree<Maybe<&2, Bool>>,
    nshared: Tr.Tree<Maybe<&2, Bool>>, parts: Tr.Tree<Maybe<&2, U32>>, nparts: Tr.Tree<Maybe<&2, U32>>, begun: U32, ended: U32, out: List<&2, Word(8n)>}

def St.first() -> St:
  St{Tr.Tree.none{}, 0, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, 0, 0, Nil{}}

# the most parts that begin in one walk
def Room() -> U32:
  8388608

def Min.term() -> U32:
  7

def Min.name() -> U32:
  3

# Numbers of terms
# ----------------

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

# what a walk gives: the state and the term
type Got is Data:
  Got{s: St, x: Node}

def Entries.find(es: List<&2, Entry>, +k: List<&2, U32>) -> Maybe<&2, U32>:
  match es:
    case Nil{}:
      None{}
    case Con{Entry{j, i}, r}:
      Entries.find.if(Key.same(j, k), i, u => Entries.find(r, k))

def Got.at(m: Maybe<&2, U32>, +k: List<&2, U32>, +h: U32, es: List<&2, Entry>, +z: U32, +a: An, s: St) -> Got:
  match m s:
    case Some{i} s:
      Got{s, Node{i, z, a}}
    case None{} St{tab, +n, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out}:
      Got{St{Tr.Tree.add(~List<&2, Entry>, tab, h, Con{Entry{k, n}, es}), U32.add(n, 1), lens, cand, shared, ncand, nshared, parts,
        nparts, begun, ended, out}, Node{n, z, a}}

# the term a, of z bytes, whose key is k, with its number
def St.tab(s: St) -> Tr.Tree<Maybe<&2, List<&2, Entry>>>:
  match s:
    case St{tab, _, _, _, _, _, _, _, _, _, _, _}:
      tab

def Got.of.at(+es: List<&2, Entry>, +k: List<&2, U32>, +h: U32, +z: U32, +a: An, s: St) -> Got:
  Got.at(Entries.find(es, k), k, h, es, z, a, s)

# a bucket of the table of terms, by the low 22 bits of the hash of the key k
def Got.of(+k: List<&2, U32>, +z: U32, +a: An, +s: St) -> Got:
  +h = U32.and(Key.hash(k, 2166136261), 4194303)
  Got.of.at(Maybe.default(&2, List<&2, Entry>, Tr.Tree.get(~List<&2, Entry>, St.tab(s), h), Nil{}), k, h, z, a, s)

# s, which knows how many bytes the name k has
def St.lens.at(m: Maybe<&2, U32>, +k: U32, +ns: X.Names, s: St) -> St:
  match m s:
    case Some{_} s:
      s
    case None{} St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out}:
      St{tab, n, Tr.Tree.add(~U32, lens, k, U32.from_nat(List.length(&2, Word(8n), X.Names.text(ns, k)))), cand, shared, ncand, nshared,
        parts, nparts, begun, ended, out}

def St.lens_of(s: St) -> Tr.Tree<Maybe<&2, U32>>:
  match s:
    case St{_, _, lens, _, _, _, _, _, _, _, _, _}:
      lens

def St.lens(+k: U32, +ns: X.Names, +s: St) -> St:
  St.lens.at(Tr.Tree.get(~U32, St.lens_of(s), k), k, ns, s)

# how many bytes the name k has, once s knows it
def St.len(+k: U32, s: St) -> U32:
  Maybe.default(&2, U32, Tr.Tree.get(~U32, St.lens_of(s), k), 0)

# the compact bytes of the name k, from its size z
def Name.size(+z: U32) -> U32:
  U32.add(1, U32.add(z, z))

def Quan.num(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      0
    case Bk.Quan.Q1{}:
      1
    case Bk.Quan.Q2{}:
      2

def Got.state(g: Got) -> St:
  match g:
    case Got{s, _}:
      s

def Got.node(g: Got) -> Node:
  match g:
    case Got{_, x}:
      x

# the term of the one part x
def Got.one(+tag: U32, g: Got) -> Got:
  match g:
    case Got{s, +x}:
      Got.of([tag, Node.id(x)], U32.add(Node.size(x), 1), An.one{tag, x}, s)

def Got.two(+tag: U32, +a: Node, g: Got) -> Got:
  match g:
    case Got{s, +b}:
      Got.of([tag, Node.id(a), Node.id(b)], U32.add(U32.add(Node.size(a), Node.size(b)), 1), An.two{tag, a, b}, s)

def Got.three(+tag: U32, +a: Node, +b: Node, g: Got) -> Got:
  match g:
    case Got{s, +c}:
      Got.of([tag, Node.id(a), Node.id(b), Node.id(c)], U32.add(U32.add(U32.add(Node.size(a), Node.size(b)), Node.size(c)), 1),
        An.three{tag, a, b, c}, s)

def Got.lam(+q: U32, g: Got) -> Got:
  match g:
    case Got{s, +f}:
      Got.of([21, q, Node.id(f)], U32.add(Node.size(f), 2), An.lam{q, f}, s)

def Got.quan(+tag: U32, +q: U32, +a: Node, g: Got) -> Got:
  match g:
    case Got{s, +b}:
      Got.of([tag, q, Node.id(a), Node.id(b)], U32.add(U32.add(Node.size(a), Node.size(b)), 2), An.quan{tag, q, a, b}, s)

def Got.mat(+k: U32, +z: U32, +h: Node, g: Got) -> Got:
  match g:
    case Got{s, +m}:
      Got.of([28, k, Node.id(h), Node.id(m)], U32.add(U32.add(U32.add(Node.size(h), Node.size(m)), Name.size(z)), 1),
        An.mat{k, h, m}, s)

# the bytes of the names ks of an Enu, each with the token after it, once s knows their sizes
def Enu.size(ks: List<&2, U32>, +s: St) -> U32:
  match ks:
    case Nil{}:
      2
    case Con{+k, r}:
      U32.add(Enu.size(r, s), U32.add(Name.size(St.len(k, s)), 1))

def St.lens.all(ks: List<&2, U32>, +ns: X.Names, s: St) -> St:
  match ks:
    case Nil{}:
      s
    case Con{+k, r}:
      St.lens.all(r, ns, St.lens(k, ns, s))

def Enu.key(+ks: List<&2, U32>) -> List<&2, U32>:
  Con{26, Con{U32.from_nat(List.length(&2, U32, ks)), ks}}

def Index.of(at: Maybe<&2, U32>, d: U32) -> U32:
  match at:
    case Some{at}:
      U32.sub(U32.sub(d, 1), at)
    case None{}:
      0

# The walks
# ---------

# what a walk does next
type Item is Data:
  Item.term{x: Node}
  Item.name{k: U32}
  # the first walk: the term id has been met
  Item.cand{id: U32}
  # the second walk: the byte b; the end of the part of the term id
  Item.byte{b: U32}
  Item.end{id: U32}

# the term t of the kernel, numbered: e, d as in Kr.Ker.book
def Got.ker(t: Kr.Ker, +ns: X.Names, +e: Tr.Tree<Maybe<&2, U32>>, +d: U32, +s: St) -> Got:
  match t:
    case Kr.Ker.use{_, x}:
      Got.ker(x, ns, e, d, s)
    case Kr.Ker.var{l}:
      +i = Index.of(Tr.Tree.get(~U32, e, l), d)
      Got.of([14, i], U32.add(i, 2), An.var{i}, s)
    case Kr.Ker.ref{+k}:
      +s = St.lens(k, ns, s)
      Got.of([15, k], U32.add(Name.size(St.len(k, s)), 1), An.ref{k}, s)
    case Kr.Ker.ann{x, X}:
      +g = Got.ker(x, ns, e, d, s)
      Got.two(16, Got.node(g), Got.ker(X, ns, e, d, Got.state(g)))
    case Kr.Ker.let{q, l, v, f}:
      +g = Got.ker(v, ns, e, d, s)
      Got.quan(17, Quan.num(q), Got.node(g), Got.ker(f, ns, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), Got.state(g)))
    case Kr.Ker.typ{q}:
      Got.one(18, Got.ker(q, ns, e, d, s))
    case Kr.Ker.min{a, b}:
      +g = Got.ker(a, ns, e, d, s)
      Got.two(19, Got.node(g), Got.ker(b, ns, e, d, Got.state(g)))
    case Kr.Ker.all{q, l, A, B}:
      +g = Got.ker(A, ns, e, d, s)
      Got.quan(20, Quan.num(q), Got.node(g), Got.ker(B, ns, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), Got.state(g)))
    case Kr.Ker.lam{q, l, f}:
      Got.lam(Quan.num(q), Got.ker(f, ns, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), s))
    case Kr.Ker.app{q, f, x}:
      +g = Got.ker(f, ns, e, d, s)
      Got.quan(22, Quan.num(q), Got.node(g), Got.ker(x, ns, e, d, Got.state(g)))
    case Kr.Ker.sig{q, l, A, B}:
      +g = Got.ker(A, ns, e, d, s)
      Got.quan(23, Quan.num(q), Got.node(g), Got.ker(B, ns, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), Got.state(g)))
    case Kr.Ker.tup{q, a, b}:
      +g = Got.ker(a, ns, e, d, s)
      Got.quan(24, Quan.num(q), Got.node(g), Got.ker(b, ns, e, d, Got.state(g)))
    case Kr.Ker.prj{h}:
      Got.one(25, Got.ker(h, ns, e, d, s))
    case Kr.Ker.enu{+ks}:
      +s = St.lens.all(ks, ns, s)
      Got.of(Enu.key(ks), Enu.size(ks, s), An.enu{ks}, s)
    case Kr.Ker.lab{+k}:
      +s = St.lens(k, ns, s)
      Got.of([27, k], U32.add(Name.size(St.len(k, s)), 1), An.lab{k}, s)
    case Kr.Ker.mat{+k, h, m}:
      +s = St.lens(k, ns, s)
      +g = Got.ker(h, ns, e, d, s)
      Got.mat(k, St.len(k, s), Got.node(g), Got.ker(m, ns, e, d, Got.state(g)))
    case Kr.Ker.efq{}:
      Got.of([29], 1, An.leaf{29}, s)
    case Kr.Ker.eql{a, b, X}:
      +g = Got.ker(a, ns, e, d, s)
      +h = Got.ker(b, ns, e, d, Got.state(g))
      Got.three(30, Got.node(g), Got.node(h), Got.ker(X, ns, e, d, Got.state(h)))
    case Kr.Ker.rfl{}:
      Got.of([31], 1, An.leaf{31}, s)
    case Kr.Ker.rwt{a, +l, P, f}:
      +g = Got.ker(a, ns, e, d, s)
      +h = Got.ker(P, ns, Tr.Tree.add(~U32, Tr.Tree.add(~U32, e, l, d), U32.add(l, 1), U32.add(d, 1)), U32.add(d, 2), Got.state(g))
      Got.three(32, Got.node(g), Got.node(h), Got.ker(f, ns, e, d, Got.state(h)))

# the names ks, the last one first, before after
def Items.names(ks: List<&2, U32>, after: List<&2, Item>) -> List<&2, Item>:
  match ks:
    case Nil{}:
      after
    case Con{k, r}:
      Items.names(r, Con{Item.name{k}, after})

# the parts of a term in the first walk, before the items rest
def Items.kids(a: An, rest: List<&2, Item>) -> List<&2, Item>:
  match a:
    case An.ref{k}:
      Con{Item.name{k}, rest}
    case An.lab{k}:
      Con{Item.name{k}, rest}
    case An.one{_, x}:
      Con{Item.term{x}, rest}
    case An.two{_, a, b}:
      Con{Item.term{a}, Con{Item.term{b}, rest}}
    case An.three{_, a, b, c}:
      Con{Item.term{a}, Con{Item.term{b}, Con{Item.term{c}, rest}}}
    case An.lam{_, f}:
      Con{Item.term{f}, rest}
    case An.quan{_, _, a, b}:
      Con{Item.term{a}, Con{Item.term{b}, rest}}
    case An.mat{k, h, m}:
      Con{Item.name{k}, Con{Item.term{h}, Con{Item.term{m}, rest}}}
    case An.enu{ks}:
      Items.names(ks, rest)
    case _:
      rest

def Has(m: Maybe<&2, Bool>) -> Bool:
  Maybe.is_some(&2, Bool, m)

# The first walk
# what a step of a walk leaves: the items to do, and the state
type Next is Data:
  Next{xs: List<&2, Item>, s: St}

# The first walk
def Walk1.name.if(big: Bool, met: Bool, room: Bool, +k: U32, s: St) -> St:
  match big met room s:
    case True{} True{} _ St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out}:
      St{tab, n, lens, cand, shared, ncand, Tr.Tree.add(~Bool, nshared, k, True{}), parts, nparts, begun, ended, out}
    case True{} False{} True{} St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out}:
      St{tab, n, lens, cand, shared, Tr.Tree.add(~Bool, ncand, k, True{}), nshared, parts, nparts, U32.add(begun, 1), ended, out}
    case _ _ _ s:
      s

def Walk1.name.at(+z: U32, +k: U32, s: St) -> St:
  match s:
    case St{tab, n, lens, cand, shared, +ncand, nshared, parts, nparts, +begun, ended, out}:
      Walk1.name.if(U32.is_ge(z, Min.name), Has(Tr.Tree.get(~Bool, ncand, k)), U32.is_lt(begun, Room), k,
        St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out})

def Walk1.name(+k: U32, +ns: X.Names, +s: St) -> St:
  +s = St.lens(k, ns, s)
  Walk1.name.at(St.len(k, s), k, s)

# big: the term has enough bytes; met: an equal one was met; room: a part can begin
def Walk1.term.if(big: Bool, met: Bool, room: Bool, +id: U32, a: An, r: List<&2, Item>, s: St) -> Next:
  match big met room s:
    case True{} True{} _ St{tab, c, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out}:
      Next{r, St{tab, c, lens, cand, Tr.Tree.add(~Bool, shared, id, True{}), ncand, nshared, parts, nparts, begun, ended, out}}
    case True{} False{} True{} St{tab, c, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out}:
      Next{Items.kids(a, Con{Item.cand{id}, r}), St{tab, c, lens, cand, shared, ncand, nshared, parts, nparts, U32.add(begun, 1), ended, out}}
    case _ _ _ s:
      Next{Items.kids(a, r), s}

def Walk1.term(x: Node, r: List<&2, Item>, s: St) -> Next:
  match x s:
    case Node{+id, +size, a} St{tab, c, lens, +cand, shared, ncand, nshared, parts, nparts, +begun, ended, out}:
      Walk1.term.if(Bool.not(U32.is_lt(size, Min.term)), Has(Tr.Tree.get(~Bool, cand, id)), U32.is_lt(begun, Room), id, a, r,
        St{tab, c, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out})

def Walk1.cand(+id: U32, s: St) -> St:
  match s:
    case St{tab, c, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out}:
      St{tab, c, lens, Tr.Tree.add(~Bool, cand, id, True{}), shared, ncand, nshared, parts, nparts, begun, ended, out}

def Walk1.step(i: Item, r: List<&2, Item>, +ns: X.Names, s: St) -> Next:
  match i:
    case Item.name{+k}:
      Next{r, Walk1.name(k, ns, s)}
    case Item.cand{+id}:
      Next{r, Walk1.cand(id, s)}
    case Item.term{x}:
      Walk1.term(x, r, s)
    case _:
      Next{r, s}

# the items, one after the other
def Walk1.go(n: Nat, x: Next, +ns: X.Names) -> St:
  match n x:
    case 1n+p Next{Con{i, r}, s}:
      Walk1.go(p, Walk1.step(i, r, ns, s), ns)
    case _ Next{_, s}:
      s

# The second walk
def St.emit(+b: U32, s: St) -> St:
  match s:
    case St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out}:
      St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, Con{Sd.Byte.from_u32(b), out}}

# the copy of the part i
def St.ref(+i: U32, s: St) -> St:
  St.emit(U32.and(i, 255), St.emit(U32.and(U32.shrn(i, 8n), 255), St.emit(U32.shrn(i, 16n), St.emit(255, s))))

def St.letters(bs: List<&2, Word(8n)>, s: St) -> St:
  match bs:
    case Nil{}:
      s
    case Con{b, r}:
      St.letters(r, St.emit(Sd.Byte.to_u32(b), St.emit(6, s)))

# the bytes of the name k: its word token, then its letters, the last one first
def St.word(+k: U32, +ns: X.Names, s: St) -> St:
  St.letters(List.reverse(&2, Word(8n), X.Names.text(ns, k)), St.emit(5, s))

# the part of the name k ends: it gets the next number
def St.named(+k: U32, s: St) -> St:
  match s:
    case St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, +begun, +ended, out}:
      St{tab, n, lens, cand, shared, ncand, nshared, parts, Tr.Tree.add(~U32, nparts, k, ended), U32.add(begun, 1), U32.add(ended, 1), out}

def Walk2.name.if(shared: Bool, part: Maybe<&2, U32>, room: Bool, +k: U32, +ns: X.Names, s: St) -> St:
  match shared part room:
    case True{} Some{+i} _:
      St.ref(i, s)
    case True{} None{} True{}:
      St.named(k, St.emit(254, St.word(k, ns, St.emit(253, s))))
    case _ _ _:
      St.word(k, ns, s)

def Walk2.name(+k: U32, +ns: X.Names, s: St) -> St:
  match s:
    case St{tab, n, lens, cand, shared, ncand, +nshared, parts, +nparts, +begun, ended, out}:
      Walk2.name.if(Has(Tr.Tree.get(~Bool, nshared, k)), Tr.Tree.get(~U32, nparts, k), U32.is_lt(begun, Room), k, ns,
        St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out})

# n succ tokens, before rest
def Items.succs(n: Nat, rest: List<&2, Item>) -> List<&2, Item>:
  match n:
    case 0n:
      rest
    case 1n+p:
      Items.succs(p, Con{Item.byte{4}, rest})

# the names ks of an Enu, the last one first, each with the token after it
def Items.enu(ks: List<&2, U32>, rest: List<&2, Item>) -> List<&2, Item>:
  match ks:
    case Nil{}:
      rest
    case Con{k, r}:
      Items.enu(r, Con{Item.name{k}, Con{Item.byte{8}, rest}})

# the bytes of the term a in the second walk, before rest: its parts, then its tag
def Items.bytes(a: An, rest: List<&2, Item>) -> List<&2, Item>:
  match a:
    case An.var{i}:
      Con{Item.byte{3}, Items.succs(U32.to_nat(i), Con{Item.byte{14}, rest})}
    case An.ref{k}:
      Con{Item.name{k}, Con{Item.byte{15}, rest}}
    case An.lab{k}:
      Con{Item.name{k}, Con{Item.byte{27}, rest}}
    case An.leaf{tag}:
      Con{Item.byte{tag}, rest}
    case An.one{tag, x}:
      Con{Item.term{x}, Con{Item.byte{tag}, rest}}
    case An.two{tag, a, b}:
      Con{Item.term{a}, Con{Item.term{b}, Con{Item.byte{tag}, rest}}}
    case An.three{tag, a, b, c}:
      Con{Item.term{a}, Con{Item.term{b}, Con{Item.term{c}, Con{Item.byte{tag}, rest}}}}
    case An.lam{q, f}:
      Con{Item.byte{q}, Con{Item.term{f}, Con{Item.byte{21}, rest}}}
    case An.quan{tag, q, a, b}:
      Con{Item.byte{q}, Con{Item.term{a}, Con{Item.term{b}, Con{Item.byte{tag}, rest}}}}
    case An.mat{k, h, m}:
      Con{Item.name{k}, Con{Item.term{h}, Con{Item.term{m}, Con{Item.byte{28}, rest}}}}
    case An.enu{ks}:
      Con{Item.byte{7}, Items.enu(ks, Con{Item.byte{26}, rest})}

def St.begin(s: St) -> St:
  match s:
    case St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, +begun, ended, out}:
      St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, U32.add(begun, 1), ended, out}

# the part of the term id ends: it gets the next number

# big: the term has enough bytes; part: the part of an equal one; shared: the first walk met it again; room: a part can begin
def Walk2.term.if(big: Bool, part: Maybe<&2, U32>, shared: Bool, room: Bool, +id: U32, a: An, r: List<&2, Item>, s: St) -> Next:
  match big part shared room:
    case True{} Some{+i} _ _:
      Next{r, St.ref(i, s)}
    case _ _ True{} True{}:
      Next{Items.bytes(a, Con{Item.end{id}, r}), St.begin(St.emit(253, s))}
    case _ _ _ _:
      Next{Items.bytes(a, r), s}

def St.ended.at(+id: U32, s: St) -> St:
  match s:
    case St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, begun, +ended, out}:
      St{tab, n, lens, cand, shared, ncand, nshared, Tr.Tree.add(~U32, parts, id, ended), nparts, begun, U32.add(ended, 1), out}

def St.ended(+id: U32, s: St) -> St:
  St.ended.at(id, St.emit(254, s))

def Walk2.term(x: Node, r: List<&2, Item>, s: St) -> Next:
  match x s:
    case Node{+id, +size, a} St{tab, c, lens, cand, +shared, ncand, nshared, +parts, nparts, +begun, ended, out}:
      Walk2.term.if(Bool.not(U32.is_lt(size, Min.term)), Tr.Tree.get(~U32, parts, id), Has(Tr.Tree.get(~Bool, shared, id)),
        U32.is_lt(begun, Room), id, a, r, St{tab, c, lens, cand, shared, ncand, nshared, parts, nparts, begun, ended, out})

def Walk2.step(i: Item, r: List<&2, Item>, +ns: X.Names, s: St) -> Next:
  match i:
    case Item.name{+k}:
      Next{r, Walk2.name(k, ns, s)}
    case Item.byte{+b}:
      Next{r, St.emit(b, s)}
    case Item.end{+id}:
      Next{r, St.ended(id, s)}
    case Item.term{x}:
      Walk2.term(x, r, s)
    case _:
      Next{r, s}

def Walk2.go(n: Nat, x: Next, +ns: X.Names) -> St:
  match n x:
    case 1n+p Next{Con{i, r}, s}:
      Walk2.go(p, Walk2.step(i, r, ns, s), ns)
    case _ Next{_, s}:
      s

# The book
# --------

# the items of the def k, of the type A and the body v; more: the items after them
def Def.items(+k: U32, +A: Node, +v: Node, more: List<&2, Item>) -> List<&2, Item>:
  Con{Item.name{k}, Con{Item.term{A}, Con{Item.term{v}, more}}}

def Def.flag(o: Bool) -> U32:
  match o:
    case True{}:
      10
    case False{}:
      9

def Def.walk(second: Bool, +k: U32, +A: Node, +v: Node, +o: Bool, +ns: X.Names, s: St) -> St:
  match second:
    case True{}:
      Walk2.go(1000000000n, Next{Def.items(k, A, v, [Item.byte{Def.flag(o)}, Item.byte{13}, Item.byte{12}]), s}, ns)
    case False{}:
      Walk1.go(1000000000n, Next{Def.items(k, A, v, Nil{}), s}, ns)

# a walk over the defs ds, the last one first: second, or else first
def Defs.walk(ds: List<&2, Kr.Def>, +second: Bool, +ns: X.Names, s: St) -> St:
  match ds:
    case Nil{}:
      s
    case Con{Kr.Def{+k, A, v, +o}, more}:
      +g = Got.ker(A, ns, Tr.Tree.none{}, 0, s)
      +h = Got.ker(v, ns, Tr.Tree.none{}, 0, Got.state(g))
      Defs.walk(more, second, ns, Def.walk(second, k, Got.node(g), Got.node(h), o, ns, Got.state(h)))

# the state for the second walk, with what the first one found
def St.again(s: St) -> St:
  match s:
    case St{tab, n, lens, cand, shared, ncand, nshared, parts, nparts, _, _, _}:
      St{tab, n, lens, Tr.Tree.none{}, shared, Tr.Tree.none{}, nshared, parts, nparts, 0, 0, [Sd.Byte.from_u32(11)]}

def St.bytes(s: St) -> List<&2, Word(8n)>:
  match s:
    case St{_, _, _, _, _, _, _, _, _, _, _, out}:
      List.reverse(&2, Word(8n), out)

# the compact bytes of the book of ds, whose last def is first
def Compact.book(+ds: List<&2, Kr.Def>, +ns: X.Names) -> List<&2, Word(8n)>:
  St.bytes(Defs.walk(ds, True{}, ns, St.again(Defs.walk(ds, False{}, ns, St.first))))
