# The engine: the hashes in a program
# ====================================
#
# The linker finds a home by its name and by the hash of this name. The table of an object can
# have any number in the place of the hash. In a program, each node that has a home has the
# right hash, whatever the turns were (turns). So one finds nothing by a wrong one (wrong).

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ./turns.bend as Tn
import ../../../Shared/proofs/split.bend as By

def Name() -> Data:
  List<&2, Word(8n)>

def Tree() -> Data:
  Nm.Trie<Lk.Member>

def Members() -> Data:
  Lk.Homes<Lk.Member>

def Node(v: Maybe<&2, Lk.Member>, -i: U32, -j: Name()) -> Data:
  match v:
    case Some{_}:
      {i == Nm.Name.hash(j) : U32}
    case None{}:
      Unit

# each node of t that has a member has the hash of its name
def Right(t: Tree()) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{i, j, v, lo, hi}:
      K.P2(Node(v, i, j), K.P2(Right(lo), Right(hi)))

def All(ms: Members()) -> Data:
  match ms:
    case Lk.Homes{cs, vs, ts}:
      K.P2(Right(cs), K.P2(Right(vs), Right(ts)))

# One change
# ----------

def node.self(v: Maybe<&2, Lk.Member>, +k: Name()) -> Node(v, Nm.Name.hash(k), k):
  match v:
    case Some{_}:
      {==}
    case None{}:
      Unit{}

def has.hash(+i: U32, +j: Name(), +h: U32, +k: Name(), +b: Bool, eb: {U32.is_eq(i, h) == b : Bool}, e: {Nm.Same.if(b, j, k) == True{} : Bool}) -> {i == h : U32}:
  match b:
    case True{}:
      Q.eq.of(i, h, eb)
    case False{}:
      K.ff({i == h : U32}, e)

def has.name(+i: U32, +j: Name(), +h: U32, +k: Name(), e: {Nm.Node.has(i, j, h, k) == True{} : Bool}) -> {j == k : Name()}:
  Np.name.eq(j, k, Np.same.t(U32.is_eq(i, h), j, k, e))

# FACT: a new number, at any hash h: a node that was not there has no member
def number(t: Tree(), +b: U32, +h: U32, +k: Name(), +u: Nat, +n: U32, w: Right(t)) -> Right(Lk.Trie.number(t, b, h, k, u, n)):
  match t:
    case Nm.Trie.empty{}:
      (Unit{}, (Unit{}, Unit{}))
    case Nm.Trie.node{+i, +j, +m, +lo, +hi}:
      {\{True: _ => \{Tuple: a => r => ({\{Some: \{Lk.Member: _ => _ => w2 => w2; \{}}; \{None: w2 => Unit{}; \{}}} : @m2: Maybe<&2, Lk.Member> -> @w2: Node(m2, i, j) -> Node(Lk.Member.numbered(m2, u, n), i, j)}(m, a), r); \{}}; \{False: \{True: \{Tuple: a => \{Tuple: b2 => c => (a, (number(lo, U32.shr(b), h, k, u, n, b2), c)); \{}}; \{}}; \{False: \{Tuple: a => \{Tuple: b2 => c => (a, (b2, number(hi, U32.shr(b), h, k, u, n, c))); \{}}; \{}}; \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @w3: K.P2(Node(m, i, j), K.P2(Right(lo), Right(hi))) -> Right(Nm.Put.if(Lk.Member, has2, zero2, x3 => Nm.Trie.node{i, j, Lk.Member.numbered(m, u, n), lo, hi}, x3 => Nm.Trie.node{i, j, m, Lk.Trie.number(lo, U32.shr(b), h, k, u, n), hi}, x3 => Nm.Trie.node{i, j, m, lo, Lk.Trie.number(hi, U32.shr(b), h, k, u, n)}))}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), w)

def one(p: Lk.Put, +ms: Members(), w: All(ms)) -> All(Lk.Members.number(p, ms)):
  match p:
    case Lk.Put{Lk.Func{_, +h, +u, +a, _, _, _, _}, +i}:
      match h ms w:
        case Nt.Home.def{Nt.Side.call{}, +k} Lk.Homes{+cs, _, _} Tuple{x, r}:
          (number(cs, a, a, k, u, i, x), r)
        case Nt.Home.def{Nt.Side.value{}, +k} Lk.Homes{_, +vs, _} Tuple{x, Tuple{y, z}}:
          (x, (number(vs, a, a, k, u, i, y), z))
        case Nt.Home.def{Nt.Side.tree{}, +k} Lk.Homes{_, _, +ts} Tuple{x, Tuple{y, z}}:
          (x, (y, number(ts, a, a, k, u, i, z)))
        case Nt.Home.rt{} Lk.Homes{_, _, _} r:
          r

def zero(fs: List<&2, Lk.Func>, +ms: Members(), w: All(ms)) -> All(Lk.Members.zero(fs, ms)):
  match fs:
    case Nil{}:
      w
    case Con{+f, +rest}:
      zero(rest, Lk.Members.number(Lk.Put{f, 0}, ms), one(Lk.Put{f, 0}, ms, w))

# FACT: a new member at the hash of its name
def put(t: Tree(), +b: U32, +k: Name(), +v: Maybe<&2, Lk.Member>, w: Right(t)) -> Right(Nm.Trie.put(Lk.Member, t, b, Nm.Name.hash(k), k, v)):
  match t:
    case Nm.Trie.empty{}:
      (node.self(v, k), (Unit{}, Unit{}))
    case Nm.Trie.node{+i, +j, +m, +lo, +hi}:
      {\{True: _ => here2 => \{Tuple: _ => r => (here2({==}), r); \{}}; \{False: \{True: here2 => \{Tuple: a => \{Tuple: b2 => c => (a, (put(lo, U32.shr(b), k, v, b2), c)); \{}}; \{}}; \{False: here2 => \{Tuple: a => \{Tuple: b2 => c => (a, (b2, put(hi, U32.shr(b), k, v, c))); \{}}; \{}}; \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @here2: ({has2 == True{} : Bool} -> Node(v, i, j)) -> @w2: K.P2(Node(m, i, j), K.P2(Right(lo), Right(hi))) -> Right(Nm.Put.if(Lk.Member, has2, zero2, x3 => Nm.Trie.node{i, j, v, lo, hi}, x3 => Nm.Trie.node{i, j, m, Nm.Trie.put(Lk.Member, lo, U32.shr(b), Nm.Name.hash(k), k, v), hi}, x3 => Nm.Trie.node{i, j, m, lo, Nm.Trie.put(Lk.Member, hi, U32.shr(b), Nm.Name.hash(k), k, v)}))}(Nm.Node.has(i, j, Nm.Name.hash(k), k), Nm.Bit.is_zero(b), +e => (%Equal.sym(Name(), j, k, has.name(i, j, Nm.Name.hash(k), k, e)) : Node(v, i, _); %Equal.sym(U32, i, Nm.Name.hash(k), has.hash(i, j, Nm.Name.hash(k), k, U32.is_eq(i, Nm.Name.hash(k)), {==}, e)) : Node(v, _, k); node.self(v, k)), w)

def numbers(ps: List<&2, Lk.Put>, +ms: Members(), w: All(ms)) -> All(Lk.Members.numbers(ps, ms)):
  match ps:
    case Nil{}:
      w
    case Con{+p, +rest}:
      numbers(rest, Lk.Members.number(p, ms), one(p, ms, w))

def edits(es: List<&2, Lk.Edit>, +ms: Members(), w: All(ms)) -> All(Lk.Edits.members(es, ms)):
  match es:
    case Nil{}:
      w
    case Con{Lk.Edit{+h, _, +p}, +rest}:
      +v = Lk.Edit.member(p, Lk.Homes.get(Lk.Member, h, ms))
      edits(rest, Lk.Homes.set(Lk.Member, h, v, ms), {\{Nt.Home.def: \{Nt.Side.call: +k => \{Lk.Homes: +cs => _ => _ => \{Tuple: a => r => (put(cs, Nm.Name.hash(k), k, v, a), r); \{}}; \{}}; \{Nt.Side.value: +k => \{Lk.Homes: _ => +vs => _ => \{Tuple: a => \{Tuple: b => c => (a, (put(vs, Nm.Name.hash(k), k, v, b), c)); \{}}; \{}}; \{}}; \{Nt.Side.tree: +k => \{Lk.Homes: _ => _ => +ts => \{Tuple: a => \{Tuple: b => c => (a, (b, put(ts, Nm.Name.hash(k), k, v, c))); \{}}; \{}}; \{}}; \{}}}}; \{Nt.Home.rt: \{Lk.Homes: _ => _ => _ => r => r; \{}}; \{}}} : @h2: Nt.Home -> @ms2: Members() -> @w2: All(ms2) -> All(Lk.Homes.set(Lk.Member, h2, v, ms2))}(h, ms, w))

# Steps
# -----

# the homes of the program l have the right hashes
def edited(l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, w: All(Lk.Linked.members(l))) -> All(Lk.Linked.members(Lk.Linked.edited(l, rt, es))):
  match l:
    case Lk.Linked{_, +ms, _, _, _}:
      zero(Lk.Edits.cuts(es), Lk.Edits.members(es, ms), edits(es, ms, w))

def with(l: Lk.Linked, +t: Lk.Pages, +cs: Lk.Changes, +deep: Nat, w: All(Lk.Linked.members(l))) -> All(Lk.Linked.members(Lk.Linked.with(l, t, cs, deep))):
  match l:
    case Lk.Linked{_, _, _, _, _}:
      w

def of(+o: Lk.Linked, l: Lk.Linked, +es: List<&2, Lk.Edit>, +cs: Lk.Changes, +deep: Nat, w: All(Lk.Linked.members(l))) -> All(Lk.Linked.members(Lk.Step.linked(Lk.Step.of(o, l, es, cs, deep)))):
  match l:
    case Lk.Linked{+rt, +ms, +ls, +n, +t}:
      numbers(Lk.Linked.puts(o, l, cs, deep), ms, w)

def on(+o: Lk.Linked, +l: Lk.Linked, +es: List<&2, Lk.Edit>, +deep: Nat, w: All(Lk.Linked.members(l))) -> All(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(o, l, es, deep)))):
  +cs = Lk.Pages.changes(Lk.Linked.pages(o), Lk.Linked.width(o), Lk.Linked.width(l), Lk.Edits.cuts(es), Lk.Edits.sets(es), deep)
  of(o, Lk.Linked.with(l, Lk.Linked.pages(o), cs, deep), es, cs, deep, with(l, Lk.Linked.pages(o), cs, deep, w))

def anew(+m: Lk.Linked, +deep: Nat) -> All(Lk.Linked.members(Lk.Step.linked(Lk.Step.anew(m, deep)))):
  +es = Mk.Again(m)
  +rt = Lk.Linked.runtime(m)
  on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep, edited(Lk.Linked.empty(), rt, es, (Unit{}, (Unit{}, Unit{}))))

# FACT: after a step
def step(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Lk.Edit>, w: All(Lk.Linked.members(l))) -> All(Lk.Linked.members(Lk.Step.linked(Lk.Linked.step(l, rt, es)))):
  +d = Lk.Pages.depth()
  +s = Mk.Tried(l, rt, es, d)
  %Equal.sym(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.again(Lk.Step.keeps(Mk.Tried(l, rt, es, Lk.Pages.depth())), Mk.Tried(l, rt, es, Lk.Pages.depth()), Lk.Pages.depth()), Mk.step.is(l, rt, es)) : All(Lk.Linked.members(Lk.Step.linked(_)))
  By.bool(Lk.Step.keeps(s), b2 => All(Lk.Linked.members(Lk.Step.linked(Lk.Step.again(b2, s, d)))), By.bool(Mk.Starts(l, rt, es), b => All(Lk.Linked.members(Lk.Step.linked(Lk.Step.if(b, l, Lk.Linked.edited(l, rt, es), es, d)))), on(l, Lk.Linked.edited(l, rt, es), es, d, edited(l, rt, es, w)), anew(Lk.Linked.edited(l, rt, es), d)), anew(Lk.Step.linked(s), d))

# FACT: after any turns
def turns(ts: Tn.Turns()) -> All(Lk.Linked.members(Tn.Turns.linked(ts))):
  match ts:
    case Nil{}:
      (Unit{}, (Unit{}, Unit{}))
    case Con{+t, +rest}:
      step(Tn.Turns.linked(rest), Tn.Turn.runtime(t), Tn.Turn.edits(t), turns(rest))

# FACT: one finds nothing by a hash that is not that of the name
def wrong(t: Tree(), +b: U32, +h: U32, +k: Name(), w: Right(t), +ne: {U32.is_eq(h, Nm.Name.hash(k)) == False{} : Bool}) -> {Nm.Trie.find(Lk.Member, t, b, h, k) == None{} : Maybe<&2, Lk.Member>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      (a, bc) = w
      (l, r) = bc
      {\{True: _ => \{None: eh2 => a2 => {==}; \{Some: +w2824 => eh2 => a2 => (+e = {eh2 : {Nm.Node.has(i, j, h, k) == True{} : Bool}}; +ih = {has.hash(i, j, h, k, U32.is_eq(i, h), {==}, e) : {i == h : U32}}; K.ff({Some{w2824} == None{} : Maybe<&2, Lk.Member>}, Equal.trans(Bool, False{}, U32.is_eq(h, Nm.Name.hash(k)), True{}, Equal.sym(Bool, U32.is_eq(h, Nm.Name.hash(k)), False{}, ne), (%ih : {U32.is_eq(_, Nm.Name.hash(k)) == True{} : Bool}; (%has.name(i, j, h, k, e) : {U32.is_eq(i, Nm.Name.hash(_)) == True{} : Bool}; (%a2 : {U32.is_eq(i, _) == True{} : Bool}; Q.eq.same(i))))))); \{}}}; \{False: \{True: _ => eh2 => a2 => wrong(lo, U32.shr(b), h, k, l, ne); \{False: _ => eh2 => a2 => wrong(hi, U32.shr(b), h, k, r, ne); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> @v2: Maybe<&2, Lk.Member> -> @eh2: {Nm.Node.has(i, j, h, k) == has2 : Bool} -> @a2: Node(v2, i, j) -> {Nm.Find.if(Lk.Member, has2, zero2, v2, x => Nm.Trie.find(Lk.Member, lo, U32.shr(b), h, k), x => Nm.Trie.find(Lk.Member, hi, U32.shr(b), h, k)) == None{} : Maybe<&2, Lk.Member>}}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, {==}, a)

def side(s: Nt.Side, ms: Members(), w: All(ms)) -> Right(Lk.Homes.side(Lk.Member, s, ms)):
  match s ms w:
    case Nt.Side.call{} Lk.Homes{_, _, _} Tuple{a, _}:
      a
    case Nt.Side.value{} Lk.Homes{_, _, _} Tuple{_, Tuple{b, _}}:
      b
    case Nt.Side.tree{} Lk.Homes{_, _, _} Tuple{_, Tuple{_, c}}:
      c
