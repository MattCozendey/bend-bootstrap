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
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/Wasm/Link/proofs/num_made.bend as Mk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ./turns.bend as Tn
import ../../../Targets/shared/backend.bend as Be

def Name() -> Data:
  List<&2, Word(8n)>

def Tree() -> Data:
  Nm.Trie<Lk.Member>

def Members() -> Data:
  Hm.Homes<Lk.Member>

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
    case Hm.Homes{cs, vs, ts}:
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

def node.put(+i: U32, +j: Name(), +k: Name(), +v: Maybe<&2, Lk.Member>, +e: {Nm.Node.has(i, j, Nm.Name.hash(k), k) == True{} : Bool}) -> Node(v, i, j):
  %Equal.sym(Name(), j, k, has.name(i, j, Nm.Name.hash(k), k, e)) : Node(v, i, _)
  %Equal.sym(U32, i, Nm.Name.hash(k), has.hash(i, j, Nm.Name.hash(k), k, U32.is_eq(i, Nm.Name.hash(k)), {==}, e)) : Node(v, _, k)
  node.self(v, k)

def right.if(has: Bool, zero: Bool, +i: U32, +j: Name(), +m: Maybe<&2, Lk.Member>, +v: Maybe<&2, Lk.Member>, +lo: Tree(), +hi: Tree(), +lo2: Tree(), +hi2: Tree(), here: {has == True{} : Bool} -> Node(v, i, j), w: K.P2(Node(m, i, j), K.P2(Right(lo), Right(hi))), l: Right(lo) -> Right(lo2), h: Right(hi) -> Right(hi2)) -> Right(Nm.Put.if(Lk.Member, has, zero, x => Nm.Trie.node{i, j, v, lo, hi}, x => Nm.Trie.node{i, j, m, lo2, hi}, x => Nm.Trie.node{i, j, m, lo, hi2})):
  match has zero w:
    case True{} _ Tuple{_, r}:
      (here({==}), r)
    case False{} True{} Tuple{a, Tuple{b, c}}:
      (a, (l(b), c))
    case False{} False{} Tuple{a, Tuple{b, c}}:
      (a, (b, h(c)))

# FACT: a new member at the hash of its name
def put(t: Tree(), +b: U32, +k: Name(), +v: Maybe<&2, Lk.Member>, w: Right(t)) -> Right(Nm.Trie.put(Lk.Member, t, b, Nm.Name.hash(k), k, v)):
  match t:
    case Nm.Trie.empty{}:
      (node.self(v, k), (Unit{}, Unit{}))
    case Nm.Trie.node{+i, +j, +m, +lo, +hi}:
      right.if(Nm.Node.has(i, j, Nm.Name.hash(k), k), Nm.Bit.is_zero(b), i, j, m, v, lo, hi, Nm.Trie.put(Lk.Member, lo, U32.shr(b), Nm.Name.hash(k), k, v), Nm.Trie.put(Lk.Member, hi, U32.shr(b), Nm.Name.hash(k), k, v), e => node.put(i, j, k, v, e), w, x => put(lo, U32.shr(b), k, v, x), x => put(hi, U32.shr(b), k, v, x))

def numbered(m: Maybe<&2, Lk.Member>, -i: U32, -j: Name(), -u: Nat, -n: U32, w: Node(m, i, j)) -> Node(Lk.Member.numbered(m, u, n), i, j):
  match m:
    case Some{Lk.Member{_, _}}:
      w
    case None{}:
      Unit{}

def number.if(has: Bool, zero: Bool, +i: U32, +j: Name(), +m: Maybe<&2, Lk.Member>, +u: Nat, +n: U32, +lo: Tree(), +hi: Tree(), +lo2: Tree(), +hi2: Tree(), w: K.P2(Node(m, i, j), K.P2(Right(lo), Right(hi))), l: Right(lo) -> Right(lo2), h: Right(hi) -> Right(hi2)) -> Right(Nm.Put.if(Lk.Member, has, zero, x => Nm.Trie.node{i, j, Lk.Member.numbered(m, u, n), lo, hi}, x => Nm.Trie.node{i, j, m, lo2, hi}, x => Nm.Trie.node{i, j, m, lo, hi2})):
  match has zero w:
    case True{} _ Tuple{a, r}:
      (numbered(m, i, j, u, n, a), r)
    case False{} True{} Tuple{a, Tuple{b, c}}:
      (a, (l(b), c))
    case False{} False{} Tuple{a, Tuple{b, c}}:
      (a, (b, h(c)))

# FACT: a new number, at any hash h: a node that was not there has no member
def number(t: Tree(), +b: U32, +h: U32, +k: Name(), +u: Nat, +n: U32, w: Right(t)) -> Right(Lk.Trie.number(t, b, h, k, u, n)):
  match t:
    case Nm.Trie.empty{}:
      (Unit{}, (Unit{}, Unit{}))
    case Nm.Trie.node{+i, +j, +m, +lo, +hi}:
      number.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, m, u, n, lo, hi, Lk.Trie.number(lo, U32.shr(b), h, k, u, n), Lk.Trie.number(hi, U32.shr(b), h, k, u, n), w, x => number(lo, U32.shr(b), h, k, u, n, x), x => number(hi, U32.shr(b), h, k, u, n, x))

# All homes
# ---------

def set(h: Nt.Home, +v: Maybe<&2, Lk.Member>, ms: Members(), w: All(ms)) -> All(Hm.Homes.set(Lk.Member, h, v, ms)):
  match h ms w:
    case Nt.Home.def{Nt.Side.call{}, +k} Hm.Homes{+cs, _, _} Tuple{a, r}:
      (put(cs, Nm.Name.hash(k), k, v, a), r)
    case Nt.Home.def{Nt.Side.value{}, +k} Hm.Homes{_, +vs, _} Tuple{a, Tuple{b, c}}:
      (a, (put(vs, Nm.Name.hash(k), k, v, b), c))
    case Nt.Home.def{Nt.Side.tree{}, +k} Hm.Homes{_, _, +ts} Tuple{a, Tuple{b, c}}:
      (a, (b, put(ts, Nm.Name.hash(k), k, v, c)))
    case Nt.Home.rt{} Hm.Homes{_, _, _} r:
      r

def home.number(h: Nt.Home, +a: U32, +u: Nat, +n: U32, ms: Members(), w: All(ms)) -> All(Lk.Homes.number(h, a, u, n, ms)):
  match h ms w:
    case Nt.Home.def{Nt.Side.call{}, +k} Hm.Homes{+cs, _, _} Tuple{x, r}:
      (number(cs, a, a, k, u, n, x), r)
    case Nt.Home.def{Nt.Side.value{}, +k} Hm.Homes{_, +vs, _} Tuple{x, Tuple{y, z}}:
      (x, (number(vs, a, a, k, u, n, y), z))
    case Nt.Home.def{Nt.Side.tree{}, +k} Hm.Homes{_, _, +ts} Tuple{x, Tuple{y, z}}:
      (x, (y, number(ts, a, a, k, u, n, z)))
    case Nt.Home.rt{} Hm.Homes{_, _, _} r:
      r

def one(p: Lk.Put, +ms: Members(), w: All(ms)) -> All(Lk.Members.number(p, ms)):
  match p:
    case Lk.Put{Lk.Func{_, +h, +u, +a, _, _, _, _}, +i}:
      home.number(h, a, u, i, ms, w)

def numbers(ps: List<&2, Lk.Put>, +ms: Members(), w: All(ms)) -> All(Lk.Members.numbers(ps, ms)):
  match ps:
    case Nil{}:
      w
    case Con{+p, +rest}:
      numbers(rest, Lk.Members.number(p, ms), one(p, ms, w))

def zero(fs: List<&2, Lk.Func>, +ms: Members(), w: All(ms)) -> All(Lk.Members.zero(fs, ms)):
  match fs:
    case Nil{}:
      w
    case Con{+f, +rest}:
      zero(rest, Lk.Members.number(Lk.Put{f, 0}, ms), one(Lk.Put{f, 0}, ms, w))

def edits(es: List<&2, Be.Edit<Ob.Obj>>, +ms: Members(), w: All(ms)) -> All(Lk.Edits.members(es, ms)):
  match es:
    case Nil{}:
      w
    case Con{Be.Edit{+h, _, +p}, +rest}:
      +v = Lk.Edit.member(p, Hm.Homes.get(Lk.Member, h, ms))
      edits(rest, Hm.Homes.set(Lk.Member, h, v, ms), set(h, v, ms, w))

# Steps
# -----

# the homes of the program l have the right hashes
def edited(l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, w: All(Lk.Linked.members(l))) -> All(Lk.Linked.members(Lk.Linked.edited(l, rt, es))):
  match l:
    case Lk.Linked{_, +ms, _, _, _}:
      zero(Lk.Edits.cuts(es), Lk.Edits.members(es, ms), edits(es, ms, w))

def with(l: Lk.Linked, +t: Lk.Pages, +cs: Lk.Changes, +deep: Nat, w: All(Lk.Linked.members(l))) -> All(Lk.Linked.members(Lk.Linked.with(l, t, cs, deep))):
  match l:
    case Lk.Linked{_, _, _, _, _}:
      w

def of(+o: Lk.Linked, l: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +cs: Lk.Changes, +deep: Nat, w: All(Lk.Linked.members(l))) -> All(Lk.Linked.members(Lk.Step.linked(Lk.Step.of(o, l, es, cs, deep)))):
  match l:
    case Lk.Linked{+rt, +ms, +ls, +n, +t}:
      numbers(Lk.Linked.puts(o, Lk.Linked{rt, ms, ls, n, t}, cs, deep), ms, w)

def on(+o: Lk.Linked, +l: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, w: All(Lk.Linked.members(l))) -> All(Lk.Linked.members(Lk.Step.linked(Lk.Step.on(o, l, es, deep)))):
  +cs = Lk.Pages.changes(Lk.Linked.pages(o), Lk.Linked.width(o), Lk.Linked.width(l), Lk.Edits.cuts(es), Lk.Edits.sets(es), deep)
  of(o, Lk.Linked.with(l, Lk.Linked.pages(o), cs, deep), es, cs, deep, with(l, Lk.Linked.pages(o), cs, deep, w))

def anew(+m: Lk.Linked, +deep: Nat) -> All(Lk.Linked.members(Lk.Step.linked(Lk.Step.anew(m, deep)))):
  +es = Mk.Again(m)
  +rt = Lk.Linked.runtime(m)
  on(Lk.Linked.empty(), Lk.Linked.edited(Lk.Linked.empty(), rt, es), es, deep, edited(Lk.Linked.empty(), rt, es, (Unit{}, (Unit{}, Unit{}))))

def tried(b: Bool, +l: Lk.Linked, +m: Lk.Linked, +es: List<&2, Be.Edit<Ob.Obj>>, +deep: Nat, w: All(Lk.Linked.members(m))) -> All(Lk.Linked.members(Lk.Step.linked(Lk.Step.if(b, l, m, es, deep)))):
  match b:
    case True{}:
      on(l, m, es, deep, w)
    case False{}:
      anew(m, deep)

def again(b: Bool, +s: Lk.Step, +deep: Nat, w: All(Lk.Linked.members(Lk.Step.linked(s)))) -> All(Lk.Linked.members(Lk.Step.linked(Lk.Step.again(b, s, deep)))):
  match b:
    case True{}:
      w
    case False{}:
      anew(Lk.Step.linked(s), deep)

# FACT: after a step
def step(+l: Lk.Linked, +rt: Ob.Obj, +es: List<&2, Be.Edit<Ob.Obj>>, w: All(Lk.Linked.members(l))) -> All(Lk.Linked.members(Lk.Step.linked(Lk.Linked.step(l, rt, es)))):
  +d = Lk.Pages.depth()
  +s = Mk.Tried(l, rt, es, d)
  %Equal.sym(Lk.Step, Lk.Linked.step(l, rt, es), Lk.Step.again(Lk.Step.keeps(Mk.Tried(l, rt, es, Lk.Pages.depth())), Mk.Tried(l, rt, es, Lk.Pages.depth()), Lk.Pages.depth()), Mk.step.is(l, rt, es)) : All(Lk.Linked.members(Lk.Step.linked(_)))
  again(Lk.Step.keeps(s), s, d, tried(Mk.Starts(l, rt, es), l, Lk.Linked.edited(l, rt, es), es, d, edited(l, rt, es, w)))

# FACT: after any turns
def turns(ts: Tn.Turns(Ob.Obj, Ob.Obj)) -> All(Lk.Linked.members(Tn.Turns.linked(ts))):
  match ts:
    case Nil{}:
      (Unit{}, (Unit{}, Unit{}))
    case Con{+t, +rest}:
      step(Tn.Turns.linked(rest), Tn.Turn.runtime(Ob.Obj, Ob.Obj, t), Tn.Turn.edits(Ob.Obj, Ob.Obj, t), turns(rest))

# A wrong hash
# ------------

def wrong.if(has: Bool, zero: Bool, +i: U32, +j: Name(), v: Maybe<&2, Lk.Member>, +h: U32, +k: Name(), -lo: Maybe<&2, Lk.Member>, -hi: Maybe<&2, Lk.Member>, eh: {Nm.Node.has(i, j, h, k) == has : Bool}, +ne: {U32.is_eq(h, Nm.Name.hash(k)) == False{} : Bool}, a: Node(v, i, j), l: {lo == None{} : Maybe<&2, Lk.Member>}, r: {hi == None{} : Maybe<&2, Lk.Member>}) ->
  {Nm.Find.if(Lk.Member, has, zero, v, x => lo, x => hi) == None{} : Maybe<&2, Lk.Member>}:
  match has zero v:
    case True{} _ None{}:
      {==}
    case True{} _ Some{+x}:
      +e = {eh : {Nm.Node.has(i, j, h, k) == True{} : Bool}}
      +ih = {has.hash(i, j, h, k, U32.is_eq(i, h), {==}, e) : {i == h : U32}}
      K.ff({Some{x} == None{} : Maybe<&2, Lk.Member>}, Equal.trans(Bool, False{}, U32.is_eq(h, Nm.Name.hash(k)), True{}, Equal.sym(Bool, U32.is_eq(h, Nm.Name.hash(k)), False{}, ne),
        (%ih : {U32.is_eq(_, Nm.Name.hash(k)) == True{} : Bool}; (%has.name(i, j, h, k, e) : {U32.is_eq(i, Nm.Name.hash(_)) == True{} : Bool}; (%a : {U32.is_eq(i, _) == True{} : Bool}; Q.eq.same(i))))))
    case False{} True{} _:
      l
    case False{} False{} _:
      r

# FACT: one finds nothing by a hash that is not that of the name
def wrong(t: Tree(), +b: U32, +h: U32, +k: Name(), w: Right(t), +ne: {U32.is_eq(h, Nm.Name.hash(k)) == False{} : Bool}) -> {Nm.Trie.find(Lk.Member, t, b, h, k) == None{} : Maybe<&2, Lk.Member>}:
  match t:
    case Nm.Trie.empty{}:
      {==}
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      (a, bc) = w
      (l, r) = bc
      wrong.if(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, v, h, k, Nm.Trie.find(Lk.Member, lo, U32.shr(b), h, k), Nm.Trie.find(Lk.Member, hi, U32.shr(b), h, k), {==}, ne, a, wrong(lo, U32.shr(b), h, k, l, ne), wrong(hi, U32.shr(b), h, k, r, ne))

def side(s: Nt.Side, ms: Members(), w: All(ms)) -> Right(Hm.Homes.side(Lk.Member, s, ms)):
  match s ms w:
    case Nt.Side.call{} Hm.Homes{_, _, _} Tuple{a, _}:
      a
    case Nt.Side.value{} Hm.Homes{_, _, _} Tuple{_, Tuple{b, _}}:
      b
    case Nt.Side.tree{} Hm.Homes{_, _, _} Tuple{_, Tuple{_, c}}:
      c
