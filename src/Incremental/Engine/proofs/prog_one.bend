# The engine: there is one program
# ================================
#
# A program has the homes that its start names, those that the objects of these name, and so
# on. Each of its homes has a rank, and is there for one with a smaller rank (Seen.is_held). So
# by induction on the rank it is in each other program of the same book too (into). The facts on
# programs that this rests on are for the proof of a_tested_program as well (prog_test.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/Wasm/Link/proofs/num_order.bend as O
import ../../../Targets/shared/proofs/label_sorted.bend as S
import ../../../Targets/Wasm/Link/proofs/num_reg.bend as G
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../../../Targets/shared/backend.bend as Be
import ../../../Shared/proofs/bools.bend as Bo
import ./laws.bend as La
import ./turns.bend as Tn
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk

def Name() -> Data:
  List<&2, Word(8n)>

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# Homes that are equal
# --------------------

def cmp.eq(c: Cmp, h: T(Cmp.is_eq(c))) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      K.ff({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      K.ff({GT{} == EQ{} : Cmp}, h)

def home.eq(+h: Nt.Home, +i: Nt.Home, e: T(En.Home.is_eq(h, i))) -> {h == i : Nt.Home}:
  O.home.eq(h, i, cmp.eq(Lk.Home.cmp(h, i), e))

def home.same(+h: Nt.Home) -> T(En.Home.is_eq(h, h)):
  %Equal.sym(Cmp, Lk.Home.cmp(h, h), EQ{}, O.home.refl(h)) : T(Cmp.is_eq(_))
  {==}

# The homes of a list
# -------------------

def homes.go(found: Bool, rest: List<&2, Nt.Home>, -h: Nt.Home) ->
  {Bool.or(found, En.Homes.are_in(rest, h)) == Be.Homes.are_in.go(~En.Home.is_eq, rest, found, h) : Bool}:
  match found rest:
    case False{} _: {==}
    case True{} Nil{}: {==}
    case True{} Con{_, _}: {==}

def homes.or(+i: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home) ->
  {Bool.or(En.Home.is_eq(i, h), En.Homes.are_in(rest, h)) == En.Homes.are_in(Con{i, rest}, h) : Bool}:
  homes.go(En.Home.is_eq(i, h), rest, h)

def homes.head(+i: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home, e: T(En.Home.is_eq(i, h))) -> T(En.Homes.are_in(Con{i, rest}, h)):
  %homes.or(i, rest, h) : T(_)
  Bo.or.l(En.Home.is_eq(i, h), En.Homes.are_in(rest, h), e)

def homes.tail(+i: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home, e: T(En.Homes.are_in(rest, h))) -> T(En.Homes.are_in(Con{i, rest}, h)):
  %homes.or(i, rest, h) : T(_)
  Bo.or.r(En.Home.is_eq(i, h), En.Homes.are_in(rest, h), e)

def homes.open(+i: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home, e: T(En.Homes.are_in(Con{i, rest}, h))) ->
  T(Bool.or(En.Home.is_eq(i, h), En.Homes.are_in(rest, h))):
  Equal.trans(Bool, Bool.or(En.Home.is_eq(i, h), En.Homes.are_in(rest, h)), En.Homes.are_in(Con{i, rest}, h), True{}, homes.or(i, rest, h), e)

def homes.case(+i: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home, -G: Data, e: T(En.Homes.are_in(Con{i, rest}, h)),
  left: T(En.Home.is_eq(i, h)) -> G, right: T(En.Homes.are_in(rest, h)) -> G) -> G:
  Bo.or.case(En.Home.is_eq(i, h), En.Homes.are_in(rest, h), G, homes.open(i, rest, h, e), left, right)

def uses.at(js: List<&2, Nt.Home>, +k: Name(), +us: Tn.Users(), +j: Nt.Home, u: Tn.Uses(js, k, us), e: T(En.Homes.are_in(js, j))) -> T(En.Names.has(En.Home.users(j, us), k)):
  match js u:
    case Nil{} _:
      K.ff(T(En.Names.has(En.Home.users(j, us), k)), e)
    case Con{+i, +rest} Tuple{a, b}:
      homes.case(i, rest, j, T(En.Names.has(En.Home.users(j, us), k)), e,
        x => (%home.eq(i, j, x) : T(En.Names.has(En.Home.users(_, us), k)); a),
        y => uses.at(rest, k, us, j, b, y))

# The homes that an object names
# ------------------------------

# which part of a node one finds a name in
def is_node(-V: Data, c: Bool, z: Bool, -v: Maybe<&2, V>, -a: Maybe<&2, V>, -b: Maybe<&2, V>, -g: Data, h: T(Maybe.is_some(&2, V, Nm.Find.if(V, c, z, v, u => a, u => b))),
  here: ({c == True{} : Bool} -> g), lo: (T(Maybe.is_some(&2, V, a)) -> g), hi: (T(Maybe.is_some(&2, V, b)) -> g)) -> g:
  match c z:
    case True{} _:
      here({==})
    case False{} True{}:
      lo(h)
    case False{} False{}:
      hi(h)

# the name of the node that one finds
def node.name(+i: U32, +j: Name(), +h: U32, +k: Name(), e: {Nm.Node.has(i, j, h, k) == True{} : Bool}) -> {j == k : Name()}:
  Np.name.eq(j, k, Np.same.t(U32.is_eq(i, h), j, k, e))

# the homes of a table come before r
def table.rest(t: Nm.Trie<Ob.Place>, +s: Nt.Side, +r: List<&2, Nt.Home>, +h: Nt.Home, +e: T(En.Homes.are_in(r, h))) -> T(En.Homes.are_in(Ob.Table.homes(s, t, r), h)):
  match t:
    case Nm.Trie.empty{}:
      e
    case Nm.Trie.node{_, +k, _, +lo, +hi}:
      homes.tail(Nt.Home.def{s, k}, Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r)), h, table.rest(lo, s, Ob.Table.homes(s, hi, r), h, table.rest(hi, s, r, h, e)))

def table.in(t: Nm.Trie<Ob.Place>, +s: Nt.Side, +r: List<&2, Nt.Home>, +b: U32, +h: U32, +k: Name(), e: T(Maybe.is_some(&2, Ob.Place, Nm.Trie.find(Ob.Place, t, b, h, k)))) -> T(En.Homes.are_in(Ob.Table.homes(s, t, r), Nt.Home.def{s, k})):
  match t:
    case Nm.Trie.empty{}:
      K.ff(T(En.Homes.are_in(r, Nt.Home.def{s, k})), e)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      +more = Ob.Table.homes(s, lo, Ob.Table.homes(s, hi, r))
      +one = {En.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, k}) : Bool}
      +two = {En.Homes.are_in(more, Nt.Home.def{s, k}) : Bool}
      %homes.or(Nt.Home.def{s, j}, more, Nt.Home.def{s, k}) : T(_)
      is_node(Ob.Place, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(Ob.Place, lo, U32.shr(b), h, k), Nm.Trie.find(Ob.Place, hi, U32.shr(b), h, k), T(Bool.or(one, two)), e,
        c => Bo.or.l(one, two, (%node.name(i, j, h, k, c) : T(En.Home.is_eq(Nt.Home.def{s, j}, Nt.Home.def{s, _})); home.same(Nt.Home.def{s, j}))),
        a => Bo.or.r(one, two, table.in(lo, s, Ob.Table.homes(s, hi, r), U32.shr(b), h, k, a)),
        a => Bo.or.r(one, two, table.rest(lo, s, Ob.Table.homes(s, hi, r), Nt.Home.def{s, k}, table.in(hi, s, r, U32.shr(b), h, k, a))))

# FACT: a home that an object names is among its homes
def names.in(o: Ob.Obj, h: Nt.Home, e: T(En.Obj.names(o, h))) -> T(En.Homes.are_in(Ob.Obj.homes(o, Nil{}), h)):
  match o h:
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Home.def{Nt.Side.call{}, +k}:
      table.in(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})), Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Ob.Place, m => T(Maybe.is_some(&2, Ob.Place, m)), k, cs, e))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Home.def{Nt.Side.value{}, +k}:
      +r = Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})
      table.rest(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, r), Nt.Home.def{Nt.Side.value{}, k}, table.in(vs, Nt.Side.value{}, r, Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Ob.Place, m => T(Maybe.is_some(&2, Ob.Place, m)), k, vs, e)))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Home.def{Nt.Side.tree{}, +k}:
      +r = Ob.Table.homes(Nt.Side.tree{}, ts, Nil{})
      table.rest(cs, Nt.Side.call{}, Ob.Table.homes(Nt.Side.value{}, vs, r), Nt.Home.def{Nt.Side.tree{}, k}, table.rest(vs, Nt.Side.value{}, r, Nt.Home.def{Nt.Side.tree{}, k}, table.in(ts, Nt.Side.tree{}, Nil{}, Nm.Name.hash(k), Nm.Name.hash(k), k, Np.to.find(Ob.Place, m => T(Maybe.is_some(&2, Ob.Place, m)), k, ts, e))))
    case Ob.Obj{_, _, _, Ob.Tables{_, +cs, +vs, +ts}} Nt.Home.rt{}:
      K.ff(T(En.Homes.are_in(Ob.Table.homes(Nt.Side.call{}, cs, Ob.Table.homes(Nt.Side.value{}, vs, Ob.Table.homes(Nt.Side.tree{}, ts, Nil{}))), Nt.Home.rt{})), e)

# A home of a program
# -------------------

def Prog(+g: G.Reg(), +h: Nt.Home) -> Bool:
  Maybe.is_some(&2, Ob.Obj, G.Get(g, h))

def unless.get(b: Bool, -p: Data, e: T(b), h: La.Unless(Bool.not(b), p)) -> p:
  match b:
    case True{}:
      h
    case False{}:
      K.ff(p, e)

def only.here(+j: Name(), +s: Nt.Side, +k: Name(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +g: G.Reg(), has: T(Wk.Homes.has(Wk.Seen<Ob.Obj>, Nt.Home.def{s, k}, hs)), e: {j == k : Name()}, here: La.Unless(Bool.not(Wk.Homes.has(Wk.Seen<Ob.Obj>, Nt.Home.def{s, j}, hs)), T(Prog(g, Nt.Home.def{s, j})))) -> T(Prog(g, Nt.Home.def{s, k})):
  unless.get(Wk.Homes.has(Wk.Seen<Ob.Obj>, Nt.Home.def{s, k}, hs), T(Prog(g, Nt.Home.def{s, k})), has, (%e : La.Unless(Bool.not(Wk.Homes.has(Wk.Seen<Ob.Obj>, Nt.Home.def{s, _}, hs)), T(Prog(g, Nt.Home.def{s, _}))); here))

# hs has its homes from the table t; so the name of each one is a node of t
def only.at(t: Nm.Trie<Wk.Seen<Ob.Obj>>, +b: U32, +h: U32, +s: Nt.Side, +k: Name(), +hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +g: G.Reg(), some: T(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, Nm.Trie.find(Wk.Seen<Ob.Obj>, t, b, h, k))), +has: T(Wk.Homes.has(Wk.Seen<Ob.Obj>, Nt.Home.def{s, k}, hs)), +o: La.Only(t, s, hs, g)) -> T(Prog(g, Nt.Home.def{s, k})):
  match t:
    case Nm.Trie.empty{}:
      K.ff(T(Prog(g, Nt.Home.def{s, k})), some)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      (here, both) = o
      (l, r) = both
      is_node(Wk.Seen<Ob.Obj>, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(Wk.Seen<Ob.Obj>, lo, U32.shr(b), h, k), Nm.Trie.find(Wk.Seen<Ob.Obj>, hi, U32.shr(b), h, k), T(Prog(g, Nt.Home.def{s, k})), some,
        c => only.here(j, s, k, hs, g, has, node.name(i, j, h, k, c), here),
        a => only.at(lo, U32.shr(b), h, s, k, hs, g, a, has, l),
        a => only.at(hi, U32.shr(b), h, s, k, hs, g, a, has, r))

# FACT: a home that hs has is in the program
def table.at(h: Nt.Home, hs: Hm.Homes<Wk.Seen<Ob.Obj>>, +g: G.Reg(), +has: T(Wk.Homes.has(Wk.Seen<Ob.Obj>, h, hs)), t: La.Table(hs, g)) -> T(Prog(g, h)):
  match h hs:
    case Nt.Home.rt{} _:
      K.ff(T(Prog(g, Nt.Home.rt{})), has)
    case Nt.Home.def{Nt.Side.call{}, +k} Hm.Homes{+cs, +vs, +ts}:
      (a, _) = t
      only.at(cs, Nm.Name.hash(k), Nm.Name.hash(k), Nt.Side.call{}, k, Hm.Homes{cs, vs, ts}, g, Np.to.find(Wk.Seen<Ob.Obj>, m => T(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, m)), k, cs, has), has, a)
    case Nt.Home.def{Nt.Side.value{}, +k} Hm.Homes{+cs, +vs, +ts}:
      (_, b) = t
      (a, _) = b
      only.at(vs, Nm.Name.hash(k), Nm.Name.hash(k), Nt.Side.value{}, k, Hm.Homes{cs, vs, ts}, g, Np.to.find(Wk.Seen<Ob.Obj>, m => T(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, m)), k, vs, has), has, a)
    case Nt.Home.def{Nt.Side.tree{}, +k} Hm.Homes{+cs, +vs, +ts}:
      (_, b) = t
      (_, a) = b
      only.at(ts, Nm.Name.hash(k), Nm.Name.hash(k), Nt.Side.tree{}, k, Hm.Homes{cs, vs, ts}, g, Np.to.find(Wk.Seen<Ob.Obj>, m => T(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, m)), k, ts, has), has, a)

# what Reached says of the home h with the object o
def Home(+h: Nt.Home, +o: Ob.Obj, +g: G.Reg(), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>) -> Data:
  K.P2({La.Object(f, ds, h) == Some{o} : G.Obj()}, K.P2({Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, t)) == Some{o} : G.Obj()}, K.P2(T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, t), h, t, ss)), La.There(Ob.Obj.homes(o, Nil{}), g, f, ds))))

def home.made(-h: Nt.Home, -o: Ob.Obj, -g: G.Reg(), -t: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, x: Home(h, o, g, t, ss, f, ds)) -> {La.Object(f, ds, h) == Some{o} : G.Obj()}:
  (a, _) = x
  a

def home.seen(-h: Nt.Home, -o: Ob.Obj, -g: G.Reg(), -t: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, x: Home(h, o, g, t, ss, f, ds)) -> {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, t)) == Some{o} : G.Obj()}:
  (_, (b, _)) = x
  b

def home.held(-h: Nt.Home, -o: Ob.Obj, -g: G.Reg(), -t: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, x: Home(h, o, g, t, ss, f, ds)) -> T(En.Seen.is_held(Hm.Homes.get(Wk.Seen<Ob.Obj>, h, t), h, t, ss)):
  (_, (_, (c, _))) = x
  c

def home.there(-h: Nt.Home, -o: Ob.Obj, -g: G.Reg(), -t: Hm.Homes<Wk.Seen<Ob.Obj>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, x: Home(h, o, g, t, ss, f, ds)) -> La.There(Ob.Obj.homes(o, Nil{}), g, f, ds):
  (_, (_, (_, d))) = x
  d

def reached.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, -m: Maybe<&2, Nb.Part>, +g: G.Reg(), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, ec: {Lk.Home.cmp(h, i) == c : Cmp},
  e: {G.Its(Lb.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => m)) == Some{o} : G.Obj()}, a: Home(i, q, g, t, ss, f, ds), more: ({G.Its(m) == Some{o} : G.Obj()} -> Home(h, o, g, t, ss, f, ds))) -> Home(h, o, g, t, ss, f, ds):
  match c:
    case LT{}:
      K.none.some(Ob.Obj, Home(h, o, g, t, ss, f, ds), o, e)
    case EQ{}:
      %K.some.inj(Ob.Obj, q, o, e) : Home(h, _, g, t, ss, f, ds)
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : Home(_, q, g, t, ss, f, ds)
      a
    case GT{}:
      more(e)

# FACT: a home that one finds in gs
def reached.at(gs: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(gs, h) == Some{o} : G.Obj()}, +g: G.Reg(), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, r: La.Reached(gs, g, t, ss, f, ds)) -> Home(h, o, g, t, ss, f, ds):
  match gs:
    case Nil{}:
      K.none.some(Ob.Obj, Home(h, o, g, t, ss, f, ds), o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      (a, r1) = r
      (b, r2) = r1
      (c, r3) = r2
      (d, r4) = r3
      reached.if(Lk.Home.cmp(h, i), h, i, q, o, Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)), g, t, ss, f, ds, {==}, e, (a, (b, (c, d))), x => reached.at(rest, h, o, x, g, t, ss, f, ds, r4))

# Homes that are named
# --------------------

def there.if(c: Bool, +j: Nt.Home, +h: Nt.Home, -r: Bool, +g: G.Reg(), +f: Nat, +ds: List<&2, Bk.Def>, ec: {En.Home.is_eq(j, h) == c : Bool}, in: T(Bool.or(c, r)), a: La.Unless(Prog(g, j), {La.Object(f, ds, j) == None{} : G.Obj()}), more: (T(r) -> La.Unless(Prog(g, h), {La.Object(f, ds, h) == None{} : G.Obj()}))) -> La.Unless(Prog(g, h), {La.Object(f, ds, h) == None{} : G.Obj()}):
  match c:
    case True{}:
      %home.eq(j, h, ec) : La.Unless(Prog(g, _), {La.Object(f, ds, _) == None{} : G.Obj()})
      a
    case False{}:
      more(in)

def there.at(js: List<&2, Nt.Home>, +h: Nt.Home, in: T(En.Homes.are_in(js, h)), +g: G.Reg(), +f: Nat, +ds: List<&2, Bk.Def>, t: La.There(js, g, f, ds)) -> La.Unless(Prog(g, h), {La.Object(f, ds, h) == None{} : G.Obj()}):
  match js:
    case Nil{}:
      K.ff(La.Unless(Prog(g, h), {La.Object(f, ds, h) == None{} : G.Obj()}), in)
    case Con{+j, +rest}:
      (a, b) = t
      there.if(En.Home.is_eq(j, h), j, h, En.Homes.are_in(rest, h), g, f, ds, {==}, homes.open(j, rest, h, in), a, x => there.at(rest, h, x, g, f, ds, b))

def is_there(b: Bool, +o: Ob.Obj, -m: G.Obj(), u: La.Unless(b, {m == None{} : G.Obj()}), e: {m == Some{o} : G.Obj()}) -> T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Ob.Obj, T(False{}), o, Equal.trans(G.Obj(), None{}, m, Some{o}, Equal.sym(G.Obj(), m, None{}, u), e))

# the object of a home that is in the program: the one of a compile, and the one in the table
def got(m: G.Obj(), +h: Nt.Home, +o: Ob.Obj, +g: G.Reg(), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, em: {G.Get(g, h) == m : G.Obj()}, p: T(Maybe.is_some(&2, Ob.Obj, m)), ob: {La.Object(f, ds, h) == Some{o} : G.Obj()}, r: La.Reached(g, g, t, ss, f, ds)) -> {m == Some{o} : G.Obj()}:
  match m:
    case Some{+q}:
      Equal.trans(G.Obj(), Some{q}, La.Object(f, ds, h), Some{o}, Equal.sym(G.Obj(), La.Object(f, ds, h), Some{q}, home.made(h, q, g, t, ss, f, ds, reached.at(g, h, q, em, g, t, ss, f, ds, r))), ob)
    case None{}:
      K.ff({None{} == Some{o} : G.Obj()}, p)

def got.seen(m: G.Obj(), +h: Nt.Home, +o: Ob.Obj, +g: G.Reg(), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, em: {G.Get(g, h) == m : G.Obj()}, p: T(Maybe.is_some(&2, Ob.Obj, m)), s: {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, t)) == Some{o} : G.Obj()}, r: La.Reached(g, g, t, ss, f, ds)) -> {m == Some{o} : G.Obj()}:
  match m:
    case Some{+q}:
      Equal.trans(G.Obj(), Some{q}, Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, t)), Some{o}, Equal.sym(G.Obj(), Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, h, t)), Some{q}, home.seen(h, q, g, t, ss, f, ds, reached.at(g, h, q, em, g, t, ss, f, ds, r))), s)
    case None{}:
      K.ff({None{} == Some{o} : G.Obj()}, p)

# FACT: a home that one of js names, and that has an object, is in the program
def there.get(+js: List<&2, Nt.Home>, +h: Nt.Home, +o: Ob.Obj, in: T(En.Homes.are_in(js, h)), +e: G.Reg(), +u: Hm.Homes<Wk.Seen<Ob.Obj>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ob: {La.Object(f, ds, h) == Some{o} : G.Obj()}, th: La.There(js, e, f, ds), re: La.Reached(e, e, u, ss, f, ds)) -> {G.Get(e, h) == Some{o} : G.Obj()}:
  got(G.Get(e, h), h, o, e, u, ss, f, ds, {==}, is_there(Prog(e, h), o, La.Object(f, ds, h), there.at(js, h, in, e, f, ds, th), ob), ob, re)

# By the rank
# -----------

# what is used of the programs g and e
def Both(+ss: List<&2, Nt.Home>, +g: G.Reg(), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +e: G.Reg(), +u: Hm.Homes<Wk.Seen<Ob.Obj>>, +f: Nat, +ds: List<&2, Bk.Def>) -> Data:
  K.P2(La.Table(t, g), K.P2(La.Reached(g, g, t, ss, f, ds), K.P2(La.There(ss, e, f, ds), La.Reached(e, e, u, ss, f, ds))))

# the rank of m is less than n
def Under(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +n: Nat) -> Data:
  match m:
    case Some{Wk.Seen{_, r, _}}:
      T(Nat.is_lt(r, n))
    case None{}:
      Unit

# h is there for the home i of the program g, whose rank is less than p
def over(m: Maybe<&2, Wk.Seen<Ob.Obj>>, +i: Nt.Home, +h: Nt.Home, +o: Ob.Obj, +r: Nat, +p: Nat, +ss: List<&2, Nt.Home>, +g: G.Reg(), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +e: G.Reg(), +u: Hm.Homes<Wk.Seen<Ob.Obj>>, +f: Nat, +ds: List<&2, Bk.Def>, +em: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, t) == m : Maybe<&2, Wk.Seen<Ob.Obj>>}, held: T(En.Seen.is_over(m, h, r)), +lt: T(Nat.is_lt(r, 1n+p)), +ob: {La.Object(f, ds, h) == Some{o} : G.Obj()}, both: Both(ss, g, t, e, u, f, ds),
  ih: (@+m2: Maybe<&2, Wk.Seen<Ob.Obj>> -> @+q: Ob.Obj -> @+x: {Hm.Homes.get(Wk.Seen<Ob.Obj>, i, t) == m2 : Maybe<&2, Wk.Seen<Ob.Obj>>} -> Under(m2, p) -> @+y: {G.Get(g, i) == Some{q} : G.Obj()} -> {G.Get(e, i) == Some{q} : G.Obj()})) -> {G.Get(e, h) == Some{o} : G.Obj()}:
  match m:
    case None{}:
      K.ff({G.Get(e, h) == Some{o} : G.Obj()}, held)
    case Some{Wk.Seen{+q, +r1, +p1}}:
      (tb, b1) = both
      (+rg, b2) = b1
      (_, re1) = b2
      +re = {re1 : La.Reached(e, e, u, ss, f, ds)}
      +hd = {held : T(Bool.and(Nat.is_lt(r1, r), En.Obj.names(q, h)))}
      +s = {Equal.cong(Maybe<&2, Wk.Seen<Ob.Obj>>, G.Obj(), x => Wk.Seen.obj(Ob.Obj, x), Hm.Homes.get(Wk.Seen<Ob.Obj>, i, t), Some{Wk.Seen{q, r1, p1}}, em) : {Wk.Seen.obj(Ob.Obj, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, t)) == Some{q} : G.Obj()}}
      +has = {(%Equal.sym(Maybe<&2, Wk.Seen<Ob.Obj>>, Hm.Homes.get(Wk.Seen<Ob.Obj>, i, t), Some{Wk.Seen{q, r1, p1}}, em) : T(Maybe.is_some(&2, Wk.Seen<Ob.Obj>, _)); {==}) : T(Wk.Homes.has(Wk.Seen<Ob.Obj>, i, t))}
      +ig = {got.seen(G.Get(g, i), i, q, g, t, ss, f, ds, {==}, table.at(i, t, g, has, tb), s, rg) : {G.Get(g, i) == Some{q} : G.Obj()}}
      +ie = {ih(Some{Wk.Seen{q, r1, p1}})(q)(em)(K.lt.le.lt(r1, r, p, K.and.l(Nat.is_lt(r1, r), En.Obj.names(q, h), hd), K.lt.le(r, 1n+p, lt)))(ig) : {G.Get(e, i) == Some{q} : G.Obj()}}
      there.get(Ob.Obj.homes(q, Nil{}), h, o, names.in(q, h, K.and.r(Nat.is_lt(r1, r), En.Obj.names(q, h), hd)), e, u, ss, f, ds, ob, home.there(i, q, e, u, ss, f, ds, reached.at(e, i, q, ie, e, u, ss, f, ds, re)), re)

# LEMMA: a home of the program g is in the program e. n: more than its rank
def into(n: Nat, m: Maybe<&2, Wk.Seen<Ob.Obj>>, +h: Nt.Home, +o: Ob.Obj, +ss: List<&2, Nt.Home>, +g: G.Reg(), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +e: G.Reg(), +u: Hm.Homes<Wk.Seen<Ob.Obj>>, +f: Nat, +ds: List<&2, Bk.Def>, +both: Both(ss, g, t, e, u, f, ds), +em: {Hm.Homes.get(Wk.Seen<Ob.Obj>, h, t) == m : Maybe<&2, Wk.Seen<Ob.Obj>>}, +lt: Under(m, n), +in: {G.Get(g, h) == Some{o} : G.Obj()}) -> {G.Get(e, h) == Some{o} : G.Obj()}:
  match n m:
    case 0n Some{Wk.Seen{_, +r, _}}:
      K.lt.zero({G.Get(e, h) == Some{o} : G.Obj()}, r, lt)
    case _ None{}:
      (_, b1) = both
      (rg, _) = b1
      K.none.some(Ob.Obj, {G.Get(e, h) == Some{o} : G.Obj()}, o, (%em : {Wk.Seen.obj(Ob.Obj, _) == Some{o} : G.Obj()}; home.seen(h, o, g, t, ss, f, ds, reached.at(g, h, o, in, g, t, ss, f, ds, rg))))
    case 1n+(+p) Some{Wk.Seen{+q, +r, None{}}}:
      (_, b1) = both
      (rg, b2) = b1
      (th, re) = b2
      +hg = {reached.at(g, h, o, in, g, t, ss, f, ds, rg) : Home(h, o, g, t, ss, f, ds)}
      there.get(ss, h, o, (%em : T(En.Seen.is_held(_, h, t, ss)); home.held(h, o, g, t, ss, f, ds, hg)), e, u, ss, f, ds, home.made(h, o, g, t, ss, f, ds, hg), th, re)
    case 1n+(+p) Some{Wk.Seen{+q, +r, Some{+i}}}:
      (_, b1) = both
      (rg, _) = b1
      +hg = {reached.at(g, h, o, in, g, t, ss, f, ds, rg) : Home(h, o, g, t, ss, f, ds)}
      over(Hm.Homes.get(Wk.Seen<Ob.Obj>, i, t), i, h, o, r, p, ss, g, t, e, u, f, ds, {==}, (%em : T(En.Seen.is_held(_, h, t, ss)); home.held(h, o, g, t, ss, f, ds, hg)), lt, home.made(h, o, g, t, ss, f, ds, hg), both,
        +m2 => +q2 => +x => l => +y => into(p, m2, i, q2, ss, g, t, e, u, f, ds, both, x, l, y))

# Lists in their order
# --------------------

def Part() -> Data:
  Maybe<&2, Nb.Part>

# one finds a part by its home alone
def find.key(g: G.Reg(), +h: Nt.Home, +o: Ob.Obj, +q: Ob.Obj) -> {Lb.Sorted.find(~Nb.Part, ~G.cmp, g, Nb.Part{h, o}) == Lb.Sorted.find(~Nb.Part, ~G.cmp, g, Nb.Part{h, q}) : Part()}:
  match g:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +p}, +rest}:
      Equal.cong(Part(), Part(), m => Lb.Sorted.find.if(Nb.Part, Lk.Home.cmp(h, i), Nb.Part{i, p}, u => m), Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, Nb.Part{h, o}), Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, Nb.Part{h, q}), find.key(rest, h, o, q))

def get.has(+g: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: S.Has(~Nb.Part, ~G.cmp, g, Nb.Part{h, o})) -> {G.Get(g, h) == Some{o} : G.Obj()}:
  Equal.cong(Part(), G.Obj(), m => G.Its(m), Lb.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)), Some{Nb.Part{h, o}},
    Equal.trans(Part(), Lb.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)), Lb.Sorted.find(~Nb.Part, ~G.cmp, g, Nb.Part{h, o}), Some{Nb.Part{h, o}}, find.key(g, h, Ob.Obj.empty(), o), e))

def has.if(c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: Ob.Obj, +o: Ob.Obj, -m: Part(), -n: Part(), ec: {Lk.Home.cmp(h, i) == c : Cmp}, e: {G.Its(Lb.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => m)) == Some{o} : G.Obj()}, more: ({G.Its(m) == Some{o} : G.Obj()} -> {n == Some{Nb.Part{h, o}} : Part()})) ->
  {Lb.Sorted.find.if(Nb.Part, c, Nb.Part{i, q}, u => n) == Some{Nb.Part{h, o}} : Part()}:
  match c:
    case LT{}:
      K.none.some(Ob.Obj, {None{} == Some{Nb.Part{h, o}} : Part()}, o, e)
    case EQ{}:
      %K.some.inj(Ob.Obj, q, o, e) : {Some{Nb.Part{i, q}} == Some{Nb.Part{h, _}} : Part()}
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : {Some{Nb.Part{i, q}} == Some{Nb.Part{_, q}} : Part()}
      {==}
    case GT{}:
      more(e)

def has.get(g: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: {G.Get(g, h) == Some{o} : G.Obj()}) -> S.Has(~Nb.Part, ~G.cmp, g, Nb.Part{h, o}):
  match g:
    case Nil{}:
      K.none.some(Ob.Obj, S.Has(~Nb.Part, ~G.cmp, Nil{}, Nb.Part{h, o}), o, e)
    case Con{Nb.Part{+i, +q}, +rest}:
      has.if(Lk.Home.cmp(h, i), h, i, q, o, Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)), Lb.Sorted.find(~Nb.Part, ~G.cmp, rest, Nb.Part{h, o}), {==}, e, x => has.get(rest, h, o, x))

# more than the rank of m
def Over(m: Maybe<&2, Wk.Seen<Ob.Obj>>) -> Nat:
  match m:
    case Some{Wk.Seen{_, r, _}}:
      1n+r
    case None{}:
      0n

def over.is(m: Maybe<&2, Wk.Seen<Ob.Obj>>) -> Under(m, Over(m)):
  match m:
    case Some{Wk.Seen{_, +r, _}}:
      K.le.lt(r, 1n+r, K.le.refl(r))
    case None{}:
      Unit{}

# the homes gs of the program g are in the program e
def all.into(gs: G.Reg(), +ss: List<&2, Nt.Home>, +g: G.Reg(), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +e: G.Reg(), +u: Hm.Homes<Wk.Seen<Ob.Obj>>, +f: Nat, +ds: List<&2, Bk.Def>, +both: Both(ss, g, t, e, u, f, ds), h: S.All(Nb.Part, gs, x => S.Has(~Nb.Part, ~G.cmp, g, x))) -> S.All(Nb.Part, gs, x => S.Has(~Nb.Part, ~G.cmp, e, x)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (a, b) = h
      +m = Hm.Homes.get(Wk.Seen<Ob.Obj>, i, t)
      (has.get(e, i, o, into(Over(m), m, i, o, ss, g, t, e, u, f, ds, both, {==}, over.is(m), get.has(g, i, o, a))), all.into(rest, ss, g, t, e, u, f, ds, both, b))

def part.refl(+a: Nb.Part) -> {G.cmp(a, a) == EQ{} : Cmp}:
  O.home.refl(G.home(a))

def one.of(+f: Nat, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, +g: G.Reg(), +t: Hm.Homes<Wk.Seen<Ob.Obj>>, +e: G.Reg(), +u: Hm.Homes<Wk.Seen<Ob.Obj>>, +ig: G.Is(g), +tg: La.Table(t, g), +sg: La.There(ss, g, f, ds), +rg: La.Reached(g, g, t, ss, f, ds),
  +ie: G.Is(e), +te: La.Table(u, e), +se: La.There(ss, e, f, ds), +re: La.Reached(e, e, u, ss, f, ds)) -> {g == e : G.Reg()}:
  S.ext(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, g, e, ig, ie, all.into(g, ss, g, t, e, u, f, ds, (tg, (rg, (se, re))), S.self.all(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, ~part.refl, g, ig)),
    all.into(e, ss, e, u, g, t, f, ds, (te, (re, (sg, rg))), S.self.all(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, ~part.refl, e, ie)))

# LAW: homes that the start reaches and that miss none are one set
def La.one_program(f, ds, ss, g, t, e, u, one, two):
  match one two:
    case Tuple{ig, Tuple{tg, Tuple{sg, rg}}} Tuple{ie, Tuple{te, Tuple{se, re}}}:
      one.of(f, ds, ss, g, t, e, u, ig, tg, sg, rg, ie, te, se, re)
