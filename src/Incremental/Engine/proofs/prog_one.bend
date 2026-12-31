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
import ../../../Targets/shared/homes.bend as Hm
import ../../../Targets/shared/label.bend as Lb
import ../../../Targets/Wasm/Link/numbers.bend as Nb
import ../../../Targets/shared/proofs/home_order.bend as O
import ../../../Targets/shared/proofs/label_sorted.bend as S
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Shared/proofs/kit.bend as K
import ../../../Targets/shared/backend.bend as Be
import ../../../Shared/proofs/bools.bend as Bo
import ./laws.bend as La
import ./turns.bend as Tn
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/Native/proofs/same.bend as Same
import ../core.bend as Co
import ../../../Targets/shared/parts.bend as Pt
import ./told.bend as Tt
import ../../../Compiler/shared.bend as Cfg

def Name() -> Data:
  List<&2, Word(8n)>

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# The homes of a list
# -------------------

def homes.go(found: Bool, rest: List<&2, Nt.Home>, -h: Nt.Home) ->
  {Bool.or(found, Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h)) == Be.Homes.are_in.go(~Nt.Home.is_eq, rest, found, h) : Bool}:
  match found rest:
    case False{} _: {==}
    case True{} Nil{}: {==}
    case True{} Con{_, _}: {==}

def homes.or(+i: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home) ->
  {Bool.or(Nt.Home.is_eq(i, h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h)) == Be.Homes.are_in.by(~Nt.Home.is_eq, Con{i, rest}, h) : Bool}:
  homes.go(Nt.Home.is_eq(i, h), rest, h)

def homes.head(+i: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home, e: T(Nt.Home.is_eq(i, h))) -> T(Be.Homes.are_in.by(~Nt.Home.is_eq, Con{i, rest}, h)):
  %homes.or(i, rest, h) : T(_)
  Bo.or.l(Nt.Home.is_eq(i, h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h), e)

def homes.tail(+i: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home, e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h))) -> T(Be.Homes.are_in.by(~Nt.Home.is_eq, Con{i, rest}, h)):
  %homes.or(i, rest, h) : T(_)
  Bo.or.r(Nt.Home.is_eq(i, h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h), e)

def homes.open(+i: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home, e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, Con{i, rest}, h))) ->
  T(Bool.or(Nt.Home.is_eq(i, h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h))):
  Equal.trans(Bool, Bool.or(Nt.Home.is_eq(i, h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h)), Be.Homes.are_in.by(~Nt.Home.is_eq, Con{i, rest}, h), True{}, homes.or(i, rest, h), e)

def homes.case(+i: Nt.Home, +rest: List<&2, Nt.Home>, +h: Nt.Home, -G: Data, e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, Con{i, rest}, h)),
  left: T(Nt.Home.is_eq(i, h)) -> G, right: T(Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h)) -> G) -> G:
  Bo.or.case(Nt.Home.is_eq(i, h), Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h), G, homes.open(i, rest, h, e), left, right)

def uses.at(js: List<&2, Nt.Home>, +k: Name(), +us: Tn.Users(), +j: Nt.Home, u: Tt.Uses(js, k, us), e: T(Be.Homes.are_in.by(~Nt.Home.is_eq, js, j))) -> T(Co.Names.has(Co.Home.users(j, us), k)):
  match js u:
    case Nil{} _:
      K.ff(T(Co.Names.has(Co.Home.users(j, us), k)), e)
    case Con{+i, +rest} Tuple{a, b}:
      homes.case(i, rest, j, T(Co.Names.has(Co.Home.users(j, us), k)), e, x => (%Same.home.eq(i, j, x) : T(Co.Names.has(Co.Home.users(_, us), k)); a), y => uses.at(rest, k, us, j, b, y))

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

# A home of a program
# -------------------

def Prog(-TO: Data, +g: G.Reg(TO), +h: Nt.Home) -> Bool:
  Maybe.is_some(&2, TO, G.Get(TO, g, h))

def unless.get(b: Bool, -p: Data, e: T(b), h: La.Unless(Bool.not(b), p)) -> p:
  match b:
    case True{}:
      h
    case False{}:
      K.ff(p, e)

def only.here(-TO: Data, +j: Name(), +s: Nt.Side, +k: Name(), +hs: Hm.Homes<Wk.Seen<TO>>, +g: G.Reg(TO), has: T(Wk.Homes.has(Wk.Seen<TO>, Nt.Home.def{s, k}, hs)), e: {j == k : Name()}, here: La.Unless(Bool.not(Wk.Homes.has(Wk.Seen<TO>, Nt.Home.def{s, j}, hs)), T(Prog(TO, g, Nt.Home.def{s, j})))) -> T(Prog(TO, g, Nt.Home.def{s, k})):
  unless.get(Wk.Homes.has(Wk.Seen<TO>, Nt.Home.def{s, k}, hs), T(Prog(TO, g, Nt.Home.def{s, k})), has, (%e : La.Unless(Bool.not(Wk.Homes.has(Wk.Seen<TO>, Nt.Home.def{s, _}, hs)), T(Prog(TO, g, Nt.Home.def{s, _}))); here))

# hs has its homes from the table t; so the name of each one is a node of t
def only.at(-TO: Data, t: Nm.Trie<Wk.Seen<TO>>, +b: U32, +h: U32, +s: Nt.Side, +k: Name(), +hs: Hm.Homes<Wk.Seen<TO>>, +g: G.Reg(TO), some: T(Maybe.is_some(&2, Wk.Seen<TO>, Nm.Trie.find(Wk.Seen<TO>, t, b, h, k))), +has: T(Wk.Homes.has(Wk.Seen<TO>, Nt.Home.def{s, k}, hs)), +o: La.Only(TO, t, s, hs, g)) -> T(Prog(TO, g, Nt.Home.def{s, k})):
  match t:
    case Nm.Trie.empty{}:
      K.ff(T(Prog(TO, g, Nt.Home.def{s, k})), some)
    case Nm.Trie.node{+i, +j, +v, +lo, +hi}:
      (here, both) = o
      (l, r) = both
      is_node(Wk.Seen<TO>, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(Wk.Seen<TO>, lo, U32.shr(b), h, k), Nm.Trie.find(Wk.Seen<TO>, hi, U32.shr(b), h, k), T(Prog(TO, g, Nt.Home.def{s, k})), some, c => only.here(TO, j, s, k, hs, g, has, node.name(i, j, h, k, c), here), a => only.at(TO, lo, U32.shr(b), h, s, k, hs, g, a, has, l), a => only.at(TO, hi, U32.shr(b), h, s, k, hs, g, a, has, r))

# FACT: a home that hs has is in the program
def table.at(-TO: Data, h: Nt.Home, hs: Hm.Homes<Wk.Seen<TO>>, +g: G.Reg(TO), +has: T(Wk.Homes.has(Wk.Seen<TO>, h, hs)), t: La.Table(TO, hs, g)) -> T(Prog(TO, g, h)):
  match h hs:
    case Nt.Home.rt{} _:
      K.ff(T(Prog(TO, g, Nt.Home.rt{})), has)
    case Nt.Home.def{Nt.Side.call{}, +k} Hm.Homes{+cs, +vs, +ts}:
      (a, _) = t
      only.at(TO, cs, Nm.Name.hash(k), Nm.Name.hash(k), Nt.Side.call{}, k, Hm.Homes{cs, vs, ts}, g, Np.to.find(Wk.Seen<TO>, m => T(Maybe.is_some(&2, Wk.Seen<TO>, m)), k, cs, has), has, a)
    case Nt.Home.def{Nt.Side.value{}, +k} Hm.Homes{+cs, +vs, +ts}:
      (_, b) = t
      (a, _) = b
      only.at(TO, vs, Nm.Name.hash(k), Nm.Name.hash(k), Nt.Side.value{}, k, Hm.Homes{cs, vs, ts}, g, Np.to.find(Wk.Seen<TO>, m => T(Maybe.is_some(&2, Wk.Seen<TO>, m)), k, vs, has), has, a)
    case Nt.Home.def{Nt.Side.tree{}, +k} Hm.Homes{+cs, +vs, +ts}:
      (_, b) = t
      (_, a) = b
      only.at(TO, ts, Nm.Name.hash(k), Nm.Name.hash(k), Nt.Side.tree{}, k, Hm.Homes{cs, vs, ts}, g, Np.to.find(Wk.Seen<TO>, m => T(Maybe.is_some(&2, Wk.Seen<TO>, m)), k, ts, has), has, a)

# what Reached says of the home h with the object o
def Home(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +h: Nt.Home, +o: TO, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>) -> Data:
  K.P2({La.Object(~lim, ~TO, ~mk, f, ds, h) == Some{o} : Maybe<&2, TO>}, K.P2({Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, t)) == Some{o} : Maybe<&2, TO>}, K.P2(T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, h, t), h, t, ss)), La.There(~lim, ~TO, ~mk, hom(o), g, f, ds))))

def home.made(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, -h: Nt.Home, -o: TO, -g: G.Reg(TO), -t: Hm.Homes<Wk.Seen<TO>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, x: Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds)) -> {La.Object(~lim, ~TO, ~mk, f, ds, h) == Some{o} : Maybe<&2, TO>}:
  (a, _) = x
  a

def home.seen(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, -h: Nt.Home, -o: TO, -g: G.Reg(TO), -t: Hm.Homes<Wk.Seen<TO>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, x: Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds)) -> {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, t)) == Some{o} : Maybe<&2, TO>}:
  (_, (b, _)) = x
  b

def home.held(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, -h: Nt.Home, -o: TO, -g: G.Reg(TO), -t: Hm.Homes<Wk.Seen<TO>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, x: Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds)) -> T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, Hm.Homes.get(Wk.Seen<TO>, h, t), h, t, ss)):
  (_, (_, (c, _))) = x
  c

def home.there(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, -h: Nt.Home, -o: TO, -g: G.Reg(TO), -t: Hm.Homes<Wk.Seen<TO>>, -ss: List<&2, Nt.Home>, -f: Nat, -ds: List<&2, Bk.Def>, x: Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds)) -> La.There(~lim, ~TO, ~mk, hom(o), g, f, ds):
  (_, (_, (_, d))) = x
  d

def reached.if(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: TO, +o: TO, -m: Maybe<&2, Nb.Part>, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, ec: {Hm.Home.cmp(h, i) == c : Cmp},
  e: {G.Its(TO, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, q}, u => m)) == Some{o} : Maybe<&2, TO>}, a: Home(~lim, ~TO, ~mk, ~hom, ~nam, i, q, g, t, ss, f, ds), more: ({G.Its(TO, m) == Some{o} : Maybe<&2, TO>} -> Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds))) -> Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds):
  match c:
    case LT{}:
      K.none.some(TO, Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds), o, e)
    case EQ{}:
      %K.some.inj(TO, q, o, e) : Home(~lim, ~TO, ~mk, ~hom, ~nam, h, _, g, t, ss, f, ds)
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : Home(~lim, ~TO, ~mk, ~hom, ~nam, _, q, g, t, ss, f, ds)
      a
    case GT{}:
      more(e)

# FACT: a home that one finds in gs
def reached.at(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, gs: G.Reg(TO), +h: Nt.Home, +o: TO, e: {G.Get(TO, gs, h) == Some{o} : Maybe<&2, TO>}, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, r: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, gs, g, t, ss, f, ds)) -> Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds):
  match gs:
    case Nil{}:
      K.none.some(TO, Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds), o, e)
    case Con{Pt.Part{+i, +q}, +rest}:
      (a, r1) = r
      (b, r2) = r1
      (c, r3) = r2
      (d, r4) = r3
      reached.if(~lim, ~TO, ~mk, ~hom, ~nam, Hm.Home.cmp(h, i), h, i, q, o, G.Find(TO, rest, h), g, t, ss, f, ds, {==}, e, (a, (b, (c, d))), x => reached.at(~lim, ~TO, ~mk, ~hom, ~nam, rest, h, o, x, g, t, ss, f, ds, r4))

# Homes that are named
# --------------------

def there.if(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, c: Bool, +j: Nt.Home, +h: Nt.Home, -r: Bool, +g: G.Reg(TO), +f: Nat, +ds: List<&2, Bk.Def>, ec: {Nt.Home.is_eq(j, h) == c : Bool}, in: T(Bool.or(c, r)), a: La.Unless(Prog(TO, g, j), {La.Object(~lim, ~TO, ~mk, f, ds, j) == None{} : Maybe<&2, TO>}), more: (T(r) -> La.Unless(Prog(TO, g, h), {La.Object(~lim, ~TO, ~mk, f, ds, h) == None{} : Maybe<&2, TO>}))) -> La.Unless(Prog(TO, g, h), {La.Object(~lim, ~TO, ~mk, f, ds, h) == None{} : Maybe<&2, TO>}):
  match c:
    case True{}:
      %Same.home.eq(j, h, ec) : La.Unless(Prog(TO, g, _), {La.Object(~lim, ~TO, ~mk, f, ds, _) == None{} : Maybe<&2, TO>})
      a
    case False{}:
      more(in)

def there.at(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, js: List<&2, Nt.Home>, +h: Nt.Home, in: T(Be.Homes.are_in.by(~Nt.Home.is_eq, js, h)), +g: G.Reg(TO), +f: Nat, +ds: List<&2, Bk.Def>, t: La.There(~lim, ~TO, ~mk, js, g, f, ds)) -> La.Unless(Prog(TO, g, h), {La.Object(~lim, ~TO, ~mk, f, ds, h) == None{} : Maybe<&2, TO>}):
  match js:
    case Nil{}:
      K.ff(La.Unless(Prog(TO, g, h), {La.Object(~lim, ~TO, ~mk, f, ds, h) == None{} : Maybe<&2, TO>}), in)
    case Con{+j, +rest}:
      (a, b) = t
      there.if(~lim, ~TO, ~mk, Nt.Home.is_eq(j, h), j, h, Be.Homes.are_in.by(~Nt.Home.is_eq, rest, h), g, f, ds, {==}, homes.open(j, rest, h, in), a, x => there.at(~lim, ~TO, ~mk, rest, h, x, g, f, ds, b))

def is_there(-TO: Data, b: Bool, +o: TO, -m: Maybe<&2, TO>, u: La.Unless(b, {m == None{} : Maybe<&2, TO>}), e: {m == Some{o} : Maybe<&2, TO>}) -> T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(TO, T(False{}), o, Equal.trans(Maybe<&2, TO>, None{}, m, Some{o}, Equal.sym(Maybe<&2, TO>, m, None{}, u), e))

# the object of a home that is in the program: the one of a compile, and the one in the table
def got(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, m: Maybe<&2, TO>, +h: Nt.Home, +o: TO, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, em: {G.Get(TO, g, h) == m : Maybe<&2, TO>}, p: T(Maybe.is_some(&2, TO, m)), ob: {La.Object(~lim, ~TO, ~mk, f, ds, h) == Some{o} : Maybe<&2, TO>}, r: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, g, g, t, ss, f, ds)) -> {m == Some{o} : Maybe<&2, TO>}:
  match m:
    case Some{+q}:
      Equal.trans(Maybe<&2, TO>, Some{q}, La.Object(~lim, ~TO, ~mk, f, ds, h), Some{o}, Equal.sym(Maybe<&2, TO>, La.Object(~lim, ~TO, ~mk, f, ds, h), Some{q}, home.made(~lim, ~TO, ~mk, ~hom, ~nam, h, q, g, t, ss, f, ds, reached.at(~lim, ~TO, ~mk, ~hom, ~nam, g, h, q, em, g, t, ss, f, ds, r))), ob)
    case None{}:
      K.ff({None{} == Some{o} : Maybe<&2, TO>}, p)

def got.seen(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, m: Maybe<&2, TO>, +h: Nt.Home, +o: TO, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, em: {G.Get(TO, g, h) == m : Maybe<&2, TO>}, p: T(Maybe.is_some(&2, TO, m)), s: {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, t)) == Some{o} : Maybe<&2, TO>}, r: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, g, g, t, ss, f, ds)) -> {m == Some{o} : Maybe<&2, TO>}:
  match m:
    case Some{+q}:
      Equal.trans(Maybe<&2, TO>, Some{q}, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, t)), Some{o}, Equal.sym(Maybe<&2, TO>, Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, h, t)), Some{q}, home.seen(~lim, ~TO, ~mk, ~hom, ~nam, h, q, g, t, ss, f, ds, reached.at(~lim, ~TO, ~mk, ~hom, ~nam, g, h, q, em, g, t, ss, f, ds, r))), s)
    case None{}:
      K.ff({None{} == Some{o} : Maybe<&2, TO>}, p)

# FACT: a home that one of js names, and that has an object, is in the program
def there.get(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +js: List<&2, Nt.Home>, +h: Nt.Home, +o: TO, in: T(Be.Homes.are_in.by(~Nt.Home.is_eq, js, h)), +e: G.Reg(TO), +u: Hm.Homes<Wk.Seen<TO>>, +ss: List<&2, Nt.Home>, +f: Nat, +ds: List<&2, Bk.Def>, +ob: {La.Object(~lim, ~TO, ~mk, f, ds, h) == Some{o} : Maybe<&2, TO>}, th: La.There(~lim, ~TO, ~mk, js, e, f, ds), re: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, e, e, u, ss, f, ds)) -> {G.Get(TO, e, h) == Some{o} : Maybe<&2, TO>}:
  got(~lim, ~TO, ~mk, ~hom, ~nam, G.Get(TO, e, h), h, o, e, u, ss, f, ds, {==}, is_there(TO, Prog(TO, e, h), o, La.Object(~lim, ~TO, ~mk, f, ds, h), there.at(~lim, ~TO, ~mk, js, h, in, e, f, ds, th), ob), ob, re)

# By the rank
# -----------

# what is used of the programs g and e
def Both(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, +ss: List<&2, Nt.Home>, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +e: G.Reg(TO), +u: Hm.Homes<Wk.Seen<TO>>, +f: Nat, +ds: List<&2, Bk.Def>) -> Data:
  K.P2(La.Table(TO, t, g), K.P2(La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, g, g, t, ss, f, ds), K.P2(La.There(~lim, ~TO, ~mk, ss, e, f, ds), La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, e, e, u, ss, f, ds))))

# the rank of m is less than n
def Under(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>, +n: Nat) -> Data:
  match m:
    case Some{Wk.Seen{_, r, _}}:
      T(Nat.is_lt(r, n))
    case None{}:
      Unit

# h is there for the home i of the program g, whose rank is less than p
def over(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, m: Maybe<&2, Wk.Seen<TO>>, +i: Nt.Home, +h: Nt.Home, +o: TO, +r: Nat, +p: Nat, +ss: List<&2, Nt.Home>, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +e: G.Reg(TO), +u: Hm.Homes<Wk.Seen<TO>>, +f: Nat, +ds: List<&2, Bk.Def>, +em: {Hm.Homes.get(Wk.Seen<TO>, i, t) == m : Maybe<&2, Wk.Seen<TO>>}, held: T(Co.Seen.is_over(~TO, ~nam, m, h, r)), +lt: T(Nat.is_lt(r, 1n+p)), +ob: {La.Object(~lim, ~TO, ~mk, f, ds, h) == Some{o} : Maybe<&2, TO>}, both: Both(~lim, ~TO, ~mk, ~hom, ~nam, ss, g, t, e, u, f, ds),
  ih: (@+m2: Maybe<&2, Wk.Seen<TO>> -> @+q: TO -> @+x: {Hm.Homes.get(Wk.Seen<TO>, i, t) == m2 : Maybe<&2, Wk.Seen<TO>>} -> Under(TO, m2, p) -> @+y: {G.Get(TO, g, i) == Some{q} : Maybe<&2, TO>} -> {G.Get(TO, e, i) == Some{q} : Maybe<&2, TO>})) -> {G.Get(TO, e, h) == Some{o} : Maybe<&2, TO>}:
  match m:
    case None{}:
      K.ff({G.Get(TO, e, h) == Some{o} : Maybe<&2, TO>}, held)
    case Some{Wk.Seen{+q, +r1, +p1}}:
      (tb, b1) = both
      (+rg, b2) = b1
      (_, re1) = b2
      +re = {re1 : La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, e, e, u, ss, f, ds)}
      +hd = {held : T(Bool.and(Nat.is_lt(r1, r), nam(q, h)))}
      +s = {Equal.cong(Maybe<&2, Wk.Seen<TO>>, Maybe<&2, TO>, x => Wk.Seen.obj(TO, x), Hm.Homes.get(Wk.Seen<TO>, i, t), Some{Wk.Seen{q, r1, p1}}, em) : {Wk.Seen.obj(TO, Hm.Homes.get(Wk.Seen<TO>, i, t)) == Some{q} : Maybe<&2, TO>}}
      +has = {(%Equal.sym(Maybe<&2, Wk.Seen<TO>>, Hm.Homes.get(Wk.Seen<TO>, i, t), Some{Wk.Seen{q, r1, p1}}, em) : T(Maybe.is_some(&2, Wk.Seen<TO>, _)); {==}) : T(Wk.Homes.has(Wk.Seen<TO>, i, t))}
      +ig = {got.seen(~lim, ~TO, ~mk, ~hom, ~nam, G.Get(TO, g, i), i, q, g, t, ss, f, ds, {==}, table.at(TO, i, t, g, has, tb), s, rg) : {G.Get(TO, g, i) == Some{q} : Maybe<&2, TO>}}
      +ie = {ih(Some{Wk.Seen{q, r1, p1}})(q)(em)(K.lt.le.lt(r1, r, p, K.and.l(Nat.is_lt(r1, r), nam(q, h), hd), K.lt.le(r, 1n+p, lt)))(ig) : {G.Get(TO, e, i) == Some{q} : Maybe<&2, TO>}}
      there.get(~lim, ~TO, ~mk, ~hom, ~nam, hom(q), h, o, namin(q, h, K.and.r(Nat.is_lt(r1, r), nam(q, h), hd)), e, u, ss, f, ds, ob, home.there(~lim, ~TO, ~mk, ~hom, ~nam, i, q, e, u, ss, f, ds, reached.at(~lim, ~TO, ~mk, ~hom, ~nam, e, i, q, ie, e, u, ss, f, ds, re)), re)

# LEMMA: a home of the program g is in the program e. n: more than its rank
def into(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, n: Nat, m: Maybe<&2, Wk.Seen<TO>>, +h: Nt.Home, +o: TO, +ss: List<&2, Nt.Home>, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +e: G.Reg(TO), +u: Hm.Homes<Wk.Seen<TO>>, +f: Nat, +ds: List<&2, Bk.Def>, +both: Both(~lim, ~TO, ~mk, ~hom, ~nam, ss, g, t, e, u, f, ds), +em: {Hm.Homes.get(Wk.Seen<TO>, h, t) == m : Maybe<&2, Wk.Seen<TO>>}, +lt: Under(TO, m, n), +in: {G.Get(TO, g, h) == Some{o} : Maybe<&2, TO>}) -> {G.Get(TO, e, h) == Some{o} : Maybe<&2, TO>}:
  match n m:
    case 0n Some{Wk.Seen{_, +r, _}}:
      K.lt.zero({G.Get(TO, e, h) == Some{o} : Maybe<&2, TO>}, r, lt)
    case _ None{}:
      (_, b1) = both
      (rg, _) = b1
      K.none.some(TO, {G.Get(TO, e, h) == Some{o} : Maybe<&2, TO>}, o, (%em : {Wk.Seen.obj(TO, _) == Some{o} : Maybe<&2, TO>}; home.seen(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds, reached.at(~lim, ~TO, ~mk, ~hom, ~nam, g, h, o, in, g, t, ss, f, ds, rg))))
    case 1n+(+p) Some{Wk.Seen{+q, +r, None{}}}:
      (_, b1) = both
      (rg, b2) = b1
      (th, re) = b2
      +hg = {reached.at(~lim, ~TO, ~mk, ~hom, ~nam, g, h, o, in, g, t, ss, f, ds, rg) : Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds)}
      there.get(~lim, ~TO, ~mk, ~hom, ~nam, ss, h, o, (%em : T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, _, h, t, ss)); home.held(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds, hg)), e, u, ss, f, ds, home.made(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds, hg), th, re)
    case 1n+(+p) Some{Wk.Seen{+q, +r, Some{+i}}}:
      (_, b1) = both
      (rg, _) = b1
      +hg = {reached.at(~lim, ~TO, ~mk, ~hom, ~nam, g, h, o, in, g, t, ss, f, ds, rg) : Home(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds)}
      over(~lim, ~TO, ~mk, ~hom, ~nam, ~namin, Hm.Homes.get(Wk.Seen<TO>, i, t), i, h, o, r, p, ss, g, t, e, u, f, ds, {==}, (%em : T(Co.Seen.is_held(~TO, ~nam, ~Nt.Home.is_eq, _, h, t, ss)); home.held(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds, hg)), lt, home.made(~lim, ~TO, ~mk, ~hom, ~nam, h, o, g, t, ss, f, ds, hg), both, +m2 => +q2 => +x => l => +y => into(~lim, ~TO, ~mk, ~hom, ~nam, ~namin, p, m2, i, q2, ss, g, t, e, u, f, ds, both, x, l, y))

# Lists in their order
# --------------------

def Part() -> Data:
  Maybe<&2, Nb.Part>

# more than the rank of m
def Over(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>) -> Nat:
  match m:
    case Some{Wk.Seen{_, r, _}}:
      1n+r
    case None{}:
      0n

def over.is(-TO: Data, m: Maybe<&2, Wk.Seen<TO>>) -> Under(TO, m, Over(TO, m)):
  match m:
    case Some{Wk.Seen{_, +r, _}}:
      K.le.lt(r, 1n+r, K.le.refl(r))
    case None{}:
      Unit{}

# the homes gs of the program g are in the program e
def all.into(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, gs: G.Reg(TO), +ss: List<&2, Nt.Home>, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +e: G.Reg(TO), +u: Hm.Homes<Wk.Seen<TO>>, +f: Nat, +ds: List<&2, Bk.Def>, +both: Both(~lim, ~TO, ~mk, ~hom, ~nam, ss, g, t, e, u, f, ds), h: S.All(Nb.Part, gs, x => G.Has(TO, g, x))) -> S.All(Nb.Part, gs, x => G.Has(TO, e, x)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (a, b) = h
      +m = Hm.Homes.get(Wk.Seen<TO>, i, t)
      (G.get.has(TO, e, i, o, into(~lim, ~TO, ~mk, ~hom, ~nam, ~namin, Over(TO, m), m, i, o, ss, g, t, e, u, f, ds, both, {==}, over.is(TO, m), G.has.get(TO, g, i, o, a))), all.into(~lim, ~TO, ~mk, ~hom, ~nam, ~namin, rest, ss, g, t, e, u, f, ds, both, b))

def one.of(~lim: Cfg.Limits, ~TO: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~nam: TO -> Nt.Home -> Bool, ~namin: @o: TO -> @h: Nt.Home -> {nam(o, h) == True{} : Bool} -> {Be.Homes.are_in.by(~Nt.Home.is_eq, hom(o), h) == True{} : Bool}, +f: Nat, +ds: List<&2, Bk.Def>, +ss: List<&2, Nt.Home>, +g: G.Reg(TO), +t: Hm.Homes<Wk.Seen<TO>>, +e: G.Reg(TO), +u: Hm.Homes<Wk.Seen<TO>>, +ig: G.Is(TO, g), +tg: La.Table(TO, t, g), +sg: La.There(~lim, ~TO, ~mk, ss, g, f, ds), +rg: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, g, g, t, ss, f, ds),
  +ie: G.Is(TO, e), +te: La.Table(TO, u, e), +se: La.There(~lim, ~TO, ~mk, ss, e, f, ds), +re: La.Reached(~lim, ~TO, ~mk, ~hom, ~nam, e, e, u, ss, f, ds)) -> {g == e : G.Reg(TO)}:
  G.ext(TO, g, e, ig, ie, all.into(~lim, ~TO, ~mk, ~hom, ~nam, ~namin, g, ss, g, t, e, u, f, ds, (tg, (rg, (se, re))), G.self.all(TO, g, ig)), all.into(~lim, ~TO, ~mk, ~hom, ~nam, ~namin, e, ss, e, u, g, t, f, ds, (te, (re, (sg, rg))), G.self.all(TO, e, ie)))

# LAW: homes that the start reaches and that miss none are one set
def La.one_program(lim, TO, mk, hom, nam, namin, f, ds, ss, g, t, e, u, one, two):
  match one two:
    case Tuple{ig, Tuple{tg, Tuple{sg, rg}}} Tuple{ie, Tuple{te, Tuple{se, re}}}:
      one.of(~lim, ~TO, ~mk, ~hom, ~nam, ~namin, f, ds, ss, g, t, e, u, ig, tg, sg, rg, ie, te, se, re)
