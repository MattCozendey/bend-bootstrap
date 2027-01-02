# Build: the parts of a walk are the parts of a program
# =====================================================
#
# Link compares homes by their names (Lk.Home.cmp). This finds the same homes, so each part
# of a walk is new for the ones before it, and none is the runtime.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../Names/impl.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../../Build/impl.bend as Bd
import ../spec.bend as Sp
import ../../../Build/proofs/kit.bend as K
import ./walk_homes.bend as H
import ./walk_step.bend as S
import ./walk_ends.bend as E
import ./walk_book.bend as Wb
import ../../../../Shared/order.bend as Ord
import ../../../../Shared/proofs/bools.bend as Boo
import ../impl.bend as Bui
import ../../../../Shared/proofs/split.bend as By

def Bs() -> Data:
  List<&2, Word(8n)>

# Equal homes
# -----------

def byte.back(b: Word(8n)) -> {Sd.Byte.from_u32(Sd.Byte.to_u32(b)) == b : Word(8n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def lt.no(-G: Type, h: {LT{} == EQ{} : Cmp}) -> G:
  K.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), LT{}, EQ{}, h))

def gt.no(-G: Type, h: {GT{} == EQ{} : Cmp}) -> G:
  K.ff(G, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), GT{}, EQ{}, h))

# c, and then d, are EQ
def both.eq(c: Cmp, -d: Unit -> Cmp, h: {Ord.Cmp.or(c, d) == EQ{} : Cmp}) -> K.P2({c == EQ{} : Cmp}, {d(Unit{}) == EQ{} : Cmp}):
  match c:
    case EQ{}:
      ({==}, h)
    case LT{}:
      lt.no(K.P2({c == EQ{} : Cmp}, {d(Unit{}) == EQ{} : Cmp}), h)
    case GT{}:
      gt.no(K.P2({c == EQ{} : Cmp}, {d(Unit{}) == EQ{} : Cmp}), h)

def name.eq(j: Bs(), k: Bs(), h: {Lk.Name.cmp(j, k) == EQ{} : Cmp}) -> {j == k : Bs()}:
  match j k:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+b, +s}:
      lt.no({j == k : Bs()}, h)
    case Con{+a, +r} Nil{}:
      gt.no({j == k : Bs()}, h)
    case Con{+a, +r} Con{+b, +s}:
      {\{Tuple: x => y => (%{(%byte.back(b) : {a == _ : Word(8n)}; %Q.eq.of(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), (%Equal.sym(Cmp, U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), EQ{}, x) : {Cmp.is_eq(_) == True{} : Bool}; {==})) : {a == Sd.Byte.from_u32(_) : Word(8n)}; Equal.sym(Word(8n), Sd.Byte.from_u32(Sd.Byte.to_u32(a)), a, byte.back(a))) : {a == b : Word(8n)}} : {Con{a, r} == Con{_, s} : Bs()}; Equal.cong(Bs(), Bs(), z => Con{a, z}, r, s, name.eq(r, s, y))); \{}} : @h2: K.P2({U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)) == EQ{} : Cmp}, {Lk.Name.cmp(r, s) == EQ{} : Cmp}) -> {Con{a, r} == Con{b, s} : Bs()}}(both.eq(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), u => Lk.Name.cmp(r, s), h))

def rank.eq(s: Nt.Side, t: Nt.Side, h: {Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)) == EQ{} : Cmp}) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      lt.no({s == t : Nt.Side}, h)
    case Nt.Side.call{} Nt.Side.tree{}:
      lt.no({s == t : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.tree{}:
      lt.no({s == t : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.call{}:
      gt.no({s == t : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.call{}:
      gt.no({s == t : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.value{}:
      gt.no({s == t : Nt.Side}, h)

# homes that Link finds equal are equal
def home.eq(h: Nt.Home, i: Nt.Home, e: Boo.True(Nu.Home.is_eq(h, i))) -> {h == i : Nt.Home}:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{_, _}:
      K.ff({h == i : Nt.Home}, e)
    case Nt.Home.def{_, _} Nt.Home.rt{}:
      K.ff({h == i : Nt.Home}, e)
    case Nt.Home.def{+s, +j} Nt.Home.def{+t, +k}:
      {\{Tuple: x => y => (%name.eq(j, k, x) : {Nt.Home.def{s, j} == Nt.Home.def{t, _} : Nt.Home}; Equal.cong(Nt.Side, Nt.Home, z => Nt.Home.def{z, j}, s, t, rank.eq(s, t, y))); \{}} : @h3: K.P2({Lk.Name.cmp(j, k) == EQ{} : Cmp}, {Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)) == EQ{} : Cmp}) -> {Nt.Home.def{s, j} == Nt.Home.def{t, k} : Nt.Home}}(both.eq(Lk.Name.cmp(j, k), u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), By.cmp(Lk.Home.cmp(h, i), c => @h2: {Cmp.is_eq(c) == True{} : Bool} -> {c == EQ{} : Cmp}, h2 => K.ff({LT{} == EQ{} : Cmp}, h2), h2 => {==}, h2 => K.ff({GT{} == EQ{} : Cmp}, h2))(e)))

# New parts
# ---------

# the items qs as parts, the newest first, then r
def Items.now(qs: List<&2, H.Item>, r: List<&2, Nu.Part>) -> List<&2, Nu.Part>:
  match qs:
    case Nil{}:
      r
    case Con{H.Item{s, k, v}, rest}:
      Con{Nu.Part{Nt.Home.def{s, k}, S.Seen.obj(v)}, Items.now(rest, r)}

def now.if(+h: Nt.Home, +i: Nt.Home, -o: Ob.Obj, -ps: List<&2, Nu.Part>, -m: Maybe<&2, Bui.Seen>, n: K.P2({Nt.Home.is_eq(i, h) == False{} : Bool}, {m == None{} : Maybe<&2, Bui.Seen>}), f: @c: {m == None{} : Maybe<&2, Bui.Seen>} -> {Nu.Parts.find(ps, h) == None{} : Maybe<&2, Ob.Obj>}) ->
  {Nu.Parts.find(Con{Nu.Part{i, o}, ps}, h) == None{} : Maybe<&2, Ob.Obj>}:
  (x, y) = n
  %Equal.sym(Bool, Nu.Home.is_eq(h, i), False{}, By.bool.of(Nu.Home.is_eq(h, i), b => {b == False{} : Bool}, e => K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nt.Home.is_eq(i, h), False{}, Equal.sym(Bool, Nt.Home.is_eq(i, h), True{}, (%home.eq(h, i, e) : {Nt.Home.is_eq(_, h) == True{} : Bool}; H.home.refl(h))), x)), e => {==})) : {Nu.Parts.find.if(_, o, u => Nu.Parts.find(ps, h)) == None{} : Maybe<&2, Ob.Obj>}
  f(y)

# a home that is not there is none of the parts, nor the runtime
def now.none(qs: List<&2, H.Item>, +s: Nt.Side, +k: Bs(), +o: Ob.Obj, n: {H.Items.find(qs, Nt.Home.def{s, k}) == None{} : Maybe<&2, Bui.Seen>}) -> {Nu.Parts.find(Items.now(qs, [Nu.Part{Nt.Home.rt{}, o}]), Nt.Home.def{s, k}) == None{} : Maybe<&2, Ob.Obj>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+t, +j, +v}, +rest}:
      now.if(Nt.Home.def{s, k}, Nt.Home.def{t, j}, S.Seen.obj(v), Items.now(rest, [Nu.Part{Nt.Home.rt{}, o}]), H.Items.find(rest, Nt.Home.def{s, k}),
        E.none.ne(Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), v, H.Items.find(rest, Nt.Home.def{s, k}), n), c => now.none(rest, s, k, o, c))

def parts.new(qs: List<&2, H.Item>, +r: List<&2, Nu.Part>, +o: Ob.Obj, h: E.Once(qs)) -> {Nu.Parts.are_new(Wb.Items.parts(qs, r), [Nu.Part{Nt.Home.rt{}, o}]) == Nu.Parts.are_new(r, Items.now(qs, [Nu.Part{Nt.Home.rt{}, o}])) : Bool}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (n, b) = h
      +p = {Nu.Part{Nt.Home.def{s, k}, S.Seen.obj(v)} : Nu.Part}
      +now = Items.now(rest, [Nu.Part{Nt.Home.rt{}, o}])
      %Equal.sym(Bool, Nu.Parts.are_new(Wb.Items.parts(rest, Con{p, r}), [Nu.Part{Nt.Home.rt{}, o}]), Nu.Parts.are_new(Con{p, r}, now), parts.new(rest, Con{p, r}, o, b)) : {_ == Nu.Parts.are_new(r, Con{p, now}) : Bool}
      %Equal.sym(Maybe<&2, Ob.Obj>, Nu.Parts.find(now, Nt.Home.def{s, k}), None{}, now.none(rest, s, k, o, n)) : {Bool.and(Bool.not(Maybe.is_some(&2, Ob.Obj, _)), Nu.Parts.are_new(r, Con{p, now})) == Nu.Parts.are_new(r, Con{p, now}) : Bool}
      {==}

# FACT: each part is there once, and none is the runtime
def parts.once(+qs: List<&2, H.Item>, +o: Ob.Obj, h: E.Once(qs)) -> {Nu.Parts.are_new(Wb.Items.parts(qs, Nil{}), [Nu.Part{Nt.Home.rt{}, o}]) == True{} : Bool}:
  parts.new(qs, Nil{}, o, h)

# FACT: each part has the object that the compiler makes of its def
def parts.made(qs: List<&2, H.Item>, +r: List<&2, Nu.Part>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, -ss: List<&2, Nt.Home>, h: S.Items.ok(qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g)), m: Sp.Parts.are_made(r, Sp.Made.book{kn}, t)) -> Sp.Parts.are_made(Wb.Items.parts(qs, r), Sp.Made.book{kn}, t):
  match qs:
    case Nil{}:
      m
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      parts.made(rest, Con{Nu.Part{Nt.Home.def{s, k}, S.Seen.obj(v)}, r}, t, kn, ss, o, (e, m))
