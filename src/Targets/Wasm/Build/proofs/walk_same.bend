# Build: the parts of a walk are the parts of a program
# =====================================================
#
# Link compares homes by their names (Lk.Home.cmp). This finds the same homes, so each part
# of a walk is new for the ones before it, and none is the runtime.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../../Link/numbers.bend as Nu
import ../../../../Compiler/Build/impl.bend as Bd
import ../spec.bend as Sp
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../shared/proofs/walk_homes.bend as H
import ../../../shared/proofs/walk_step.bend as S
import ../../../shared/proofs/walk_ends.bend as E
import ./walk_book.bend as Wb
import ../../../../Shared/order.bend as Ord
import ../../../../Shared/proofs/bools.bend as Boo
import ../impl.bend as Bui
import ../../../shared/walk.bend as Wk

def Bs() -> Data:
  List<&2, Word(8n)>

# Equal homes
# -----------

def byte.back(b: Word(8n)) -> {Sd.Byte.from_u32(Sd.Byte.to_u32(b)) == b : Word(8n)}:
  match b:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      {==}

def byte.eq(+a: Word(8n), +b: Word(8n), h: {U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)) == EQ{} : Cmp}) -> {a == b : Word(8n)}:
  %byte.back(b) : {a == _ : Word(8n)}
  %Q.eq.of(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b), (%Equal.sym(Cmp, U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), EQ{}, h) : {Cmp.is_eq(_) == True{} : Bool}; {==})) : {a == Sd.Byte.from_u32(_) : Word(8n)}
  Equal.sym(Word(8n), Sd.Byte.from_u32(Sd.Byte.to_u32(a)), a, byte.back(a))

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
      lt.no(K.P2({LT{} == EQ{} : Cmp}, {d(Unit{}) == EQ{} : Cmp}), h)
    case GT{}:
      gt.no(K.P2({GT{} == EQ{} : Cmp}, {d(Unit{}) == EQ{} : Cmp}), h)

def con.eq(+a: Word(8n), +b: Word(8n), +r: Bs(), +s: Bs(), h: K.P2({U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)) == EQ{} : Cmp}, {Lb.Name.cmp(r, s) == EQ{} : Cmp}), f: @e: {Lb.Name.cmp(r, s) == EQ{} : Cmp} -> {r == s : Bs()}) -> {Con{a, r} == Con{b, s} : Bs()}:
  (x, y) = h
  %byte.eq(a, b, x) : {Con{a, r} == Con{_, s} : Bs()}
  Equal.cong(Bs(), Bs(), z => Con{a, z}, r, s, f(y))

def name.eq(j: Bs(), k: Bs(), h: {Lb.Name.cmp(j, k) == EQ{} : Cmp}) -> {j == k : Bs()}:
  match j k:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+b, +s}:
      lt.no({Nil{} == Con{b, s} : Bs()}, h)
    case Con{+a, +r} Nil{}:
      gt.no({Con{a, r} == Nil{} : Bs()}, h)
    case Con{+a, +r} Con{+b, +s}:
      con.eq(a, b, r, s, both.eq(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), u => Lb.Name.cmp(r, s), h), e => name.eq(r, s, e))

def rank.eq(s: Nt.Side, t: Nt.Side, h: {Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)) == EQ{} : Cmp}) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      lt.no({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.call{} Nt.Side.tree{}:
      lt.no({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.tree{}:
      lt.no({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.call{}:
      gt.no({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.call{}:
      gt.no({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.value{}:
      gt.no({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, h)

def cmp.is(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      K.ff({LT{} == EQ{} : Cmp}, h)
    case GT{}:
      K.ff({GT{} == EQ{} : Cmp}, h)

def def.eq(+s: Nt.Side, +t: Nt.Side, +j: Bs(), +k: Bs(), h: K.P2({Lb.Name.cmp(j, k) == EQ{} : Cmp}, {Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)) == EQ{} : Cmp})) -> {Nt.Home.def{s, j} == Nt.Home.def{t, k} : Nt.Home}:
  (x, y) = h
  %name.eq(j, k, x) : {Nt.Home.def{s, j} == Nt.Home.def{t, _} : Nt.Home}
  Equal.cong(Nt.Side, Nt.Home, z => Nt.Home.def{z, j}, s, t, rank.eq(s, t, y))

# homes that Link finds equal are equal
def home.eq(h: Nt.Home, i: Nt.Home, e: Boo.True(Nu.Home.is_eq(h, i))) -> {h == i : Nt.Home}:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{+t, +k}:
      K.ff({Nt.Home.rt{} == Nt.Home.def{t, k} : Nt.Home}, e)
    case Nt.Home.def{+s, +j} Nt.Home.rt{}:
      K.ff({Nt.Home.def{s, j} == Nt.Home.rt{} : Nt.Home}, e)
    case Nt.Home.def{+s, +j} Nt.Home.def{+t, +k}:
      def.eq(s, t, j, k, both.eq(Lb.Name.cmp(j, k), u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), cmp.is(Lk.Home.cmp(Nt.Home.def{s, j}, Nt.Home.def{t, k}), e)))

def ne.if(b: Bool, +h: Nt.Home, +i: Nt.Home, e: {Nu.Home.is_eq(h, i) == b : Bool}, n: {Nt.Home.is_eq(i, h) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nt.Home.is_eq(i, h), False{}, Equal.sym(Bool, Nt.Home.is_eq(i, h), True{}, (%home.eq(h, i, e) : {Nt.Home.is_eq(_, h) == True{} : Bool}; H.home.refl(h))), n))
    case False{}:
      {==}

# New parts
# ---------

# the items qs as parts, the newest first, then r
def Items.now(qs: List<&2, H.Item<Ob.Obj>>, r: List<&2, Nu.Part>) -> List<&2, Nu.Part>:
  match qs:
    case Nil{}:
      r
    case Con{H.Item{s, k, v}, rest}:
      Con{Nu.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)}, Items.now(rest, r)}

def now.if(+h: Nt.Home, +i: Nt.Home, -o: Ob.Obj, -ps: List<&2, Nu.Part>, -m: Maybe<&2, Wk.Seen<Ob.Obj>>, n: K.P2({Nt.Home.is_eq(i, h) == False{} : Bool}, {m == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>}), f: @c: {m == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>} -> {Nu.Parts.find(ps, h) == None{} : Maybe<&2, Ob.Obj>}) ->
  {Nu.Parts.find(Con{Nu.Part{i, o}, ps}, h) == None{} : Maybe<&2, Ob.Obj>}:
  (x, y) = n
  %Equal.sym(Bool, Nu.Home.is_eq(h, i), False{}, ne.if(Nu.Home.is_eq(h, i), h, i, {==}, x)) : {Nu.Parts.find.if(_, o, u => Nu.Parts.find(ps, h)) == None{} : Maybe<&2, Ob.Obj>}
  f(y)

# a home that is not there is none of the parts, nor the runtime
def now.none(qs: List<&2, H.Item<Ob.Obj>>, +s: Nt.Side, +k: Bs(), +o: Ob.Obj, n: {H.Items.find(Ob.Obj, qs, Nt.Home.def{s, k}) == None{} : Maybe<&2, Wk.Seen<Ob.Obj>>}) -> {Nu.Parts.find(Items.now(qs, [Nu.Part{Nt.Home.rt{}, o}]), Nt.Home.def{s, k}) == None{} : Maybe<&2, Ob.Obj>}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+t, +j, +v}, +rest}:
      now.if(Nt.Home.def{s, k}, Nt.Home.def{t, j}, S.Seen.obj(Ob.Obj, v), Items.now(rest, [Nu.Part{Nt.Home.rt{}, o}]), H.Items.find(Ob.Obj, rest, Nt.Home.def{s, k}),
        E.none.ne(Ob.Obj, Nt.Home.is_eq(Nt.Home.def{t, j}, Nt.Home.def{s, k}), v, H.Items.find(Ob.Obj, rest, Nt.Home.def{s, k}), n), c => now.none(rest, s, k, o, c))

def parts.new(qs: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Nu.Part>, +o: Ob.Obj, h: E.Once(Ob.Obj, qs)) -> {Nu.Parts.are_new(Wb.Items.parts(qs, r), [Nu.Part{Nt.Home.rt{}, o}]) == Nu.Parts.are_new(r, Items.now(qs, [Nu.Part{Nt.Home.rt{}, o}])) : Bool}:
  match qs:
    case Nil{}:
      {==}
    case Con{H.Item{+s, +k, +v}, +rest}:
      (n, b) = h
      +p = {Nu.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)} : Nu.Part}
      +now = Items.now(rest, [Nu.Part{Nt.Home.rt{}, o}])
      %Equal.sym(Bool, Nu.Parts.are_new(Wb.Items.parts(rest, Con{p, r}), [Nu.Part{Nt.Home.rt{}, o}]), Nu.Parts.are_new(Con{p, r}, now), parts.new(rest, Con{p, r}, o, b)) : {_ == Nu.Parts.are_new(r, Con{p, now}) : Bool}
      %Equal.sym(Maybe<&2, Ob.Obj>, Nu.Parts.find(now, Nt.Home.def{s, k}), None{}, now.none(rest, s, k, o, n)) : {Bool.and(Bool.not(Maybe.is_some(&2, Ob.Obj, _)), Nu.Parts.are_new(r, Con{p, now})) == Nu.Parts.are_new(r, Con{p, now}) : Bool}
      {==}

# FACT: each part is there once, and none is the runtime
def parts.once(+qs: List<&2, H.Item<Ob.Obj>>, +o: Ob.Obj, h: E.Once(Ob.Obj, qs)) -> {Nu.Parts.are_new(Wb.Items.parts(qs, Nil{}), [Nu.Part{Nt.Home.rt{}, o}]) == True{} : Bool}:
  parts.new(qs, Nil{}, o, h)

# FACT: each part has the object that the compiler makes of its def
def parts.made(qs: List<&2, H.Item<Ob.Obj>>, +r: List<&2, Nu.Part>, +t: Nm.Trie<Bk.Def>, +kn: Bd.Known, -ss: List<&2, Nt.Home>, h: S.Items.ok(Ob.Obj, Bui.Obj.homes, qs, ss, g => Wb.Obj(Bd.Book{t, kn}, g)), m: Sp.Parts.are_made(r, Sp.Made.book{kn}, t)) -> Sp.Parts.are_made(Wb.Items.parts(qs, r), Sp.Made.book{kn}, t):
  match qs:
    case Nil{}:
      m
    case Con{H.Item{+s, +k, +v}, +rest}:
      (e, (_, (_, (_, o)))) = h
      parts.made(rest, Con{Nu.Part{Nt.Home.def{s, k}, S.Seen.obj(Ob.Obj, v)}, r}, t, kn, ss, o,
        ((%Wb.def.obj.eq(kn, s, Nm.Trie.get(Bk.Def, k, t)) : {_ == Some{S.Seen.obj(Ob.Obj, v)} : Maybe<&2, Ob.Obj>}; e), m))
