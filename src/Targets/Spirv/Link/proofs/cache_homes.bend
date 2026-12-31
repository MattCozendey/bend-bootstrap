# The cache of the linker has the homes of the turns, each once
# ==============================================================

import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../shared/label.bend as Lb
import ../../../shared/parts.bend as Pt
import ../../../shared/proofs/home_map.bend as Hp
import ../../../shared/proofs/home_order.bend as Ho
import ../../../shared/proofs/label_sorted.bend as S
import ../../../shared/proofs/registry.bend as G
import ../../../shared/proofs/turns.bend as Tu
import ../../Code/impl.bend as Cd
import ../relocate.bend as Rl
import ./order.bend as Od
import ./pack_all.bend as Pk

def O() -> Data:
  Od.Fns()

def Reg() -> Data:
  G.Reg(O())

# hs and g had the same changes
type Cached<-hs: Rl.Objects(), -g: Reg()> is Data:
  Cached.none{a: {Hm.Homes.none(O()) == hs : Rl.Objects()}, b: {Nil{} == g : Reg()}}
  Cached.put{ms: Rl.Objects(), f: Reg(), h: Nt.Home, p: Maybe<&2, O()>, d: {Tu.Home.is_def(h) == True{} : Bool}, prev: Cached<ms, f>,
    a: {Hm.Homes.set(O(), h, p, ms) == hs : Rl.Objects()}, b: {G.Reg.put(O(), f, h, p) == g : Reg()}}

def cached.is(-hs: Rl.Objects(), -g: Reg(), c: Cached<hs, g>) -> G.Is(O(), g):
  match c:
    case Cached.none{_, b}:
      %b : G.Is(O(), _)
      Unit{}
    case Cached.put{+ms, +f, +h, +p, _, prev, _, b}:
      %b : G.Is(O(), _)
      G.put.is(O(), p, f, h, cached.is(ms, f, prev))

def cached.edits(es: List<&2, Be.Edit<O()>>, +hs: Rl.Objects(), +g: Reg(), -old: Reg(), c: Cached<hs, g>, f: Tu.Fair(O(), es, old)) -> Cached<Rl.Objects.edit(es, hs), G.Reg.edits(O(), es, g)>:
  match es:
    case Nil{}:
      c
    case Con{Be.Edit{+h, _, +p}, +rest}:
      (d, (_, (_, more))) = f
      cached.edits(rest, Hm.Homes.set(O(), h, p, hs), G.Reg.put(O(), g, h, p), old, Cached.put{hs, g, h, p, d, c, {==}, {==}}, more)

# One home
# --------

def get.if(c: Cmp, +i: Nt.Home, +h: Nt.Home, +p: Maybe<&2, O()>, +ms: Rl.Objects(), +m: Maybe<&2, O()>, +ec: {Hm.Home.cmp(i, h) == c : Cmp}, d: {Tu.Home.is_def(h) == True{} : Bool}, e: {Hm.Homes.get(O(), i, ms) == m : Maybe<&2, O()>}) ->
  {Hm.Homes.get(O(), i, Hm.Homes.set(O(), h, p, ms)) == S.At(O(), c, p, m) : Maybe<&2, O()>}:
  match c:
    case EQ{}:
      %Equal.sym(Nt.Home, i, h, Ho.home.eq(i, h, ec)) : {Hm.Homes.get(O(), _, Hm.Homes.set(O(), h, p, ms)) == p : Maybe<&2, O()>}
      Hp.get.set(O(), h, p, ms, d)
    case LT{}:
      Equal.trans(Maybe<&2, O()>, Hm.Homes.get(O(), i, Hm.Homes.set(O(), h, p, ms)), Hm.Homes.get(O(), i, ms), m,
        Hp.get.other(O(), h, i, p, ms, (%Equal.sym(Cmp, Hm.Home.cmp(i, h), LT{}, ec) : {Cmp.is_eq(_) == False{} : Bool}; {==})), e)
    case GT{}:
      Equal.trans(Maybe<&2, O()>, Hm.Homes.get(O(), i, Hm.Homes.set(O(), h, p, ms)), Hm.Homes.get(O(), i, ms), m,
        Hp.get.other(O(), h, i, p, ms, (%Equal.sym(Cmp, Hm.Home.cmp(i, h), GT{}, ec) : {Cmp.is_eq(_) == False{} : Bool}; {==})), e)

def none.get(i: Nt.Home) -> {Hm.Homes.get(O(), i, Hm.Homes.none(O())) == None{} : Maybe<&2, O()>}:
  match i:
    case Nt.Home.def{Nt.Side.call{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.value{}, _}:
      {==}
    case Nt.Home.def{Nt.Side.tree{}, _}:
      {==}
    case Nt.Home.rt{}:
      {==}

# FACT: both give the same object of a home
def cached.get(-hs: Rl.Objects(), -g: Reg(), +i: Nt.Home, c: Cached<hs, g>) -> {Hm.Homes.get(O(), i, hs) == G.Get(O(), g, i) : Maybe<&2, O()>}:
  match c:
    case Cached.none{a, b}:
      %a : {Hm.Homes.get(O(), i, _) == G.Get(O(), g, i) : Maybe<&2, O()>}
      %b : {Hm.Homes.get(O(), i, Hm.Homes.none(O())) == G.Get(O(), _, i) : Maybe<&2, O()>}
      none.get(i)
    case Cached.put{+ms, +f, +h, +p, d, +prev, a, b}:
      %a : {Hm.Homes.get(O(), i, _) == G.Get(O(), g, i) : Maybe<&2, O()>}
      %b : {Hm.Homes.get(O(), i, Hm.Homes.set(O(), h, p, ms)) == G.Get(O(), _, i) : Maybe<&2, O()>}
      %Equal.sym(Maybe<&2, O()>, G.Get(O(), G.Reg.put(O(), f, h, p), i), S.At(O(), Hm.Home.cmp(i, h), p, G.Get(O(), f, i)), G.get.put(O(), p, f, h, i, cached.is(ms, f, prev))) :
        {Hm.Homes.get(O(), i, Hm.Homes.set(O(), h, p, ms)) == _ : Maybe<&2, O()>}
      get.if(Hm.Home.cmp(i, h), i, h, p, ms, G.Get(O(), f, i), {==}, d, cached.get(ms, f, i, prev))

# All functions
# -------------

# the functions of a program, home by home
def Flat(g: Reg()) -> O():
  match g:
    case Nil{}:
      Nil{}
    case Con{Pt.Part{_, o}, rest}:
      Od.Cat(o, Flat(rest))

def add.if(c: Cmp, +h: Nt.Home, +q: O(), +i: Nt.Home, +o: O(), +rest: Reg(), +new: Reg(), +m: Maybe<&2, Pt.Part<O()>>, ih: Od.Ord(Od.Cat(Pk.Of(G.Its(O(), m)), Flat(new)), Od.Cat(q, Flat(rest)))) ->
  Od.Ord(Od.Cat(Pk.Of(G.Its(O(), Lb.Sorted.find.if(Pt.Part<O()>, c, Pt.Part{i, o}, u => m))), Flat(Lb.Sorted.set.if(Pt.Part<O()>, c, Pt.Part{h, q}, Pt.Part{i, o}, rest, u => new))), Od.Cat(q, Od.Cat(o, Flat(rest)))):
  match c:
    case LT{}:
      Od.refl(Od.Cat(q, Od.Cat(o, Flat(rest))))
    case EQ{}:
      Od.past(o, q, Flat(rest))
    case GT{}:
      Pk.front(o, Pk.Of(G.Its(O(), m)), q, Flat(new), Flat(rest), ih)

def add.flat(g: Reg(), +h: Nt.Home, +q: O()) -> Od.Ord(Od.Cat(Pk.Of(G.Get(O(), g, h)), Flat(G.Reg.add(O(), g, Pt.Part{h, q}))), Od.Cat(q, Flat(g))):
  match g:
    case Nil{}:
      Od.refl(Od.Cat(q, Nil{}))
    case Con{Pt.Part{+i, +o}, +rest}:
      add.if(Hm.Home.cmp(h, i), h, q, i, o, rest, G.Reg.add(O(), rest, Pt.Part{h, q}), G.Find(O(), rest, h), add.flat(rest, h, q))

def cut.if(c: Cmp, +i: Nt.Home, +o: O(), +rest: Reg(), +new: Reg(), +m: Maybe<&2, Pt.Part<O()>>, ih: Od.Ord(Od.Cat(Pk.Of(G.Its(O(), m)), Flat(new)), Flat(rest))) ->
  Od.Ord(Od.Cat(Pk.Of(G.Its(O(), Lb.Sorted.find.if(Pt.Part<O()>, c, Pt.Part{i, o}, u => m))), Flat(Lb.Sorted.cut.if(Pt.Part<O()>, c, Pt.Part{i, o}, rest, u => new))), Od.Cat(o, Flat(rest))):
  match c:
    case LT{}:
      Od.refl(Od.Cat(o, Flat(rest)))
    case EQ{}:
      Od.refl(Od.Cat(o, Flat(rest)))
    case GT{}:
      Pk.front(o, Pk.Of(G.Its(O(), m)), Nil{}, Flat(new), Flat(rest), ih)

def cut.flat(g: Reg(), +h: Nt.Home) -> Od.Ord(Od.Cat(Pk.Of(G.Get(O(), g, h)), Flat(G.Reg.cut(O(), g, h))), Flat(g)):
  match g:
    case Nil{}:
      Od.refl(Nil{})
    case Con{Pt.Part{+i, +o}, +rest}:
      cut.if(Hm.Home.cmp(h, i), i, o, rest, G.Reg.cut(O(), rest, h), G.Find(O(), rest, h), cut.flat(rest, h))

# FACT: a change of one home of a program changes only its functions
def put.flat(p: Maybe<&2, O()>, +g: Reg(), +h: Nt.Home) -> Od.Ord(Od.Cat(Pk.Of(G.Get(O(), g, h)), Flat(G.Reg.put(O(), g, h, p))), Od.Cat(Pk.Of(p), Flat(g))):
  match p:
    case Some{+q}:
      add.flat(g, h, q)
    case None{}:
      cut.flat(g, h)

# r behind both
def behind(+x: O(), +y: O(), +a: O(), +b: O(), +r: O(), h: Od.Ord(Od.Cat(x, a), Od.Cat(y, b))) -> Od.Ord(Od.Cat(x, Od.Cat(a, r)), Od.Cat(y, Od.Cat(b, r))):
  %K.app.assoc(Cd.Body, x, a, r) : Od.Ord(_, Od.Cat(y, Od.Cat(b, r)))
  %K.app.assoc(Cd.Body, y, b, r) : Od.Ord(Od.Cat(Od.Cat(x, a), r), _)
  Od.app.r(Od.Cat(x, a), Od.Cat(y, b), r, h)

# LAW: the functions of the cache are those of the homes, each once
def cached.flat(-hs: Rl.Objects(), -g: Reg(), +r: O(), c: Cached<hs, g>) -> Od.Ord(Rl.Objects.all(hs, r), Od.Cat(Flat(g), r)):
  match c:
    case Cached.none{a, b}:
      %a : Od.Ord(Rl.Objects.all(_, r), Od.Cat(Flat(g), r))
      %b : Od.Ord(r, Od.Cat(Flat(_), r))
      Od.refl(r)
    case Cached.put{+ms, +f, +h, +p, +d, +prev, a, b}:
      +hs1 = Hm.Homes.set(O(), h, p, ms)
      +g1 = G.Reg.put(O(), f, h, p)
      +x = Pk.Of(G.Get(O(), f, h))
      %a : Od.Ord(Rl.Objects.all(_, r), Od.Cat(Flat(g), r))
      %b : Od.Ord(Rl.Objects.all(hs1, r), Od.Cat(Flat(_), r))
      Od.cancel(x, Rl.Objects.all(hs1, r), Od.Cat(Flat(g1), r),
        Od.then(Od.Cat(x, Rl.Objects.all(hs1, r)), Od.Cat(Pk.Of(p), Rl.Objects.all(ms, r)), Od.Cat(x, Od.Cat(Flat(g1), r)),
          (%cached.get(ms, f, h, prev) : Od.Ord(Od.Cat(Pk.Of(_), Rl.Objects.all(hs1, r)), Od.Cat(Pk.Of(p), Rl.Objects.all(ms, r))); Pk.homes.set(h, ms, p, r, d)),
          Od.then(Od.Cat(Pk.Of(p), Rl.Objects.all(ms, r)), Od.Cat(Pk.Of(p), Od.Cat(Flat(f), r)), Od.Cat(x, Od.Cat(Flat(g1), r)),
            Od.app.l(Pk.Of(p), Rl.Objects.all(ms, r), Od.Cat(Flat(f), r), cached.flat(ms, f, r, prev)),
            Od.sym(Od.Cat(x, Od.Cat(Flat(g1), r)), Od.Cat(Pk.Of(p), Od.Cat(Flat(f), r)), behind(x, Pk.Of(p), Flat(g1), Flat(f), r, put.flat(p, f, h))))))

# LAW: a pack has the functions of the homes, each once
def pack.flat(+hs: Rl.Objects(), +g: Reg(), +count: Nat, +r: O(), +c: Cached<hs, g>) -> Od.Ord(Rl.Objects.pack(hs, count, r), Od.Cat(Flat(g), r)):
  Od.then(Rl.Objects.pack(hs, count, r), Rl.Objects.all(hs, r), Od.Cat(Flat(g), r), Pk.pack.all(hs, count, r), cached.flat(hs, g, r, c))
