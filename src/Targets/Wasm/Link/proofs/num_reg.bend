# Link: the homes of a program
# ============================
#
# A program as the list of its homes in their order, each one with its object. Whatever the
# steps that made it, two programs with the same homes are one list then.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../shared/label.bend as Lb
import ../numbers.bend as Nb
import ./num_order.bend as O
import ../../../shared/proofs/label_sorted.bend as S
import ./num_func.bend as F
import ../../../../Shared/proofs/order.bend as Ord
import ../../../shared/parts.bend as Pt
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm

# Homes in their order
# --------------------

def Reg() -> Data:
  List<&2, Nb.Part>

def Obj() -> Data:
  Maybe<&2, Ob.Obj>

def home(p: Nb.Part) -> Nt.Home:
  match p:
    case Pt.Part{h, _}:
      h

def cmp(a: Nb.Part, b: Nb.Part) -> Cmp:
  Hm.Home.cmp(home(a), home(b))

def flip(+a: Nb.Part, +b: Nb.Part) -> {cmp(b, a) == Ord.flip(cmp(a, b)) : Cmp}:
  O.home.flip(home(a), home(b))

def trans(+a: Nb.Part, +b: Nb.Part, +c: Nb.Part, h: {cmp(a, b) == LT{} : Cmp}, g: {cmp(b, c) == LT{} : Cmp}) -> {cmp(a, c) == LT{} : Cmp}:
  O.home.trans(home(a), home(b), home(c), h, g)

def same(+a: Nb.Part, +b: Nb.Part, +c: Nb.Part, h: {cmp(a, b) == EQ{} : Cmp}) -> {cmp(c, a) == cmp(c, b) : Cmp}:
  Equal.sym(Cmp, cmp(c, b), cmp(c, a), F.home.same.r(home(a), home(b), home(c), h))

# Objects by their homes
# ----------------------

def Key(h: Nt.Home) -> Nb.Part:
  Pt.Part{h, Ob.Obj.empty()}

def Its(m: Maybe<&2, Nb.Part>) -> Obj():
  match m:
    case Some{Pt.Part{_, o}}:
      Some{o}
    case None{}:
      None{}

# the object of the home h
def Get(g: Reg(), +h: Nt.Home) -> Obj():
  Its(Lb.Sorted.find(~Nb.Part, ~cmp, g, Key(h)))

def its.at(c: Cmp, -x: Maybe<&2, Nb.Part>, -m: Maybe<&2, Nb.Part>) -> {Its(S.At(Nb.Part, c, x, m)) == S.At(Ob.Obj, c, Its(x), Its(m)) : Obj()}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Reg.set(g: Reg(), +h: Nt.Home, +q: Ob.Obj) -> Reg():
  Lb.Sorted.set(~Nb.Part, ~cmp, g, Pt.Part{h, q})

def Reg.cut(g: Reg(), +h: Nt.Home) -> Reg():
  Lb.Sorted.cut(~Nb.Part, ~cmp, g, Key(h))

def Is(g: Reg()) -> Data:
  S.Is(~Nb.Part, ~cmp, g)

def get.set(+g: Reg(), +h: Nt.Home, +q: Ob.Obj, +i: Nt.Home) -> {Get(Reg.set(g, h, q), i) == S.At(Ob.Obj, Hm.Home.cmp(i, h), Some{q}, Get(g, i)) : Obj()}:
  Equal.trans(Obj(), Get(Reg.set(g, h, q), i), Its(S.At(Nb.Part, cmp(Key(i), Pt.Part{h, q}), Some{Pt.Part{h, q}}, Lb.Sorted.find(~Nb.Part, ~cmp, g, Key(i)))), S.At(Ob.Obj, Hm.Home.cmp(i, h), Some{q}, Get(g, i)),
    Equal.cong(Maybe<&2, Nb.Part>, Obj(), m => Its(m), Lb.Sorted.find(~Nb.Part, ~cmp, Reg.set(g, h, q), Key(i)), S.At(Nb.Part, cmp(Key(i), Pt.Part{h, q}), Some{Pt.Part{h, q}}, Lb.Sorted.find(~Nb.Part, ~cmp, g, Key(i))),
      S.set.find(~Nb.Part, ~cmp, ~flip, ~trans, ~same, g, Pt.Part{h, q}, Key(i))),
    its.at(cmp(Key(i), Pt.Part{h, q}), Some{Pt.Part{h, q}}, Lb.Sorted.find(~Nb.Part, ~cmp, g, Key(i))))

def get.cut(+g: Reg(), +h: Nt.Home, +i: Nt.Home, e: Is(g)) -> {Get(Reg.cut(g, h), i) == S.At(Ob.Obj, Hm.Home.cmp(i, h), None{}, Get(g, i)) : Obj()}:
  Equal.trans(Obj(), Get(Reg.cut(g, h), i), Its(S.At(Nb.Part, cmp(Key(i), Key(h)), None{}, Lb.Sorted.find(~Nb.Part, ~cmp, g, Key(i)))), S.At(Ob.Obj, Hm.Home.cmp(i, h), None{}, Get(g, i)),
    Equal.cong(Maybe<&2, Nb.Part>, Obj(), m => Its(m), Lb.Sorted.find(~Nb.Part, ~cmp, Reg.cut(g, h), Key(i)), S.At(Nb.Part, cmp(Key(i), Key(h)), None{}, Lb.Sorted.find(~Nb.Part, ~cmp, g, Key(i))),
      S.cut.find(~Nb.Part, ~cmp, ~flip, ~trans, ~same, g, Key(h), Key(i), e)),
    its.at(cmp(Key(i), Key(h)), None{}, Lb.Sorted.find(~Nb.Part, ~cmp, g, Key(i))))

# Edits
# -----

# the home h has the object p now
def Reg.put(g: Reg(), +h: Nt.Home, p: Obj()) -> Reg():
  match p:
    case Some{+q}:
      Reg.set(g, h, q)
    case None{}:
      Reg.cut(g, h)

# the program g after the edits es
def Reg.edits(es: List<&2, Be.Edit<Ob.Obj>>, g: Reg()) -> Reg():
  match es:
    case Nil{}:
      g
    case Con{Be.Edit{+h, _, p}, rest}:
      Reg.edits(rest, Reg.put(g, h, p))

def put.is(p: Obj(), +g: Reg(), +h: Nt.Home, e: Is(g)) -> Is(Reg.put(g, h, p)):
  match p:
    case Some{+q}:
      S.set.is(~Nb.Part, ~cmp, ~flip, ~same, g, Pt.Part{h, q}, e)
    case None{}:
      S.cut.is(~Nb.Part, ~cmp, ~trans, g, Key(h), e)

def edits.is(es: List<&2, Be.Edit<Ob.Obj>>, +g: Reg(), e: Is(g)) -> Is(Reg.edits(es, g)):
  match es:
    case Nil{}:
      e
    case Con{Be.Edit{+h, _, +p}, rest}:
      edits.is(rest, Reg.put(g, h, p), put.is(p, g, h, e))

def get.put(p: Obj(), +g: Reg(), +h: Nt.Home, +i: Nt.Home, e: Is(g)) -> {Get(Reg.put(g, h, p), i) == S.At(Ob.Obj, Hm.Home.cmp(i, h), p, Get(g, i)) : Obj()}:
  match p:
    case Some{+q}:
      get.set(g, h, q, i)
    case None{}:
      get.cut(g, h, i, e)

# the object of the home h after the edits es, when it was m
def After(es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home, m: Obj()) -> Obj():
  match es:
    case Nil{}:
      m
    case Con{Be.Edit{i, _, p}, rest}:
      After(rest, h, S.At(Ob.Obj, Hm.Home.cmp(h, i), p, m))

# FACT: the objects after some edits
def edits.get(es: List<&2, Be.Edit<Ob.Obj>>, +g: Reg(), +i: Nt.Home, +e: Is(g)) -> {Get(Reg.edits(es, g), i) == After(es, i, Get(g, i)) : Obj()}:
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{+h, _, +p}, +rest}:
      %get.put(p, g, h, i, e) : {Get(Reg.edits(rest, Reg.put(g, h, p)), i) == After(rest, i, _) : Obj()}
      edits.get(rest, Reg.put(g, h, p), i, put.is(p, g, h, e))
