# The homes of a program
# ======================
#
# A program as the list of its homes in their order, each one with its object. Whatever the
# steps that made it, two programs with the same homes are one list then. O is the type of the
# objects of a target. Nothing here asks more of a target.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/order.bend as Ord
import ../backend.bend as Be
import ../homes.bend as Hm
import ../label.bend as Lb
import ../parts.bend as Pt
import ./home_order.bend as O
import ./label_sorted.bend as S

# Not equal
# ---------

def at.no(-A: Data, c: Cmp, -x: Maybe<&2, A>, -m: Maybe<&2, A>, h: {Cmp.is_eq(c) == False{} : Bool}) -> {S.At(A, c, x, m) == m : Maybe<&2, A>}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.ft({x == m : Maybe<&2, A>}, h)
    case GT{}:
      {==}

def not.by(b: Bool, h: {b == True{} : Bool} -> {True{} == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      h({==})
    case False{}:
      {==}

# Homes in their order
# --------------------

def Reg(-O: Data) -> Data:
  List<&2, Pt.Part<O>>

def home(-O: Data, p: Pt.Part<O>) -> Nt.Home:
  match p:
    case Pt.Part{h, _}:
      h

def cmp(-O: Data, a: Pt.Part<O>, b: Pt.Part<O>) -> Cmp:
  Hm.Home.cmp(home(O, a), home(O, b))

def flip.is(+h: Nt.Home, +i: Nt.Home, +c: Cmp, e: {Hm.Home.cmp(h, i) == c : Cmp}) -> {Hm.Home.cmp(i, h) == Ord.flip(c) : Cmp}:
  %e : {Hm.Home.cmp(i, h) == Ord.flip(_) : Cmp}
  O.home.flip(h, i)

def flip(-O: Data, +a: Pt.Part<O>, +b: Pt.Part<O>) -> {cmp(O, b, a) == Ord.flip(cmp(O, a, b)) : Cmp}:
  O.home.flip(home(O, a), home(O, b))

# Objects by their homes
# ----------------------

# the home h with its object
def Find(-O: Data, g: Reg(O), +h: Nt.Home) -> Maybe<&2, Pt.Part<O>>:
  match g:
    case Nil{}:
      None{}
    case Con{Pt.Part{+i, +o}, rest}:
      Lb.Sorted.find.if(Pt.Part<O>, Hm.Home.cmp(h, i), Pt.Part{i, o}, u => Find(O, rest, h))

def Its(-O: Data, m: Maybe<&2, Pt.Part<O>>) -> Maybe<&2, O>:
  match m:
    case Some{Pt.Part{_, o}}:
      Some{o}
    case None{}:
      None{}

# the object of the home h
def Get(-O: Data, g: Reg(O), +h: Nt.Home) -> Maybe<&2, O>:
  Its(O, Find(O, g, h))

def its.at(-O: Data, c: Cmp, -x: Maybe<&2, Pt.Part<O>>, -m: Maybe<&2, Pt.Part<O>>) -> {Its(O, S.At(Pt.Part<O>, c, x, m)) == S.At(O, c, Its(O, x), Its(O, m)) : Maybe<&2, O>}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Reg.add(-O: Data, g: Reg(O), +p: Pt.Part<O>) -> Reg(O):
  match g:
    case Nil{}:
      [p]
    case Con{+y, +rest}:
      Lb.Sorted.set.if(Pt.Part<O>, cmp(O, p, y), p, y, rest, u => Reg.add(O, rest, p))

def Reg.set(-O: Data, g: Reg(O), +h: Nt.Home, +q: O) -> Reg(O):
  Reg.add(O, g, Pt.Part{h, q})

def Reg.cut(-O: Data, g: Reg(O), +h: Nt.Home) -> Reg(O):
  match g:
    case Nil{}:
      Nil{}
    case Con{+y, +rest}:
      Lb.Sorted.cut.if(Pt.Part<O>, Hm.Home.cmp(h, home(O, y)), y, rest, u => Reg.cut(O, rest, h))

# The order
# ---------

# the home h comes before all of g, if these are in order
def Low(-O: Data, -h: Nt.Home, g: Reg(O)) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{y, _}:
      {Hm.Home.cmp(h, home(O, y)) == LT{} : Cmp}

def Is(-O: Data, g: Reg(O)) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      K.P2(Low(O, home(O, x), rest), Is(O, rest))

# one finds nothing that comes before all
def low.find(-O: Data, g: Reg(O), +h: Nt.Home, l: Low(O, h, g)) -> {Find(O, g, h) == None{} : Maybe<&2, Pt.Part<O>>}:
  match g:
    case Nil{}:
      {==}
    case Con{Pt.Part{+i, +o}, +rest}:
      %Equal.sym(Cmp, Hm.Home.cmp(h, i), LT{}, l) : {Lb.Sorted.find.if(Pt.Part<O>, _, Pt.Part{i, o}, u => Find(O, rest, h)) == None{} : Maybe<&2, Pt.Part<O>>}
      {==}

def low.trans(-O: Data, g: Reg(O), +h: Nt.Home, +i: Nt.Home, l: Low(O, h, g), e: {Hm.Home.cmp(i, h) == LT{} : Cmp}) -> Low(O, i, g):
  match g:
    case Nil{}:
      Unit{}
    case Con{+y, _}:
      O.home.trans(i, h, home(O, y), e, l)

# A thing more
# ------------

def set.if(-O: Data, c: Cmp, +x: Pt.Part<O>, +y: Pt.Part<O>, +rest: Reg(O), +z: Nt.Home, +ec: {Hm.Home.cmp(home(O, x), home(O, y)) == c : Cmp},
  ih: {Find(O, Reg.add(O, rest, x), z) == S.At(Pt.Part<O>, Hm.Home.cmp(z, home(O, x)), Some{x}, Find(O, rest, z)) : Maybe<&2, Pt.Part<O>>}) ->
  {Find(O, Lb.Sorted.set.if(Pt.Part<O>, c, x, y, rest, u => Reg.add(O, rest, x)), z) == S.At(Pt.Part<O>, Hm.Home.cmp(z, home(O, x)), Some{x}, Find(O, Con{y, rest}, z)) : Maybe<&2, Pt.Part<O>>}:
  match c x y:
    case LT{} Pt.Part{+h, +p} Pt.Part{+i, +o}:
      S.set.lt(Pt.Part<O>, Hm.Home.cmp(z, h), Hm.Home.cmp(z, i), Pt.Part{h, p}, Pt.Part{i, o}, Find(O, rest, z), e => O.home.trans(z, h, i, e, ec))
    case EQ{} Pt.Part{+h, +p} Pt.Part{+i, +o}:
      S.set.eq(Pt.Part<O>, Hm.Home.cmp(z, h), Hm.Home.cmp(z, i), Pt.Part{h, p}, Pt.Part{i, o}, Find(O, rest, z), O.home.same.r(h, i, z, ec))
    case GT{} Pt.Part{+h, +p} Pt.Part{+i, +o}:
      S.set.gt(Pt.Part<O>, Hm.Home.cmp(z, h), Hm.Home.cmp(z, i), Some{Pt.Part{h, p}}, Pt.Part{i, o}, Find(O, rest, z), Find(O, Reg.add(O, rest, Pt.Part{h, p}), z), ih,
        e => (%Equal.sym(Nt.Home, z, i, O.home.eq(z, i, e)) : {Hm.Home.cmp(_, h) == LT{} : Cmp}; flip.is(h, i, GT{}, ec)),
        e => O.home.trans(z, i, h, e, flip.is(h, i, GT{}, ec)))

# FACT: what one finds in g with x is x, and else what one found before
def set.find(-O: Data, g: Reg(O), +x: Pt.Part<O>, +z: Nt.Home) -> {Find(O, Reg.add(O, g, x), z) == S.At(Pt.Part<O>, Hm.Home.cmp(z, home(O, x)), Some{x}, Find(O, g, z)) : Maybe<&2, Pt.Part<O>>}:
  match g x:
    case Nil{} Pt.Part{+h, +p}:
      S.one(Pt.Part<O>, Hm.Home.cmp(z, h), Pt.Part{h, p})
    case Con{+y, +rest} +x0:
      set.if(O, cmp(O, x0, y), x0, y, rest, z, {==}, set.find(O, rest, x0, z))

def get.set(-O: Data, +g: Reg(O), +h: Nt.Home, +q: O, +i: Nt.Home) -> {Get(O, Reg.set(O, g, h, q), i) == S.At(O, Hm.Home.cmp(i, h), Some{q}, Get(O, g, i)) : Maybe<&2, O>}:
  Equal.trans(Maybe<&2, O>, Get(O, Reg.set(O, g, h, q), i), Its(O, S.At(Pt.Part<O>, Hm.Home.cmp(i, h), Some{Pt.Part{h, q}}, Find(O, g, i))), S.At(O, Hm.Home.cmp(i, h), Some{q}, Get(O, g, i)),
    Equal.cong(Maybe<&2, Pt.Part<O>>, Maybe<&2, O>, m => Its(O, m), Find(O, Reg.set(O, g, h, q), i), S.At(Pt.Part<O>, Hm.Home.cmp(i, h), Some{Pt.Part{h, q}}, Find(O, g, i)), set.find(O, g, Pt.Part{h, q}, i)),
    its.at(O, Hm.Home.cmp(i, h), Some{Pt.Part{h, q}}, Find(O, g, i)))

# A thing less
# ------------

def cut.if(-O: Data, c: Cmp, +h: Nt.Home, +y: Pt.Part<O>, +rest: Reg(O), +z: Nt.Home, +ec: {Hm.Home.cmp(h, home(O, y)) == c : Cmp}, +lo: Low(O, home(O, y), rest),
  ih: {Find(O, Reg.cut(O, rest, h), z) == S.At(Pt.Part<O>, Hm.Home.cmp(z, h), None{}, Find(O, rest, z)) : Maybe<&2, Pt.Part<O>>}) ->
  {Find(O, Lb.Sorted.cut.if(Pt.Part<O>, c, y, rest, u => Reg.cut(O, rest, h)), z) == S.At(Pt.Part<O>, Hm.Home.cmp(z, h), None{}, Find(O, Con{y, rest}, z)) : Maybe<&2, Pt.Part<O>>}:
  match c y:
    case LT{} Pt.Part{+i, +o}:
      S.cut.lt(Pt.Part<O>, Hm.Home.cmp(z, h), Hm.Home.cmp(z, i), Pt.Part{i, o}, Find(O, rest, z), e => (%Equal.sym(Nt.Home, z, h, O.home.eq(z, h, e)) : {Hm.Home.cmp(_, i) == LT{} : Cmp}; ec))
    case EQ{} Pt.Part{+i, +o}:
      S.cut.eq(Pt.Part<O>, Hm.Home.cmp(z, h), Hm.Home.cmp(z, i), Pt.Part{i, o}, Find(O, rest, z), O.home.same.r(h, i, z, ec),
        e => low.find(O, rest, z, (%Equal.sym(Nt.Home, z, i, O.home.eq(z, i, Equal.trans(Cmp, Hm.Home.cmp(z, i), Hm.Home.cmp(z, h), EQ{}, O.home.same.r(h, i, z, ec), e))) : Low(O, _, rest); lo)),
        e => low.find(O, rest, z, low.trans(O, rest, i, z, lo, Equal.trans(Cmp, Hm.Home.cmp(z, i), Hm.Home.cmp(z, h), LT{}, O.home.same.r(h, i, z, ec), e))))
    case GT{} Pt.Part{+i, +o}:
      S.set.gt(Pt.Part<O>, Hm.Home.cmp(z, h), Hm.Home.cmp(z, i), None{}, Pt.Part{i, o}, Find(O, rest, z), Find(O, Reg.cut(O, rest, h), z), ih,
        e => (%Equal.sym(Nt.Home, z, i, O.home.eq(z, i, e)) : {Hm.Home.cmp(_, h) == LT{} : Cmp}; flip.is(h, i, GT{}, ec)),
        e => O.home.trans(z, i, h, e, flip.is(h, i, GT{}, ec)))

# FACT: what one finds in g without h is what one found before, but not h
def cut.find(-O: Data, g: Reg(O), +h: Nt.Home, +z: Nt.Home, e: Is(O, g)) -> {Find(O, Reg.cut(O, g, h), z) == S.At(Pt.Part<O>, Hm.Home.cmp(z, h), None{}, Find(O, g, z)) : Maybe<&2, Pt.Part<O>>}:
  match g:
    case Nil{}:
      S.none(Pt.Part<O>, Hm.Home.cmp(z, h))
    case Con{+y, +rest}:
      (lo, ir) = e
      cut.if(O, Hm.Home.cmp(h, home(O, y)), h, y, rest, z, {==}, lo, cut.find(O, rest, h, z, ir))

def get.cut(-O: Data, +g: Reg(O), +h: Nt.Home, +i: Nt.Home, e: Is(O, g)) -> {Get(O, Reg.cut(O, g, h), i) == S.At(O, Hm.Home.cmp(i, h), None{}, Get(O, g, i)) : Maybe<&2, O>}:
  Equal.trans(Maybe<&2, O>, Get(O, Reg.cut(O, g, h), i), Its(O, S.At(Pt.Part<O>, Hm.Home.cmp(i, h), None{}, Find(O, g, i))), S.At(O, Hm.Home.cmp(i, h), None{}, Get(O, g, i)),
    Equal.cong(Maybe<&2, Pt.Part<O>>, Maybe<&2, O>, m => Its(O, m), Find(O, Reg.cut(O, g, h), i), S.At(Pt.Part<O>, Hm.Home.cmp(i, h), None{}, Find(O, g, i)), cut.find(O, g, h, i, e)),
    its.at(O, Hm.Home.cmp(i, h), None{}, Find(O, g, i)))

# The order stays
# ---------------

def low.set.if(-O: Data, c: Cmp, +x: Pt.Part<O>, -h: Nt.Home, +w: Pt.Part<O>, +more: Reg(O), hx: {Hm.Home.cmp(h, home(O, x)) == LT{} : Cmp}, hw: {Hm.Home.cmp(h, home(O, w)) == LT{} : Cmp}, -s: Reg(O)) ->
  Low(O, h, Lb.Sorted.set.if(Pt.Part<O>, c, x, w, more, u => s)):
  match c:
    case LT{}:
      hx
    case EQ{}:
      hx
    case GT{}:
      hw

def low.set(-O: Data, g: Reg(O), +x: Pt.Part<O>, -h: Nt.Home, hx: {Hm.Home.cmp(h, home(O, x)) == LT{} : Cmp}, l: Low(O, h, g)) -> Low(O, h, Reg.add(O, g, x)):
  match g:
    case Nil{}:
      hx
    case Con{+w, +more}:
      low.set.if(O, cmp(O, x, w), x, h, w, more, hx, l, Reg.add(O, more, x))

def set.is.if(-O: Data, c: Cmp, +x: Pt.Part<O>, +y: Pt.Part<O>, +rest: Reg(O), +ec: {Hm.Home.cmp(home(O, x), home(O, y)) == c : Cmp}, +lo: Low(O, home(O, y), rest), ir: Is(O, rest), ih: Is(O, Reg.add(O, rest, x))) ->
  Is(O, Lb.Sorted.set.if(Pt.Part<O>, c, x, y, rest, u => Reg.add(O, rest, x))):
  match c:
    case LT{}:
      (ec, (lo, ir))
    case EQ{}:
      ((%Equal.sym(Nt.Home, home(O, x), home(O, y), O.home.eq(home(O, x), home(O, y), ec)) : Low(O, _, rest); lo), ir)
    case GT{}:
      (low.set(O, rest, x, home(O, y), flip.is(home(O, x), home(O, y), GT{}, ec), lo), ih)

# FACT: a list in order with x is in order
def set.is(-O: Data, g: Reg(O), +x: Pt.Part<O>, e: Is(O, g)) -> Is(O, Reg.add(O, g, x)):
  match g:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{+y, +rest}:
      (lo, +ir) = e
      set.is.if(O, cmp(O, x, y), x, y, rest, {==}, lo, ir, set.is(O, rest, x, ir))

def low.cut.if(-O: Data, c: Cmp, +h: Nt.Home, +w: Pt.Part<O>, +more: Reg(O), hw: {Hm.Home.cmp(h, home(O, w)) == LT{} : Cmp}, lo: Low(O, home(O, w), more), -s: Reg(O)) ->
  Low(O, h, Lb.Sorted.cut.if(Pt.Part<O>, c, w, more, u => s)):
  match c:
    case LT{}:
      hw
    case EQ{}:
      low.trans(O, more, home(O, w), h, lo, hw)
    case GT{}:
      hw

def low.cut(-O: Data, g: Reg(O), +i: Nt.Home, +h: Nt.Home, l: Low(O, h, g), e: Is(O, g)) -> Low(O, h, Reg.cut(O, g, i)):
  match g:
    case Nil{}:
      Unit{}
    case Con{+w, +more}:
      (lo, _) = e
      low.cut.if(O, Hm.Home.cmp(i, home(O, w)), h, w, more, l, lo, Reg.cut(O, more, i))

def cut.is.if(-O: Data, c: Cmp, +h: Nt.Home, +y: Pt.Part<O>, +rest: Reg(O), lo: Low(O, home(O, y), rest), +ir: Is(O, rest), ih: Is(O, Reg.cut(O, rest, h))) ->
  Is(O, Lb.Sorted.cut.if(Pt.Part<O>, c, y, rest, u => Reg.cut(O, rest, h))):
  match c:
    case LT{}:
      (lo, ir)
    case EQ{}:
      ir
    case GT{}:
      (low.cut(O, rest, h, home(O, y), lo, ir), ih)

# FACT: a list in order without h is in order
def cut.is(-O: Data, g: Reg(O), +h: Nt.Home, e: Is(O, g)) -> Is(O, Reg.cut(O, g, h)):
  match g:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (lo, +ir) = e
      cut.is.if(O, Hm.Home.cmp(h, home(O, y)), h, y, rest, lo, ir, cut.is(O, rest, h, ir))

# Edits
# -----

# the home h has the object p now
def Reg.put(-O: Data, g: Reg(O), +h: Nt.Home, p: Maybe<&2, O>) -> Reg(O):
  match p:
    case Some{+q}:
      Reg.set(O, g, h, q)
    case None{}:
      Reg.cut(O, g, h)

# the program g after the edits es
def Reg.edits(-O: Data, es: List<&2, Be.Edit<O>>, g: Reg(O)) -> Reg(O):
  match es:
    case Nil{}:
      g
    case Con{Be.Edit{+h, _, p}, rest}:
      Reg.edits(O, rest, Reg.put(O, g, h, p))

def put.is(-O: Data, p: Maybe<&2, O>, +g: Reg(O), +h: Nt.Home, e: Is(O, g)) -> Is(O, Reg.put(O, g, h, p)):
  match p:
    case Some{+q}:
      set.is(O, g, Pt.Part{h, q}, e)
    case None{}:
      cut.is(O, g, h, e)

def edits.is(-O: Data, es: List<&2, Be.Edit<O>>, +g: Reg(O), e: Is(O, g)) -> Is(O, Reg.edits(O, es, g)):
  match es:
    case Nil{}:
      e
    case Con{Be.Edit{+h, _, +p}, rest}:
      edits.is(O, rest, Reg.put(O, g, h, p), put.is(O, p, g, h, e))

def get.put(-O: Data, p: Maybe<&2, O>, +g: Reg(O), +h: Nt.Home, +i: Nt.Home, e: Is(O, g)) -> {Get(O, Reg.put(O, g, h, p), i) == S.At(O, Hm.Home.cmp(i, h), p, Get(O, g, i)) : Maybe<&2, O>}:
  match p:
    case Some{+q}:
      get.set(O, g, h, q, i)
    case None{}:
      get.cut(O, g, h, i, e)

# the object of the home h after the edits es, when it was m
def After(-O: Data, es: List<&2, Be.Edit<O>>, +h: Nt.Home, m: Maybe<&2, O>) -> Maybe<&2, O>:
  match es:
    case Nil{}:
      m
    case Con{Be.Edit{i, _, p}, rest}:
      After(O, rest, h, S.At(O, Hm.Home.cmp(h, i), p, m))

# FACT: the objects after some edits
def edits.get(-O: Data, es: List<&2, Be.Edit<O>>, +g: Reg(O), +i: Nt.Home, +e: Is(O, g)) -> {Get(O, Reg.edits(O, es, g), i) == After(O, es, i, Get(O, g, i)) : Maybe<&2, O>}:
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{+h, _, +p}, +rest}:
      %get.put(O, p, g, h, i, e) : {Get(O, Reg.edits(O, rest, Reg.put(O, g, h, p)), i) == After(O, rest, i, _) : Maybe<&2, O>}
      edits.get(O, rest, Reg.put(O, g, h, p), i, put.is(O, p, g, h, e))

# The same homes
# --------------

# one finds x itself in g
def Has(-O: Data, -g: Reg(O), -x: Pt.Part<O>) -> Data:
  {Find(O, g, home(O, x)) == Some{x} : Maybe<&2, Pt.Part<O>>}

# x comes before each of g
def lows(-O: Data, g: Reg(O), +x: Pt.Part<O>, +l: Low(O, home(O, x), g), e: Is(O, g)) -> S.All(Pt.Part<O>, g, y => {cmp(O, x, y) == LT{} : Cmp}):
  match g:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (lo, ir) = e
      (l, lows(O, rest, x, low.trans(O, rest, home(O, y), home(O, x), lo, l), ir))

# what comes after x, the first of a list, is in the rest or not at all
def after(-O: Data, +x: Pt.Part<O>, +rest: Reg(O), +z: Nt.Home, l: {Hm.Home.cmp(home(O, x), z) == LT{} : Cmp}) -> {Find(O, Con{x, rest}, z) == Find(O, rest, z) : Maybe<&2, Pt.Part<O>>}:
  match x:
    case Pt.Part{+h, +o}:
      %Equal.sym(Cmp, Hm.Home.cmp(z, h), GT{}, flip.is(h, z, LT{}, l)) : {Lb.Sorted.find.if(Pt.Part<O>, _, Pt.Part{h, o}, u => Find(O, rest, z)) == Find(O, rest, z) : Maybe<&2, Pt.Part<O>>}
      {==}

def self.tail(-O: Data, zs: Reg(O), +x: Pt.Part<O>, +ys: Reg(O), l: S.All(Pt.Part<O>, zs, z => {cmp(O, x, z) == LT{} : Cmp}), h: S.All(Pt.Part<O>, zs, z => Has(O, ys, z))) -> S.All(Pt.Part<O>, zs, z => Has(O, Con{x, ys}, z)):
  match zs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      (lz, lr) = l
      (hz, hr) = h
      ((%Equal.sym(Maybe<&2, Pt.Part<O>>, Find(O, Con{x, ys}, home(O, z)), Find(O, ys, home(O, z)), after(O, x, ys, home(O, z), lz)) : {_ == Some{z} : Maybe<&2, Pt.Part<O>>}; hz),
       self.tail(O, rest, x, ys, lr, hr))

def self.head(-O: Data, x: Pt.Part<O>, -rest: Reg(O)) -> Has(O, Con{x, rest}, x):
  match x:
    case Pt.Part{+h, +o}:
      %Equal.sym(Cmp, Hm.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {Lb.Sorted.find.if(Pt.Part<O>, _, Pt.Part{h, o}, u => Find(O, rest, h)) == Some{Pt.Part{h, o}} : Maybe<&2, Pt.Part<O>>}
      {==}

# FACT: one finds each home of a list in order
def self.all(-O: Data, g: Reg(O), e: Is(O, g)) -> S.All(Pt.Part<O>, g, x => Has(O, g, x)):
  match g:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (lo, +hr) = e
      (self.head(O, x, rest), self.tail(O, rest, x, rest, lows(O, rest, x, lo, hr), self.all(O, rest, hr)))

def tails(-O: Data, zs: Reg(O), +x: Pt.Part<O>, +ys: Reg(O), l: S.All(Pt.Part<O>, zs, z => {cmp(O, x, z) == LT{} : Cmp}), h: S.All(Pt.Part<O>, zs, z => Has(O, Con{x, ys}, z))) -> S.All(Pt.Part<O>, zs, z => Has(O, ys, z)):
  match zs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      (lz, lr) = l
      (hz, hr) = h
      ((%after(O, x, ys, home(O, z), lz) : {_ == Some{z} : Maybe<&2, Pt.Part<O>>}; hz), tails(O, rest, x, ys, lr, hr))

def head.eq(-O: Data, c: Cmp, +x: Pt.Part<O>, +y: Pt.Part<O>, +xs: Reg(O), +ys: Reg(O), e: {Hm.Home.cmp(home(O, x), home(O, y)) == c : Cmp}, hx: Has(O, Con{y, ys}, x), hy: Has(O, Con{x, xs}, y)) -> {y == x : Pt.Part<O>}:
  match c x y:
    case LT{} Pt.Part{+h, +p} Pt.Part{+i, +o}:
      K.none.some(Pt.Part<O>, {Pt.Part{i, o} == Pt.Part{h, p} : Pt.Part<O>}, Pt.Part{h, p}, (%e : {Lb.Sorted.find.if(Pt.Part<O>, _, Pt.Part{i, o}, u => Find(O, ys, h)) == Some{Pt.Part{h, p}} : Maybe<&2, Pt.Part<O>>}; hx))
    case EQ{} Pt.Part{+h, +p} Pt.Part{+i, +o}:
      K.some.inj(Pt.Part<O>, Pt.Part{i, o}, Pt.Part{h, p}, (%e : {Lb.Sorted.find.if(Pt.Part<O>, _, Pt.Part{i, o}, u => Find(O, ys, h)) == Some{Pt.Part{h, p}} : Maybe<&2, Pt.Part<O>>}; hx))
    case GT{} Pt.Part{+h, +p} Pt.Part{+i, +o}:
      K.none.some(Pt.Part<O>, {Pt.Part{i, o} == Pt.Part{h, p} : Pt.Part<O>}, Pt.Part{i, o}, (%flip.is(h, i, GT{}, e) : {Lb.Sorted.find.if(Pt.Part<O>, _, Pt.Part{h, p}, u => Find(O, xs, i)) == Some{Pt.Part{i, o}} : Maybe<&2, Pt.Part<O>>}; hy))

# FACT: two lists in order in which one finds the same things are one list
def ext(-O: Data, xs: Reg(O), ys: Reg(O), ix: Is(O, xs), iy: Is(O, ys), hx: S.All(Pt.Part<O>, xs, x => Has(O, ys, x)), hy: S.All(Pt.Part<O>, ys, y => Has(O, xs, y))) -> {xs == ys : Reg(O)}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys2}:
      (h, _) = hy
      K.none.some(Pt.Part<O>, {Nil{} == Con{y, ys2} : Reg(O)}, y, h)
    case Con{+x, +xs2} Nil{}:
      (h, _) = hx
      K.none.some(Pt.Part<O>, {Con{x, xs2} == Nil{} : Reg(O)}, x, h)
    case Con{+x, +xs2} Con{+y, +ys2}:
      (+lx, +ix2) = ix
      (+ly, +iy2) = iy
      (hx1, hx2) = hx
      (hy1, hy2) = hy
      +e = head.eq(O, cmp(O, x, y), x, y, xs2, ys2, {==}, hx1, hy1)
      %Equal.sym(Pt.Part<O>, y, x, e) : {Con{x, xs2} == Con{_, ys2} : Reg(O)}
      Equal.cong(Reg(O), Reg(O), l => Con{x, l}, xs2, ys2, ext(O, xs2, ys2, ix2, iy2,
        tails(O, xs2, x, ys2, lows(O, xs2, x, lx, ix2), (%e : S.All(Pt.Part<O>, xs2, z => Has(O, Con{_, ys2}, z)); hx2)),
        tails(O, ys2, x, xs2, lows(O, ys2, x, (%e : Low(O, home(O, _), ys2); ly), iy2), hy2)))

# FACT: a home of a program finds its object there
def has.get(-O: Data, g: Reg(O), +h: Nt.Home, -o: O, e: Has(O, g, Pt.Part{h, o})) -> {Get(O, g, h) == Some{o} : Maybe<&2, O>}:
  Equal.cong(Maybe<&2, Pt.Part<O>>, Maybe<&2, O>, m => Its(O, m), Find(O, g, h), Some{Pt.Part{h, o}}, e)

def has.if(-O: Data, c: Cmp, +h: Nt.Home, +i: Nt.Home, +q: O, +o: O, -m: Maybe<&2, Pt.Part<O>>, ec: {Hm.Home.cmp(h, i) == c : Cmp}, e: {Its(O, Lb.Sorted.find.if(Pt.Part<O>, c, Pt.Part{i, q}, u => m)) == Some{o} : Maybe<&2, O>},
  more: ({Its(O, m) == Some{o} : Maybe<&2, O>} -> {m == Some{Pt.Part{h, o}} : Maybe<&2, Pt.Part<O>>})) -> {Lb.Sorted.find.if(Pt.Part<O>, c, Pt.Part{i, q}, u => m) == Some{Pt.Part{h, o}} : Maybe<&2, Pt.Part<O>>}:
  match c:
    case LT{}:
      K.none.some(O, {None{} == Some{Pt.Part{h, o}} : Maybe<&2, Pt.Part<O>>}, o, e)
    case EQ{}:
      %K.some.inj(O, q, o, e) : {Some{Pt.Part{i, q}} == Some{Pt.Part{h, _}} : Maybe<&2, Pt.Part<O>>}
      %Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : {Some{Pt.Part{i, q}} == Some{Pt.Part{_, q}} : Maybe<&2, Pt.Part<O>>}
      {==}
    case GT{}:
      more(e)

# FACT: and the other way round
def get.has(-O: Data, g: Reg(O), +h: Nt.Home, +o: O, e: {Get(O, g, h) == Some{o} : Maybe<&2, O>}) -> Has(O, g, Pt.Part{h, o}):
  match g:
    case Nil{}:
      K.none.some(O, {None{} == Some{Pt.Part{h, o}} : Maybe<&2, Pt.Part<O>>}, o, e)
    case Con{Pt.Part{+i, +q}, +rest}:
      has.if(O, Hm.Home.cmp(h, i), h, i, q, o, Find(O, rest, h), {==}, e, a => get.has(O, rest, h, o, a))

def set.all.if(-O: Data, c: Cmp, +x: Pt.Part<O>, +y: Pt.Part<O>, +rest: Reg(O), -s: Reg(O), -p: Pt.Part<O> -> Data, hx: p(x), hy: p(y), hr: S.All(Pt.Part<O>, rest, p), hs: S.All(Pt.Part<O>, s, p)) ->
  S.All(Pt.Part<O>, Lb.Sorted.set.if(Pt.Part<O>, c, x, y, rest, u => s), p):
  match c:
    case LT{}:
      (hx, (hy, hr))
    case EQ{}:
      (hx, hr)
    case GT{}:
      (hy, hs)

# FACT: what holds of x and of all of g holds of all of g with x
def set.all(-O: Data, g: Reg(O), +x: Pt.Part<O>, -p: Pt.Part<O> -> Data, +hx: p(x), h: S.All(Pt.Part<O>, g, p)) -> S.All(Pt.Part<O>, Reg.add(O, g, x), p):
  match g:
    case Nil{}:
      (hx, Unit{})
    case Con{+y, +rest}:
      (hy, +hr) = h
      set.all.if(O, cmp(O, x, y), x, y, rest, Reg.add(O, rest, x), p, hx, hy, hr, set.all(O, rest, x, p, hx, hr))

def cut.all.if(-O: Data, c: Cmp, +y: Pt.Part<O>, +rest: Reg(O), -s: Reg(O), -p: Pt.Part<O> -> Data, hy: p(y), hr: S.All(Pt.Part<O>, rest, p), hs: S.All(Pt.Part<O>, s, p)) -> S.All(Pt.Part<O>, Lb.Sorted.cut.if(Pt.Part<O>, c, y, rest, u => s), p):
  match c:
    case LT{}:
      (hy, hr)
    case EQ{}:
      hr
    case GT{}:
      (hy, hs)

# FACT: what holds of all of g holds of all of g without h
def cut.all(-O: Data, g: Reg(O), +h: Nt.Home, -p: Pt.Part<O> -> Data, a: S.All(Pt.Part<O>, g, p)) -> S.All(Pt.Part<O>, Reg.cut(O, g, h), p):
  match g:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (hy, +hr) = a
      cut.all.if(O, Hm.Home.cmp(h, home(O, y)), y, rest, Reg.cut(O, rest, h), p, hy, hr, cut.all(O, rest, h, p, hr))
