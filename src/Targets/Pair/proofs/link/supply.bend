# A supply hands out a number that nobody uses
# ============================================
#
# used: the numbers that somebody has. In the link these are always the keys of a tree d.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../link.bend as L
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/tree.bend as Tp
import ./every.bend as Ev
import ./tables.bend as Tb

def Tr2(-b: Bool) -> Data:
  {b == True{} : Bool}

def Fa(-b: Bool) -> Data:
  {b == False{} : Bool}

# n is none of these
def Apart(-n: U32, ns: L.Us()) -> Data:
  match ns:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      K.P2(Fa(U32.is_eq(n, k)), Apart(n, rest))

# a spare number was used once, is not used now, and is spare only once
def Spare(~V: Data, spare: L.Us(), -top: U32, -d: L.Dict(V)) -> Data:
  match spare:
    case Nil{}:
      Unit
    case Con{+n, +rest}:
      K.P2(Tr2(U32.is_lt(n, top)), K.P2(Fa(L.Dict.has(~V, d, n)), K.P2(Apart(n, rest), Spare(~V, rest, top, d))))

def below(~V: Data, top: U32, d: L.Dict(V), +k: U32) -> Bool:
  Bool.not(L.Dict.has(~V, d, k)) || U32.is_lt(k, top)

# what a supply is right for
def Free(~V: Data, s: L.Supply, -d: L.Dict(V)) -> Data:
  match s:
    case L.Supply{+top, +spare}:
      K.P2(Ev.Every(k => Tr2(below(~V, top, d, k))), Spare(~V, spare, top, d))

# Has and has not
# ---------------

def has.pick(-V: Data, c: Bool, -x: V, m: Maybe<&2, V>) -> {Maybe.is_some(&2, V, Tb.pick(V, c, Some{x}, m)) == c || Maybe.is_some(&2, V, m) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def has.add(~V: Data, +d: L.Dict(V), +n: U32, +x: V, +k: U32) -> {L.Dict.has(~V, Tr.Tree.add(~V, d, n, x), k) == U32.is_eq(n, k) || L.Dict.has(~V, d, k) : Bool}:
  %Equal.sym(Maybe<&2, V>, Tr.Tree.get(~V, Tr.Tree.add(~V, d, n, x), k), Tb.pick(V, U32.is_eq(n, k), Some{x}, Tr.Tree.get(~V, d, k)), Tb.dict.add(~V, d, n, x, k)) :
    {Maybe.is_some(&2, V, _) == U32.is_eq(n, k) || L.Dict.has(~V, d, k) : Bool}
  has.pick(V, U32.is_eq(n, k), x, Tr.Tree.get(~V, d, k))

def none.pick(-V: Data, c: Bool, m: Maybe<&2, V>) -> {Maybe.is_some(&2, V, Tb.pick(V, c, None{}, m)) == Bool.not(c) && Maybe.is_some(&2, V, m) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def has.del(~V: Data, +d: L.Dict(V), +n: U32, +k: U32) -> {L.Dict.has(~V, Tr.Tree.del(~V, d, n), k) == Bool.not(U32.is_eq(n, k)) && L.Dict.has(~V, d, k) : Bool}:
  %Equal.sym(Maybe<&2, V>, Tr.Tree.get(~V, Tr.Tree.del(~V, d, n), k), Tb.pick(V, U32.is_eq(n, k), None{}, Tr.Tree.get(~V, d, k)), Tb.dict.del(~V, d, n, k)) :
    {Maybe.is_some(&2, V, _) == Bool.not(U32.is_eq(n, k)) && L.Dict.has(~V, d, k) : Bool}
  none.pick(V, U32.is_eq(n, k), Tr.Tree.get(~V, d, k))

def or.no(a: Bool, b: Bool, ha: Fa(a), hb: Fa(b)) -> Fa(a || b):
  match a:
    case True{}:
      ha
    case False{}:
      hb

# The next number
# ---------------

def lt.self(+a: U32) -> Fa(U32.is_lt(a, a)):
  Q.le.not(a, a, Oi.u32.le_refl(a))

def or.lt(h: Bool, l: Bool, e: Tr2(Bool.not(h) || l), no: Fa(l)) -> Fa(h):
  match h l:
    case False{} _:
      {==}
    case True{} False{}:
      Equal.sym(Bool, False{}, True{}, e)
    case True{} True{}:
      no

def top.free(~V: Data, +top: U32, +d: L.Dict(V), b: Ev.Every(k => Tr2(below(~V, top, d, k)))) -> Fa(L.Dict.has(~V, d, top)):
  or.lt(L.Dict.has(~V, d, top), U32.is_lt(top, top), Ev.out(k => Tr2(below(~V, top, d, k)), b, top), lt.self(top))

# LAW: nobody uses the next number
def next(~V: Data, s: L.Supply, +d: L.Dict(V), h: Free(~V, s, d)) -> Fa(L.Dict.has(~V, d, L.Supply.next(s))):
  match s h:
    case L.Supply{+top, Nil{}} Tuple{b, _}:
      top.free(~V, top, d, b)
    case L.Supply{_, Con{_, _}} Tuple{_, Tuple{_, Tuple{no, _}}}:
      no

# Taking it
# ---------
#
# a new top, or the same one, is above all

type Two<-V: Data> is Data:
  Two{a: U32, b: U32, n: U32, d: L.Dict(V), x: V}

def Two.know(~V: Data, t: Two<V>) -> Data:
  match t:
    case Two{+a, +b, +n, +d, +x}:
      K.P2(Ev.Every(k => Tr2(below(~V, a, d, k))), K.P2(Tr2(U32.is_le(a, b)), Tr2(U32.is_lt(n, b))))

def Two.goal(~V: Data, t: Two<V>, k: U32) -> Data:
  match t:
    case Two{+a, +b, +n, +d, +x}:
      Tr2(below(~V, b, Tr.Tree.add(~V, d, n, x), k))

def add.if(c: Bool, h: Bool, -n: U32, -k: U32, -a: U32, +b: U32, e: {U32.is_eq(n, k) == c : Bool}, old: Tr2(Bool.not(h) || U32.is_lt(k, a)),
  up: Tr2(U32.is_lt(k, a)) -> Tr2(U32.is_lt(k, b)), new: Tr2(U32.is_eq(n, k)) -> Tr2(U32.is_lt(k, b))) -> Tr2(Bool.not(c || h) || U32.is_lt(k, b)):
  match c h:
    case True{} _:
      new(e)
    case False{} True{}:
      up(old)
    case False{} False{}:
      {==}

def add.at(~V: Data, +t: Two<V>, +h: Two.know(~V, t), +k: U32) -> Two.goal(~V, t, k):
  match t h:
    case Two{+a, +b, +n, +d, +x} Tuple{+old, Tuple{+le, +lt}}:
      %Equal.sym(Bool, L.Dict.has(~V, Tr.Tree.add(~V, d, n, x), k), U32.is_eq(n, k) || L.Dict.has(~V, d, k), has.add(~V, d, n, x, k)) : Tr2(Bool.not(_) || U32.is_lt(k, b))
      add.if(U32.is_eq(n, k), L.Dict.has(~V, d, k), n, k, a, b, {==}, Ev.out(j => Tr2(below(~V, a, d, j)), old, k),
        e => Q.lt.le.trans(k, a, b, e, le), e => (%Q.eq.of(n, k, e) : Tr2(U32.is_lt(_, b)); lt))

def below.add(~V: Data, +a: U32, +b: U32, +n: U32, +d: L.Dict(V), +x: V, +old: Ev.Every(k => Tr2(below(~V, a, d, k))), +le: Tr2(U32.is_le(a, b)), +lt: Tr2(U32.is_lt(n, b))) ->
  Ev.Every(k => Tr2(below(~V, b, Tr.Tree.add(~V, d, n, x), k))):
  Ev.in(~Two<V>, ~Two.know(~V), ~Two.goal(~V), ~add.at(~V), Two{a, b, n, d, x}, Tuple{old, Tuple{le, lt}})

def below.new(~V: Data, +n: U32, +top: U32, +d: L.Dict(V), +x: V, +old: Ev.Every(k => Tr2(below(~V, top, d, k))), +lt: Tr2(U32.is_lt(n, top))) ->
  Ev.Every(k => Tr2(below(~V, top, Tr.Tree.add(~V, d, n, x), k))):
  below.add(~V, top, top, n, d, x, old, Oi.u32.le_refl(top), lt)

def max.if(+a: U32, ne: Fa(U32.is_eq(a, 4294967295)), e: Either<{a == 4294967295 : U32}, {U32.is_lt(a, 4294967295) == True{} : Bool}>) -> Tr2(U32.is_lt(a, 4294967295)):
  match e:
    case Inl{e}:
      K.ft(Tr2(U32.is_lt(a, 4294967295)), Equal.trans(Bool, True{}, U32.is_eq(a, 4294967295), False{}, Equal.sym(Bool, U32.is_eq(a, 4294967295), True{}, (%Equal.sym(U32, a, 4294967295, e) : {U32.is_eq(_, 4294967295) == True{} : Bool}; {==})), ne))
    case Inr{h}:
      h

def lt.max(+a: U32, ne: Fa(U32.is_eq(a, 4294967295))) -> Tr2(U32.is_lt(a, 4294967295)):
  max.if(a, ne, Oi.u32.le_to_lt_or_eq(a, 4294967295, Or.never.le(a)))

# the spare numbers stay free when n is used, which is none of them
def spare.add(~V: Data, ns: L.Us(), +a: U32, +n: U32, +d: L.Dict(V), +x: V, h: Spare(~V, ns, a, d), ap: Apart(n, ns)) -> Spare(~V, ns, a, Tr.Tree.add(~V, d, n, x)):
  match ns h ap:
    case Nil{} _ _:
      Unit{}
    case Con{+k, +rest} Tuple{lt, Tuple{no, Tuple{kr, sr}}} Tuple{ne, nr}:
      Tuple{lt, Tuple{(%Equal.sym(Bool, L.Dict.has(~V, Tr.Tree.add(~V, d, n, x), k), U32.is_eq(n, k) || L.Dict.has(~V, d, k), has.add(~V, d, n, x, k)) : Fa(_);
          or.no(U32.is_eq(n, k), L.Dict.has(~V, d, k), ne, no)),
        Tuple{kr, spare.add(~V, rest, a, n, d, x, sr, nr)}}}

# LAW: after it was taken, the supply is right for the numbers with the new one
def take(~V: Data, s: L.Supply, +d: L.Dict(V), +x: V, h: Free(~V, s, d), +ne: Fa(U32.is_eq(L.Supply.next(s), 4294967295))) ->
  Free(~V, L.Supply.take(s), Tr.Tree.add(~V, d, L.Supply.next(s), x)):
  match s h:
    case L.Supply{+top, Nil{}} Tuple{+b, _}:
      %Equal.sym(Bool, U32.is_eq(top, 4294967295), False{}, ne) : Free(~V, L.Supply{L.Supply.up(_, top), Nil{}}, Tr.Tree.add(~V, d, top, x))
      +lt = {(%Oi.u32.inc_eq(top) : Tr2(U32.is_lt(top, _)); Oi.u32.lt_inc(top, lt.max(top, ne))) : Tr2(U32.is_lt(top, U32.inc(top)))}
      Tuple{below.add(~V, top, U32.inc(top), top, d, x, b, Or.lt.le(top, U32.inc(top), lt), lt), Unit{}}
    case L.Supply{+top, Con{+n, +rest}} Tuple{+b, Tuple{+lt, Tuple{no, Tuple{ap, sp}}}}:
      Tuple{below.new(~V, n, top, d, x, b, lt), spare.add(~V, rest, top, n, d, x, sp, ap)}

# Giving one back
# ---------------

type Three<-V: Data> is Data:
  Three{a: U32, n: U32, d: L.Dict(V)}

def Three.know(~V: Data, t: Three<V>) -> Data:
  match t:
    case Three{+a, _, +d}:
      Ev.Every(k => Tr2(below(~V, a, d, k)))

def Three.goal(~V: Data, t: Three<V>, k: U32) -> Data:
  match t:
    case Three{+a, +n, +d}:
      Tr2(below(~V, a, Tr.Tree.del(~V, d, n), k))

def del.if(c: Bool, h: Bool, -l: Bool, old: Tr2(Bool.not(h) || l)) -> Tr2(Bool.not(Bool.not(c) && h) || l):
  match c:
    case True{}:
      {==}
    case False{}:
      old

def del.at(~V: Data, +t: Three<V>, +h: Three.know(~V, t), +k: U32) -> Three.goal(~V, t, k):
  match t h:
    case Three{+a, +n, +d} +old:
      %Equal.sym(Bool, L.Dict.has(~V, Tr.Tree.del(~V, d, n), k), Bool.not(U32.is_eq(n, k)) && L.Dict.has(~V, d, k), has.del(~V, d, n, k)) : Tr2(Bool.not(_) || U32.is_lt(k, a))
      del.if(U32.is_eq(n, k), L.Dict.has(~V, d, k), U32.is_lt(k, a), Ev.out(j => Tr2(below(~V, a, d, j)), old, k))

def and.no(a: Bool, b: Bool, h: Fa(b)) -> Fa(a && b):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def spare.del(~V: Data, ns: L.Us(), +a: U32, +n: U32, +d: L.Dict(V), h: Spare(~V, ns, a, d)) -> Spare(~V, ns, a, Tr.Tree.del(~V, d, n)):
  match ns h:
    case Nil{} _:
      Unit{}
    case Con{+k, +rest} Tuple{lt, Tuple{no, Tuple{kr, sr}}}:
      Tuple{lt, Tuple{(%Equal.sym(Bool, L.Dict.has(~V, Tr.Tree.del(~V, d, n), k), Bool.not(U32.is_eq(n, k)) && L.Dict.has(~V, d, k), has.del(~V, d, n, k)) : Fa(_);
          and.no(Bool.not(U32.is_eq(n, k)), L.Dict.has(~V, d, k), no)),
        Tuple{kr, spare.del(~V, rest, a, n, d, sr)}}}

def apart.if(~V: Data, c: Bool, +n: U32, +k: U32, +d: L.Dict(V), +e: {U32.is_eq(n, k) == c : Bool}, yes: Tr2(L.Dict.has(~V, d, n)), no: Fa(L.Dict.has(~V, d, k))) -> Fa(c):
  match c:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, L.Dict.has(~V, d, n), False{}, Equal.sym(Bool, L.Dict.has(~V, d, n), True{}, yes), (%Equal.sym(U32, n, k, Q.eq.of(n, k, e)) : Fa(L.Dict.has(~V, d, _)); no))

# a number that is in use is not spare
def apart(~V: Data, ns: L.Us(), +a: U32, +n: U32, +d: L.Dict(V), h: Spare(~V, ns, a, d), +yes: Tr2(L.Dict.has(~V, d, n))) -> Apart(n, ns):
  match ns h:
    case Nil{} _:
      Unit{}
    case Con{+k, +rest} Tuple{_, Tuple{no, Tuple{_, sr}}}:
      Tuple{apart.if(~V, U32.is_eq(n, k), n, k, d, {==}, yes, no), apart(~V, rest, a, n, d, sr, yes)}

def lt.of(h: Bool, -l: Bool, e: Tr2(Bool.not(h) || l), yes: Tr2(h)) -> Tr2(l):
  match h:
    case True{}:
      e
    case False{}:
      K.ff(Tr2(l), yes)

def has.not(~V: Data, +d: L.Dict(V), +n: U32) -> Fa(L.Dict.has(~V, Tr.Tree.del(~V, d, n), n)):
  %Equal.sym(Maybe<&2, V>, Tr.Tree.get(~V, Tr.Tree.del(~V, d, n), n), None{}, Tp.del.same(~V, d, n)) : Fa(Maybe.is_some(&2, V, _))
  {==}

# LAW: a number that was in use can be given back
def give(~V: Data, s: L.Supply, +n: U32, +d: L.Dict(V), h: Free(~V, s, d), +yes: Tr2(L.Dict.has(~V, d, n))) -> Free(~V, L.Supply.give(s, n), Tr.Tree.del(~V, d, n)):
  match s h:
    case L.Supply{+top, +ns} Tuple{+b, +sp}:
      Tuple{Ev.in(~Three<V>, ~Three.know(~V), ~Three.goal(~V), ~del.at(~V), Three{top, n, d}, b),
        Tuple{lt.of(L.Dict.has(~V, d, n), U32.is_lt(n, top), Ev.out(j => Tr2(below(~V, top, d, j)), b, n), yes),
          Tuple{has.not(~V, d, n), Tuple{apart(~V, ns, top, n, d, sp, yes), spare.del(~V, ns, top, n, d, sp)}}}}

# LAW: what a number in use has can change
def put(~V: Data, s: L.Supply, +n: U32, +d: L.Dict(V), +x: V, h: Free(~V, s, d), +yes: Tr2(L.Dict.has(~V, d, n))) -> Free(~V, s, Tr.Tree.add(~V, d, n, x)):
  match s h:
    case L.Supply{+top, +ns} Tuple{+b, +sp}:
      Tuple{below.new(~V, n, top, d, x, b, lt.of(L.Dict.has(~V, d, n), U32.is_lt(n, top), Ev.out(j => Tr2(below(~V, top, d, j)), b, n), yes)),
        spare.add(~V, ns, top, n, d, x, sp, apart(~V, ns, top, n, d, sp, yes))}

def new.at(~V: Data, +u: Unit, +h: Unit, +k: U32) -> Tr2(below(~V, 0, Tr.Tree.none{}, k)):
  {==}

# LAW: at first no number is in use
def new(~V: Data) -> Free(~V, L.Supply.new(), Tr.Tree.none{}):
  Tuple{Ev.in(~Unit, ~(u => Unit), ~(u => k => Tr2(below(~V, 0, Tr.Tree.none{}, k))), ~new.at(~V), Unit{}, Unit{}), Unit{}}

# a supply that is not full gives a number that is not the last one
def not_full(~V: Data, s: L.Supply, +d: L.Dict(V), h: Free(~V, s, d), no: Fa(L.Supply.is_full(s))) -> Fa(U32.is_eq(L.Supply.next(s), 4294967295)):
  match s h:
    case L.Supply{+top, Nil{}} _:
      no
    case L.Supply{+top, Con{+n, _}} Tuple{_, Tuple{lt, _}}:
      Q.lt.ne(n, 4294967295, Q.lt.le.trans(n, top, 4294967295, lt, Or.never.le(top)))

# A full supply stays full
# ------------------------

# s is full only when t is. So when t is not full at the end of a step, no s before it was
def Since(-s: L.Supply, -t: L.Supply) -> Data:
  Tr2(Tt.so(L.Supply.is_full(s), L.Supply.is_full(t)))

def so.self(b: Bool) -> Tr2(Tt.so(b, b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def so.then(a: Bool, b: Bool, -c: Bool, h: Tr2(Tt.so(a, b)), g: Tr2(Tt.so(b, c))) -> Tr2(Tt.so(a, c)):
  match a b:
    case True{} True{}:
      g
    case True{} False{}:
      K.ff(Tr2(c), h)
    case False{} _:
      {==}

def so.not(a: Bool, -b: Bool, h: Tr2(Tt.so(a, b)), no: Fa(b)) -> Fa(a):
  match a:
    case True{}:
      Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), no)
    case False{}:
      {==}

def since.self(+s: L.Supply) -> Since(s, s):
  so.self(L.Supply.is_full(s))

def since.then(+s: L.Supply, +t: L.Supply, -u: L.Supply, a: Since(s, t), b: Since(t, u)) -> Since(s, u):
  so.then(L.Supply.is_full(s), L.Supply.is_full(t), L.Supply.is_full(u), a, b)

# LAW: not full at the end is not full before
def since.not(+s: L.Supply, -t: L.Supply, h: Since(s, t), no: Fa(L.Supply.is_full(t))) -> Fa(L.Supply.is_full(s)):
  so.not(L.Supply.is_full(s), L.Supply.is_full(t), h, no)

def up.last(b: Bool, +top: U32, e: {U32.is_eq(top, 4294967295) == b : Bool}) -> Tr2(Tt.so(b, U32.is_eq(L.Supply.up(b, top), 4294967295))):
  match b:
    case True{}:
      e
    case False{}:
      {==}

def since.take(s: L.Supply) -> Since(s, L.Supply.take(s)):
  match s:
    case L.Supply{+top, Nil{}}:
      up.last(U32.is_eq(top, 4294967295), top, {==})
    case L.Supply{+top, Con{_, _}}:
      so.self(U32.is_eq(top, 4294967295))

def since.give(s: L.Supply, -n: U32) -> Since(s, L.Supply.give(s, n)):
  match s:
    case L.Supply{+top, _}:
      so.self(U32.is_eq(top, 4294967295))

# A use with real types, so that our solver checks the templates above
def real(+s: L.Supply, +d: L.Dict(U32), +x: U32, +h: Free(~U32, s, d), +no: Fa(L.Supply.is_full(s))) ->
  K.P2(Fa(L.Dict.has(~U32, d, L.Supply.next(s))), K.P2(Free(~U32, L.Supply.take(s), Tr.Tree.add(~U32, d, L.Supply.next(s), x)), Free(~U32, L.Supply.new(), Tr.Tree.none{}))):
  Tuple{next(~U32, s, d, h), Tuple{take(~U32, s, d, x, h, not_full(~U32, s, d, h, no)), new(~U32)}}

def real.give(+s: L.Supply, +d: L.Dict(U32), +n: U32, +x: U32, +h: Free(~U32, s, d), +yes: Tr2(L.Dict.has(~U32, d, n))) ->
  K.P2(Free(~U32, L.Supply.give(s, n), Tr.Tree.del(~U32, d, n)), Free(~U32, s, Tr.Tree.add(~U32, d, n, x))):
  Tuple{give(~U32, s, n, d, h, yes), put(~U32, s, n, d, x, h, yes)}
