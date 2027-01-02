# selection: an element of a tree of values
# =========================================
#
# What Flow finds in an array of 2^k elements, when it asks for n elements and the element i.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./sim_spec.bend as Ss
import ./walk_val.bend as W
import ./tree_num.bend as Tn
import ./tree_flow.bend as Tf
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/arith.bend as A

# Numbers
# -------

def half.twice(+n: Nat) -> {Nt.Nat.half(Nat.double(n)) == n : Nat}:
  %Tn.half.same(Nat.double(n)) : {_ == n : Nat}
  Dou.half.double(n)

# n is even, and not 0
def Half.when(+n: Nat, +h: Nat) -> Bool:
  Nat.is_lt(0n, h) && Nat.is_eq(n, Nat.double(h))

def half.is(+n: Nat, +h: Nat) -> {Fl.Half.is(n, h) == Half.when(n, h) : Bool}:
  Equal.cong(Nat, Bool, x => Nat.is_lt(0n, h) && Nat.is_eq(n, x), Nat.add(h, h), Nat.double(h), L.twice(h))

def half.yes(+p: Nat) -> K.Yes(Fl.Half.is(Nat.double(W.Size(p)), W.Size(p))):
  %Equal.sym(Bool, Fl.Half.is(Nat.double(W.Size(p)), W.Size(p)), Half.when(Nat.double(W.Size(p)), W.Size(p)), half.is(Nat.double(W.Size(p)), W.Size(p))) : K.Yes(_)
  K.and.i(Nat.is_lt(0n, W.Size(p)), Nat.is_eq(Nat.double(W.Size(p)), Nat.double(W.Size(p))), By.nat(W.Size(p), h => @e: K.Yes(Nat.is_le(1n, h)) -> K.Yes(Nat.is_lt(0n, h)), e => e, _ => e => {==})(Tn.size.some(p)), K.eq.refl(Nat.double(W.Size(p))))

# n is no size of 1 + p levels: it has no half, or its half is no size of p levels
def Odd(+n: Nat, +p: Nat) -> Data:
  Gc.Alt(K.No(Fl.Half.is(n, Nt.Nat.half(n))), K.No(Nat.is_eq(Nt.Nat.half(n), W.Size(p))))

def odd(+n: Nat, +p: Nat, +no: K.No(Nat.is_eq(n, Nat.double(W.Size(p))))) -> Odd(n, p):
  By.bool.of(Fl.Half.is(n, Nt.Nat.half(n)), b => Odd(n, p), +e => (+h = Nt.Nat.half(n); +g = {Equal.trans(Bool, Half.when(n, h), Fl.Half.is(n, h), True{}, Equal.sym(Bool, Fl.Half.is(n, h), Half.when(n, h), half.is(n, h)), e) : K.Yes(Half.when(n, h))}; Inr{By.bool.of(Nat.is_eq(h, W.Size(p)), c => K.No(Nat.is_eq(h, W.Size(p))), +e2 => Empty.absurd(K.No(Nat.is_eq(h, W.Size(p))), K.ft(Empty, (%no : {True{} == _ : Bool}; Equal.sym(Bool, Nat.is_eq(n, Nat.double(W.Size(p))), True{}, (%Equal.trans(Nat, n, Nat.double(h), Nat.double(W.Size(p)), K.eq.nat(n, Nat.double(h), K.and.r(Nat.is_lt(0n, h), Nat.is_eq(n, Nat.double(h)), g)), (%K.eq.nat(h, W.Size(p), e2) : {Nat.double(h) == Nat.double(_) : Nat}; {==})) : K.Yes(Nat.is_eq(n, _)); K.eq.refl(n)))))), e2 => e2)}), e => Inl{e})

def twice.lt(+i: Nat, +s: Nat, +lt: Tn.Lt(i, Nat.double(s)), +ge: K.No(Nat.is_lt(i, s))) -> Tn.Lt(Nat.sub(i, s), s):
  +le = {K.lt.not(i, s, ge) : K.Yes(Nat.is_le(s, i))}
  +e = {K.le.sub(s, i, le) : {Nat.add(s, Nat.sub(i, s)) == i : Nat}}
  A.lt.cut(s, Nat.sub(i, s), s, (%Equal.sym(Nat, Nat.add(s, Nat.sub(i, s)), i, e) : Tn.Lt(_, Nat.add(s, s)); %Equal.sym(Nat, Nat.add(s, s), Nat.double(s), L.twice(s)) : Tn.Lt(i, _); lt))

def ge.cancel(s: Nat, +a: Nat, +b: Nat, h: K.No(Nat.is_lt(Nat.add(s, a), Nat.add(s, b)))) -> K.No(Nat.is_lt(a, b)):
  match s:
    case 0n:
      h
    case 1n+p:
      ge.cancel(p, a, b, h)

def big(+i: Nat, +s: Nat, +ge: K.No(Nat.is_lt(i, Nat.double(s)))) -> K.No(Nat.is_lt(i, s)):
  By.bool.of(Nat.is_lt(i, s), c => K.No(Nat.is_lt(i, s)), +e => K.ft(K.No(Nat.is_lt(i, s)), (%K.lt.le.lt(i, s, Nat.double(s), e, A.le.double(s)) : {_ == False{} : Bool}; ge)), e => e)

def twice.ge(+i: Nat, +s: Nat, +ge: K.No(Nat.is_lt(i, Nat.double(s)))) -> K.No(Nat.is_lt(Nat.sub(i, s), s)):
  +le = {K.lt.not(i, s, big(i, s, ge)) : K.Yes(Nat.is_le(s, i))}
  +e = {K.le.sub(s, i, le) : {Nat.add(s, Nat.sub(i, s)) == i : Nat}}
  ge.cancel(s, Nat.sub(i, s), s, (%Equal.sym(Nat, Nat.add(s, Nat.sub(i, s)), i, e) : K.No(Nat.is_lt(_, Nat.add(s, s))); %Equal.sym(Nat, Nat.add(s, s), Nat.double(s), L.twice(s)) : K.No(Nat.is_lt(i, _)); ge))

def Same(+a: Fl.Val, +c: Fl.Val, r: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  r

def Fst(+a: Fl.Val, +c: Fl.Val, r: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  Maybe.map(&2, Fl.Val, Fl.Val, y => W.Node(y, c), r)

def Snd(+a: Fl.Val, +c: Fl.Val, r: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  Maybe.map(&2, Fl.Val, Fl.Val, y => W.Node(a, y), r)

# Look
# ----

# the numbers do not fit
def look.both.none(+b: Bool, +c: Bool, +x: Fl.Val, +y: Fl.Val, r: Maybe<&2, Fl.Val>, q: Maybe<&2, Fl.Val>, e: {r == None{} : Maybe<&2, Fl.Val>}, f: {q == None{} : Maybe<&2, Fl.Val>}) -> {Fl.Val.when(b, Fl.Pick.val(c, Same(x, y, r), Same(x, y, q))) == None{} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, r, None{}, e) : {Fl.Val.when(b, Fl.Pick.val(c, Same(x, y, _), Same(x, y, q))) == None{} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, q, None{}, f) : {Fl.Val.when(b, Fl.Pick.val(c, Same(x, y, None{}), Same(x, y, _))) == None{} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Pick.val(c, None{}, None{}), None{}, Tf.pick.none(c)) : {Fl.Val.when(b, _) == None{} : Maybe<&2, Fl.Val>}
  Tf.when.none(b)

def look.leaf.size(+e: Fl.Val, +n: Nat, +i: Nat, no: K.No(Nat.is_eq(n, 1n))) -> {Fl.Val.look(W.Leaf(e), n, i) == None{} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Bool, Nat.is_eq(n, 1n), False{}, no) : {Fl.Val.when(_ && Nat.is_eq(i, 0n) && Fl.Val.is_data(e), Some{e}) == None{} : Maybe<&2, Fl.Val>}
  {==}

def look.size(k: Nat, t: W.Tr, +ist: K.Yes(W.Tr.is(k, t)), +n: Nat, +i: Nat, +no: K.No(Nat.is_eq(n, W.Size(k)))) -> {Fl.Val.look(W.Tr.val(t), n, i) == None{} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n W.Tr.leaf{+e}:
      look.leaf.size(e, n, i, no)
    case 1n+(+p) W.Tr.node{+a, +b}:
      +t1 = Fl.Val.look(W.Tr.val(b), Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)))
      {\{Inl: e2 => (%Equal.sym(Bool, Fl.Half.is(n, Nt.Nat.half(n)), False{}, e2) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Same(W.Tr.val(a), W.Tr.val(b), Fl.Val.look(W.Tr.val(a), Nt.Nat.half(n), i)), Same(W.Tr.val(a), W.Tr.val(b), t1))) == None{} : Maybe<&2, Fl.Val>}; {==}); \{Inr: +e2 => look.both.none(Fl.Half.is(n, Nt.Nat.half(n)), Nat.is_lt(i, Nt.Nat.half(n)), W.Tr.val(a), W.Tr.val(b), Fl.Val.look(W.Tr.val(a), Nt.Nat.half(n), i), t1, look.size(p, a, K.and.l(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nt.Nat.half(n), i, e2), look.size(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), e2)); \{}}} : @o2: Odd(n, p) -> {Fl.Val.look(W.Node(W.Tr.val(a), W.Tr.val(b)), n, i) == None{} : Maybe<&2, Fl.Val>}}(odd(n, p, no))
    case 0n W.Tr.node{_, _}:
      K.ff({Fl.Val.look(W.Tr.val(t), n, i) == None{} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(_) W.Tr.leaf{_}:
      K.ff({Fl.Val.look(W.Tr.val(t), n, i) == None{} : Maybe<&2, Fl.Val>}, ist)

# n is the size: the halves have their own
def look.even(+p: Nat, +x: Fl.Val, +y: Fl.Val, +i: Nat, +c: Bool, +e: {Nat.is_lt(i, W.Size(p)) == c : Bool}) -> {Fl.Val.look(W.Node(x, y), Nat.double(W.Size(p)), i) == Fl.Pick.val(c, Same(x, y, Fl.Val.look(x, W.Size(p), i)), Same(x, y, Fl.Val.look(y, W.Size(p), Nat.sub(i, W.Size(p))))) : Maybe<&2, Fl.Val>}:
  -t4 = Nat.double(W.Size(p))
  -t3 = Same(x, y, Fl.Val.look(x, W.Size(p), i))
  -t2 = Same(x, y, Fl.Val.look(y, W.Size(p), Nat.sub(i, W.Size(p))))
  -t1 = Fl.Pick.val(c, t3, t2)
  %Equal.sym(Nat, Nt.Nat.half(t4), W.Size(p), half.twice(W.Size(p))) : {Fl.Val.when(Fl.Half.is(t4, _), Fl.Pick.val(Nat.is_lt(i, _), Same(x, y, Fl.Val.look(x, _, i)), Same(x, y, Fl.Val.look(y, _, Nat.sub(i, _))))) == t1 : Maybe<&2, Fl.Val>}
  %Equal.sym(Bool, Fl.Half.is(t4, W.Size(p)), True{}, half.yes(p)) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, W.Size(p)), t3, t2)) == t1 : Maybe<&2, Fl.Val>}
  %Equal.sym(Bool, Nat.is_lt(i, W.Size(p)), c, e) : {Fl.Pick.val(_, t3, t2) == t1 : Maybe<&2, Fl.Val>}
  {==}

def look.out(k: Nat, t: W.Tr, +ist: K.Yes(W.Tr.is(k, t)), +i: Nat, +no: K.No(Nat.is_lt(i, W.Size(k)))) -> {Fl.Val.look(W.Tr.val(t), W.Size(k), i) == None{} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n W.Tr.leaf{+e}:
      By.nat(i, i2 => @no2: K.No(Nat.is_lt(i2, 1n)) -> {Fl.Val.look(W.Leaf(e), 1n, i2) == None{} : Maybe<&2, Fl.Val>}, no2 => K.ft({Fl.Val.look(W.Leaf(e), 1n, 0n) == None{} : Maybe<&2, Fl.Val>}, no2), _ => no2 => {==})(no)
    case 1n+(+p) W.Tr.node{+a, +b}:
      %look.both.none(True{}, False{}, W.Tr.val(a), W.Tr.val(b), None{}, Fl.Val.look(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p))), {==}, look.out(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nat.sub(i, W.Size(p)), twice.ge(i, W.Size(p), no))) : {Fl.Val.look(W.Node(W.Tr.val(a), W.Tr.val(b)), Nat.double(W.Size(p)), i) == _ : Maybe<&2, Fl.Val>}
      look.even(p, W.Tr.val(a), W.Tr.val(b), i, False{}, big(i, W.Size(p), no))
    case 0n W.Tr.node{_, _}:
      K.ff({Fl.Val.look(W.Tr.val(t), W.Size(0n), i) == None{} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(+p) W.Tr.leaf{_}:
      K.ff({Fl.Val.look(W.Tr.val(t), W.Size(1n+p), i) == None{} : Maybe<&2, Fl.Val>}, ist)

def at.if(c: Bool, +x: Fl.Val, +y: Fl.Val, +a: Fl.Val, +b: Fl.Val, +r: Maybe<&2, Fl.Val>, +q: Maybe<&2, Fl.Val>, one: K.Yes(c) -> {r == Some{x} : Maybe<&2, Fl.Val>}, two: K.No(c) -> {q == Some{y} : Maybe<&2, Fl.Val>}) -> {Fl.Pick.val(c, Same(a, b, r), Same(a, b, q)) == Some{W.At.if(c, x, y)} : Maybe<&2, Fl.Val>}:
  match c:
    case True{}:
      one({==})
    case False{}:
      two({==})

def look.hit(k: Nat, t: W.Tr, +ist: K.Yes(W.Tr.is(k, t)), +i: Nat, +lt: Tn.Lt(i, W.Size(k))) -> {Fl.Val.look(W.Tr.val(t), W.Size(k), i) == Some{W.Tr.at(k, t, i)} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n W.Tr.leaf{+e}:
      By.nat(i, i2 => @lt2: Tn.Lt(i2, 1n) -> {Fl.Val.look(W.Leaf(e), 1n, i2) == Some{e} : Maybe<&2, Fl.Val>}, lt2 => (%Equal.sym(Bool, Fl.Val.is_data(e), True{}, K.and.r(Fl.Val.is_term(e), Fl.Val.is_data(e), ist)) : {Fl.Val.when(_, Some{e}) == Some{e} : Maybe<&2, Fl.Val>}; {==}), +p2 => lt2 => K.lt.zero({Fl.Val.look(W.Leaf(e), 1n, 1n+p2) == Some{e} : Maybe<&2, Fl.Val>}, p2, lt2))(lt)
    case 1n+(+p) W.Tr.node{+a, +b}:
      %at.if(Nat.is_lt(i, W.Size(p)), W.Tr.at(p, a, i), W.Tr.at(p, b, Nat.sub(i, W.Size(p))), W.Tr.val(a), W.Tr.val(b), Fl.Val.look(W.Tr.val(a), W.Size(p), i), Fl.Val.look(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p))),
          +g => look.hit(p, a, K.and.l(W.Tr.is(p, a), W.Tr.is(p, b), ist), i, g), g => look.hit(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nat.sub(i, W.Size(p)), twice.lt(i, W.Size(p), lt, g))) : {Fl.Val.look(W.Node(W.Tr.val(a), W.Tr.val(b)), Nat.double(W.Size(p)), i) == _ : Maybe<&2, Fl.Val>}
      look.even(p, W.Tr.val(a), W.Tr.val(b), i, Nat.is_lt(i, W.Size(p)), {==})
    case 0n W.Tr.node{_, _}:
      K.ff({Fl.Val.look(W.Tr.val(t), W.Size(0n), i) == Some{W.Tr.at(0n, t, i)} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(+p) W.Tr.leaf{_}:
      K.ff({Fl.Val.look(W.Tr.val(t), W.Size(1n+p), i) == Some{W.Tr.at(1n+p, t, i)} : Maybe<&2, Fl.Val>}, ist)

# Write
# -----

# the numbers do not fit
def put.both.none(+b: Bool, +c: Bool, +x: Fl.Val, +y: Fl.Val, r: Maybe<&2, Fl.Val>, q: Maybe<&2, Fl.Val>, e: {r == None{} : Maybe<&2, Fl.Val>}, f: {q == None{} : Maybe<&2, Fl.Val>}) -> {Fl.Val.when(b, Fl.Pick.val(c, Fst(x, y, r), Snd(x, y, q))) == None{} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, r, None{}, e) : {Fl.Val.when(b, Fl.Pick.val(c, Fst(x, y, _), Snd(x, y, q))) == None{} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, q, None{}, f) : {Fl.Val.when(b, Fl.Pick.val(c, Fst(x, y, None{}), Snd(x, y, _))) == None{} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Pick.val(c, None{}, None{}), None{}, Tf.pick.none(c)) : {Fl.Val.when(b, _) == None{} : Maybe<&2, Fl.Val>}
  Tf.when.none(b)

def put.size(k: Nat, t: W.Tr, +ist: K.Yes(W.Tr.is(k, t)), +n: Nat, +i: Nat, +v: Fl.Val, +no: K.No(Nat.is_eq(n, W.Size(k)))) -> {Fl.Val.write(W.Tr.val(t), n, i, v) == None{} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n W.Tr.leaf{+e}:
      %Equal.sym(Bool, Nat.is_eq(n, 1n), False{}, no) : {Fl.Val.when(_ && Nat.is_eq(i, 0n), Some{W.Leaf(v)}) == None{} : Maybe<&2, Fl.Val>}
      {==}
    case 1n+(+p) W.Tr.node{+a, +b}:
      +t2 = Fl.Val.write(W.Tr.val(a), Nt.Nat.half(n), i, v)
      +t1 = Fl.Val.write(W.Tr.val(b), Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), v)
      {\{Inl: e2 => (%Equal.sym(Bool, Fl.Half.is(n, Nt.Nat.half(n)), False{}, e2) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Fst(W.Tr.val(a), W.Tr.val(b), t2), Snd(W.Tr.val(a), W.Tr.val(b), t1))) == None{} : Maybe<&2, Fl.Val>}; {==}); \{Inr: +e2 => put.both.none(Fl.Half.is(n, Nt.Nat.half(n)), Nat.is_lt(i, Nt.Nat.half(n)), W.Tr.val(a), W.Tr.val(b), t2, t1, put.size(p, a, K.and.l(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nt.Nat.half(n), i, v, e2), put.size(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), v, e2)); \{}}} : @o2: Odd(n, p) -> {Fl.Val.write(W.Node(W.Tr.val(a), W.Tr.val(b)), n, i, v) == None{} : Maybe<&2, Fl.Val>}}(odd(n, p, no))
    case 0n W.Tr.node{_, _}:
      K.ff({Fl.Val.write(W.Tr.val(t), n, i, v) == None{} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(_) W.Tr.leaf{_}:
      K.ff({Fl.Val.write(W.Tr.val(t), n, i, v) == None{} : Maybe<&2, Fl.Val>}, ist)

# n is the size: the halves have their own
def put.even(+p: Nat, +x: Fl.Val, +y: Fl.Val, +i: Nat, +v: Fl.Val, +c: Bool, +e: {Nat.is_lt(i, W.Size(p)) == c : Bool}) -> {Fl.Val.write(W.Node(x, y), Nat.double(W.Size(p)), i, v) == Fl.Pick.val(c, Fst(x, y, Fl.Val.write(x, W.Size(p), i, v)), Snd(x, y, Fl.Val.write(y, W.Size(p), Nat.sub(i, W.Size(p)), v))) : Maybe<&2, Fl.Val>}:
  -t4 = Nat.double(W.Size(p))
  -t3 = Fst(x, y, Fl.Val.write(x, W.Size(p), i, v))
  -t2 = Snd(x, y, Fl.Val.write(y, W.Size(p), Nat.sub(i, W.Size(p)), v))
  -t1 = Fl.Pick.val(c, t3, t2)
  %Equal.sym(Nat, Nt.Nat.half(t4), W.Size(p), half.twice(W.Size(p))) : {Fl.Val.when(Fl.Half.is(t4, _), Fl.Pick.val(Nat.is_lt(i, _), Fst(x, y, Fl.Val.write(x, _, i, v)), Snd(x, y, Fl.Val.write(y, _, Nat.sub(i, _), v)))) == t1 : Maybe<&2, Fl.Val>}
  %Equal.sym(Bool, Fl.Half.is(t4, W.Size(p)), True{}, half.yes(p)) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, W.Size(p)), t3, t2)) == t1 : Maybe<&2, Fl.Val>}
  %Equal.sym(Bool, Nat.is_lt(i, W.Size(p)), c, e) : {Fl.Pick.val(_, t3, t2) == t1 : Maybe<&2, Fl.Val>}
  {==}

def put.out(k: Nat, t: W.Tr, +ist: K.Yes(W.Tr.is(k, t)), +i: Nat, +v: Fl.Val, +no: K.No(Nat.is_lt(i, W.Size(k)))) -> {Fl.Val.write(W.Tr.val(t), W.Size(k), i, v) == None{} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n W.Tr.leaf{+e}:
      By.nat(i, i2 => @no2: K.No(Nat.is_lt(i2, 1n)) -> {Fl.Val.write(W.Leaf(e), 1n, i2, v) == None{} : Maybe<&2, Fl.Val>}, no2 => K.ft({Fl.Val.write(W.Leaf(e), 1n, 0n, v) == None{} : Maybe<&2, Fl.Val>}, no2), _ => no2 => {==})(no)
    case 1n+(+p) W.Tr.node{+a, +b}:
      %put.both.none(True{}, False{}, W.Tr.val(a), W.Tr.val(b), None{}, Fl.Val.write(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p)), v), {==}, put.out(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nat.sub(i, W.Size(p)), v, twice.ge(i, W.Size(p), no))) : {Fl.Val.write(W.Node(W.Tr.val(a), W.Tr.val(b)), Nat.double(W.Size(p)), i, v) == _ : Maybe<&2, Fl.Val>}
      put.even(p, W.Tr.val(a), W.Tr.val(b), i, v, False{}, big(i, W.Size(p), no))
    case 0n W.Tr.node{_, _}:
      K.ff({Fl.Val.write(W.Tr.val(t), W.Size(0n), i, v) == None{} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(+p) W.Tr.leaf{_}:
      K.ff({Fl.Val.write(W.Tr.val(t), W.Size(1n+p), i, v) == None{} : Maybe<&2, Fl.Val>}, ist)

# the element is there
def put.leaf.hit(+e: Fl.Val, i: Nat, +v: Fl.Val, lt: Tn.Lt(i, 1n)) -> {Fl.Val.write(W.Leaf(e), 1n, i, v) == Some{W.Leaf(v)} : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      K.lt.zero({Fl.Val.write(W.Leaf(e), 1n, 1n+p, v) == Some{W.Leaf(v)} : Maybe<&2, Fl.Val>}, p, lt)

def put.if(c: Bool, +a: W.Tr, +b: W.Tr, +a1: W.Tr, +b1: W.Tr, +r: Maybe<&2, Fl.Val>, +q: Maybe<&2, Fl.Val>, one: K.Yes(c) -> {r == Some{W.Tr.val(a1)} : Maybe<&2, Fl.Val>}, two: K.No(c) -> {q == Some{W.Tr.val(b1)} : Maybe<&2, Fl.Val>}) -> {Fl.Pick.val(c, Fst(W.Tr.val(a), W.Tr.val(b), r), Snd(W.Tr.val(a), W.Tr.val(b), q)) == Some{W.Tr.val(W.Put.if(c, W.Tr.node{a1, b}, W.Tr.node{a, b1}))} : Maybe<&2, Fl.Val>}:
  match c:
    case True{}:
      %Equal.sym(Maybe<&2, Fl.Val>, r, Some{W.Tr.val(a1)}, one({==})) : {Fst(W.Tr.val(a), W.Tr.val(b), _) == Some{W.Node(W.Tr.val(a1), W.Tr.val(b))} : Maybe<&2, Fl.Val>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Fl.Val>, q, Some{W.Tr.val(b1)}, two({==})) : {Snd(W.Tr.val(a), W.Tr.val(b), _) == Some{W.Node(W.Tr.val(a), W.Tr.val(b1))} : Maybe<&2, Fl.Val>}
      {==}

def put.hit(k: Nat, t: W.Tr, +ist: K.Yes(W.Tr.is(k, t)), +i: Nat, +v: Fl.Val, +lt: Tn.Lt(i, W.Size(k))) -> {Fl.Val.write(W.Tr.val(t), W.Size(k), i, v) == Some{W.Tr.val(W.Tr.put(k, t, i, v))} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n W.Tr.leaf{+e}:
      put.leaf.hit(e, i, v, lt)
    case 1n+(+p) W.Tr.node{+a, +b}:
      %put.if(Nat.is_lt(i, W.Size(p)), a, b, W.Tr.put(p, a, i, v), W.Tr.put(p, b, Nat.sub(i, W.Size(p)), v), Fl.Val.write(W.Tr.val(a), W.Size(p), i, v), Fl.Val.write(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p)), v),
          +g => put.hit(p, a, K.and.l(W.Tr.is(p, a), W.Tr.is(p, b), ist), i, v, g), g => put.hit(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nat.sub(i, W.Size(p)), v, twice.lt(i, W.Size(p), lt, g))) : {Fl.Val.write(W.Node(W.Tr.val(a), W.Tr.val(b)), Nat.double(W.Size(p)), i, v) == _ : Maybe<&2, Fl.Val>}
      put.even(p, W.Tr.val(a), W.Tr.val(b), i, v, Nat.is_lt(i, W.Size(p)), {==})
    case 0n W.Tr.node{_, _}:
      K.ff({Fl.Val.write(W.Tr.val(t), W.Size(0n), i, v) == Some{W.Tr.val(W.Tr.put(0n, t, i, v))} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(+p) W.Tr.leaf{_}:
      K.ff({Fl.Val.write(W.Tr.val(t), W.Size(1n+p), i, v) == Some{W.Tr.val(W.Tr.put(1n+p, t, i, v))} : Maybe<&2, Fl.Val>}, ist)
