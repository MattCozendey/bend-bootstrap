# selection: an element of a tree of values
# =========================================
#
# What Flow finds in an array of 2^k elements, when it asks for n elements and the element i.

import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./sim_spec.bend as Ss
import ./walk_val.bend as W
import ./tree_num.bend as Tn
import ./tree_flow.bend as Tf

def No() -> Maybe<&2, Fl.Val>:
  None{}

# Numbers
# -------

def half.twice(+n: Nat) -> {Nt.Nat.half(Nat.double(n)) == n : Nat}:
  %Tn.half.same(Nat.double(n)) : {_ == n : Nat}
  W.half.double(n)

def add.twice(n: Nat) -> {Nat.add(n, n) == Nat.double(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {1n+_ == 2n+Nat.double(p) : Nat}
      Equal.cong(Nat, Nat, x => 2n+x, Nat.add(p, p), Nat.double(p), add.twice(p))

# n is even, and not 0
def Half.when(+n: Nat, +h: Nat) -> Bool:
  Nat.is_lt(0n, h) && Nat.is_eq(n, Nat.double(h))

def half.is(+n: Nat, +h: Nat) -> {Fl.Half.is(n, h) == Half.when(n, h) : Bool}:
  Equal.cong(Nat, Bool, x => Nat.is_lt(0n, h) && Nat.is_eq(n, x), Nat.add(h, h), Nat.double(h), add.twice(h))

def some.lt(h: Nat, e: {Nat.is_le(1n, h) == True{} : Bool}) -> {Nat.is_lt(0n, h) == True{} : Bool}:
  match h:
    case 0n:
      e
    case 1n+_:
      {==}

def half.yes(+p: Nat) -> {Fl.Half.is(Nat.double(W.Size(p)), W.Size(p)) == True{} : Bool}:
  %Equal.sym(Bool, Fl.Half.is(Nat.double(W.Size(p)), W.Size(p)), Half.when(Nat.double(W.Size(p)), W.Size(p)), half.is(Nat.double(W.Size(p)), W.Size(p))) : {_ == True{} : Bool}
  K.and.i(Nat.is_lt(0n, W.Size(p)), Nat.is_eq(Nat.double(W.Size(p)), Nat.double(W.Size(p))), some.lt(W.Size(p), Tn.size.some(p)), K.eq.refl(Nat.double(W.Size(p))))

# n is no size of 1 + p levels: it has no half, or its half is no size of p levels
def Odd(+n: Nat, +p: Nat) -> Data:
  Gc.Alt({Fl.Half.is(n, Nt.Nat.half(n)) == False{} : Bool}, {Nat.is_eq(Nt.Nat.half(n), W.Size(p)) == False{} : Bool})

def ne.of(+a: Nat, +b: Nat, c: Bool, +e: {Nat.is_eq(a, b) == c : Bool}, no: {a == b : Nat} -> Empty) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match c:
    case True{}:
      Empty.absurd({Nat.is_eq(a, b) == False{} : Bool}, no(K.eq.nat(a, b, e)))
    case False{}:
      e

def ne.no(+a: Nat, +b: Nat, no: {Nat.is_eq(a, b) == False{} : Bool}, +e: {a == b : Nat}) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(a, b), False{}, Equal.sym(Bool, Nat.is_eq(a, b), True{}, (%e : {Nat.is_eq(a, _) == True{} : Bool}; K.eq.refl(a))), no))

def odd.of(b: Bool, +n: Nat, +p: Nat, +no: {Nat.is_eq(n, Nat.double(W.Size(p))) == False{} : Bool}, +e: {Fl.Half.is(n, Nt.Nat.half(n)) == b : Bool}) -> Odd(n, p):
  match b:
    case False{}:
      Inl{e}
    case True{}:
      +h = Nt.Nat.half(n)
      +g = {Equal.trans(Bool, Half.when(n, h), Fl.Half.is(n, h), True{}, Equal.sym(Bool, Fl.Half.is(n, h), Half.when(n, h), half.is(n, h)), e) : {Half.when(n, h) == True{} : Bool}}
      Inr{ne.of(h, W.Size(p), Nat.is_eq(h, W.Size(p)), {==}, q => ne.no(n, Nat.double(W.Size(p)), no, Equal.trans(Nat, n, Nat.double(h), Nat.double(W.Size(p)), K.eq.nat(n, Nat.double(h), K.and.r(Nat.is_lt(0n, h), Nat.is_eq(n, Nat.double(h)), g)), Equal.cong(Nat, Nat, y => Nat.double(y), h, W.Size(p), q))))}

def odd(+n: Nat, +p: Nat, +no: {Nat.is_eq(n, Nat.double(W.Size(p))) == False{} : Bool}) -> Odd(n, p):
  odd.of(Fl.Half.is(n, Nt.Nat.half(n)), n, p, no, {==})

# places
def lt.cancel(s: Nat, +a: Nat, +b: Nat, h: Tn.Lt(Nat.add(s, a), Nat.add(s, b))) -> Tn.Lt(a, b):
  match s:
    case 0n:
      h
    case 1n+p:
      lt.cancel(p, a, b, h)

def twice.lt(+i: Nat, +s: Nat, +lt: Tn.Lt(i, Nat.double(s)), +ge: {Nat.is_lt(i, s) == False{} : Bool}) -> Tn.Lt(Nat.sub(i, s), s):
  +le = {K.lt.not(i, s, ge) : {Nat.is_le(s, i) == True{} : Bool}}
  +e = {K.le.sub(s, i, le) : {Nat.add(s, Nat.sub(i, s)) == i : Nat}}
  lt.cancel(s, Nat.sub(i, s), s, (%Equal.sym(Nat, Nat.add(s, Nat.sub(i, s)), i, e) : Tn.Lt(_, Nat.add(s, s)); %Equal.sym(Nat, Nat.add(s, s), Nat.double(s), add.twice(s)) : Tn.Lt(i, _); lt))

def ge.cancel(s: Nat, +a: Nat, +b: Nat, h: {Nat.is_lt(Nat.add(s, a), Nat.add(s, b)) == False{} : Bool}) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match s:
    case 0n:
      h
    case 1n+p:
      ge.cancel(p, a, b, h)

def big.of(+i: Nat, +s: Nat, c: Bool, +ge: {Nat.is_lt(i, Nat.double(s)) == False{} : Bool}, +e: {Nat.is_lt(i, s) == c : Bool}) -> {Nat.is_lt(i, s) == False{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      K.ft({Nat.is_lt(i, s) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(i, Nat.double(s)), False{}, Equal.sym(Bool, Nat.is_lt(i, Nat.double(s)), True{}, K.lt.le.lt(i, s, Nat.double(s), e, Tn.double.up(s))), ge))

def big(+i: Nat, +s: Nat, +ge: {Nat.is_lt(i, Nat.double(s)) == False{} : Bool}) -> {Nat.is_lt(i, s) == False{} : Bool}:
  big.of(i, s, Nat.is_lt(i, s), ge, {==})

def twice.ge(+i: Nat, +s: Nat, +ge: {Nat.is_lt(i, Nat.double(s)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(i, s), s) == False{} : Bool}:
  +le = {K.lt.not(i, s, big(i, s, ge)) : {Nat.is_le(s, i) == True{} : Bool}}
  +e = {K.le.sub(s, i, le) : {Nat.add(s, Nat.sub(i, s)) == i : Nat}}
  ge.cancel(s, Nat.sub(i, s), s, (%Equal.sym(Nat, Nat.add(s, Nat.sub(i, s)), i, e) : {Nat.is_lt(_, Nat.add(s, s)) == False{} : Bool}; %Equal.sym(Nat, Nat.add(s, s), Nat.double(s), add.twice(s)) : {Nat.is_lt(i, _) == False{} : Bool}; ge))

def Same(+a: Fl.Val, +c: Fl.Val, r: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  r

def Fst(+a: Fl.Val, +c: Fl.Val, r: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  Maybe.map(&2, Fl.Val, Fl.Val, y => W.Node(y, c), r)

def Snd(+a: Fl.Val, +c: Fl.Val, r: Maybe<&2, Fl.Val>) -> Maybe<&2, Fl.Val>:
  Maybe.map(&2, Fl.Val, Fl.Val, y => W.Node(a, y), r)

# Look
# ----

def look.leaf(+e: Fl.Val, +n: Nat, +i: Nat) -> {Fl.Val.look(W.Leaf(e), n, i) == Fl.Val.when(Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n) && Fl.Val.is_data(e), Some{e}) : Maybe<&2, Fl.Val>}:
  {==}

def look.node(+a: Fl.Val, +c: Fl.Val, +n: Nat, +i: Nat) -> {Fl.Val.look(W.Node(a, c), n, i) == Fl.Val.when(Fl.Half.is(n, Nt.Nat.half(n)), Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Same(a, c, Fl.Val.look(a, Nt.Nat.half(n), i)), Same(a, c, Fl.Val.look(c, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)))))) : Maybe<&2, Fl.Val>}:
  {==}

# the numbers do not fit
def look.both.none(+b: Bool, +c: Bool, +x: Fl.Val, +y: Fl.Val, r: Maybe<&2, Fl.Val>, q: Maybe<&2, Fl.Val>, e: {r == None{} : Maybe<&2, Fl.Val>}, f: {q == None{} : Maybe<&2, Fl.Val>}) -> {Fl.Val.when(b, Fl.Pick.val(c, Same(x, y, r), Same(x, y, q))) == None{} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, r, None{}, e) : {Fl.Val.when(b, Fl.Pick.val(c, Same(x, y, _), Same(x, y, q))) == None{} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, q, None{}, f) : {Fl.Val.when(b, Fl.Pick.val(c, Same(x, y, None{}), Same(x, y, _))) == None{} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Pick.val(c, None{}, None{}), None{}, Tf.pick.none(c)) : {Fl.Val.when(b, _) == None{} : Maybe<&2, Fl.Val>}
  Tf.when.none(b)

def look.size.node(+p: Nat, +x: Fl.Val, +y: Fl.Val, +n: Nat, +i: Nat, o: Odd(n, p), one: {Nat.is_eq(Nt.Nat.half(n), W.Size(p)) == False{} : Bool} -> {Fl.Val.look(x, Nt.Nat.half(n), i) == None{} : Maybe<&2, Fl.Val>}, two: {Nat.is_eq(Nt.Nat.half(n), W.Size(p)) == False{} : Bool} -> {Fl.Val.look(y, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n))) == None{} : Maybe<&2, Fl.Val>}) -> {Fl.Val.look(W.Node(x, y), n, i) == None{} : Maybe<&2, Fl.Val>}:
  match o:
    case Inl{e}:
      %Equal.sym(Bool, Fl.Half.is(n, Nt.Nat.half(n)), False{}, e) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Same(x, y, Fl.Val.look(x, Nt.Nat.half(n), i)), Same(x, y, Fl.Val.look(y, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)))))) == None{} : Maybe<&2, Fl.Val>}
      {==}
    case Inr{+e}:
      look.both.none(Fl.Half.is(n, Nt.Nat.half(n)), Nat.is_lt(i, Nt.Nat.half(n)), x, y, Fl.Val.look(x, Nt.Nat.half(n), i), Fl.Val.look(y, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n))), one(e), two(e))

def look.leaf.size(+e: Fl.Val, +n: Nat, +i: Nat, no: {Nat.is_eq(n, 1n) == False{} : Bool}) -> {Fl.Val.look(W.Leaf(e), n, i) == None{} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Bool, Nat.is_eq(n, 1n), False{}, no) : {Fl.Val.when(_ && Nat.is_eq(i, 0n) && Fl.Val.is_data(e), Some{e}) == None{} : Maybe<&2, Fl.Val>}
  {==}

def look.size(k: Nat, t: Lf.Leaf<Fl.Val>, +ist: Ss.T(W.Tr.is(k, t)), +n: Nat, +i: Nat, +no: {Nat.is_eq(n, W.Size(k)) == False{} : Bool}) -> {Fl.Val.look(W.Tr.val(t), n, i) == None{} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n Lf.Leaf.one{+e}:
      look.leaf.size(e, n, i, no)
    case 1n+(+p) Lf.Leaf.two{+a, +b}:
      look.size.node(p, W.Tr.val(a), W.Tr.val(b), n, i, odd(n, p, no), +g => look.size(p, a, K.and.l(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nt.Nat.half(n), i, g), +g => look.size(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), g))
    case 0n Lf.Leaf.two{+a, +b}:
      K.ff({Fl.Val.look(W.Tr.val(Lf.Leaf.two{a, b}), n, i) == None{} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff({Fl.Val.look(W.Tr.val(Lf.Leaf.one{e}), n, i) == None{} : Maybe<&2, Fl.Val>}, ist)

# n is the size: the halves have their own
def look.even(+p: Nat, +x: Fl.Val, +y: Fl.Val, +i: Nat, +c: Bool, +e: {Nat.is_lt(i, W.Size(p)) == c : Bool}) -> {Fl.Val.look(W.Node(x, y), Nat.double(W.Size(p)), i) == Fl.Pick.val(c, Same(x, y, Fl.Val.look(x, W.Size(p), i)), Same(x, y, Fl.Val.look(y, W.Size(p), Nat.sub(i, W.Size(p))))) : Maybe<&2, Fl.Val>}:
  %Equal.sym(Nat, Nt.Nat.half(Nat.double(W.Size(p))), W.Size(p), half.twice(W.Size(p))) : {Fl.Val.when(Fl.Half.is(Nat.double(W.Size(p)), _), Fl.Pick.val(Nat.is_lt(i, _), Same(x, y, Fl.Val.look(x, _, i)), Same(x, y, Fl.Val.look(y, _, Nat.sub(i, _))))) == Fl.Pick.val(c, Same(x, y, Fl.Val.look(x, W.Size(p), i)), Same(x, y, Fl.Val.look(y, W.Size(p), Nat.sub(i, W.Size(p))))) : Maybe<&2, Fl.Val>}
  %Equal.sym(Bool, Fl.Half.is(Nat.double(W.Size(p)), W.Size(p)), True{}, half.yes(p)) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, W.Size(p)), Same(x, y, Fl.Val.look(x, W.Size(p), i)), Same(x, y, Fl.Val.look(y, W.Size(p), Nat.sub(i, W.Size(p)))))) == Fl.Pick.val(c, Same(x, y, Fl.Val.look(x, W.Size(p), i)), Same(x, y, Fl.Val.look(y, W.Size(p), Nat.sub(i, W.Size(p))))) : Maybe<&2, Fl.Val>}
  %Equal.sym(Bool, Nat.is_lt(i, W.Size(p)), c, e) : {Fl.Pick.val(_, Same(x, y, Fl.Val.look(x, W.Size(p), i)), Same(x, y, Fl.Val.look(y, W.Size(p), Nat.sub(i, W.Size(p))))) == Fl.Pick.val(c, Same(x, y, Fl.Val.look(x, W.Size(p), i)), Same(x, y, Fl.Val.look(y, W.Size(p), Nat.sub(i, W.Size(p))))) : Maybe<&2, Fl.Val>}
  {==}

# the place is past the end
def look.leaf.out(+e: Fl.Val, i: Nat, no: {Nat.is_lt(i, 1n) == False{} : Bool}) -> {Fl.Val.look(W.Leaf(e), 1n, i) == None{} : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      K.ft({Fl.Val.look(W.Leaf(e), 1n, 0n) == None{} : Maybe<&2, Fl.Val>}, no)
    case 1n+_:
      {==}

def look.out(k: Nat, t: Lf.Leaf<Fl.Val>, +ist: Ss.T(W.Tr.is(k, t)), +i: Nat, +no: {Nat.is_lt(i, W.Size(k)) == False{} : Bool}) -> {Fl.Val.look(W.Tr.val(t), W.Size(k), i) == None{} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n Lf.Leaf.one{+e}:
      look.leaf.out(e, i, no)
    case 1n+(+p) Lf.Leaf.two{+a, +b}:
      Equal.trans(Maybe<&2, Fl.Val>, Fl.Val.look(W.Node(W.Tr.val(a), W.Tr.val(b)), Nat.double(W.Size(p)), i), Same(W.Tr.val(a), W.Tr.val(b), Fl.Val.look(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p)))), None{}, look.even(p, W.Tr.val(a), W.Tr.val(b), i, False{}, big(i, W.Size(p), no)),
        look.both.none(True{}, False{}, W.Tr.val(a), W.Tr.val(b), None{}, Fl.Val.look(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p))), {==}, look.out(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nat.sub(i, W.Size(p)), twice.ge(i, W.Size(p), no))))
    case 0n Lf.Leaf.two{+a, +b}:
      K.ff({Fl.Val.look(W.Tr.val(Lf.Leaf.two{a, b}), W.Size(0n), i) == None{} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff({Fl.Val.look(W.Tr.val(Lf.Leaf.one{e}), W.Size(1n+p), i) == None{} : Maybe<&2, Fl.Val>}, ist)

# the element is there
def look.leaf.hit(+e: Fl.Val, i: Nat, lt: Tn.Lt(i, 1n), +data: Ss.T(Fl.Val.is_data(e))) -> {Fl.Val.look(W.Leaf(e), 1n, i) == Some{e} : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      %Equal.sym(Bool, Fl.Val.is_data(e), True{}, data) : {Fl.Val.when(_, Some{e}) == Some{e} : Maybe<&2, Fl.Val>}
      {==}
    case 1n+(+p):
      K.lt.zero({Fl.Val.look(W.Leaf(e), 1n, 1n+p) == Some{e} : Maybe<&2, Fl.Val>}, p, lt)

def at.if(c: Bool, +x: Fl.Val, +y: Fl.Val, +a: Fl.Val, +b: Fl.Val, +r: Maybe<&2, Fl.Val>, +q: Maybe<&2, Fl.Val>, one: {c == True{} : Bool} -> {r == Some{x} : Maybe<&2, Fl.Val>}, two: {c == False{} : Bool} -> {q == Some{y} : Maybe<&2, Fl.Val>}) -> {Fl.Pick.val(c, Same(a, b, r), Same(a, b, q)) == Some{W.At.if(c, x, y)} : Maybe<&2, Fl.Val>}:
  match c:
    case True{}:
      one({==})
    case False{}:
      two({==})

def look.hit(k: Nat, t: Lf.Leaf<Fl.Val>, +ist: Ss.T(W.Tr.is(k, t)), +i: Nat, +lt: Tn.Lt(i, W.Size(k))) -> {Fl.Val.look(W.Tr.val(t), W.Size(k), i) == Some{W.Tr.at(k, t, i)} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n Lf.Leaf.one{+e}:
      look.leaf.hit(e, i, lt, K.and.r(Fl.Val.is_term(e), Fl.Val.is_data(e), ist))
    case 1n+(+p) Lf.Leaf.two{+a, +b}:
      Equal.trans(Maybe<&2, Fl.Val>, Fl.Val.look(W.Node(W.Tr.val(a), W.Tr.val(b)), Nat.double(W.Size(p)), i), Fl.Pick.val(Nat.is_lt(i, W.Size(p)), Fl.Val.look(W.Tr.val(a), W.Size(p), i), Fl.Val.look(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p)))), Some{W.Tr.at(1n+p, Lf.Leaf.two{a, b}, i)}, look.even(p, W.Tr.val(a), W.Tr.val(b), i, Nat.is_lt(i, W.Size(p)), {==}),
        at.if(Nat.is_lt(i, W.Size(p)), W.Tr.at(p, a, i), W.Tr.at(p, b, Nat.sub(i, W.Size(p))), W.Tr.val(a), W.Tr.val(b), Fl.Val.look(W.Tr.val(a), W.Size(p), i), Fl.Val.look(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p))),
          +g => look.hit(p, a, K.and.l(W.Tr.is(p, a), W.Tr.is(p, b), ist), i, g), +g => look.hit(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nat.sub(i, W.Size(p)), twice.lt(i, W.Size(p), lt, g))))
    case 0n Lf.Leaf.two{+a, +b}:
      K.ff({Fl.Val.look(W.Tr.val(Lf.Leaf.two{a, b}), W.Size(0n), i) == Some{W.Tr.at(0n, Lf.Leaf.two{a, b}, i)} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff({Fl.Val.look(W.Tr.val(Lf.Leaf.one{e}), W.Size(1n+p), i) == Some{W.Tr.at(1n+p, Lf.Leaf.one{e}, i)} : Maybe<&2, Fl.Val>}, ist)

# Write
# -----

def put.leaf(+e: Fl.Val, +n: Nat, +i: Nat, +v: Fl.Val) -> {Fl.Val.write(W.Leaf(e), n, i, v) == Fl.Val.when(Nat.is_eq(n, 1n) && Nat.is_eq(i, 0n), Some{W.Leaf(v)}) : Maybe<&2, Fl.Val>}:
  {==}

def put.node(+a: Fl.Val, +c: Fl.Val, +n: Nat, +i: Nat, +v: Fl.Val) -> {Fl.Val.write(W.Node(a, c), n, i, v) == Fl.Val.when(Fl.Half.is(n, Nt.Nat.half(n)), Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Fst(a, c, Fl.Val.write(a, Nt.Nat.half(n), i, v)), Snd(a, c, Fl.Val.write(c, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), v)))) : Maybe<&2, Fl.Val>}:
  {==}

# the numbers do not fit
def put.both.none(+b: Bool, +c: Bool, +x: Fl.Val, +y: Fl.Val, r: Maybe<&2, Fl.Val>, q: Maybe<&2, Fl.Val>, e: {r == None{} : Maybe<&2, Fl.Val>}, f: {q == None{} : Maybe<&2, Fl.Val>}) -> {Fl.Val.when(b, Fl.Pick.val(c, Fst(x, y, r), Snd(x, y, q))) == None{} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, r, None{}, e) : {Fl.Val.when(b, Fl.Pick.val(c, Fst(x, y, _), Snd(x, y, q))) == None{} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, q, None{}, f) : {Fl.Val.when(b, Fl.Pick.val(c, Fst(x, y, None{}), Snd(x, y, _))) == None{} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Pick.val(c, None{}, None{}), None{}, Tf.pick.none(c)) : {Fl.Val.when(b, _) == None{} : Maybe<&2, Fl.Val>}
  Tf.when.none(b)

def put.size.node(+p: Nat, +x: Fl.Val, +y: Fl.Val, +n: Nat, +i: Nat, +v: Fl.Val, o: Odd(n, p), one: {Nat.is_eq(Nt.Nat.half(n), W.Size(p)) == False{} : Bool} -> {Fl.Val.write(x, Nt.Nat.half(n), i, v) == None{} : Maybe<&2, Fl.Val>}, two: {Nat.is_eq(Nt.Nat.half(n), W.Size(p)) == False{} : Bool} -> {Fl.Val.write(y, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), v) == None{} : Maybe<&2, Fl.Val>}) -> {Fl.Val.write(W.Node(x, y), n, i, v) == None{} : Maybe<&2, Fl.Val>}:
  match o:
    case Inl{e}:
      %Equal.sym(Bool, Fl.Half.is(n, Nt.Nat.half(n)), False{}, e) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, Nt.Nat.half(n)), Fst(x, y, Fl.Val.write(x, Nt.Nat.half(n), i, v)), Snd(x, y, Fl.Val.write(y, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), v)))) == None{} : Maybe<&2, Fl.Val>}
      {==}
    case Inr{+e}:
      put.both.none(Fl.Half.is(n, Nt.Nat.half(n)), Nat.is_lt(i, Nt.Nat.half(n)), x, y, Fl.Val.write(x, Nt.Nat.half(n), i, v), Fl.Val.write(y, Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), v), one(e), two(e))

def put.leaf.size(+e: Fl.Val, +n: Nat, +i: Nat, +v: Fl.Val, no: {Nat.is_eq(n, 1n) == False{} : Bool}) -> {Fl.Val.write(W.Leaf(e), n, i, v) == None{} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Bool, Nat.is_eq(n, 1n), False{}, no) : {Fl.Val.when(_ && Nat.is_eq(i, 0n), Some{W.Leaf(v)}) == None{} : Maybe<&2, Fl.Val>}
  {==}

def put.size(k: Nat, t: Lf.Leaf<Fl.Val>, +ist: Ss.T(W.Tr.is(k, t)), +n: Nat, +i: Nat, +v: Fl.Val, +no: {Nat.is_eq(n, W.Size(k)) == False{} : Bool}) -> {Fl.Val.write(W.Tr.val(t), n, i, v) == None{} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n Lf.Leaf.one{+e}:
      put.leaf.size(e, n, i, v, no)
    case 1n+(+p) Lf.Leaf.two{+a, +b}:
      put.size.node(p, W.Tr.val(a), W.Tr.val(b), n, i, v, odd(n, p, no), +g => put.size(p, a, K.and.l(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nt.Nat.half(n), i, v, g), +g => put.size(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nt.Nat.half(n), Nat.sub(i, Nt.Nat.half(n)), v, g))
    case 0n Lf.Leaf.two{+a, +b}:
      K.ff({Fl.Val.write(W.Tr.val(Lf.Leaf.two{a, b}), n, i, v) == None{} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff({Fl.Val.write(W.Tr.val(Lf.Leaf.one{e}), n, i, v) == None{} : Maybe<&2, Fl.Val>}, ist)

# n is the size: the halves have their own
def put.even(+p: Nat, +x: Fl.Val, +y: Fl.Val, +i: Nat, +v: Fl.Val, +c: Bool, +e: {Nat.is_lt(i, W.Size(p)) == c : Bool}) -> {Fl.Val.write(W.Node(x, y), Nat.double(W.Size(p)), i, v) == Fl.Pick.val(c, Fst(x, y, Fl.Val.write(x, W.Size(p), i, v)), Snd(x, y, Fl.Val.write(y, W.Size(p), Nat.sub(i, W.Size(p)), v))) : Maybe<&2, Fl.Val>}:
  %Equal.sym(Nat, Nt.Nat.half(Nat.double(W.Size(p))), W.Size(p), half.twice(W.Size(p))) : {Fl.Val.when(Fl.Half.is(Nat.double(W.Size(p)), _), Fl.Pick.val(Nat.is_lt(i, _), Fst(x, y, Fl.Val.write(x, _, i, v)), Snd(x, y, Fl.Val.write(y, _, Nat.sub(i, _), v)))) == Fl.Pick.val(c, Fst(x, y, Fl.Val.write(x, W.Size(p), i, v)), Snd(x, y, Fl.Val.write(y, W.Size(p), Nat.sub(i, W.Size(p)), v))) : Maybe<&2, Fl.Val>}
  %Equal.sym(Bool, Fl.Half.is(Nat.double(W.Size(p)), W.Size(p)), True{}, half.yes(p)) : {Fl.Val.when(_, Fl.Pick.val(Nat.is_lt(i, W.Size(p)), Fst(x, y, Fl.Val.write(x, W.Size(p), i, v)), Snd(x, y, Fl.Val.write(y, W.Size(p), Nat.sub(i, W.Size(p)), v)))) == Fl.Pick.val(c, Fst(x, y, Fl.Val.write(x, W.Size(p), i, v)), Snd(x, y, Fl.Val.write(y, W.Size(p), Nat.sub(i, W.Size(p)), v))) : Maybe<&2, Fl.Val>}
  %Equal.sym(Bool, Nat.is_lt(i, W.Size(p)), c, e) : {Fl.Pick.val(_, Fst(x, y, Fl.Val.write(x, W.Size(p), i, v)), Snd(x, y, Fl.Val.write(y, W.Size(p), Nat.sub(i, W.Size(p)), v))) == Fl.Pick.val(c, Fst(x, y, Fl.Val.write(x, W.Size(p), i, v)), Snd(x, y, Fl.Val.write(y, W.Size(p), Nat.sub(i, W.Size(p)), v))) : Maybe<&2, Fl.Val>}
  {==}

# the place is past the end
def put.leaf.out(+e: Fl.Val, i: Nat, +v: Fl.Val, no: {Nat.is_lt(i, 1n) == False{} : Bool}) -> {Fl.Val.write(W.Leaf(e), 1n, i, v) == None{} : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      K.ft({Fl.Val.write(W.Leaf(e), 1n, 0n, v) == None{} : Maybe<&2, Fl.Val>}, no)
    case 1n+_:
      {==}

def put.out(k: Nat, t: Lf.Leaf<Fl.Val>, +ist: Ss.T(W.Tr.is(k, t)), +i: Nat, +v: Fl.Val, +no: {Nat.is_lt(i, W.Size(k)) == False{} : Bool}) -> {Fl.Val.write(W.Tr.val(t), W.Size(k), i, v) == None{} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n Lf.Leaf.one{+e}:
      put.leaf.out(e, i, v, no)
    case 1n+(+p) Lf.Leaf.two{+a, +b}:
      Equal.trans(Maybe<&2, Fl.Val>, Fl.Val.write(W.Node(W.Tr.val(a), W.Tr.val(b)), Nat.double(W.Size(p)), i, v), Snd(W.Tr.val(a), W.Tr.val(b), Fl.Val.write(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p)), v)), None{}, put.even(p, W.Tr.val(a), W.Tr.val(b), i, v, False{}, big(i, W.Size(p), no)),
        put.both.none(True{}, False{}, W.Tr.val(a), W.Tr.val(b), None{}, Fl.Val.write(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p)), v), {==}, put.out(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nat.sub(i, W.Size(p)), v, twice.ge(i, W.Size(p), no))))
    case 0n Lf.Leaf.two{+a, +b}:
      K.ff({Fl.Val.write(W.Tr.val(Lf.Leaf.two{a, b}), W.Size(0n), i, v) == None{} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff({Fl.Val.write(W.Tr.val(Lf.Leaf.one{e}), W.Size(1n+p), i, v) == None{} : Maybe<&2, Fl.Val>}, ist)

# the element is there
def put.leaf.hit(+e: Fl.Val, i: Nat, +v: Fl.Val, lt: Tn.Lt(i, 1n)) -> {Fl.Val.write(W.Leaf(e), 1n, i, v) == Some{W.Leaf(v)} : Maybe<&2, Fl.Val>}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      K.lt.zero({Fl.Val.write(W.Leaf(e), 1n, 1n+p, v) == Some{W.Leaf(v)} : Maybe<&2, Fl.Val>}, p, lt)

def some.fst(+a: Fl.Val, +c: Fl.Val, +y: Fl.Val, r: Maybe<&2, Fl.Val>, e: {r == Some{y} : Maybe<&2, Fl.Val>}) -> {Fst(a, c, r) == Some{W.Node(y, c)} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, r, Some{y}, e) : {Fst(a, c, _) == Some{W.Node(y, c)} : Maybe<&2, Fl.Val>}
  {==}

def some.snd(+a: Fl.Val, +c: Fl.Val, +y: Fl.Val, r: Maybe<&2, Fl.Val>, e: {r == Some{y} : Maybe<&2, Fl.Val>}) -> {Snd(a, c, r) == Some{W.Node(a, y)} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, r, Some{y}, e) : {Snd(a, c, _) == Some{W.Node(a, y)} : Maybe<&2, Fl.Val>}
  {==}

def put.if(c: Bool, +a: Lf.Leaf<Fl.Val>, +b: Lf.Leaf<Fl.Val>, +a1: Lf.Leaf<Fl.Val>, +b1: Lf.Leaf<Fl.Val>, +r: Maybe<&2, Fl.Val>, +q: Maybe<&2, Fl.Val>, one: {c == True{} : Bool} -> {r == Some{W.Tr.val(a1)} : Maybe<&2, Fl.Val>}, two: {c == False{} : Bool} -> {q == Some{W.Tr.val(b1)} : Maybe<&2, Fl.Val>}) -> {Fl.Pick.val(c, Fst(W.Tr.val(a), W.Tr.val(b), r), Snd(W.Tr.val(a), W.Tr.val(b), q)) == Some{W.Tr.val(W.Put.if(c, Lf.Leaf.two{a1, b}, Lf.Leaf.two{a, b1}))} : Maybe<&2, Fl.Val>}:
  match c:
    case True{}:
      some.fst(W.Tr.val(a), W.Tr.val(b), W.Tr.val(a1), r, one({==}))
    case False{}:
      some.snd(W.Tr.val(a), W.Tr.val(b), W.Tr.val(b1), q, two({==}))

def put.hit(k: Nat, t: Lf.Leaf<Fl.Val>, +ist: Ss.T(W.Tr.is(k, t)), +i: Nat, +v: Fl.Val, +lt: Tn.Lt(i, W.Size(k))) -> {Fl.Val.write(W.Tr.val(t), W.Size(k), i, v) == Some{W.Tr.val(W.Tr.put(k, t, i, v))} : Maybe<&2, Fl.Val>}:
  match k t:
    case 0n Lf.Leaf.one{+e}:
      put.leaf.hit(e, i, v, lt)
    case 1n+(+p) Lf.Leaf.two{+a, +b}:
      Equal.trans(Maybe<&2, Fl.Val>, Fl.Val.write(W.Node(W.Tr.val(a), W.Tr.val(b)), Nat.double(W.Size(p)), i, v), Fl.Pick.val(Nat.is_lt(i, W.Size(p)), Fst(W.Tr.val(a), W.Tr.val(b), Fl.Val.write(W.Tr.val(a), W.Size(p), i, v)), Snd(W.Tr.val(a), W.Tr.val(b), Fl.Val.write(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p)), v))), Some{W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.two{a, b}, i, v))}, put.even(p, W.Tr.val(a), W.Tr.val(b), i, v, Nat.is_lt(i, W.Size(p)), {==}),
        put.if(Nat.is_lt(i, W.Size(p)), a, b, W.Tr.put(p, a, i, v), W.Tr.put(p, b, Nat.sub(i, W.Size(p)), v), Fl.Val.write(W.Tr.val(a), W.Size(p), i, v), Fl.Val.write(W.Tr.val(b), W.Size(p), Nat.sub(i, W.Size(p)), v),
          +g => put.hit(p, a, K.and.l(W.Tr.is(p, a), W.Tr.is(p, b), ist), i, v, g), +g => put.hit(p, b, K.and.r(W.Tr.is(p, a), W.Tr.is(p, b), ist), Nat.sub(i, W.Size(p)), v, twice.lt(i, W.Size(p), lt, g))))
    case 0n Lf.Leaf.two{+a, +b}:
      K.ff({Fl.Val.write(W.Tr.val(Lf.Leaf.two{a, b}), W.Size(0n), i, v) == Some{W.Tr.val(W.Tr.put(0n, Lf.Leaf.two{a, b}, i, v))} : Maybe<&2, Fl.Val>}, ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff({Fl.Val.write(W.Tr.val(Lf.Leaf.one{e}), W.Size(1n+p), i, v) == Some{W.Tr.val(W.Tr.put(1n+p, Lf.Leaf.one{e}, i, v))} : Maybe<&2, Fl.Val>}, ist)

