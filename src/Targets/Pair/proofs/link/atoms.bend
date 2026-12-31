# What each small change of a link does to what the clauses ask
# =============================================================
#
# A clause asks a call by I.of, and a side by a question q. Each lemma says what such a question gets after one change.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../read.bend as Rd
import ../../role.bend as Ro
import ../../link.bend as L
import ./tables.bend as Tb
import ./keys.bend as Ks
import ./inv.bend as I

# Bools
# -----

def same.refl(a: Bool) -> {Tt.same(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def eqs(+a: Bool, -b: Bool, e: {a == b : Bool}) -> {Tt.same(a, b) == True{} : Bool}:
  %e : {Tt.same(a, _) == True{} : Bool}
  same.refl(a)

def pick.or(e: Bool, t: Bool, l: Bool) -> {Bool.or(t, Bool.or(e, l)) == Tt.pick(e, True{}, Bool.or(t, l)) : Bool}:
  match e t:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def so.refl(a: Bool) -> {Tt.so(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# Equal keys
# ----------

def eq.refl(c: U32) -> {U32.is_eq(c, c) == True{} : Bool}:
  Q.eq.same(c)

def cong.if(b: Bool, +a: U32, +c: U32, q: U32 -> Bool, e: {U32.is_eq(a, c) == b : Bool}) -> {Tt.so(b, Tt.same(q(a), q(c))) == True{} : Bool}:
  match b:
    case True{}:
      %Q.eq.of(a, c, e) : {Tt.same(q(a), q(_)) == True{} : Bool}
      same.refl(q(a))
    case False{}:
      {==}

def cong(+a: U32, +c: U32, q: U32 -> Bool) -> {Tt.so(U32.is_eq(a, c), Tt.same(q(a), q(c))) == True{} : Bool}:
  cong.if(U32.is_eq(a, c), a, c, q, {==})

def sym.if(b: Bool, +a: U32, +c: U32, e: {U32.is_eq(a, c) == b : Bool}) -> {Tt.so(b, U32.is_eq(c, a)) == True{} : Bool}:
  match b:
    case True{}:
      %Q.eq.of(a, c, e) : {U32.is_eq(_, a) == True{} : Bool}
      Q.eq.same(a)
    case False{}:
      {==}

def trans.if(b: Bool, +a: U32, +c: U32, +k: U32, e: {U32.is_eq(a, c) == b : Bool}) -> {Tt.so(b && U32.is_eq(c, k), U32.is_eq(a, k)) == True{} : Bool}:
  match b:
    case True{}:
      %Q.eq.of(a, c, e) : {Tt.so(U32.is_eq(_, k), U32.is_eq(a, k)) == True{} : Bool}
      so.refl(U32.is_eq(a, k))
    case False{}:
      {==}

def eq.sym(+a: U32, +c: U32) -> {Tt.so(U32.is_eq(a, c), U32.is_eq(c, a)) == True{} : Bool}:
  sym.if(U32.is_eq(a, c), a, c, {==})

def eq.trans(+a: U32, +b: U32, +c: U32) -> {Tt.so(U32.is_eq(a, b) && U32.is_eq(b, c), U32.is_eq(a, c)) == True{} : Bool}:
  trans.if(U32.is_eq(a, b), a, b, c, {==})

def who.refl(a: L.Who) -> {L.Who.is_same(a, a) == True{} : Bool}:
  match a:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      {==}

def who.cong(a: L.Who, b: L.Who, q: L.Who -> Bool) -> {Tt.so(L.Who.is_same(a, b), Tt.same(q(a), q(b))) == True{} : Bool}:
  match a b:
    case L.Who.one{} L.Who.one{}:
      same.refl(q(L.Who.one{}))
    case L.Who.two{} L.Who.two{}:
      same.refl(q(L.Who.two{}))
    case L.Who.out{} L.Who.out{}:
      same.refl(q(L.Who.out{}))
    case L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.two{}:
      {==}

def who.sym(a: L.Who, b: L.Who) -> {Tt.so(L.Who.is_same(a, b), L.Who.is_same(b, a)) == True{} : Bool}:
  match a b:
    case L.Who.one{} L.Who.one{}:
      {==}
    case L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.two{}:
      {==}
    case L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.two{}:
      {==}
    case L.Who.out{} L.Who.out{}:
      {==}

def who.trans(a: L.Who, b: L.Who, c: L.Who) -> {Tt.so(L.Who.is_same(a, b) && L.Who.is_same(b, c), L.Who.is_same(a, c)) == True{} : Bool}:
  match a b c:
    case L.Who.one{} L.Who.one{} L.Who.one{}:
      {==}
    case L.Who.one{} L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.one{} L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.one{} L.Who.two{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.one{} L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.one{} L.Who.out{} L.Who.two{}:
      {==}
    case L.Who.one{} L.Who.out{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.one{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.two{} L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.two{} L.Who.two{}:
      {==}
    case L.Who.two{} L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.two{} L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.two{} L.Who.out{} L.Who.two{}:
      {==}
    case L.Who.two{} L.Who.out{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.one{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.one{} L.Who.two{}:
      {==}
    case L.Who.out{} L.Who.one{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.two{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.two{} L.Who.two{}:
      {==}
    case L.Who.out{} L.Who.two{} L.Who.out{}:
      {==}
    case L.Who.out{} L.Who.out{} L.Who.one{}:
      {==}
    case L.Who.out{} L.Who.out{} L.Who.two{}:
      {==}
    case L.Who.out{} L.Who.out{} L.Who.out{}:
      {==}

def who.all(a: L.Who) -> {(L.Who.is_same(a, L.Who.one{}) || (L.Who.is_same(a, L.Who.two{}) || L.Who.is_same(a, L.Who.out{}))) == True{} : Bool}:
  match a:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      {==}

# Any call and any side
# ---------------------

def any.call(-A: Data, x: L.Call, -f: L.Call -> L.Call, -q: L.Call -> A,
  e: @-a: U32 -> @-b: L.Who -> @-c: U32 -> @-d: Maybe<&2, U32> -> @-g: Maybe<&2, U32> -> @-h: Bool -> @-i: L.Runs -> @-j: L.Answer -> @-k: L.Marks() -> @-m: L.Marks() ->
    {q(f(L.Call{a, b, c, d, g, h, i, j, k, m})) == q(L.Call{a, b, c, d, g, h, i, j, k, m}) : A}) -> {q(f(x)) == q(x) : A}:
  match x:
    case L.Call{a, b, c, d, g, h, i, j, k, m}:
      e(a)(b)(c)(d)(g)(h)(i)(j)(k)(m)

def any.side(-A: Data, x: L.Side, -f: L.Side -> L.Side, -q: L.Side -> A,
  e: @-a: L.View -> @-b: L.Dict(U32) -> @-c: L.Dict(U32) -> @-d: L.Marks() -> @-g: Nat -> @-h: L.Wait -> @-i: L.Marks() -> @-j: L.Marks() -> @-k: L.Us() -> @-m: Maybe<&2, Ro.Say<L.Body>> -> @-n: L.Us() -> @-o: L.News -> @-p: Bool -> @-r: Bool ->
    {q(f(L.Side{a, b, c, d, g, h, i, j, k, m, n, o, p, r})) == q(L.Side{a, b, c, d, g, h, i, j, k, m, n, o, p, r}) : A}) -> {q(f(x)) == q(x) : A}:
  match x:
    case L.Side{a, b, c, d, g, h, i, j, k, m, n, o, p, r}:
      e(a)(b)(c)(d)(g)(h)(i)(j)(k)(m)(n)(o)(p)(r)

# The calls
# ---------

def put.calls(l: L.Link, -c: U32, -y: L.Call) -> {L.Link.calls(L.Link.put(l, c, y)) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, y) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def of.eq(-l: L.Link, -m: L.Link, -k: U32, -p: L.Call -> Bool, e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> {I.of(l, k, p) == I.of(m, k, p) : Bool}:
  %e : {I.there(L.Call, Tr.Tree.get(~L.Call, _, k), p) == I.of(m, k, p) : Bool}
  {==}

def there.pick(b: Bool, -y: L.Call, -m: Maybe<&2, L.Call>, -p: L.Call -> Bool) -> {I.there(L.Call, Tb.pick(L.Call, b, Some{y}, m), p) == Tt.pick(b, p(y), I.there(L.Call, m, p)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def of.put(+l: L.Link, +c: U32, +y: L.Call, +k: U32, -p: L.Call -> Bool) -> {I.of(L.Link.put(l, c, y), k, p) == Tt.pick(U32.is_eq(c, k), p(y), I.of(l, k, p)) : Bool}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), put.calls(l, c, y)) :
    {I.there(L.Call, Tr.Tree.get(~L.Call, _, k), p) == Tt.pick(U32.is_eq(c, k), p(y), I.of(l, k, p)) : Bool}
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), k), Tb.pick(L.Call, U32.is_eq(c, k), Some{y}, I.call(l, k)), Tb.dict.add(~L.Call, L.Link.calls(l), c, y, k)) :
    {I.there(L.Call, _, p) == Tt.pick(U32.is_eq(c, k), p(y), I.of(l, k, p)) : Bool}
  there.pick(U32.is_eq(c, k), y, I.call(l, k), p)

# what is known of a call
def of.at(-l: L.Link, -c: U32, -x: L.Call, -p: L.Call -> Bool, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}) -> {I.of(l, c, p) == p(x) : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{x}, h) : {I.there(L.Call, _, p) == p(x) : Bool}
  {==}

def keep.if(b: Bool, -l: L.Link, +c: U32, +k: U32, -u: Bool, -p: L.Call -> Bool, e: {U32.is_eq(c, k) == b : Bool}, h: {I.of(l, c, p) == u : Bool}) -> {Tt.pick(b, u, I.of(l, k, p)) == I.of(l, k, p) : Bool}:
  match b:
    case True{}:
      %Q.eq.of(c, k, e) : {u == I.of(l, _, p) : Bool}
      Equal.sym(Bool, I.of(l, c, p), u, h)
    case False{}:
      {==}

# the question does not see the change
def of.keep(+l: L.Link, +c: U32, +x: L.Call, +y: L.Call, +k: U32, -p: L.Call -> Bool, h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, e: {p(x) == p(y) : Bool}) -> {I.of(L.Link.put(l, c, y), k, p) == I.of(l, k, p) : Bool}:
  Equal.trans(Bool, I.of(L.Link.put(l, c, y), k, p), Tt.pick(U32.is_eq(c, k), p(y), I.of(l, k, p)), I.of(l, k, p), of.put(l, c, y, k, p),
    keep.if(U32.is_eq(c, k), l, c, k, p(y), p, {==}, Equal.trans(Bool, I.of(l, c, p), p(x), p(y), of.at(l, c, x, p, h), e)))

# Sides
# -----

def put.side(l: L.Link, -c: U32, -y: L.Call, v: L.Who) -> {L.Link.side(L.Link.put(l, c, y), v) == L.Link.side(l, v) : L.Side}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def side.eq(-A: Data, -s: L.Side, -t: L.Side, -q: L.Side -> A, e: {s == t : L.Side}) -> {q(s) == q(t) : A}:
  %e : {q(s) == q(_) : A}
  {==}

def set.calls(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.calls(L.Link.set(l, w, s)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def set.new(l: L.Link, w: L.Who, -s: L.Side, v: L.Who, -q: L.Side -> Bool) -> {q(L.Link.side(L.Link.set(l, w, s), v)) == Tt.pick(L.Who.is_same(w, v), q(s), q(L.Link.side(l, v))) : Bool}:
  match l w v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.out{}:
      {==}

def set.keep(l: L.Link, w: L.Who, -s: L.Side, v: L.Who, -q: L.Side -> Bool, e: {q(s) == q(L.Link.side(l, w)) : Bool}) -> {q(L.Link.side(L.Link.set(l, w, s), v)) == q(L.Link.side(l, v)) : Bool}:
  match l w v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.one{}:
      e
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.two{}:
      e
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.out{}:
      e

# The news of a side
# ------------------

def push.calls.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side) -> {L.Link.calls(L.Link.push.if(b, l, w, s)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match b:
    case True{}:
      {==}
    case False{}:
      set.calls(l, w, s)

def push.calls(+l: L.Link, +w: L.Who, -f: Bool, -x: L.What, -c: U32) -> {L.Link.calls(L.Link.push(l, w, f, x, c)) == L.Link.calls(l) : L.Dict(L.Call)}:
  push.calls.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), f, x, c))

def push.keep.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, +v: L.Who, -q: L.Side -> Bool, e: {q(s) == q(L.Link.side(l, w)) : Bool}) -> {q(L.Link.side(L.Link.push.if(b, l, w, s), v)) == q(L.Link.side(l, v)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      set.keep(l, w, s, v, q, e)

def push.new.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side, +v: L.Who, -q: L.Side -> Bool) ->
  {q(L.Link.side(L.Link.push.if(b, l, w, s), v)) == Tt.pick(Bool.not(b), Tt.pick(L.Who.is_same(w, v), q(s), q(L.Link.side(l, v))), q(L.Link.side(l, v))) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      set.new(l, w, s, v, q)

def push.new(+l: L.Link, +w: L.Who, -f: Bool, -x: L.What, -c: U32, +v: L.Who, -q: L.Side -> Bool, -u: Bool, e: {q(L.Side.push(L.Link.side(l, w), f, x, c)) == u : Bool}) ->
  {q(L.Link.side(L.Link.push(l, w, f, x, c), v)) == Tt.pick(Bool.not(L.Side.is_dead(L.Link.side(l, w))), Tt.pick(L.Who.is_same(w, v), u, q(L.Link.side(l, v))), q(L.Link.side(l, v))) : Bool}:
  %e : {q(L.Link.side(L.Link.push(l, w, f, x, c), v)) == Tt.pick(Bool.not(L.Side.is_dead(L.Link.side(l, w))), Tt.pick(L.Who.is_same(w, v), _, q(L.Link.side(l, v))), q(L.Link.side(l, v))) : Bool}
  push.new.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), f, x, c), v, q)

def push.keep(+l: L.Link, +w: L.Who, -f: Bool, -x: L.What, -c: U32, +v: L.Who, -q: L.Side -> Bool, e: {q(L.Side.push(L.Link.side(l, w), f, x, c)) == q(L.Link.side(l, w)) : Bool}) ->
  {q(L.Link.side(L.Link.push(l, w, f, x, c), v)) == q(L.Link.side(l, v)) : Bool}:
  push.keep.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), f, x, c), v, q, e)

# set, when it is known what the question gets of the new side
def set.new2(+l: L.Link, +w: L.Who, -s: L.Side, +v: L.Who, -q: L.Side -> Bool, -u: Bool, e: {q(s) == u : Bool}) ->
  {q(L.Link.side(L.Link.set(l, w, s), v)) == Tt.pick(L.Who.is_same(w, v), u, q(L.Link.side(l, v))) : Bool}:
  %e : {q(L.Link.side(L.Link.set(l, w, s), v)) == Tt.pick(L.Who.is_same(w, v), _, q(L.Link.side(l, v))) : Bool}
  set.new(l, w, s, v, q)

def of.to(-l: L.Link, -m: L.Link, -k: U32, -p: L.Call -> Bool, e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> {I.of(m, k, p) == I.of(l, k, p) : Bool}:
  %e : {I.of(m, k, p) == I.there(L.Call, Tr.Tree.get(~L.Call, _, k), p) : Bool}
  {==}

def is_some.of(m: Maybe<&2, L.Call>) -> {Maybe.is_some(&2, L.Call, m) == I.there(L.Call, m, x => True{}) : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def has.of(-l: L.Link, +c: U32, +m: Maybe<&2, L.Call>, e: {I.call(l, c) == m : Maybe<&2, L.Call>}) -> {I.c.has(l, c) == I.of(l, c, x => True{}) : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), m, e) : {Maybe.is_some(&2, L.Call, _) == I.there(L.Call, _, x => True{}) : Bool}
  is_some.of(m)

def has.get(+l: L.Link, +c: U32) -> {I.c.has(l, c) == I.of(l, c, x => True{}) : Bool}:
  has.of(l, c, I.call(l, c), {==})

# from a question of any call to whether the call is there
def has.any(+l: L.Link, +m: L.Link, +c: U32, e: {I.of(m, c, x => True{}) == I.of(l, c, x => True{}) : Bool}) -> {I.c.has(m, c) == I.c.has(l, c) : Bool}:
  Equal.trans(Bool, I.c.has(m, c), I.of(m, c, x => True{}), I.c.has(l, c), has.get(m, c),
    Equal.trans(Bool, I.of(m, c, x => True{}), I.of(l, c, x => True{}), I.c.has(l, c), e, Equal.sym(Bool, I.c.has(l, c), I.of(l, c, x => True{}), has.get(l, c))))

# What does not change with the calls and the sides
# -------------------------------------------------

def put.main(l: L.Link, -c: U32, -y: L.Call) -> {L.Link.main(L.Link.put(l, c, y)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def put.shapes(l: L.Link, -c: U32, -y: L.Call) -> {L.Link.shapes(L.Link.put(l, c, y)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def set.main(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.main(L.Link.set(l, w, s)) == L.Link.main(l) : Bool}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def set.shapes(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.shapes(L.Link.set(l, w, s)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def push.main.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side) -> {L.Link.main(L.Link.push.if(b, l, w, s)) == L.Link.main(l) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      set.main(l, w, s)

def push.main(+l: L.Link, +w: L.Who, -f: Bool, -x: L.What, -c: U32) -> {L.Link.main(L.Link.push(l, w, f, x, c)) == L.Link.main(l) : Bool}:
  push.main.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), f, x, c))

def push.shapes.if(b: Bool, +l: L.Link, +w: L.Who, -s: L.Side) -> {L.Link.shapes(L.Link.push.if(b, l, w, s)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match b:
    case True{}:
      {==}
    case False{}:
      set.shapes(l, w, s)

def push.shapes(+l: L.Link, +w: L.Who, -f: Bool, -x: L.What, -c: U32) -> {L.Link.shapes(L.Link.push(l, w, f, x, c)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  push.shapes.if(L.Side.is_dead(L.Link.side(l, w)), l, w, L.Side.push(L.Link.side(l, w), f, x, c))

def node.eq(-l: L.Link, -m: L.Link, -n: U32, e: {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}) -> {I.l.node(m, n) == I.l.node(l, n) : Bool}:
  %e : {I.l.node(m, n) == Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, _, n)) : Bool}
  {==}

def kid.eq(-l: L.Link, -m: L.Link, -n: U32, -k: U32, e: {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}) -> {I.l.kid(m, n, k) == I.l.kid(l, n, k) : Bool}:
  %e : {I.l.kid(m, n, k) == I.there(L.Shape, Tr.Tree.get(~L.Shape, _, n), x => I.has(L.Shape.kids(x), k)) : Bool}
  {==}

# The fields that change
# ----------------------

def has.pick(-A: Data, b: Bool, -x: Maybe<&2, A>, -y: Maybe<&2, A>, -t: Bool, e: {Maybe.is_some(&2, A, x) == t : Bool}) -> {Maybe.is_some(&2, A, Tb.pick(A, b, x, y)) == Tt.pick(b, t, Maybe.is_some(&2, A, y)) : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

def has.del(~A: Data, +t: L.Dict(A), +k: U32, +j: U32) -> {L.Dict.has(~A, Tr.Tree.del(~A, t, k), j) == Tt.pick(U32.is_eq(k, j), False{}, L.Dict.has(~A, t, j)) : Bool}:
  %Equal.sym(Maybe<&2, A>, Tr.Tree.get(~A, Tr.Tree.del(~A, t, k), j), Tb.pick(A, U32.is_eq(k, j), None{}, Tr.Tree.get(~A, t, j)), Tb.dict.del(~A, t, k, j)) :
    {Maybe.is_some(&2, A, _) == Tt.pick(U32.is_eq(k, j), False{}, L.Dict.has(~A, t, j)) : Bool}
  has.pick(A, U32.is_eq(k, j), None{}, Tr.Tree.get(~A, t, j), False{}, {==})

def at.pick(b: Bool, -y: Maybe<&2, U32>, -c: U32) -> {I.is_at(Tb.pick(U32, b, None{}, y), c) == Tt.pick(b, False{}, I.is_at(y, c)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.del(+t: L.Dict(U32), +k: U32, +j: U32, -c: U32) -> {I.is_at(Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), j), c) == Tt.pick(U32.is_eq(k, j), False{}, I.is_at(Tr.Tree.get(~U32, t, j), c)) : Bool}:
  %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), j), Tb.pick(U32, U32.is_eq(k, j), None{}, Tr.Tree.get(~U32, t, j)), Tb.dict.del(~U32, t, k, j)) :
    {I.is_at(_, c) == Tt.pick(U32.is_eq(k, j), False{}, I.is_at(Tr.Tree.get(~U32, t, j), c)) : Bool}
  at.pick(U32.is_eq(k, j), Tr.Tree.get(~U32, t, j), c)

def far.near(s: L.Side, +e: U32, +j: U32) -> {L.Dict.has(~Unit, L.Side.near(L.Side.with_near(s, Tr.Tree.del(~Unit, L.Side.near(s), e))), j) == Tt.pick(U32.is_eq(e, j), False{}, L.Dict.has(~Unit, L.Side.near(s), j)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, +near, _, _, _, _, _, _}:
      has.del(~Unit, near, e, j)

def unopen.open(s: L.Side, +t: U32, +j: U32, -c: U32) ->
  {I.is_at(Tr.Tree.get(~U32, L.Side.open(L.Side.with_open(s, Tr.Tree.del(~U32, L.Side.open(s), t))), j), c) == Tt.pick(U32.is_eq(t, j), False{}, I.is_at(Tr.Tree.get(~U32, L.Side.open(s), j), c)) : Bool}:
  match s:
    case L.Side{_, _, +open, _, _, _, _, _, _, _, _, _, _, _}:
      at.del(open, t, j, c)

def gone(b: Bool, -t: L.Marks(), +e: U32, +j: U32, k: {U32.is_eq(e, j) == b : Bool}, h: {L.Dict.has(~Unit, t, e) == False{} : Bool}) -> {L.Dict.has(~Unit, t, j) == Tt.pick(b, False{}, L.Dict.has(~Unit, t, j)) : Bool}:
  match b:
    case True{}:
      %Q.eq.of(e, j, k) : {L.Dict.has(~Unit, t, _) == False{} : Bool}
      h
    case False{}:
      {==}

def drop.work.if(b: Bool, s: L.Side, +e: U32, +j: U32, h: {L.Dict.has(~Unit, L.Side.work(s), e) == b : Bool}) ->
  {L.Dict.has(~Unit, L.Side.work(L.Side.del_work.if(b, s, e)), j) == Tt.pick(U32.is_eq(e, j), False{}, L.Dict.has(~Unit, L.Side.work(s), j)) : Bool}:
  match b s:
    case True{} L.Side{_, _, _, +work, _, _, _, _, _, _, _, _, _, _}:
      has.del(~Unit, work, e, j)
    case False{} +same:
      gone(U32.is_eq(e, j), L.Side.work(same), e, j, {==}, h)

def drop.work(+s: L.Side, +e: U32, +j: U32) -> {L.Dict.has(~Unit, L.Side.work(L.Side.del_work(s, e)), j) == Tt.pick(U32.is_eq(e, j), False{}, L.Dict.has(~Unit, L.Side.work(s), j)) : Bool}:
  drop.work.if(L.Dict.has(~Unit, L.Side.work(s), e), s, e, j, {==})

# any question that does not see the work
def drop.keep.if(b: Bool, s: L.Side, -e: U32, -q: L.Side -> Bool,
  h: @-a: L.View -> @-b: L.Dict(U32) -> @-c: L.Dict(U32) -> @-d: L.Marks() -> @-g: Nat -> @-h: L.Wait -> @-i: L.Marks() -> @-j: L.Marks() -> @-k: L.Us() -> @-m: Maybe<&2, Ro.Say<L.Body>> -> @-n: L.Us() -> @-o: L.News -> @-p: Bool -> @-r: Bool -> @-d2: L.Marks() -> @-g2: Nat ->
    {q(L.Side{a, b, c, d2, g2, h, i, j, k, m, n, o, p, r}) == q(L.Side{a, b, c, d, g, h, i, j, k, m, n, o, p, r}) : Bool}) -> {q(L.Side.del_work.if(b, s, e)) == q(s) : Bool}:
  match b s:
    case True{} L.Side{a, b, c, d, g, w, i, j, k, m, n, o, p, r}:
      h(a)(b)(c)(d)(g)(w)(i)(j)(k)(m)(n)(o)(p)(r)(Tr.Tree.del(~Unit, d, e))(Nat.sub(g, 1n))
    case False{} same:
      {==}

def push.first(b: Bool, -c: U32, -xs: L.Us(), -j: U32) -> {I.has(Rd.Us.if(b, c, xs), j) == Tt.pick(b, U32.is_eq(c, j) || I.has(xs, j), I.has(xs, j)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def queue.push(q: L.Queue, +c: U32, +j: U32) -> {I.in_queue(L.Queue.push(q, c), j) == Tt.pick(U32.is_eq(c, j), True{}, I.in_queue(q, j)) : Bool}:
  match q:
    case L.Queue{+todo, +late}:
      pick.or(U32.is_eq(c, j), I.has(todo, j), I.has(late, j))

# a question that does not see what is pushed
def push.any(x: L.Side, -f: Bool, -w: L.What, -u: U32, -q: L.Side -> Bool,
  e: @-a: L.View -> @-b: L.Dict(U32) -> @-c: L.Dict(U32) -> @-d: L.Marks() -> @-g: Nat -> @-h: L.Wait -> @-i: L.Marks() -> @-j: L.Marks() -> @-k: L.Us() -> @-m: Maybe<&2, Ro.Say<L.Body>> -> @-n: L.Us() -> @-o: L.Queue -> @-o2: L.Queue -> @-o3: L.Queue -> @-p: Bool -> @-r: Bool -> 
    {q(L.Side.push(L.Side{a, b, c, d, g, h, i, j, k, m, n, L.News{o, o2, o3}, p, r}, f, w, u)) == q(L.Side{a, b, c, d, g, h, i, j, k, m, n, L.News{o, o2, o3}, p, r}) : Bool}) -> {q(L.Side.push(x, f, w, u)) == q(x) : Bool}:
  match x:
    case L.Side{a, b, c, d, g, h, i, j, k, m, n, L.News{o, o2, o3}, p, r}:
      e(a)(b)(c)(d)(g)(h)(i)(j)(k)(m)(n)(o)(o2)(o3)(p)(r)

def push.answer(s: L.Side, -f: Bool, +c: U32, +j: U32) -> {I.in_queue(I.answers(L.Side.news(L.Side.push(s, f, L.What.answer{}, c))), j) == Tt.pick(U32.is_eq(c, j), True{}, I.in_queue(I.answers(L.Side.news(s)), j)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{a, _, _}, _, _}:
      queue.push(a, c, j)

def push.cancel(s: L.Side, -f: Bool, +c: U32, +j: U32) -> {I.in_queue(I.cancels(L.Side.news(L.Side.push(s, f, L.What.cancel{}, c))), j) == Tt.pick(U32.is_eq(c, j), True{}, I.in_queue(I.cancels(L.Side.news(s)), j)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, _, a}, _, _}:
      queue.push(a, c, j)

def push.submit(s: L.Side, -f: Bool, +c: U32, +j: U32) -> {I.in_queue(I.submits(L.Side.news(L.Side.push(s, f, L.What.submit{}, c))), j) == Tt.pick(U32.is_eq(c, j), True{}, I.in_queue(I.submits(L.Side.news(s)), j)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, L.News{_, a, _}, _, _}:
      queue.push(a, c, j)

def push.firsts(s: L.Side, f: Bool, -x: L.What, -c: U32, -j: U32) -> {I.has(L.Side.first(L.Side.push(s, f, x, c)), j) == Tt.pick(f, U32.is_eq(c, j) || I.has(L.Side.first(s), j), I.has(L.Side.first(s), j)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, first, _, _, _}:
      push.first(f, c, first, j)

def or.assoc(a: Bool, -b: Bool, -c: Bool) -> {(a || b) || c == a || (b || c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def in.append(xs: L.Us(), -ys: L.Us(), +j: U32) -> {I.has(List.append(&2, U32, xs, ys), j) == I.has(xs, j) || I.has(ys, j) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, I.has(List.append(&2, U32, rest, ys), j), I.has(rest, j) || I.has(ys, j), in.append(rest, ys, j)) : {U32.is_eq(x, j) || _ == (U32.is_eq(x, j) || I.has(rest, j)) || I.has(ys, j) : Bool}
      Equal.sym(Bool, (U32.is_eq(x, j) || I.has(rest, j)) || I.has(ys, j), U32.is_eq(x, j) || (I.has(rest, j) || I.has(ys, j)), or.assoc(U32.is_eq(x, j), I.has(rest, j), I.has(ys, j)))

def in.parts(+t: L.Marks(), -ys: L.Us(), +j: U32, f: Ks.Fit(Unit, t)) -> {I.has(List.append(&2, U32, Tr.Tree.keys(~Unit, t), ys), j) == L.Dict.has(~Unit, t, j) || I.has(ys, j) : Bool}:
  %Ks.keys(~Unit, t, j, f) : {I.has(List.append(&2, U32, Tr.Tree.keys(~Unit, t), ys), j) == _ || I.has(ys, j) : Bool}
  in.append(Tr.Tree.keys(~Unit, t), ys, j)

def or.false(a: Bool) -> {a == a || False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}
