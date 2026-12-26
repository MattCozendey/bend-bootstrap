import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../../Core/proofs/array.bend as Ar
import ../../Core/proofs/places.bend as P
import ../../Core/proofs/top_nums.bend as Tn
import ../../Core/proofs/eval_store.bend as Es
import ../reader.bend as J

# The table of ../reader.bend
# ===========================
#
# The item that was put at a number is there, and each other number keeps its item.

# One step
# --------

def pick_with(w: Nat, -x: J.Table, t: J.Table) -> {J.Table.pick(w, J.Table.with(w, x, t)) == x : J.Table}:
  match w t:
    case 0n J.Table.none{}:
      {==}
    case 0n J.Table.leaf{_}:
      {==}
    case 0n J.Table.node{_, _, _, _}:
      {==}
    case 1n J.Table.none{}:
      {==}
    case 1n J.Table.leaf{_}:
      {==}
    case 1n J.Table.node{_, _, _, _}:
      {==}
    case 2n J.Table.none{}:
      {==}
    case 2n J.Table.leaf{_}:
      {==}
    case 2n J.Table.node{_, _, _, _}:
      {==}
    case 3n+_ J.Table.none{}:
      {==}
    case 3n+_ J.Table.leaf{_}:
      {==}
    case 3n+_ J.Table.node{_, _, _, _}:
      {==}

def pick_other(t: J.Table, w: Nat, v: Nat, -x: J.Table, lw: {Nat.is_lt(w, 4n) == True{} : Bool}, lv: {Nat.is_lt(v, 4n) == True{} : Bool}, ne: {Nat.is_eq(w, v) == False{} : Bool}) -> {J.Table.pick(v, J.Table.with(w, x, t)) == J.Table.pick(v, t) : J.Table}:
  match t w v:
    case J.Table.none{} 0n 0n:
      Ar.no({J.Table.pick(0n, J.Table.with(0n, x, J.Table.none{})) == J.Table.pick(0n, J.Table.none{}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.none{} 0n 1n:
      {==}
    case J.Table.none{} 0n 2n:
      {==}
    case J.Table.none{} 0n 3n:
      {==}
    case J.Table.none{} 0n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(0n, x, J.Table.none{})) == J.Table.pick(4n+v, J.Table.none{}) : J.Table}, v, lv)
    case J.Table.none{} 1n 0n:
      {==}
    case J.Table.none{} 1n 1n:
      Ar.no({J.Table.pick(1n, J.Table.with(1n, x, J.Table.none{})) == J.Table.pick(1n, J.Table.none{}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.none{} 1n 2n:
      {==}
    case J.Table.none{} 1n 3n:
      {==}
    case J.Table.none{} 1n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(1n, x, J.Table.none{})) == J.Table.pick(4n+v, J.Table.none{}) : J.Table}, v, lv)
    case J.Table.none{} 2n 0n:
      {==}
    case J.Table.none{} 2n 1n:
      {==}
    case J.Table.none{} 2n 2n:
      Ar.no({J.Table.pick(2n, J.Table.with(2n, x, J.Table.none{})) == J.Table.pick(2n, J.Table.none{}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.none{} 2n 3n:
      {==}
    case J.Table.none{} 2n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(2n, x, J.Table.none{})) == J.Table.pick(4n+v, J.Table.none{}) : J.Table}, v, lv)
    case J.Table.none{} 3n 0n:
      {==}
    case J.Table.none{} 3n 1n:
      {==}
    case J.Table.none{} 3n 2n:
      {==}
    case J.Table.none{} 3n 3n:
      Ar.no({J.Table.pick(3n, J.Table.with(3n, x, J.Table.none{})) == J.Table.pick(3n, J.Table.none{}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.none{} 3n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(3n, x, J.Table.none{})) == J.Table.pick(4n+v, J.Table.none{}) : J.Table}, v, lv)
    case J.Table.none{} 4n+w v:
      K.lt.zero({J.Table.pick(v, J.Table.with(4n+w, x, J.Table.none{})) == J.Table.pick(v, J.Table.none{}) : J.Table}, w, lw)
    case J.Table.leaf{x0} 0n 0n:
      Ar.no({J.Table.pick(0n, J.Table.with(0n, x, J.Table.leaf{x0})) == J.Table.pick(0n, J.Table.leaf{x0}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.leaf{x0} 0n 1n:
      {==}
    case J.Table.leaf{x0} 0n 2n:
      {==}
    case J.Table.leaf{x0} 0n 3n:
      {==}
    case J.Table.leaf{x0} 0n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(0n, x, J.Table.leaf{x0})) == J.Table.pick(4n+v, J.Table.leaf{x0}) : J.Table}, v, lv)
    case J.Table.leaf{x0} 1n 0n:
      {==}
    case J.Table.leaf{x0} 1n 1n:
      Ar.no({J.Table.pick(1n, J.Table.with(1n, x, J.Table.leaf{x0})) == J.Table.pick(1n, J.Table.leaf{x0}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.leaf{x0} 1n 2n:
      {==}
    case J.Table.leaf{x0} 1n 3n:
      {==}
    case J.Table.leaf{x0} 1n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(1n, x, J.Table.leaf{x0})) == J.Table.pick(4n+v, J.Table.leaf{x0}) : J.Table}, v, lv)
    case J.Table.leaf{x0} 2n 0n:
      {==}
    case J.Table.leaf{x0} 2n 1n:
      {==}
    case J.Table.leaf{x0} 2n 2n:
      Ar.no({J.Table.pick(2n, J.Table.with(2n, x, J.Table.leaf{x0})) == J.Table.pick(2n, J.Table.leaf{x0}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.leaf{x0} 2n 3n:
      {==}
    case J.Table.leaf{x0} 2n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(2n, x, J.Table.leaf{x0})) == J.Table.pick(4n+v, J.Table.leaf{x0}) : J.Table}, v, lv)
    case J.Table.leaf{x0} 3n 0n:
      {==}
    case J.Table.leaf{x0} 3n 1n:
      {==}
    case J.Table.leaf{x0} 3n 2n:
      {==}
    case J.Table.leaf{x0} 3n 3n:
      Ar.no({J.Table.pick(3n, J.Table.with(3n, x, J.Table.leaf{x0})) == J.Table.pick(3n, J.Table.leaf{x0}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.leaf{x0} 3n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(3n, x, J.Table.leaf{x0})) == J.Table.pick(4n+v, J.Table.leaf{x0}) : J.Table}, v, lv)
    case J.Table.leaf{x0} 4n+w v:
      K.lt.zero({J.Table.pick(v, J.Table.with(4n+w, x, J.Table.leaf{x0})) == J.Table.pick(v, J.Table.leaf{x0}) : J.Table}, w, lw)
    case J.Table.node{a, b, c, d} 0n 0n:
      Ar.no({J.Table.pick(0n, J.Table.with(0n, x, J.Table.node{a, b, c, d})) == J.Table.pick(0n, J.Table.node{a, b, c, d}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.node{a, b, c, d} 0n 1n:
      {==}
    case J.Table.node{a, b, c, d} 0n 2n:
      {==}
    case J.Table.node{a, b, c, d} 0n 3n:
      {==}
    case J.Table.node{a, b, c, d} 0n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(0n, x, J.Table.node{a, b, c, d})) == J.Table.pick(4n+v, J.Table.node{a, b, c, d}) : J.Table}, v, lv)
    case J.Table.node{a, b, c, d} 1n 0n:
      {==}
    case J.Table.node{a, b, c, d} 1n 1n:
      Ar.no({J.Table.pick(1n, J.Table.with(1n, x, J.Table.node{a, b, c, d})) == J.Table.pick(1n, J.Table.node{a, b, c, d}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.node{a, b, c, d} 1n 2n:
      {==}
    case J.Table.node{a, b, c, d} 1n 3n:
      {==}
    case J.Table.node{a, b, c, d} 1n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(1n, x, J.Table.node{a, b, c, d})) == J.Table.pick(4n+v, J.Table.node{a, b, c, d}) : J.Table}, v, lv)
    case J.Table.node{a, b, c, d} 2n 0n:
      {==}
    case J.Table.node{a, b, c, d} 2n 1n:
      {==}
    case J.Table.node{a, b, c, d} 2n 2n:
      Ar.no({J.Table.pick(2n, J.Table.with(2n, x, J.Table.node{a, b, c, d})) == J.Table.pick(2n, J.Table.node{a, b, c, d}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.node{a, b, c, d} 2n 3n:
      {==}
    case J.Table.node{a, b, c, d} 2n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(2n, x, J.Table.node{a, b, c, d})) == J.Table.pick(4n+v, J.Table.node{a, b, c, d}) : J.Table}, v, lv)
    case J.Table.node{a, b, c, d} 3n 0n:
      {==}
    case J.Table.node{a, b, c, d} 3n 1n:
      {==}
    case J.Table.node{a, b, c, d} 3n 2n:
      {==}
    case J.Table.node{a, b, c, d} 3n 3n:
      Ar.no({J.Table.pick(3n, J.Table.with(3n, x, J.Table.node{a, b, c, d})) == J.Table.pick(3n, J.Table.node{a, b, c, d}) : J.Table}, Equal.sym(Bool, True{}, False{}, ne))
    case J.Table.node{a, b, c, d} 3n 4n+v:
      K.lt.zero({J.Table.pick(4n+v, J.Table.with(3n, x, J.Table.node{a, b, c, d})) == J.Table.pick(4n+v, J.Table.node{a, b, c, d}) : J.Table}, v, lv)
    case J.Table.node{a, b, c, d} 4n+w v:
      K.lt.zero({J.Table.pick(v, J.Table.with(4n+w, x, J.Table.node{a, b, c, d})) == J.Table.pick(v, J.Table.node{a, b, c, d}) : J.Table}, w, lw)

# The way of a number
# -------------------

# the two lowest bits
def Low(x: U32) -> Nat:
  match x:
    case U32{WCon{a, WCon{b, _}}}:
      Q.bit(a, Q.bit(b, 0n))

def and_zero(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      %Equal.sym(Word(p), Word.and(p, t, Word.zero(p)), Word.zero(p), and_zero(p, t)) : {WCon{Bool.and(b, False{}), _} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
      Equal.cong(Bool, Word(1n+p), c => WCon{c, Word.zero(p)}, Bool.and(b, False{}), False{}, K.and.f(b))

def low_bits(a: Bool, b: Bool) -> {Word.to_nat(32n, WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), Word.zero(30n)}}) == Q.bit(a, Q.bit(b, 0n)) : Nat}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def low_is(x: U32) -> {U32.to_nat(U32.and(x, 3)) == Low(x) : Nat}:
  match x:
    case U32{WCon{+a, WCon{+b, +r}}}:
      %Equal.sym(Word(30n), Word.and(30n, r, Word.zero(30n)), Word.zero(30n), and_zero(30n, r)) : {Word.to_nat(32n, WCon{Bool.and(a, True{}), WCon{Bool.and(b, True{}), _}}) == Q.bit(a, Q.bit(b, 0n)) : Nat}
      low_bits(a, b)

def low_lt(x: U32) -> {Nat.is_lt(Low(x), 4n) == True{} : Bool}:
  match x:
    case U32{WCon{True{}, WCon{True{}, _}}}:
      {==}
    case U32{WCon{True{}, WCon{False{}, _}}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, _}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, _}}}:
      {==}

def way_lt(+m: Nat, +i: U32) -> {Nat.is_lt(J.Table.way(m, i), 4n) == True{} : Bool}:
  +x = U32.shrn(i, Nat.add(m, m))
  %Equal.sym(Nat, U32.to_nat(U32.and(x, 3)), Low(x), low_is(x)) : {Nat.is_lt(_, 4n) == True{} : Bool}
  low_lt(x)

# A number is its ways
# --------------------

def Unpad(n: Nat, w: Word(1n+n)) -> Word(n):
  match n w:
    case 0n _:
      WNil{}
    case 1n+p WCon{b, t}:
      WCon{b, Unpad(p, t)}

def unpad(n: Nat, w: Word(n)) -> {Unpad(n, Word.shr.pad(n, w)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Word(p), Word(1n+p), u => WCon{b, u}, Unpad(p, Word.shr.pad(p, t)), t, unpad(p, t))

# x without its two lowest bits, from two steps to the right
def Rest(x: U32) -> Word(30n):
  match x:
    case U32{w}:
      Unpad(30n, Unpad(31n, w))

def rest(-a: Bool, -b: Bool, +r: Word(30n)) -> {Rest(U32.shr(U32.shr(U32{WCon{a, WCon{b, r}}}))) == r : Word(30n)}:
  %Equal.sym(Word(31n), Unpad(31n, Word.shr.pad(31n, Word.shr.pad(30n, r))), Word.shr.pad(30n, r), unpad(31n, Word.shr.pad(30n, r))) : {Unpad(30n, _) == r : Word(30n)}
  unpad(30n, r)

def First(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n:
      True{}
    case 2n:
      False{}
    case _:
      True{}

def Second(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n:
      False{}
    case _:
      True{}

def first(a: Bool, b: Bool) -> {First(Q.bit(a, Q.bit(b, 0n))) == a : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def second(a: Bool, b: Bool) -> {Second(Q.bit(a, Q.bit(b, 0n))) == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# from fa == a, fa == fb and fb == b
def across(-T: Data, -a: T, -fa: T, -fb: T, -b: T, ea: {fa == a : T}, e: {fa == fb : T}, eb: {fb == b : T}) -> {a == b : T}:
  %ea : {_ == b : T}
  Equal.trans(T, fa, fb, b, e, eb)

def same_word(x: U32, y: U32, +e: {U32.shr(U32.shr(x)) == U32.shr(U32.shr(y)) : U32}, +l: {Low(x) == Low(y) : Nat}) -> {x == y : U32}:
  match x y:
    case U32{WCon{+a, WCon{+b, +r}}} U32{WCon{+c, WCon{+d, +s}}}:
      +m = Q.bit(a, Q.bit(b, 0n))
      +n = Q.bit(c, Q.bit(d, 0n))
      +u = U32.shr(U32.shr(U32{WCon{a, WCon{b, r}}}))
      +v = U32.shr(U32.shr(U32{WCon{c, WCon{d, s}}}))
      %across(Bool, a, First(m), First(n), c, first(a, b), Equal.cong(Nat, Bool, k => First(k), m, n, l), first(c, d)) : {U32{WCon{a, WCon{b, r}}} == U32{WCon{_, WCon{d, s}}} : U32}
      %across(Bool, b, Second(m), Second(n), d, second(a, b), Equal.cong(Nat, Bool, k => Second(k), m, n, l), second(c, d)) : {U32{WCon{a, WCon{b, r}}} == U32{WCon{a, WCon{_, s}}} : U32}
      %across(Word(30n), r, Rest(u), Rest(v), s, rest(a, b, r), Equal.cong(U32, Word(30n), k => Rest(k), u, v, e), rest(c, d, s)) : {U32{WCon{a, WCon{b, r}}} == U32{WCon{a, WCon{b, _}}} : U32}
      {==}

# i and j go the same way at each of the last n steps
def Same(n: Nat, +i: U32, +j: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++m:
      Bool.and(Nat.is_eq(J.Table.way(m, i), J.Table.way(m, j)), Same(m, i, j))

def same(n: Nat, +i: U32, +j: U32, top: {U32.shrn(i, Nat.add(n, n)) == U32.shrn(j, Nat.add(n, n)) : U32}, +s: {Same(n, i, j) == True{} : Bool}) -> {i == j : U32}:
  match n:
    case 0n:
      top
    case 1n++m:
      +x = U32.shrn(i, Nat.add(m, m))
      +y = U32.shrn(j, Nat.add(m, m))
      +we = K.eq.nat(J.Table.way(m, i), J.Table.way(m, j), K.and.l(Nat.is_eq(J.Table.way(m, i), J.Table.way(m, j)), Same(m, i, j), s))
      same(m, i, j,
        same_word(x, y, (%K.add.succ(m, m) : {U32.shr(U32.shrn(i, _)) == U32.shr(U32.shrn(j, _)) : U32}; top : {U32.shr(U32.shr(x)) == U32.shr(U32.shr(y)) : U32}),
          across(Nat, Low(x), U32.to_nat(U32.and(x, 3)), U32.to_nat(U32.and(y, 3)), Low(y), low_is(x), we, low_is(y))),
        K.and.r(Nat.is_eq(J.Table.way(m, i), J.Table.way(m, j)), Same(m, i, j), s))

# Get and put
# -----------

def get_same(n: Nat, +i: U32, +x: Bk.Item, +t: J.Table) -> {J.Table.get(n, i, J.Table.put(n, i, x, t)) == x : Bk.Item}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      +w = J.Table.way(m, i)
      +u = J.Table.pick(w, t)
      %Equal.sym(J.Table, J.Table.pick(w, J.Table.with(w, J.Table.put(m, i, x, u), t)), J.Table.put(m, i, x, u), pick_with(w, J.Table.put(m, i, x, u), t)) : {J.Table.get(m, i, _) == x : Bk.Item}
      get_same(m, i, x, u)

def get_step(b: Bool, +m: Nat, +i: U32, +j: U32, +x: Bk.Item, +t: J.Table, +e: {Nat.is_eq(J.Table.way(m, i), J.Table.way(m, j)) == b : Bool}, s: {Bool.and(b, Same(m, i, j)) == False{} : Bool},
  ih: @+u: J.Table -> @q: {Same(m, i, j) == False{} : Bool} -> {J.Table.get(m, j, J.Table.put(m, i, x, u)) == J.Table.get(m, j, u) : Bk.Item}) ->
  {J.Table.get(1n+m, j, J.Table.put(1n+m, i, x, t)) == J.Table.get(1n+m, j, t) : Bk.Item}:
  match b:
    case True{}:
      +w = J.Table.way(m, i)
      +u = J.Table.pick(w, t)
      %K.eq.nat(w, J.Table.way(m, j), e) : {J.Table.get(m, j, J.Table.pick(_, J.Table.with(w, J.Table.put(m, i, x, u), t))) == J.Table.get(m, j, J.Table.pick(_, t)) : Bk.Item}
      %Equal.sym(J.Table, J.Table.pick(w, J.Table.with(w, J.Table.put(m, i, x, u), t)), J.Table.put(m, i, x, u), pick_with(w, J.Table.put(m, i, x, u), t)) : {J.Table.get(m, j, _) == J.Table.get(m, j, u) : Bk.Item}
      ih(u)(s)
    case False{}:
      +w = J.Table.way(m, i)
      +v = J.Table.way(m, j)
      Equal.cong(J.Table, Bk.Item, r => J.Table.get(m, j, r), J.Table.pick(v, J.Table.with(w, J.Table.put(m, i, x, J.Table.pick(w, t)), t)), J.Table.pick(v, t),
        pick_other(t, w, v, J.Table.put(m, i, x, J.Table.pick(w, t)), way_lt(m, i), way_lt(m, j), e))

# the number j keeps its item when i goes another way
def get_other(n: Nat, +i: U32, +j: U32, +x: Bk.Item, +t: J.Table, s: {Same(n, i, j) == False{} : Bool}) -> {J.Table.get(n, j, J.Table.put(n, i, x, t)) == J.Table.get(n, j, t) : Bk.Item}:
  match n:
    case 0n:
      Ar.no({J.Table.get(0n, j, J.Table.put(0n, i, x, t)) == J.Table.get(0n, j, t) : Bk.Item}, Equal.sym(Bool, True{}, False{}, s))
    case 1n++m:
      get_step(Nat.is_eq(J.Table.way(m, i), J.Table.way(m, j)), m, i, j, x, t, {==}, s, u => q => get_other(m, i, j, x, u, q))

# Numbers below 2^d
# -----------------

def far(+d: Nat, +u: U32, h: {Nat.is_lt(U32.to_nat(u), P.Pow(d)) == True{} : Bool}, +f: {N.fits(32n, U32.to_nat(u)) == True{} : Bool}) -> {U32.shrn(u, 1n+d) == 0 : U32}:
  +n = U32.to_nat(u)
  +z = K.lt.one(Q.halved(d, n), Ho.halved.lt(d, n, 1n, (%Tn.pow_times(d) : {Nat.is_lt(n, _) == True{} : Bool}; h : {Nat.is_lt(n, Q.times2(d, 1n)) == True{} : Bool})))
  Equal.cong(U32, U32, x => U32.shr(x), U32.shrn(u, d), 0,
    (%Es.from_to(u) : {U32.shrn(_, d) == 0 : U32};
     %Equal.sym(U32, U32.shrn(U.U(n), d), U.U(Q.halved(d, n)), Ho.shrn(d, n, f)) : {_ == 0 : U32};
     %Equal.sym(Nat, Q.halved(d, n), 0n, z) : {U.U(_) == 0 : U32};
     {==} : {U32.shrn(u, d) == 0 : U32}))
