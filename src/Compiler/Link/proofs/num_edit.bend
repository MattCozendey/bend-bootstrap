# Link: the functions of the edits
# ================================
#
# What the lists of functions that come and go say of the function u of the home h.

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/index.bend as Ix
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_sorted.bend as S
import ./num_func.bend as F
import ./num_reg.bend as G

def One() -> Data:
  Maybe<&2, Lk.Func>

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

def is.eq(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      K.ff({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      K.ff({GT{} == EQ{} : Cmp}, h)

def not.by(b: Bool, h: {b == True{} : Bool} -> {True{} == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      h({==})
    case False{}:
      {==}

# functions with two numbers
def ne.u(+f: Lk.Func, +g: Lk.Func, +h: {Nat.is_eq(F.U(f), F.U(g)) == False{} : Bool}) -> {Cmp.is_eq(Lk.Func.cmp(f, g)) == False{} : Bool}:
  not.by(Cmp.is_eq(Lk.Func.cmp(f, g)), e => (%K.eq.refl(F.U(f)) : {_ == False{} : Bool};
    (%Equal.sym(Nat, F.U(f), F.U(g), F.same.u(f, g, is.eq(Lk.Func.cmp(f, g), e))) : {Nat.is_eq(F.U(f), _) == False{} : Bool}; h) : {True{} == False{} : Bool}))

# functions of two homes
def ne.h(+f: Lk.Func, +g: Lk.Func, +h: {Cmp.is_eq(Lk.Home.cmp(F.H(f), F.H(g))) == False{} : Bool}) -> {Cmp.is_eq(Lk.Func.cmp(f, g)) == False{} : Bool}:
  not.by(Cmp.is_eq(Lk.Func.cmp(f, g)), e =>
    Equal.trans(Bool, True{}, Cmp.is_eq(Lk.Home.cmp(F.H(f), F.H(f))), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), EQ{}, Lk.Home.cmp(F.H(f), F.H(f)), Equal.sym(Cmp, Lk.Home.cmp(F.H(f), F.H(f)), EQ{}, O.home.refl(F.H(f)))),
      (%Equal.sym(Nt.Home, F.H(f), F.H(g), F.same.h(f, g, is.eq(Lk.Func.cmp(f, g), e))) : {Cmp.is_eq(Lk.Home.cmp(F.H(f), _)) == False{} : Bool}; h)))

# Functions in a list
# -------------------

def First(-A: Data, m: Maybe<&2, A>, n: Maybe<&2, A>) -> Maybe<&2, A>:
  match m:
    case Some{x}:
      Some{x}
    case None{}:
      n

def or.none(-A: Data, m: Maybe<&2, A>) -> {First(A, m, None{}) == m : Maybe<&2, A>}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def or.assoc(-A: Data, a: Maybe<&2, A>, -b: Maybe<&2, A>, -c: Maybe<&2, A>) -> {First(A, First(A, a, b), c) == First(A, a, First(A, b, c)) : Maybe<&2, A>}:
  match a:
    case Some{_}:
      {==}
    case None{}:
      {==}

# the last one of fs that is z in the order
def In(fs: F.Fns(), +z: Lk.Func) -> One():
  match fs:
    case Nil{}:
      None{}
    case Con{+f, rest}:
      First(Lk.Func, In(rest, z), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}))

def in.app(xs: F.Fns(), +ys: F.Fns(), +z: Lk.Func) -> {In(List.append(&2, Lk.Func, xs, ys), z) == First(Lk.Func, In(ys, z), In(xs, z)) : One()}:
  match xs:
    case Nil{}:
      Equal.sym(One(), First(Lk.Func, In(ys, z), None{}), In(ys, z), or.none(Lk.Func, In(ys, z)))
    case Con{+f, +rest}:
      +a = S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{})
      Equal.trans(One(), First(Lk.Func, In(List.append(&2, Lk.Func, rest, ys), z), a), First(Lk.Func, First(Lk.Func, In(ys, z), In(rest, z)), a), First(Lk.Func, In(ys, z), First(Lk.Func, In(rest, z), a)),
        Equal.cong(One(), One(), m => First(Lk.Func, m, a), In(List.append(&2, Lk.Func, rest, ys), z), First(Lk.Func, In(ys, z), In(rest, z)), in.app(rest, ys, z)),
        or.assoc(Lk.Func, In(ys, z), In(rest, z), a))

# a function that is not the first one
def in.skip(+f: Lk.Func, +rest: F.Fns(), +z: Lk.Func, h: {Cmp.is_eq(Lk.Func.cmp(z, f)) == False{} : Bool}) -> {In(Con{f, rest}, z) == In(rest, z) : One()}:
  %Equal.sym(One(), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), None{}, at.no(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}, h)) : {First(Lk.Func, In(rest, z), _) == In(rest, z) : One()}
  or.none(Lk.Func, In(rest, z))

# those of another home
def in.home(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: F.Fns(), +z: Lk.Func, +e: {Cmp.is_eq(Lk.Home.cmp(F.H(z), h)) == False{} : Bool}) -> {In(F.Fns.of(bs, h, n, r), z) == In(r, z) : One()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(One(), In(Con{F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r)}, z), In(F.Fns.of(rest, h, 1n+n, r), z), In(r, z),
        in.skip(F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r), z, ne.h(z, F.Fn(h, n, b), e)), in.home(rest, h, 1n+n, r, z, e))

def lt.ne(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  K.lt.ne(a, b, h)

# those with larger numbers
def in.late(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: F.Fns(), +z: Lk.Func, +e: {Nat.is_lt(F.U(z), n) == True{} : Bool}) -> {In(F.Fns.of(bs, h, n, r), z) == In(r, z) : One()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(One(), In(Con{F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r)}, z), In(F.Fns.of(rest, h, 1n+n, r), z), In(r, z),
        in.skip(F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r), z, ne.u(z, F.Fn(h, n, b), lt.ne(F.U(z), n, e))), in.late(rest, h, 1n+n, r, z, K.lt.succ(F.U(z), n, e)))

# the function u of h, whose body is b
def Its(+h: Nt.Home, +u: Nat, b: Maybe<&2, Ob.Body>) -> One():
  match b:
    case Some{+b0}:
      Some{F.Fn(h, u, b0)}
    case None{}:
      None{}

def Nth(bs: List<&2, Ob.Body>, +h: Nt.Home, +u: Nat, k: Nat) -> One():
  Its(h, u, List.get(&2, Ob.Body, bs, k))

def lt.self(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.self(p)

def add.ne(n: Nat, +j: Nat) -> {Nat.is_eq(Nat.add(n, 1n+j), n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      add.ne(p, j)

def in.nth(bs: List<&2, Ob.Body>, k: Nat, +h: Nt.Home, +n: Nat, +r: F.Fns(), +c: Ob.Body) -> {In(F.Fns.of(bs, h, n, r), F.Fn(h, Nat.add(n, k), c)) == First(Lk.Func, In(r, F.Fn(h, Nat.add(n, k), c)), Nth(bs, h, Nat.add(n, k), k)) : One()}:
  match bs k:
    case Nil{} +j:
      Equal.sym(One(), First(Lk.Func, In(r, F.Fn(h, Nat.add(n, j), c)), None{}), In(r, F.Fn(h, Nat.add(n, j), c)), or.none(Lk.Func, In(r, F.Fn(h, Nat.add(n, j), c))))
    case Con{+b, +rest} 0n:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {In(F.Fns.of(Con{b, rest}, h, n, r), F.Fn(h, _, c)) == First(Lk.Func, In(r, F.Fn(h, _, c)), Some{F.Fn(h, _, b)}) : One()}
      +z = F.Fn(h, n, c)
      %Equal.sym(Cmp, Lk.Func.cmp(F.Fn(h, n, c), F.Fn(h, n, b)), EQ{}, F.fn.refl(h, n, c, b)) :
        {First(Lk.Func, In(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, n, c)), S.At(Lk.Func, _, Some{F.Fn(h, n, b)}, None{})) == First(Lk.Func, In(r, F.Fn(h, n, c)), Some{F.Fn(h, n, b)}) : One()}
      Equal.cong(One(), One(), m => First(Lk.Func, m, Some{F.Fn(h, n, b)}), In(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, n, c)), In(r, F.Fn(h, n, c)), in.late(rest, h, 1n+n, r, F.Fn(h, n, c), lt.self(n)))
    case Con{+b, +rest} 1n++j:
      +u = Nat.add(n, 1n+j)
      Equal.trans(One(), In(Con{F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r)}, F.Fn(h, u, c)), In(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, u, c)), First(Lk.Func, In(r, F.Fn(h, u, c)), Nth(rest, h, u, j)),
        in.skip(F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r), F.Fn(h, u, c), ne.u(F.Fn(h, u, c), F.Fn(h, n, b), add.ne(n, j))),
        (%Equal.sym(Nat, Nat.add(n, 1n+j), Nat.add(1n+n, j), K.add.succ(n, j)) : {In(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, _, c)) == First(Lk.Func, In(r, F.Fn(h, _, c)), Nth(rest, h, _, j)) : One()};
         in.nth(rest, j, h, 1n+n, r, c)))

# Bodies by their numbers
# -----------------------

def get.none(-A: Data, xs: List<&2, A>, u: Nat, h: {Nat.is_le(List.length(&2, A, xs), u) == True{} : Bool}) -> {List.get(&2, A, xs, u) == None{} : Maybe<&2, A>}:
  match xs u:
    case Nil{} _:
      {==}
    case Con{x, rest} 0n:
      K.ff({Some{x} == None{} : Maybe<&2, A>}, h)
    case Con{_, rest} 1n+v:
      get.none(A, rest, v, h)

# the function u of the home h with the object p
def Of(p: G.Obj(), +h: Nt.Home, +u: Nat) -> One():
  match p:
    case Some{q}:
      Nth(Lk.Obj.bodies(q), h, u, u)
    case None{}:
      None{}

def rev.len(bs: List<&2, Ob.Body>, +r: List<&2, Ob.Body>) -> {K.len(Ob.Body, Lk.Bodies.rev(bs, r)) == Nat.add(K.len(Ob.Body, bs), K.len(Ob.Body, r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(Nat, K.len(Ob.Body, Lk.Bodies.rev(rest, Con{b, r})), Nat.add(K.len(Ob.Body, rest), 1n+K.len(Ob.Body, r)), 1n+Nat.add(K.len(Ob.Body, rest), K.len(Ob.Body, r)),
        rev.len(rest, Con{b, r}), K.add.succ(K.len(Ob.Body, rest), K.len(Ob.Body, r)))

def count.len(o: Ob.Obj) -> {List.length(&2, Ob.Body, Lk.Obj.bodies(o)) == Lk.Obj.count(o) : Nat}:
  match o:
    case Ob.Obj{_, _, +bs, _}:
      Equal.trans(Nat, K.len(Ob.Body, Lk.Bodies.rev(bs, Nil{})), Nat.add(K.len(Ob.Body, bs), 0n), K.len(Ob.Body, bs), rev.len(bs, Nil{}), K.add.zero(K.len(Ob.Body, bs)))

# past the last one there is none
def of.past(p: G.Obj(), +h: Nt.Home, +u: Nat, e: {Nat.is_le(Lk.Maybe.count(p), u) == True{} : Bool}) -> {Of(p, h, u) == None{} : One()}:
  match p:
    case Some{+q}:
      %Equal.sym(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Lk.Obj.bodies(q), u), None{}, get.none(Ob.Body, Lk.Obj.bodies(q), u, (%Equal.sym(Nat, List.length(&2, Ob.Body, Lk.Obj.bodies(q)), Lk.Obj.count(q), count.len(q)) : {Nat.is_le(_, u) == True{} : Bool}; e))) :
        {Its(h, u, _) == None{} : One()}
      {==}
    case None{}:
      {==}

def funcs.in(p: G.Obj(), +h: Nt.Home, +u: Nat, +c: Ob.Body, +r: F.Fns()) -> {In(Lk.Maybe.funcs(h, p, r), F.Fn(h, u, c)) == First(Lk.Func, In(r, F.Fn(h, u, c)), Of(p, h, u)) : One()}:
  match p:
    case Some{+q}:
      %Equal.sym(F.Fns(), Lk.Home.funcs(h, q, r), F.Fns.of(Lk.Obj.bodies(q), h, 0n, r), F.home.funcs(h, q, r)) : {In(_, F.Fn(h, u, c)) == First(Lk.Func, In(r, F.Fn(h, u, c)), Nth(Lk.Obj.bodies(q), h, u, u)) : One()}
      in.nth(Lk.Obj.bodies(q), u, h, 0n, r, c)
    case None{}:
      Equal.sym(One(), First(Lk.Func, In(r, F.Fn(h, u, c)), None{}), In(r, F.Fn(h, u, c)), or.none(Lk.Func, In(r, F.Fn(h, u, c))))

def funcs.out(p: G.Obj(), +i: Nt.Home, +z: Lk.Func, +r: F.Fns(), e: {Cmp.is_eq(Lk.Home.cmp(F.H(z), i)) == False{} : Bool}) -> {In(Lk.Maybe.funcs(i, p, r), z) == In(r, z) : One()}:
  match p:
    case Some{+q}:
      %Equal.sym(F.Fns(), Lk.Home.funcs(i, q, r), F.Fns.of(Lk.Obj.bodies(q), i, 0n, r), F.home.funcs(i, q, r)) : {In(_, z) == In(r, z) : One()}
      in.home(Lk.Obj.bodies(q), i, 0n, r, z, e)
    case None{}:
      {==}

# Functions from a number on
# --------------------------

def number.is(f: Lk.Func) -> {Lk.Func.number(f) == F.U(f) : Nat}:
  match f:
    case Lk.Func{_, _, _, _, _, _, _, _}:
      {==}

def Late(b: Bool, m: One()) -> One():
  match b:
    case True{}:
      None{}
    case False{}:
      m

# t: whether f is z; b: whether the number of f is less than n
def from.if(t: Bool, b: Bool, +f: Lk.Func, +z: Lk.Func, +more: F.Fns(), +l: Bool, +x: One(), et: {Cmp.is_eq(Lk.Func.cmp(z, f)) == t : Bool}, eb: {t == True{} : Bool} -> {b == l : Bool}, +ih: {In(more, z) == Late(l, x) : One()}) ->
  {In(Lk.Funcs.from.if(b, f, more), z) == Late(l, First(Lk.Func, x, S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}))) : One()}:
  match t b:
    case False{} True{}:
      %Equal.sym(One(), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), None{}, at.no(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}, et)) : {In(more, z) == Late(l, First(Lk.Func, x, _)) : One()}
      %Equal.sym(One(), First(Lk.Func, x, None{}), x, or.none(Lk.Func, x)) : {In(more, z) == Late(l, _) : One()}
      ih
    case False{} False{}:
      %Equal.sym(One(), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), None{}, at.no(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}, et)) : {First(Lk.Func, In(more, z), _) == Late(l, First(Lk.Func, x, _)) : One()}
      %Equal.sym(One(), First(Lk.Func, x, None{}), x, or.none(Lk.Func, x)) : {First(Lk.Func, In(more, z), None{}) == Late(l, _) : One()}
      %Equal.sym(One(), First(Lk.Func, In(more, z), None{}), In(more, z), or.none(Lk.Func, In(more, z))) : {_ == Late(l, x) : One()}
      ih
    case True{} True{}:
      +el = eb({==})
      %el : {In(more, z) == Late(_, First(Lk.Func, x, S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}))) : One()}
      (%Equal.sym(Bool, True{}, l, el) : {In(more, z) == Late(_, x) : One()}; ih)
    case True{} False{}:
      +el = eb({==})
      %el : {First(Lk.Func, In(more, z), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{})) == Late(_, First(Lk.Func, x, S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}))) : One()}
      Equal.cong(One(), One(), m => First(Lk.Func, m, S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{})), In(more, z), x, (%Equal.sym(Bool, False{}, l, el) : {In(more, z) == Late(_, x) : One()}; ih))

def late.none(b: Bool) -> {None{} == Late(b, None{}) : One()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def in.from(fs: F.Fns(), +n: Nat, +z: Lk.Func) -> {In(Lk.Funcs.from(fs, n), z) == Late(Nat.is_lt(F.U(z), n), In(fs, z)) : One()}:
  match fs:
    case Nil{}:
      late.none(Nat.is_lt(F.U(z), n))
    case Con{+f, +rest}:
      from.if(Cmp.is_eq(Lk.Func.cmp(z, f)), Nat.is_lt(Lk.Func.number(f), n), f, z, Lk.Funcs.from(rest, n), Nat.is_lt(F.U(z), n), In(rest, z), {==},
        e => (%Equal.sym(Nat, Lk.Func.number(f), F.U(f), number.is(f)) : {Nat.is_lt(_, n) == Nat.is_lt(F.U(z), n) : Bool};
              %F.same.u(z, f, is.eq(Lk.Func.cmp(z, f), e)) : {Nat.is_lt(_, n) == Nat.is_lt(F.U(z), n) : Bool}; {==}),
        in.from(rest, n, z))
