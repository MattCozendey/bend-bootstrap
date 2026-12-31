# Link: the functions of the edits
# ================================
#
# What the lists of functions that come and go say of the function u of the home h.

import Base
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/proofs/list.bend as Ls
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../shared/proofs/home_order.bend as O
import ../../../shared/proofs/label_sorted.bend as S
import ./num_func.bend as F
import ../../../shared/proofs/registry.bend as G
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm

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

def not.by(b: Bool, h: {b == True{} : Bool} -> {True{} == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      h({==})
    case False{}:
      {==}

# functions with two numbers
def ne.u(+f: Lk.Func, +g: Lk.Func, +h: {Nat.is_eq(F.U(f), F.U(g)) == False{} : Bool}) -> {Cmp.is_eq(Lk.Func.cmp(f, g)) == False{} : Bool}:
  not.by(Cmp.is_eq(Lk.Func.cmp(f, g)), e => (%K.eq.refl(F.U(f)) : {_ == False{} : Bool};
    (%Equal.sym(Nat, F.U(f), F.U(g), F.same.u(f, g, Wo.is_eq.cmp(Lk.Func.cmp(f, g), e))) : {Nat.is_eq(F.U(f), _) == False{} : Bool}; h) : {True{} == False{} : Bool}))

# functions of two homes
def ne.h(+f: Lk.Func, +g: Lk.Func, +h: {Cmp.is_eq(Hm.Home.cmp(F.H(f), F.H(g))) == False{} : Bool}) -> {Cmp.is_eq(Lk.Func.cmp(f, g)) == False{} : Bool}:
  not.by(Cmp.is_eq(Lk.Func.cmp(f, g)), e =>
    Equal.trans(Bool, True{}, Cmp.is_eq(Hm.Home.cmp(F.H(f), F.H(f))), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), EQ{}, Hm.Home.cmp(F.H(f), F.H(f)), Equal.sym(Cmp, Hm.Home.cmp(F.H(f), F.H(f)), EQ{}, O.home.refl(F.H(f)))),
      (%Equal.sym(Nt.Home, F.H(f), F.H(g), F.same.h(f, g, Wo.is_eq.cmp(Lk.Func.cmp(f, g), e))) : {Cmp.is_eq(Hm.Home.cmp(F.H(f), _)) == False{} : Bool}; h)))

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
def in.home(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: F.Fns(), +z: Lk.Func, +e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), h)) == False{} : Bool}) -> {In(F.Fns.of(bs, h, n, r), z) == In(r, z) : One()}:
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
      Equal.cong(One(), One(), m => First(Lk.Func, m, Some{F.Fn(h, n, b)}), In(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, n, c)), In(r, F.Fn(h, n, c)), in.late(rest, h, 1n+n, r, F.Fn(h, n, c), K.lt.next(n)))
    case Con{+b, +rest} 1n++j:
      +u = Nat.add(n, 1n+j)
      Equal.trans(One(), In(Con{F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r)}, F.Fn(h, u, c)), In(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, u, c)), First(Lk.Func, In(r, F.Fn(h, u, c)), Nth(rest, h, u, j)),
        in.skip(F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r), F.Fn(h, u, c), ne.u(F.Fn(h, u, c), F.Fn(h, n, b), add.ne(n, j))),
        (%Equal.sym(Nat, Nat.add(n, 1n+j), Nat.add(1n+n, j), K.add.succ(n, j)) : {In(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, _, c)) == First(Lk.Func, In(r, F.Fn(h, _, c)), Nth(rest, h, _, j)) : One()};
         in.nth(rest, j, h, 1n+n, r, c)))

# Bodies by their numbers
# -----------------------

# the function u of the home h with the object p
def Of(p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat) -> One():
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
def of.past(p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, e: {Nat.is_le(Lk.Maybe.count(p), u) == True{} : Bool}) -> {Of(p, h, u) == None{} : One()}:
  match p:
    case Some{+q}:
      %Equal.sym(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Lk.Obj.bodies(q), u), None{}, Ls.get.none(Ob.Body, Lk.Obj.bodies(q), u, (%Equal.sym(Nat, List.length(&2, Ob.Body, Lk.Obj.bodies(q)), Lk.Obj.count(q), count.len(q)) : {Nat.is_le(_, u) == True{} : Bool}; e))) :
        {Its(h, u, _) == None{} : One()}
      {==}
    case None{}:
      {==}

def funcs.in(p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, +c: Ob.Body, +r: F.Fns()) -> {In(Lk.Maybe.funcs(h, p, r), F.Fn(h, u, c)) == First(Lk.Func, In(r, F.Fn(h, u, c)), Of(p, h, u)) : One()}:
  match p:
    case Some{+q}:
      %Equal.sym(F.Fns(), Lk.Home.funcs(h, q, r), F.Fns.of(Lk.Obj.bodies(q), h, 0n, r), F.home.funcs(h, q, r)) : {In(_, F.Fn(h, u, c)) == First(Lk.Func, In(r, F.Fn(h, u, c)), Nth(Lk.Obj.bodies(q), h, u, u)) : One()}
      in.nth(Lk.Obj.bodies(q), u, h, 0n, r, c)
    case None{}:
      Equal.sym(One(), First(Lk.Func, In(r, F.Fn(h, u, c)), None{}), In(r, F.Fn(h, u, c)), or.none(Lk.Func, In(r, F.Fn(h, u, c))))

def funcs.out(p: Maybe<&2, Ob.Obj>, +i: Nt.Home, +z: Lk.Func, +r: F.Fns(), e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), i)) == False{} : Bool}) -> {In(Lk.Maybe.funcs(i, p, r), z) == In(r, z) : One()}:
  match p:
    case Some{+q}:
      %Equal.sym(F.Fns(), Lk.Home.funcs(i, q, r), F.Fns.of(Lk.Obj.bodies(q), i, 0n, r), F.home.funcs(i, q, r)) : {In(_, z) == In(r, z) : One()}
      in.home(Lk.Obj.bodies(q), i, 0n, r, z, e)
    case None{}:
      {==}

# The changed functions of a home
# -------------------------------

# the bodies bs that cs does not have at the same number, as functions from the number n on; then r
def News.of(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, r: F.Fns()) -> F.Fns():
  match bs cs:
    case Nil{} _:
      r
    case Con{+b, rest} Nil{}:
      Con{F.Fn(h, n, b), News.of(rest, Nil{}, h, 1n+n, r)}
    case Con{+b, rest} Con{+c, more}:
      Lk.Bodies.news.if(Lk.Body.is_eq(b, c), x => F.Fn(h, n, b), News.of(rest, more, h, 1n+n, r))

def news.of(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>, +h: Nt.Home, +u: Nat, +r: F.Fns()) -> {Lk.Bodies.news(bs, cs, h, Lk.Home.hash(h), u, Lk.Counted{Nb.Digits.of(u), Nat.add(List.length(&2, U32, Nb.Digits.of(u)), Lk.Home.length(h))}, r) == News.of(bs, cs, h, u, r) : F.Fns()}:
  match bs cs:
    case Nil{} _:
      {==}
    case Con{+b, +rest} Nil{}:
      %Equal.sym(Lk.Counted, Lk.Digits.step(Nb.Digits.of(u), Nat.add(List.length(&2, U32, Nb.Digits.of(u)), Lk.Home.length(h))), Lk.Counted{Nb.Digits.of(1n+u), Nat.add(List.length(&2, U32, Nb.Digits.of(1n+u)), Lk.Home.length(h))}, F.digits.step.eq(Nb.Digits.of(u), Lk.Home.length(h))) :
        {Con{F.Fn(h, u, b), Lk.Bodies.news(rest, Nil{}, h, Lk.Home.hash(h), 1n+u, _, r)} == Con{F.Fn(h, u, b), News.of(rest, Nil{}, h, 1n+u, r)} : F.Fns()}
      Equal.cong(F.Fns(), F.Fns(), l => Con{F.Fn(h, u, b), l}, Lk.Bodies.news(rest, Nil{}, h, Lk.Home.hash(h), 1n+u, Lk.Counted{Nb.Digits.of(1n+u), Nat.add(List.length(&2, U32, Nb.Digits.of(1n+u)), Lk.Home.length(h))}, r), News.of(rest, Nil{}, h, 1n+u, r), news.of(rest, Nil{}, h, 1n+u, r))
    case Con{+b, +rest} Con{+c, +more}:
      %Equal.sym(Lk.Counted, Lk.Digits.step(Nb.Digits.of(u), Nat.add(List.length(&2, U32, Nb.Digits.of(u)), Lk.Home.length(h))), Lk.Counted{Nb.Digits.of(1n+u), Nat.add(List.length(&2, U32, Nb.Digits.of(1n+u)), Lk.Home.length(h))}, F.digits.step.eq(Nb.Digits.of(u), Lk.Home.length(h))) :
        {Lk.Bodies.news.if(Lk.Body.is_eq(b, c), x => F.Fn(h, u, b), Lk.Bodies.news(rest, more, h, Lk.Home.hash(h), 1n+u, _, r)) == Lk.Bodies.news.if(Lk.Body.is_eq(b, c), x => F.Fn(h, u, b), News.of(rest, more, h, 1n+u, r)) : F.Fns()}
      Equal.cong(F.Fns(), F.Fns(), l => Lk.Bodies.news.if(Lk.Body.is_eq(b, c), x => F.Fn(h, u, b), l), Lk.Bodies.news(rest, more, h, Lk.Home.hash(h), 1n+u, Lk.Counted{Nb.Digits.of(1n+u), Nat.add(List.length(&2, U32, Nb.Digits.of(1n+u)), Lk.Home.length(h))}, r), News.of(rest, more, h, 1n+u, r), news.of(rest, more, h, 1n+u, r))

def news.skip(t: Bool, +f: Lk.Func, +l: F.Fns(), +z: Lk.Func, h: {Cmp.is_eq(Lk.Func.cmp(z, f)) == False{} : Bool}) -> {In(Lk.Bodies.news.if(t, x => f, l), z) == In(l, z) : One()}:
  match t:
    case True{}:
      {==}
    case False{}:
      in.skip(f, l, z, h)

# those of another home
def news.home(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: F.Fns(), +z: Lk.Func, +e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), h)) == False{} : Bool}) -> {In(News.of(bs, cs, h, n, r), z) == In(r, z) : One()}:
  match bs cs:
    case Nil{} _:
      {==}
    case Con{+b, +rest} Nil{}:
      Equal.trans(One(), In(Con{F.Fn(h, n, b), News.of(rest, Nil{}, h, 1n+n, r)}, z), In(News.of(rest, Nil{}, h, 1n+n, r), z), In(r, z),
        in.skip(F.Fn(h, n, b), News.of(rest, Nil{}, h, 1n+n, r), z, ne.h(z, F.Fn(h, n, b), e)), news.home(rest, Nil{}, h, 1n+n, r, z, e))
    case Con{+b, +rest} Con{+c, +more}:
      Equal.trans(One(), In(Lk.Bodies.news.if(Lk.Body.is_eq(b, c), x => F.Fn(h, n, b), News.of(rest, more, h, 1n+n, r)), z), In(News.of(rest, more, h, 1n+n, r), z), In(r, z),
        news.skip(Lk.Body.is_eq(b, c), F.Fn(h, n, b), News.of(rest, more, h, 1n+n, r), z, ne.h(z, F.Fn(h, n, b), e)), news.home(rest, more, h, 1n+n, r, z, e))

# those with larger numbers
def news.late(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: F.Fns(), +z: Lk.Func, +e: {Nat.is_lt(F.U(z), n) == True{} : Bool}) -> {In(News.of(bs, cs, h, n, r), z) == In(r, z) : One()}:
  match bs cs:
    case Nil{} _:
      {==}
    case Con{+b, +rest} Nil{}:
      Equal.trans(One(), In(Con{F.Fn(h, n, b), News.of(rest, Nil{}, h, 1n+n, r)}, z), In(News.of(rest, Nil{}, h, 1n+n, r), z), In(r, z),
        in.skip(F.Fn(h, n, b), News.of(rest, Nil{}, h, 1n+n, r), z, ne.u(z, F.Fn(h, n, b), lt.ne(F.U(z), n, e))), news.late(rest, Nil{}, h, 1n+n, r, z, K.lt.succ(F.U(z), n, e)))
    case Con{+b, +rest} Con{+c, +more}:
      Equal.trans(One(), In(Lk.Bodies.news.if(Lk.Body.is_eq(b, c), x => F.Fn(h, n, b), News.of(rest, more, h, 1n+n, r)), z), In(News.of(rest, more, h, 1n+n, r), z), In(r, z),
        news.skip(Lk.Body.is_eq(b, c), F.Fn(h, n, b), News.of(rest, more, h, 1n+n, r), z, ne.u(z, F.Fn(h, n, b), lt.ne(F.U(z), n, e))), news.late(rest, more, h, 1n+n, r, z, K.lt.succ(F.U(z), n, e)))

def Newer.if(same: Bool, +b: Ob.Body) -> Maybe<&2, Ob.Body>:
  match same:
    case True{}:
      None{}
    case False{}:
      Some{b}

# the body b of a function that had the body c, when it is another one
def Newer(b: Maybe<&2, Ob.Body>, c: Maybe<&2, Ob.Body>) -> Maybe<&2, Ob.Body>:
  match b c:
    case None{} _:
      None{}
    case Some{+x} None{}:
      Some{x}
    case Some{+x} Some{+y}:
      Newer.if(Lk.Body.is_eq(x, y), x)

def news.first(t: Bool, +b: Ob.Body, +h: Nt.Home, +n: Nat, +c: Ob.Body, +l: F.Fns(), +r: F.Fns(), hl: {In(l, F.Fn(h, n, c)) == In(r, F.Fn(h, n, c)) : One()}) ->
  {In(Lk.Bodies.news.if(t, x => F.Fn(h, n, b), l), F.Fn(h, n, c)) == First(Lk.Func, In(r, F.Fn(h, n, c)), Its(h, n, Newer.if(t, b))) : One()}:
  match t:
    case True{}:
      Equal.trans(One(), In(l, F.Fn(h, n, c)), In(r, F.Fn(h, n, c)), First(Lk.Func, In(r, F.Fn(h, n, c)), None{}), hl, Equal.sym(One(), First(Lk.Func, In(r, F.Fn(h, n, c)), None{}), In(r, F.Fn(h, n, c)), or.none(Lk.Func, In(r, F.Fn(h, n, c)))))
    case False{}:
      %Equal.sym(Cmp, Lk.Func.cmp(F.Fn(h, n, c), F.Fn(h, n, b)), EQ{}, F.fn.refl(h, n, c, b)) :
        {First(Lk.Func, In(l, F.Fn(h, n, c)), S.At(Lk.Func, _, Some{F.Fn(h, n, b)}, None{})) == First(Lk.Func, In(r, F.Fn(h, n, c)), Some{F.Fn(h, n, b)}) : One()}
      Equal.cong(One(), One(), m => First(Lk.Func, m, Some{F.Fn(h, n, b)}), In(l, F.Fn(h, n, c)), In(r, F.Fn(h, n, c)), hl)

def news.nth(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>, k: Nat, +h: Nt.Home, +n: Nat, +r: F.Fns(), +c: Ob.Body) ->
  {In(News.of(bs, cs, h, n, r), F.Fn(h, Nat.add(n, k), c)) == First(Lk.Func, In(r, F.Fn(h, Nat.add(n, k), c)), Its(h, Nat.add(n, k), Newer(List.get(&2, Ob.Body, bs, k), List.get(&2, Ob.Body, cs, k)))) : One()}:
  match bs cs k:
    case Nil{} _ +j:
      Equal.sym(One(), First(Lk.Func, In(r, F.Fn(h, Nat.add(n, j), c)), None{}), In(r, F.Fn(h, Nat.add(n, j), c)), or.none(Lk.Func, In(r, F.Fn(h, Nat.add(n, j), c))))
    case Con{+b, +rest} Nil{} 0n:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {In(News.of(Con{b, rest}, Nil{}, h, n, r), F.Fn(h, _, c)) == First(Lk.Func, In(r, F.Fn(h, _, c)), Some{F.Fn(h, _, b)}) : One()}
      news.first(False{}, b, h, n, c, News.of(rest, Nil{}, h, 1n+n, r), r, news.late(rest, Nil{}, h, 1n+n, r, F.Fn(h, n, c), K.lt.next(n)))
    case Con{+b, +rest} Con{+d, +more} 0n:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {In(News.of(Con{b, rest}, Con{d, more}, h, n, r), F.Fn(h, _, c)) == First(Lk.Func, In(r, F.Fn(h, _, c)), Its(h, _, Newer.if(Lk.Body.is_eq(b, d), b))) : One()}
      news.first(Lk.Body.is_eq(b, d), b, h, n, c, News.of(rest, more, h, 1n+n, r), r, news.late(rest, more, h, 1n+n, r, F.Fn(h, n, c), K.lt.next(n)))
    case Con{+b, +rest} Nil{} 1n++j:
      +u = Nat.add(n, 1n+j)
      Equal.trans(One(), In(Con{F.Fn(h, n, b), News.of(rest, Nil{}, h, 1n+n, r)}, F.Fn(h, u, c)), In(News.of(rest, Nil{}, h, 1n+n, r), F.Fn(h, u, c)), First(Lk.Func, In(r, F.Fn(h, u, c)), Its(h, u, Newer(List.get(&2, Ob.Body, rest, j), List.get(&2, Ob.Body, Nil{}, j)))),
        in.skip(F.Fn(h, n, b), News.of(rest, Nil{}, h, 1n+n, r), F.Fn(h, u, c), ne.u(F.Fn(h, u, c), F.Fn(h, n, b), add.ne(n, j))),
        (%Equal.sym(Nat, Nat.add(n, 1n+j), Nat.add(1n+n, j), K.add.succ(n, j)) : {In(News.of(rest, Nil{}, h, 1n+n, r), F.Fn(h, _, c)) == First(Lk.Func, In(r, F.Fn(h, _, c)), Its(h, _, Newer(List.get(&2, Ob.Body, rest, j), List.get(&2, Ob.Body, Nil{}, j)))) : One()};
         news.nth(rest, Nil{}, j, h, 1n+n, r, c)))
    case Con{+b, +rest} Con{+d, +more} 1n++j:
      +u = Nat.add(n, 1n+j)
      Equal.trans(One(), In(Lk.Bodies.news.if(Lk.Body.is_eq(b, d), x => F.Fn(h, n, b), News.of(rest, more, h, 1n+n, r)), F.Fn(h, u, c)), In(News.of(rest, more, h, 1n+n, r), F.Fn(h, u, c)), First(Lk.Func, In(r, F.Fn(h, u, c)), Its(h, u, Newer(List.get(&2, Ob.Body, rest, j), List.get(&2, Ob.Body, more, j)))),
        news.skip(Lk.Body.is_eq(b, d), F.Fn(h, n, b), News.of(rest, more, h, 1n+n, r), F.Fn(h, u, c), ne.u(F.Fn(h, u, c), F.Fn(h, n, b), add.ne(n, j))),
        (%Equal.sym(Nat, Nat.add(n, 1n+j), Nat.add(1n+n, j), K.add.succ(n, j)) : {In(News.of(rest, more, h, 1n+n, r), F.Fn(h, _, c)) == First(Lk.Func, In(r, F.Fn(h, _, c)), Its(h, _, Newer(List.get(&2, Ob.Body, rest, j), List.get(&2, Ob.Body, more, j)))) : One()};
         news.nth(rest, more, j, h, 1n+n, r, c)))

# the function u of the home h, when the object p has another body there than o
def Fresh(o: Maybe<&2, Ob.Obj>, p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat) -> One():
  match o p:
    case _ None{}:
      None{}
    case Some{e} Some{q}:
      Its(h, u, Newer(List.get(&2, Ob.Body, Lk.Obj.bodies(q), u), List.get(&2, Ob.Body, Lk.Obj.bodies(e), u)))
    case None{} Some{q}:
      Nth(Lk.Obj.bodies(q), h, u, u)

def news.in(o: Maybe<&2, Ob.Obj>, p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, +c: Ob.Body, +r: F.Fns()) -> {In(Lk.Maybe.news(h, o, p, r), F.Fn(h, u, c)) == First(Lk.Func, In(r, F.Fn(h, u, c)), Fresh(o, p, h, u)) : One()}:
  match o p:
    case _ None{}:
      Equal.sym(One(), First(Lk.Func, In(r, F.Fn(h, u, c)), None{}), In(r, F.Fn(h, u, c)), or.none(Lk.Func, In(r, F.Fn(h, u, c))))
    case Some{+e} Some{+q}:
      %Equal.sym(F.Fns(), Lk.Maybe.news(h, Some{e}, Some{q}, r), News.of(Lk.Obj.bodies(q), Lk.Obj.bodies(e), h, 0n, r), news.of(Lk.Obj.bodies(q), Lk.Obj.bodies(e), h, 0n, r)) :
        {In(_, F.Fn(h, u, c)) == First(Lk.Func, In(r, F.Fn(h, u, c)), Fresh(Some{e}, Some{q}, h, u)) : One()}
      news.nth(Lk.Obj.bodies(q), Lk.Obj.bodies(e), u, h, 0n, r, c)
    case None{} Some{+q}:
      funcs.in(Some{q}, h, u, c, r)

def news.out(o: Maybe<&2, Ob.Obj>, p: Maybe<&2, Ob.Obj>, +i: Nt.Home, +z: Lk.Func, +r: F.Fns(), e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), i)) == False{} : Bool}) -> {In(Lk.Maybe.news(i, o, p, r), z) == In(r, z) : One()}:
  match o p:
    case _ None{}:
      {==}
    case Some{+a} Some{+q}:
      %Equal.sym(F.Fns(), Lk.Maybe.news(i, Some{a}, Some{q}, r), News.of(Lk.Obj.bodies(q), Lk.Obj.bodies(a), i, 0n, r), news.of(Lk.Obj.bodies(q), Lk.Obj.bodies(a), i, 0n, r)) : {In(_, z) == In(r, z) : One()}
      news.home(Lk.Obj.bodies(q), Lk.Obj.bodies(a), i, 0n, r, z, e)
    case None{} Some{+q}:
      funcs.out(Some{q}, i, z, r, e)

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
              %F.same.u(z, f, Wo.is_eq.cmp(Lk.Func.cmp(z, f), e)) : {Nat.is_lt(_, n) == Nat.is_lt(F.U(z), n) : Bool}; {==}),
        in.from(rest, n, z))

# Functions that an edit takes away
# ---------------------------------

def late.past(b: Bool, +o: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, +n: Nat, eb: {Nat.is_lt(u, n) == b : Bool}, e: {Nat.is_le(Lk.Maybe.count(o), n) == True{} : Bool}) -> {Late(b, Of(o, h, u)) == None{} : One()}:
  match b:
    case True{}:
      {==}
    case False{}:
      of.past(o, h, u, K.le.trans(Lk.Maybe.count(o), n, u, e, K.lt.not(u, n, eb)))

def cuts.in(b: Bool, +h: Nt.Home, +o: Maybe<&2, Ob.Obj>, +n: Nat, +r: F.Fns(), +u: Nat, +c: Ob.Body, eb: {Nat.is_le(Lk.Maybe.count(o), n) == b : Bool}) ->
  {In(Lk.Edits.cuts.if(b, h, o, n, r), F.Fn(h, u, c)) == First(Lk.Func, In(r, F.Fn(h, u, c)), Late(Nat.is_lt(u, n), Of(o, h, u))) : One()}:
  match b:
    case True{}:
      %Equal.sym(One(), Late(Nat.is_lt(u, n), Of(o, h, u)), None{}, late.past(Nat.is_lt(u, n), o, h, u, n, {==}, eb)) : {In(r, F.Fn(h, u, c)) == First(Lk.Func, In(r, F.Fn(h, u, c)), _) : One()}
      Equal.sym(One(), First(Lk.Func, In(r, F.Fn(h, u, c)), None{}), In(r, F.Fn(h, u, c)), or.none(Lk.Func, In(r, F.Fn(h, u, c))))
    case False{}:
      +z = F.Fn(h, u, c)
      Equal.trans(One(), In(List.append(&2, Lk.Func, Lk.Funcs.from(Lk.Maybe.funcs(h, o, Nil{}), n), r), F.Fn(h, u, c)), First(Lk.Func, In(r, F.Fn(h, u, c)), In(Lk.Funcs.from(Lk.Maybe.funcs(h, o, Nil{}), n), F.Fn(h, u, c))),
        First(Lk.Func, In(r, F.Fn(h, u, c)), Late(Nat.is_lt(u, n), Of(o, h, u))),
        in.app(Lk.Funcs.from(Lk.Maybe.funcs(h, o, Nil{}), n), r, F.Fn(h, u, c)),
        Equal.cong(One(), One(), m => First(Lk.Func, In(r, F.Fn(h, u, c)), m), In(Lk.Funcs.from(Lk.Maybe.funcs(h, o, Nil{}), n), F.Fn(h, u, c)), Late(Nat.is_lt(u, n), Of(o, h, u)),
          Equal.trans(One(), In(Lk.Funcs.from(Lk.Maybe.funcs(h, o, Nil{}), n), F.Fn(h, u, c)), Late(Nat.is_lt(u, n), In(Lk.Maybe.funcs(h, o, Nil{}), F.Fn(h, u, c))), Late(Nat.is_lt(u, n), Of(o, h, u)),
            in.from(Lk.Maybe.funcs(h, o, Nil{}), n, F.Fn(h, u, c)),
            Equal.cong(One(), One(), m => Late(Nat.is_lt(u, n), m), In(Lk.Maybe.funcs(h, o, Nil{}), F.Fn(h, u, c)), Of(o, h, u), funcs.in(o, h, u, c, Nil{})))))

def cuts.out(b: Bool, +i: Nt.Home, +o: Maybe<&2, Ob.Obj>, +n: Nat, +r: F.Fns(), +z: Lk.Func, +e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), i)) == False{} : Bool}) -> {In(Lk.Edits.cuts.if(b, i, o, n, r), z) == In(r, z) : One()}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(One(), In(List.append(&2, Lk.Func, Lk.Funcs.from(Lk.Maybe.funcs(i, o, Nil{}), n), r), z), First(Lk.Func, In(r, z), In(Lk.Funcs.from(Lk.Maybe.funcs(i, o, Nil{}), n), z)), in.app(Lk.Funcs.from(Lk.Maybe.funcs(i, o, Nil{}), n), r, z)) : {_ == In(r, z) : One()}
      %Equal.sym(One(), In(Lk.Funcs.from(Lk.Maybe.funcs(i, o, Nil{}), n), z), Late(Nat.is_lt(F.U(z), n), In(Lk.Maybe.funcs(i, o, Nil{}), z)), in.from(Lk.Maybe.funcs(i, o, Nil{}), n, z)) : {First(Lk.Func, In(r, z), _) == In(r, z) : One()}
      %Equal.sym(One(), In(Lk.Maybe.funcs(i, o, Nil{}), z), None{}, funcs.out(o, i, z, Nil{}, e)) : {First(Lk.Func, In(r, z), Late(Nat.is_lt(F.U(z), n), _)) == In(r, z) : One()}
      %late.none(Nat.is_lt(F.U(z), n)) : {First(Lk.Func, In(r, z), _) == In(r, z) : One()}
      or.none(Lk.Func, In(r, z))

# The edit of a home
# ------------------

def Edit() -> Data:
  Maybe<&2, Be.Edit<Ob.Obj>>

def Edit.home(e: Be.Edit<Ob.Obj>) -> Nt.Home:
  match e:
    case Be.Edit{h, _, _}:
      h

def Edited.if(here: Bool, e: Be.Edit<Ob.Obj>, rest: Edit()) -> Edit():
  match here:
    case True{}:
      Some{e}
    case False{}:
      rest

# the first edit of the home h
def Edited(es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home) -> Edit():
  match es:
    case Nil{}:
      None{}
    case Con{+e, rest}:
      Edited.if(Cmp.is_eq(Hm.Home.cmp(h, Edit.home(e))), e, Edited(rest, h))

def Def.is(h: Nt.Home) -> Bool:
  match h:
    case Nt.Home.def{_, _}:
      True{}
    case Nt.Home.rt{}:
      False{}

# the edits es are edits of the program g: each home is there once, with the object that
# it had
def Fair(es: List<&2, Be.Edit<Ob.Obj>>, -g: G.Reg(Ob.Obj)) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{+h, o, _}, +rest}:
      K.P2({Def.is(h) == True{} : Bool}, K.P2({G.Get(Ob.Obj, g, h) == o : Maybe<&2, Ob.Obj>}, K.P2({Edited(rest, h) == None{} : Edit()}, Fair(rest, g))))

def none.l(b: Bool, -e: Be.Edit<Ob.Obj>, -r: Edit(), h: {Edited.if(b, e, r) == None{} : Edit()}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.none.some(Be.Edit<Ob.Obj>, {True{} == False{} : Bool}, e, Equal.sym(Edit(), Some{e}, None{}, h))
    case False{}:
      {==}

def none.r(b: Bool, -e: Be.Edit<Ob.Obj>, -r: Edit(), h: {Edited.if(b, e, r) == None{} : Edit()}) -> {r == None{} : Edit()}:
  match b:
    case True{}:
      K.none.some(Be.Edit<Ob.Obj>, {r == None{} : Edit()}, e, Equal.sym(Edit(), Some{e}, None{}, h))
    case False{}:
      h

# what the edits say of the function u of the home h, when its edit is m
def Says(-es: List<&2, Be.Edit<Ob.Obj>>, -g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c: Ob.Body, m: Edit()) -> Data:
  match m:
    case None{}:
      K.P2({In(Lk.Edits.sets(es), F.Fn(h, u, c)) == None{} : One()}, K.P2({In(Lk.Edits.cuts(es), F.Fn(h, u, c)) == None{} : One()}, {G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)) == G.Get(Ob.Obj, g, h) : Maybe<&2, Ob.Obj>}))
    case Some{Be.Edit{_, +o, +p}}:
      K.P2({In(Lk.Edits.sets(es), F.Fn(h, u, c)) == Fresh(o, p, h, u) : One()}, K.P2({In(Lk.Edits.cuts(es), F.Fn(h, u, c)) == Late(Nat.is_lt(u, Lk.Maybe.count(p)), Of(o, h, u)) : One()},
        K.P2({G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)) == p : Maybe<&2, Ob.Obj>}, {G.Get(Ob.Obj, g, h) == o : Maybe<&2, Ob.Obj>})))

# a home without an edit
def quiet.sets(es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home, +u: Nat, +c: Ob.Body, +e: {Edited(es, h) == None{} : Edit()}) -> {In(Lk.Edits.sets(es), F.Fn(h, u, c)) == None{} : One()}:
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{+i, +o, +p}, +rest}:
      Equal.trans(One(), In(Lk.Maybe.news(i, o, p, Lk.Edits.sets(rest)), F.Fn(h, u, c)), In(Lk.Edits.sets(rest), F.Fn(h, u, c)), None{},
        news.out(o, p, i, F.Fn(h, u, c), Lk.Edits.sets(rest), none.l(Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, p}, Edited(rest, h), e)),
        quiet.sets(rest, h, u, c, none.r(Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, p}, Edited(rest, h), e)))

def quiet.cuts(es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home, +u: Nat, +c: Ob.Body, +e: {Edited(es, h) == None{} : Edit()}) -> {In(Lk.Edits.cuts(es), F.Fn(h, u, c)) == None{} : One()}:
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{+i, +o, +p}, +rest}:
      Equal.trans(One(), In(Lk.Edits.cuts.if(Nat.is_le(Lk.Maybe.count(o), Lk.Maybe.count(p)), i, o, Lk.Maybe.count(p), Lk.Edits.cuts(rest)), F.Fn(h, u, c)), In(Lk.Edits.cuts(rest), F.Fn(h, u, c)), None{},
        cuts.out(Nat.is_le(Lk.Maybe.count(o), Lk.Maybe.count(p)), i, o, Lk.Maybe.count(p), Lk.Edits.cuts(rest), F.Fn(h, u, c), none.l(Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, p}, Edited(rest, h), e)),
        quiet.cuts(rest, h, u, c, none.r(Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, p}, Edited(rest, h), e)))

# the edits es say the same as the edits fs
def says.same(m: Edit(), -es: List<&2, Be.Edit<Ob.Obj>>, -fs: List<&2, Be.Edit<Ob.Obj>>, -g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c: Ob.Body,
  +a: {In(Lk.Edits.sets(es), F.Fn(h, u, c)) == In(Lk.Edits.sets(fs), F.Fn(h, u, c)) : One()}, +b: {In(Lk.Edits.cuts(es), F.Fn(h, u, c)) == In(Lk.Edits.cuts(fs), F.Fn(h, u, c)) : One()}, +d: {G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)) == G.After(Ob.Obj, fs, h, G.Get(Ob.Obj, g, h)) : Maybe<&2, Ob.Obj>},
  s: Says(fs, g, h, u, c, m)) -> Says(es, g, h, u, c, m):
  match m:
    case None{}:
      (x, yz) = s
      (y, z) = yz
      (Equal.trans(One(), In(Lk.Edits.sets(es), F.Fn(h, u, c)), In(Lk.Edits.sets(fs), F.Fn(h, u, c)), None{}, a, x),
        (Equal.trans(One(), In(Lk.Edits.cuts(es), F.Fn(h, u, c)), In(Lk.Edits.cuts(fs), F.Fn(h, u, c)), None{}, b, y),
         Equal.trans(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), G.After(Ob.Obj, fs, h, G.Get(Ob.Obj, g, h)), G.Get(Ob.Obj, g, h), d, z)))
    case Some{Be.Edit{_, +o, +p}}:
      (x, yz) = s
      (y, zw) = yz
      (z, w) = zw
      (Equal.trans(One(), In(Lk.Edits.sets(es), F.Fn(h, u, c)), In(Lk.Edits.sets(fs), F.Fn(h, u, c)), Fresh(o, p, h, u), a, x),
        (Equal.trans(One(), In(Lk.Edits.cuts(es), F.Fn(h, u, c)), In(Lk.Edits.cuts(fs), F.Fn(h, u, c)), Late(Nat.is_lt(u, Lk.Maybe.count(p)), Of(o, h, u)), b, y),
         (Equal.trans(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), G.After(Ob.Obj, fs, h, G.Get(Ob.Obj, g, h)), p, d, z), w)))

# the object after the edits, when only the first one is of h
def after.quiet(es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home, +m: Maybe<&2, Ob.Obj>, e: {Edited(es, h) == None{} : Edit()}) -> {G.After(Ob.Obj, es, h, m) == m : Maybe<&2, Ob.Obj>}:
  match es:
    case Nil{}:
      {==}
    case Con{Be.Edit{+i, +o, +p}, +rest}:
      +f = e
      %Equal.sym(Maybe<&2, Ob.Obj>, S.At(Ob.Obj, Hm.Home.cmp(h, i), p, m), m, at.no(Ob.Obj, Hm.Home.cmp(h, i), p, m, none.l(Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, p}, Edited(rest, h), f))) : {G.After(Ob.Obj, rest, h, _) == m : Maybe<&2, Ob.Obj>}
      after.quiet(rest, h, m, none.r(Cmp.is_eq(Hm.Home.cmp(h, i)), Be.Edit{i, o, p}, Edited(rest, h), f))

def after.here(+rest: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +p: Maybe<&2, Ob.Obj>, e: {Edited(rest, h) == None{} : Edit()}) -> {G.After(Ob.Obj, rest, h, S.At(Ob.Obj, Hm.Home.cmp(h, h), p, G.Get(Ob.Obj, g, h))) == p : Maybe<&2, Ob.Obj>}:
  %Equal.sym(Cmp, Hm.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {G.After(Ob.Obj, rest, h, S.At(Ob.Obj, _, p, G.Get(Ob.Obj, g, h))) == p : Maybe<&2, Ob.Obj>}
  after.quiet(rest, h, p, e)

def says.if(t: Bool, +h: Nt.Home, +i: Nt.Home, +o: Maybe<&2, Ob.Obj>, +p: Maybe<&2, Ob.Obj>, +rest: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +u: Nat, +c: Ob.Body, +et: {Cmp.is_eq(Hm.Home.cmp(h, i)) == t : Bool}, +old: {G.Get(Ob.Obj, g, i) == o : Maybe<&2, Ob.Obj>}, +q: {Edited(rest, i) == None{} : Edit()},
  ih: Says(rest, g, h, u, c, Edited(rest, h))) -> Says(Con{Be.Edit{i, o, p}, rest}, g, h, u, c, Edited.if(t, Be.Edit{i, o, p}, Edited(rest, h))):
  match t:
    case True{}:
      +hi = O.home.eq(h, i, Wo.is_eq.cmp(Hm.Home.cmp(h, i), et))
      %hi : Says(Con{Be.Edit{_, o, p}, rest}, g, h, u, c, Some{Be.Edit{i, o, p}})
      +qh = {(%Equal.sym(Nt.Home, h, i, hi) : {Edited(rest, _) == None{} : Edit()}; q) : {Edited(rest, h) == None{} : Edit()}}
      +s = quiet.sets(rest, h, u, c, qh)
      +k = quiet.cuts(rest, h, u, c, qh)
      (Equal.trans(One(), In(Lk.Maybe.news(h, o, p, Lk.Edits.sets(rest)), F.Fn(h, u, c)), First(Lk.Func, In(Lk.Edits.sets(rest), F.Fn(h, u, c)), Fresh(o, p, h, u)), Fresh(o, p, h, u),
         news.in(o, p, h, u, c, Lk.Edits.sets(rest)), (%Equal.sym(One(), In(Lk.Edits.sets(rest), F.Fn(h, u, c)), None{}, s) : {First(Lk.Func, _, Fresh(o, p, h, u)) == Fresh(o, p, h, u) : One()}; {==})),
        (Equal.trans(One(), In(Lk.Edits.cuts.if(Nat.is_le(Lk.Maybe.count(o), Lk.Maybe.count(p)), h, o, Lk.Maybe.count(p), Lk.Edits.cuts(rest)), F.Fn(h, u, c)),
           First(Lk.Func, In(Lk.Edits.cuts(rest), F.Fn(h, u, c)), Late(Nat.is_lt(u, Lk.Maybe.count(p)), Of(o, h, u))), Late(Nat.is_lt(u, Lk.Maybe.count(p)), Of(o, h, u)),
           cuts.in(Nat.is_le(Lk.Maybe.count(o), Lk.Maybe.count(p)), h, o, Lk.Maybe.count(p), Lk.Edits.cuts(rest), u, c, {==}),
           (%Equal.sym(One(), In(Lk.Edits.cuts(rest), F.Fn(h, u, c)), None{}, k) : {First(Lk.Func, _, Late(Nat.is_lt(u, Lk.Maybe.count(p)), Of(o, h, u))) == Late(Nat.is_lt(u, Lk.Maybe.count(p)), Of(o, h, u)) : One()}; {==})),
         (after.here(rest, g, h, p, qh), (%Equal.sym(Nt.Home, h, i, hi) : {G.Get(Ob.Obj, g, _) == o : Maybe<&2, Ob.Obj>}; old))))
    case False{}:
      says.same(Edited(rest, h), Con{Be.Edit{i, o, p}, rest}, rest, g, h, u, c, news.out(o, p, i, F.Fn(h, u, c), Lk.Edits.sets(rest), et),
        cuts.out(Nat.is_le(Lk.Maybe.count(o), Lk.Maybe.count(p)), i, o, Lk.Maybe.count(p), Lk.Edits.cuts(rest), F.Fn(h, u, c), et),
        (%Equal.sym(Maybe<&2, Ob.Obj>, S.At(Ob.Obj, Hm.Home.cmp(h, i), p, G.Get(Ob.Obj, g, h)), G.Get(Ob.Obj, g, h), at.no(Ob.Obj, Hm.Home.cmp(h, i), p, G.Get(Ob.Obj, g, h), et)) : {G.After(Ob.Obj, rest, h, _) == G.After(Ob.Obj, rest, h, G.Get(Ob.Obj, g, h)) : Maybe<&2, Ob.Obj>}; {==}), ih)

# FACT: what the edits of a program say of the function u of the home h
def says(es: List<&2, Be.Edit<Ob.Obj>>, +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c: Ob.Body, f: Fair(es, g)) -> Says(es, g, h, u, c, Edited(es, h)):
  match es:
    case Nil{}:
      ({==}, ({==}, {==}))
    case Con{Be.Edit{+i, +o, +p}, +rest}:
      (_, f1) = f
      (old, f2) = f1
      (q, more) = f2
      says.if(Cmp.is_eq(Hm.Home.cmp(h, i)), h, i, o, p, rest, g, u, c, {==}, old, q, says(rest, g, h, u, c, more))
