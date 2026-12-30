# Link: the order of the functions
# ================================
#
# A function of a program is Fn(h, u, b): its home, its number there and its body say
# all the rest. Two functions are equal in the order when home and number are.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ../../../shared/proofs/label_names.bend as Ln
import ../../../../Shared/order.bend as Ord
import ../../../../Shared/proofs/order.bend as Ord1
import ../../../../Shared/proofs/u32.bend as U321

def Fns() -> Data:
  List<&2, Lk.Func>

def H(f: Lk.Func) -> Nt.Home:
  match f:
    case Lk.Func{_, h, _, _, _, _, _, _}:
      h

def U(f: Lk.Func) -> Nat:
  match f:
    case Lk.Func{_, _, u, _, _, _, _, _}:
      u

def B(f: Lk.Func) -> Ob.Body:
  match f:
    case Lk.Func{_, _, _, _, _, _, _, b}:
      b

def Tail(h: Nt.Home, i: Nt.Home, u: Nat, v: Nat) -> Cmp:
  Ord.Cmp.or(Lk.Home.cmp(h, i), k => Nat.cmp(u, v))

def cmp.is(f: Lk.Func, g: Lk.Func) -> {Lk.Func.cmp(f, g) == Ord.Cmp.or(U32.cmp(Lk.Func.x(f), Lk.Func.x(g)), k => Ord.Cmp.or(Lk.Home.cmp(H(f), H(g)), l => Nat.cmp(U(f), U(g)))) : Cmp}:
  match f g:
    case Lk.Func{_, _, _, _, _, _, _, _} Lk.Func{_, _, _, _, _, _, _, _}:
      {==}

# FACT: the order the other way round
def flip(+f: Lk.Func, +g: Lk.Func) -> {Lk.Func.cmp(g, f) == Ord1.flip(Lk.Func.cmp(f, g)) : Cmp}:
  match f g:
    case Lk.Func{+x, +h, +u, _, _, _, _, _} Lk.Func{+y, +i, +v, _, _, _, _, _}:
      %Equal.sym(Cmp, U32.cmp(y, x), Ord1.flip(U32.cmp(x, y)), Ord1.u32.flip(x, y)) :
        {Ord.Cmp.or(_, k => Ord.Cmp.or(Lk.Home.cmp(i, h), l => Nat.cmp(v, u))) == Ord1.flip(Ord.Cmp.or(U32.cmp(x, y), k => Ord.Cmp.or(Lk.Home.cmp(h, i), l => Nat.cmp(u, v)))) : Cmp}
      Ord1.or.flip(U32.cmp(x, y), Ord.Cmp.or(Lk.Home.cmp(h, i), l => Nat.cmp(u, v)), Ord.Cmp.or(Lk.Home.cmp(i, h), l => Nat.cmp(v, u)),
        (%Equal.sym(Cmp, Lk.Home.cmp(i, h), Ord1.flip(Lk.Home.cmp(h, i)), O.home.flip(h, i)) :
          {Ord.Cmp.or(_, l => Nat.cmp(v, u)) == Ord1.flip(Ord.Cmp.or(Lk.Home.cmp(h, i), l => Nat.cmp(u, v))) : Cmp};
         Ord1.or.flip(Lk.Home.cmp(h, i), Nat.cmp(u, v), Nat.cmp(v, u), O.nat.flip(u, v))))

def home.same.l(+a: Nt.Home, +b: Nt.Home, -c: Nt.Home, h: {Lk.Home.cmp(a, b) == EQ{} : Cmp}) -> {Lk.Home.cmp(a, c) == Lk.Home.cmp(b, c) : Cmp}:
  %O.home.eq(a, b, h) : {Lk.Home.cmp(a, c) == Lk.Home.cmp(_, c) : Cmp}
  {==}

def home.same.r(+a: Nt.Home, +b: Nt.Home, -c: Nt.Home, h: {Lk.Home.cmp(a, b) == EQ{} : Cmp}) -> {Lk.Home.cmp(c, b) == Lk.Home.cmp(c, a) : Cmp}:
  %O.home.eq(a, b, h) : {Lk.Home.cmp(c, _) == Lk.Home.cmp(c, a) : Cmp}
  {==}

# FACT: the order goes on
def trans(+f: Lk.Func, +g: Lk.Func, +e: Lk.Func, p: {Lk.Func.cmp(f, g) == LT{} : Cmp}, q: {Lk.Func.cmp(g, e) == LT{} : Cmp}) -> {Lk.Func.cmp(f, e) == LT{} : Cmp}:
  match f g e:
    case Lk.Func{+x, +h, +u, _, _, _, _, _} Lk.Func{+y, +i, +v, _, _, _, _, _} Lk.Func{+z, +j, +w, _, _, _, _, _}:
      Ord1.or.trans(U32.cmp(x, y), U32.cmp(y, z), U32.cmp(x, z), Ord.Cmp.or(Lk.Home.cmp(h, i), l => Nat.cmp(u, v)), Ord.Cmp.or(Lk.Home.cmp(i, j), l => Nat.cmp(v, w)), Ord.Cmp.or(Lk.Home.cmp(h, j), l => Nat.cmp(u, w)),
        a => b => Ord1.u32.trans(x, y, z, a, b), a => Ln.u32.same.l(x, y, z, a), a => Ln.u32.same.r(y, z, x, a),
        a => b => Ord1.or.trans(Lk.Home.cmp(h, i), Lk.Home.cmp(i, j), Lk.Home.cmp(h, j), Nat.cmp(u, v), Nat.cmp(v, w), Nat.cmp(u, w),
          c => d => O.home.trans(h, i, j, c, d), c => home.same.l(h, i, j, c), c => home.same.r(i, j, h, c),
          c => d => O.nat.trans(u, v, w, c, d), a, b), p, q)

# FACT: two functions that are equal in the order have the same hash, home and number
def same.x(+f: Lk.Func, +g: Lk.Func, e: {Lk.Func.cmp(f, g) == EQ{} : Cmp}) -> {Lk.Func.x(f) == Lk.Func.x(g) : U32}:
  Ord1.u32.eq(Lk.Func.x(f), Lk.Func.x(g), Ln.or.eq.l(U32.cmp(Lk.Func.x(f), Lk.Func.x(g)), Tail(H(f), H(g), U(f), U(g)), (%cmp.is(f, g) : {_ == EQ{} : Cmp}; e)))

def same.h(+f: Lk.Func, +g: Lk.Func, e: {Lk.Func.cmp(f, g) == EQ{} : Cmp}) -> {H(f) == H(g) : Nt.Home}:
  O.home.eq(H(f), H(g), Ln.or.eq.l(Lk.Home.cmp(H(f), H(g)), Nat.cmp(U(f), U(g)), Ln.or.eq.r(U32.cmp(Lk.Func.x(f), Lk.Func.x(g)), Tail(H(f), H(g), U(f), U(g)), (%cmp.is(f, g) : {_ == EQ{} : Cmp}; e))))

def same.u(+f: Lk.Func, +g: Lk.Func, e: {Lk.Func.cmp(f, g) == EQ{} : Cmp}) -> {U(f) == U(g) : Nat}:
  O.nat.eq(U(f), U(g), Ln.or.eq.r(Lk.Home.cmp(H(f), H(g)), Nat.cmp(U(f), U(g)), Ln.or.eq.r(U32.cmp(Lk.Func.x(f), Lk.Func.x(g)), Tail(H(f), H(g), U(f), U(g)), (%cmp.is(f, g) : {_ == EQ{} : Cmp}; e))))

# FACT: they compare in the same way with all others
def same(+f: Lk.Func, +g: Lk.Func, +e: Lk.Func, h: {Lk.Func.cmp(f, g) == EQ{} : Cmp}) -> {Lk.Func.cmp(e, f) == Lk.Func.cmp(e, g) : Cmp}:
  +k = {h : {Lk.Func.cmp(f, g) == EQ{} : Cmp}}
  %Equal.sym(Cmp, Lk.Func.cmp(e, f), Ord.Cmp.or(U32.cmp(Lk.Func.x(e), Lk.Func.x(f)), a => Tail(H(e), H(f), U(e), U(f))), cmp.is(e, f)) : {_ == Lk.Func.cmp(e, g) : Cmp}
  %Equal.sym(Cmp, Lk.Func.cmp(e, g), Ord.Cmp.or(U32.cmp(Lk.Func.x(e), Lk.Func.x(g)), a => Tail(H(e), H(g), U(e), U(g))), cmp.is(e, g)) :
    {Ord.Cmp.or(U32.cmp(Lk.Func.x(e), Lk.Func.x(f)), a => Tail(H(e), H(f), U(e), U(f))) == _ : Cmp}
  %same.x(f, g, k) : {Ord.Cmp.or(U32.cmp(Lk.Func.x(e), Lk.Func.x(f)), a => Tail(H(e), H(f), U(e), U(f))) == Ord.Cmp.or(U32.cmp(Lk.Func.x(e), _), a => Tail(H(e), H(g), U(e), U(g))) : Cmp}
  %same.h(f, g, k) : {Ord.Cmp.or(U32.cmp(Lk.Func.x(e), Lk.Func.x(f)), a => Tail(H(e), H(f), U(e), U(f))) == Ord.Cmp.or(U32.cmp(Lk.Func.x(e), Lk.Func.x(f)), a => Tail(H(e), _, U(e), U(g))) : Cmp}
  %same.u(f, g, k) : {Ord.Cmp.or(U32.cmp(Lk.Func.x(e), Lk.Func.x(f)), a => Tail(H(e), H(f), U(e), U(f))) == Ord.Cmp.or(U32.cmp(Lk.Func.x(e), Lk.Func.x(f)), a => Tail(H(e), H(f), U(e), _)) : Cmp}
  {==}

def refl(+f: Lk.Func) -> {Lk.Func.cmp(f, f) == EQ{} : Cmp}:
  %Equal.sym(Cmp, Lk.Func.cmp(f, f), Ord.Cmp.or(U32.cmp(Lk.Func.x(f), Lk.Func.x(f)), a => Tail(H(f), H(f), U(f), U(f))), cmp.is(f, f)) : {_ == EQ{} : Cmp}
  %Equal.sym(Cmp, U32.cmp(Lk.Func.x(f), Lk.Func.x(f)), EQ{}, Ord1.u32.refl(Lk.Func.x(f))) : {Ord.Cmp.or(_, a => Tail(H(f), H(f), U(f), U(f))) == EQ{} : Cmp}
  %Equal.sym(Cmp, Lk.Home.cmp(H(f), H(f)), EQ{}, O.home.refl(H(f))) : {Ord.Cmp.or(_, k => Nat.cmp(U(f), U(f))) == EQ{} : Cmp}
  K.cmp.refl(U(f))

# Functions of homes
# ------------------

# The equality
# ------------

def first(a: Bool, -b: Bool, h: {Lk.Same.if(a, u => b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def second(a: Bool, -b: Bool, h: {Lk.Same.if(a, u => b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, h)

def side.eq(s: Nt.Side, t: Nt.Side, h: {Nt.Side.is_eq(s, t) == True{} : Bool}) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      K.ff({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.call{} Nt.Side.tree{}:
      K.ff({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.call{}:
      K.ff({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.value{} Nt.Side.tree{}:
      K.ff({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.call{}:
      K.ff({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.value{}:
      K.ff({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}

def side.refl(s: Nt.Side) -> {Nt.Side.is_eq(s, s) == True{} : Bool}:
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def home.eq(h: Nt.Home, i: Nt.Home, +e: {Lk.Home.same(h, i) == True{} : Bool}) -> {h == i : Nt.Home}:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{t, k}:
      K.ff({Nt.Home.rt{} == Nt.Home.def{t, k} : Nt.Home}, e)
    case Nt.Home.def{s, j} Nt.Home.rt{}:
      K.ff({Nt.Home.def{s, j} == Nt.Home.rt{} : Nt.Home}, e)
    case Nt.Home.def{+s, +j} Nt.Home.def{+t, +k}:
      %side.eq(s, t, first(Nt.Side.is_eq(s, t), Nm.Name.same(j, k), e)) : {Nt.Home.def{s, j} == Nt.Home.def{_, k} : Nt.Home}
      %Np.same.eq(j, k, second(Nt.Side.is_eq(s, t), Nm.Name.same(j, k), e)) : {Nt.Home.def{s, j} == Nt.Home.def{s, _} : Nt.Home}
      {==}

def home.refl(h: Nt.Home) -> {Lk.Home.same(h, h) == True{} : Bool}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Bool, Nt.Side.is_eq(s, s), True{}, side.refl(s)) : {Lk.Same.if(_, u => Nm.Name.same(k, k)) == True{} : Bool}
      %Equal.sym(Bool, Nm.Name.same(k, k), Sd.Name.is_eq(k, k), Np.same.is(k, k)) : {_ == True{} : Bool}
      Np.name.refl(k)

# functions that are equal have the same place in the order
def eq.cmp(f: Lk.Func, g: Lk.Func, +e: {Lk.Func.same(f, g) == True{} : Bool}) -> {Lk.Func.cmp(f, g) == EQ{} : Cmp}:
  match f g:
    case Lk.Func{+x, +h, +u, +a, +ds, +m, +w, +b} Lk.Func{+y, +i, +v, _, _, _, _, _}:
      +e1 = {second(U32.is_eq(x, y), Lk.Same.if(Nat.is_eq(u, v), k => Lk.Home.same(h, i)), e) : {Lk.Same.if(Nat.is_eq(u, v), k => Lk.Home.same(h, i)) == True{} : Bool}}
      %U321.u32.eq(x, y, first(U32.is_eq(x, y), Lk.Same.if(Nat.is_eq(u, v), k => Lk.Home.same(h, i)), e)) : {Ord.Cmp.or(U32.cmp(x, _), k => Ord.Cmp.or(Lk.Home.cmp(h, i), l => Nat.cmp(u, v))) == EQ{} : Cmp}
      %K.eq.nat(u, v, first(Nat.is_eq(u, v), Lk.Home.same(h, i), e1)) : {Ord.Cmp.or(U32.cmp(x, x), k => Ord.Cmp.or(Lk.Home.cmp(h, i), l => Nat.cmp(u, _))) == EQ{} : Cmp}
      %home.eq(h, i, second(Nat.is_eq(u, v), Lk.Home.same(h, i), e1)) : {Ord.Cmp.or(U32.cmp(x, x), k => Ord.Cmp.or(Lk.Home.cmp(h, _), l => Nat.cmp(u, u))) == EQ{} : Cmp}
      refl(Lk.Func{x, h, u, a, ds, m, w, b})

def eq.refl(f: Lk.Func) -> {Lk.Func.same(f, f) == True{} : Bool}:
  match f:
    case Lk.Func{+x, +h, +u, _, _, _, _, _}:
      %Equal.sym(Bool, U32.is_eq(x, x), True{}, Np.u32.refl(x)) : {Lk.Same.if(_, k => Lk.Same.if(Nat.is_eq(u, u), l => Lk.Home.same(h, h))) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_eq(u, u), True{}, K.eq.refl(u)) : {Lk.Same.if(_, l => Lk.Home.same(h, h)) == True{} : Bool}
      home.refl(h)

def X(+h: Nt.Home, u: Nat) -> U32:
  Lk.Func.hash(h, Lk.Home.hash(h), u)

# the function u of the home h, which is b
def Fn(+h: Nt.Home, +u: Nat, +b: Ob.Body) -> Lk.Func:
  Lk.Func{X(h, u), h, u, Lk.Home.hash(h), Nb.Digits.of(u), Nat.add(List.length(&2, U32, Nb.Digits.of(u)), Lk.Home.length(h)), Lk.Body.room(b), b}

# whether f is a function of a home
def Own(f: Lk.Func) -> Data:
  match f:
    case Lk.Func{x, +h, +u, a, ds, m, w, +b}:
      {Lk.Func{x, h, u, a, ds, m, w, b} == Fn(h, u, b) : Lk.Func}

def own(+h: Nt.Home, +u: Nat, +b: Ob.Body) -> Own(Fn(h, u, b)):
  {==}

def own.eq(f: Lk.Func, h: Own(f)) -> {f == Fn(H(f), U(f), B(f)) : Lk.Func}:
  match f:
    case Lk.Func{_, _, _, _, _, _, _, _}:
      h

def fn.refl(+h: Nt.Home, +u: Nat, +b: Ob.Body, +c: Ob.Body) -> {Lk.Func.cmp(Fn(h, u, b), Fn(h, u, c)) == EQ{} : Cmp}:
  %Equal.sym(Cmp, U32.cmp(X(h, u), X(h, u)), EQ{}, Ord1.u32.refl(X(h, u))) : {Ord.Cmp.or(_, a => Tail(h, h, u, u)) == EQ{} : Cmp}
  %Equal.sym(Cmp, Lk.Home.cmp(h, h), EQ{}, O.home.refl(h)) : {Ord.Cmp.or(_, k => Nat.cmp(u, u)) == EQ{} : Cmp}
  K.cmp.refl(u)

# the functions bs of h from the number u on, then r
def Fns.of(bs: List<&2, Ob.Body>, +h: Nt.Home, +u: Nat, r: Fns()) -> Fns():
  match bs:
    case Nil{}:
      r
    case Con{b, rest}:
      Con{Fn(h, u, b), Fns.of(rest, h, 1n+u, r)}

def digits.step.if(nine: Bool, +d: U32, +rest: List<&2, U32>, +m0: Nat,
  ih: {Lk.Digits.step(rest, Nat.add(List.length(&2, U32, rest), 1n+m0)) == Lk.Counted{Lk.Digits.next(rest), Nat.add(List.length(&2, U32, Lk.Digits.next(rest)), 1n+m0)} : Lk.Counted}) ->
  {Lk.Digits.step.if(nine, d, rest, 1n+Nat.add(List.length(&2, U32, rest), m0), u => Lk.Digits.step(rest, 1n+Nat.add(List.length(&2, U32, rest), m0))) == Lk.Counted{Lk.Digits.next.if(nine, d, rest, u => Lk.Digits.next(rest)), Nat.add(List.length(&2, U32, Lk.Digits.next.if(nine, d, rest, u => Lk.Digits.next(rest))), m0)} : Lk.Counted}:
  match nine:
    case True{}:
      %K.add.succ(List.length(&2, U32, rest), m0) : {Lk.Digits.cons48(Lk.Digits.step(rest, _)) == Lk.Counted{Con{48, Lk.Digits.next(rest)}, 1n+Nat.add(List.length(&2, U32, Lk.Digits.next(rest)), m0)} : Lk.Counted}
      %Equal.sym(Lk.Counted, Lk.Digits.step(rest, Nat.add(List.length(&2, U32, rest), 1n+m0)), Lk.Counted{Lk.Digits.next(rest), Nat.add(List.length(&2, U32, Lk.Digits.next(rest)), 1n+m0)}, ih) :
        {Lk.Digits.cons48(_) == Lk.Counted{Con{48, Lk.Digits.next(rest)}, 1n+Nat.add(List.length(&2, U32, Lk.Digits.next(rest)), m0)} : Lk.Counted}
      %K.add.succ(List.length(&2, U32, Lk.Digits.next(rest)), m0) : {Lk.Counted{Con{48, Lk.Digits.next(rest)}, Nat.add(List.length(&2, U32, Lk.Digits.next(rest)), 1n+m0)} == Lk.Counted{Con{48, Lk.Digits.next(rest)}, _} : Lk.Counted}
      {==}
    case False{}:
      {==}

def digits.step.eq(ds: List<&2, U32>, +m0: Nat) -> {Lk.Digits.step(ds, Nat.add(List.length(&2, U32, ds), m0)) == Lk.Counted{Lk.Digits.next(ds), Nat.add(List.length(&2, U32, Lk.Digits.next(ds)), m0)} : Lk.Counted}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      digits.step.if(U32.is_eq(d, 57), d, rest, m0, digits.step.eq(rest, 1n+m0))

def funcs.of(bs: List<&2, Ob.Body>, +h: Nt.Home, +u: Nat, +r: Fns()) -> {Lk.Bodies.funcs(bs, h, Lk.Home.hash(h), u, Lk.Counted{Nb.Digits.of(u), Nat.add(List.length(&2, U32, Nb.Digits.of(u)), Lk.Home.length(h))}, r) == Fns.of(bs, h, u, r) : Fns()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %Equal.sym(Lk.Counted, Lk.Digits.step(Nb.Digits.of(u), Nat.add(List.length(&2, U32, Nb.Digits.of(u)), Lk.Home.length(h))), Lk.Counted{Nb.Digits.of(1n+u), Nat.add(List.length(&2, U32, Nb.Digits.of(1n+u)), Lk.Home.length(h))}, digits.step.eq(Nb.Digits.of(u), Lk.Home.length(h))) :
        {Con{Fn(h, u, b), Lk.Bodies.funcs(rest, h, Lk.Home.hash(h), 1n+u, _, r)} == Con{Fn(h, u, b), Fns.of(rest, h, 1n+u, r)} : Fns()}
      Equal.cong(Fns(), Fns(), l => Con{Fn(h, u, b), l}, Lk.Bodies.funcs(rest, h, Lk.Home.hash(h), 1n+u, Lk.Counted{Nb.Digits.of(1n+u), Nat.add(List.length(&2, U32, Nb.Digits.of(1n+u)), Lk.Home.length(h))}, r), Fns.of(rest, h, 1n+u, r), funcs.of(rest, h, 1n+u, r))

# FACT: the functions of a home
def home.funcs(+h: Nt.Home, +o: Ob.Obj, +r: Fns()) -> {Lk.Home.funcs(h, o, r) == Fns.of(Lk.Obj.bodies(o), h, 0n, r) : Fns()}:
  funcs.of(Lk.Obj.bodies(o), h, 0n, r)
