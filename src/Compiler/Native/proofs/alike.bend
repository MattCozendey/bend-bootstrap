# Environments that are the same but for holes
# ============================================
#
# Alike promises something for each level. A proof can use such a promise only once, so here it becomes one Bool

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/vals.bend as Vs
import ../../Flow/proofs/view.bend as V
import ../calls.bend as Nc
import ./value.bend as Va

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def F(b: Bool) -> Data:
  {b == False{} : Bool}

def MV() -> Data:
  Maybe<&2, Fl.Val>

def Ex(-A: Data, -P: @-x: A -> Data) -> Data:
  Sigma<&2, &2, A, x => P(x)>

# a Bool and what it is
def Is(b: Bool) -> Data:
  Ex(Bool, c => {b == c : Bool})

def seen(b: Bool) -> Is(b):
  (b, {==})

def May.same(a: MV(), b: MV()) -> Bool:
  match a b:
    case Some{x} Some{y}:
      Va.Val.same(x, y)
    case None{} None{}:
      True{}
    case _ _:
      False{}

def may.eq(a: MV(), b: MV(), +h: T(May.same(a, b))) -> {a == b : MV()}:
  match a b:
    case Some{+x} Some{+y}:
      Equal.cong(Fl.Val, MV(), z => Some{z}, x, y, Va.val.eq(x, y, h))
    case None{} None{}:
      {==}
    case Some{+x} None{}:
      K.ff({Some{x} == None{} : MV()}, h)
    case None{} Some{+y}:
      K.ff({None{} == Some{y} : MV()}, h)

def may.refl(a: MV()) -> T(May.same(a, a)):
  match a:
    case Some{+x}:
      Va.val.refl(x)
    case None{}:
      {==}

def may.of(-a: MV(), +b: MV(), e: {a == b : MV()}) -> T(May.same(a, b)):
  %Equal.sym(MV(), a, b, e) : T(May.same(_, b))
  may.refl(b)

# Questions about all levels
# --------------------------

type Ask is Data:
  # the two environments have the same value, or it is a hole
  Ask.near{hs: Nc.Holes(), e: Fl.Val, u: Fl.Val}
  # when g: what is a term in e is one in u
  Ask.term{g: Bool, e: Fl.Val, u: Fl.Val}

def Term(+e: Fl.Val, i: Nat) -> Bool:
  Fl.Atom.is_term(e, Fl.Atom.loc{i})

def Ask.holds(q: Ask, +i: Nat) -> Bool:
  match q:
    case Ask.near{hs, e, u}:
      Bool.or(Nc.Holes.has(hs, i), May.same(Fl.Val.at(e, i), Fl.Val.at(u, i)))
    case Ask.term{g, e, u}:
      Bool.or(Bool.not(g), Bool.or(Bool.not(Term(e, i)), Term(u, i)))

def All(n: Nat, +q: Ask) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Ask.holds(q, p) && All(p, q)

def Not(+q: Ask) -> Data:
  Ex(Nat, i => F(Ask.holds(q, i)))

def not.if(a: Bool, +p: Nat, +q: Ask, e: {Ask.holds(q, p) == a : Bool}, h: F(a && All(p, q)), rest: F(All(p, q)) -> Not(q)) -> Not(q):
  match a:
    case True{}:
      rest(h)
    case False{}:
      (p, e)

def not.all(n: Nat, +q: Ask, h: F(All(n, q))) -> Not(q):
  match n:
    case 0n:
      K.ft(Not(q), h)
    case 1n+(+p):
      not.if(Ask.holds(q, p), p, q, {==}, h, g => not.all(p, q, g))

def no.not(-G: Type, -q: Ask, no: Not(q), f: @+i: Nat -> T(Ask.holds(q, i))) -> G:
  (+i, e) = no
  K.ff(G, Equal.trans(Bool, False{}, Ask.holds(q, i), True{}, Equal.sym(Bool, Ask.holds(q, i), False{}, e), f(i)))

def all.if(b: Bool, +n: Nat, +q: Ask, e: {All(n, q) == b : Bool}, f: @+i: Nat -> T(Ask.holds(q, i))) -> T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      no.not({False{} == True{} : Bool}, q, not.all(n, q, e), f)

def all.of(+n: Nat, +q: Ask, f: @+i: Nat -> T(Ask.holds(q, i))) -> T(All(n, q)):
  all.if(All(n, q), n, q, {==}, f)

# i is less than n when it is less than 1 + n and not n
def lt.ne(i: Nat, n: Nat, h: T(Nat.is_lt(i, 1n+n)), g: F(Nat.is_eq(i, n))) -> T(Nat.is_lt(i, n)):
  match i n:
    case 0n 0n:
      K.ft(T(Nat.is_lt(0n, 0n)), g)
    case 0n 1n+_:
      {==}
    case 1n+(+j) 0n:
      K.lt.zero(T(Nat.is_lt(1n+j, 0n)), j, h)
    case 1n+j 1n+m:
      lt.ne(j, m, h, g)

def all.at.if(b: Bool, +p: Nat, +i: Nat, +q: Ask, e: {Nat.is_eq(i, p) == b : Bool}, h: T(Nat.is_lt(i, 1n+p)), +g: T(All(1n+p, q)),
  rest: T(Nat.is_lt(i, p)) -> T(All(p, q)) -> T(Ask.holds(q, i))) -> T(Ask.holds(q, i)):
  match b:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : T(Ask.holds(q, _))
      K.and.l(Ask.holds(q, p), All(p, q), g)
    case False{}:
      rest(lt.ne(i, p, h, e), K.and.r(Ask.holds(q, p), All(p, q), g))

def all.at(n: Nat, +i: Nat, +q: Ask, h: T(Nat.is_lt(i, n)), g: T(All(n, q))) -> T(Ask.holds(q, i)):
  match n:
    case 0n:
      K.lt.zero(T(Ask.holds(q, i)), i, h)
    case 1n+(+p):
      all.at.if(Nat.is_eq(i, p), p, i, q, {==}, h, g, h2 => g2 => all.at(p, i, q, h2, g2))

# Levels
# ------

def some.zero(+j: Nat) -> {False{} == Nat.is_lt(j, 0n) : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+_:
      {==}

def Some.lt(e: Fl.Val, j: Nat) -> Data:
  {Maybe.is_some(&2, Fl.Val, Fl.Val.at(e, j)) == Nat.is_lt(j, Fl.Val.length(e)) : Bool}

def some.con(+a: Fl.Val, +b: Fl.Val, j: Nat, ih: @+j: Nat -> Some.lt(b, j)) -> Some.lt(Fl.Val.con{a, b}, j):
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      ih(p)

def at.some(e: Fl.Val, i: Nat) -> {Maybe.is_some(&2, Fl.Val, Fl.Val.at(e, i)) == Nat.is_lt(i, Fl.Val.length(e)) : Bool}:
  V.val.con.rec(~Unit, ~Type,
    ~(_ => v => @+j: Nat -> {Maybe.is_some(&2, Fl.Val, Fl.Val.at(v, j)) == Nat.is_lt(j, Fl.Val.length(v)) : Bool}),
    ~(_ => _ => @+j: Nat -> {False{} == Nat.is_lt(j, 0n) : Bool}),
    ~(_ => _ => r => r), ~(+_ => +_ => +j => some.zero(j)), ~(+_ => +a => +b => ih => +j => some.con(a, b, j, ih)), ~(+_ => {==}), Unit{}, e)(i)

# the value at the level i of e, with the values vs after it
def Picked(+e: Fl.Val, +vs: Fl.Val, +i: Nat) -> MV():
  Fl.Pick.val(Nat.is_lt(i, Fl.Val.length(e)), Fl.Val.at(e, i), Fl.Val.at(vs, Nat.sub(i, Fl.Val.length(e))))

def picked.zero(+vs: Fl.Val, i: Nat) -> {Fl.Val.at(vs, i) == Fl.Pick.val(Nat.is_lt(i, 0n), None{}, Fl.Val.at(vs, Nat.sub(i, 0n))) : MV()}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      {==}

def Picks(+vs: Fl.Val, +e: Fl.Val, +i: Nat) -> Data:
  {Fl.Val.at(Fl.Val.append(e, vs), i) == Picked(e, vs, i) : MV()}

def picked.con(+vs: Fl.Val, +a: Fl.Val, +b: Fl.Val, i: Nat, ih: @+i: Nat -> Picks(vs, b, i)) -> Picks(vs, Fl.Val.con{a, b}, i):
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      ih(p)

def at.picked(e: Fl.Val, +vs: Fl.Val, i: Nat) -> Picks(vs, e, i):
  V.val.con.rec(~Fl.Val, ~Type, ~(us => v => @+j: Nat -> Picks(us, v, j)),
    ~(us => _ => @+j: Nat -> {Fl.Val.at(us, j) == Fl.Pick.val(Nat.is_lt(j, 0n), None{}, Fl.Val.at(us, Nat.sub(j, 0n))) : MV()}),
    ~(_ => _ => r => r), ~(+us => +_ => +j => picked.zero(us, j)), ~(+us => +a => +b => ih => +j => picked.con(us, a, b, j, ih)),
    ~(+_ => {==}), vs, e)(i)

# Alike as one Bool
# -----------------

def Same(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val) -> Data:
  K.P2({Fl.Val.length(e) == Fl.Val.length(u) : Nat}, T(All(Fl.Val.length(e), Ask.near{hs, e, u})))

def or.near(a: Bool, b: Bool, f: F(a) -> T(b)) -> T(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      f({==})

def same.of(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, h: Nc.Alike(hs, e, u)) -> Same(hs, e, u):
  (n, f) = h
  (n, all.of(Fl.Val.length(e), Ask.near{hs, e, u}, +i => or.near(Nc.Holes.has(hs, i), May.same(Fl.Val.at(e, i), Fl.Val.at(u, i)),
    g => may.of(Fl.Val.at(e, i), Fl.Val.at(u, i), f(i, g)))))

def none.at(m: MV(), h: F(Maybe.is_some(&2, Fl.Val, m))) -> {m == None{} : MV()}:
  match m:
    case Some{+x}:
      K.ft({Some{x} == None{} : MV()}, h)
    case None{}:
      {==}

def out.at(+e: Fl.Val, +i: Nat, h: F(Nat.is_lt(i, Fl.Val.length(e)))) -> {Fl.Val.at(e, i) == None{} : MV()}:
  none.at(Fl.Val.at(e, i), Equal.trans(Bool, Maybe.is_some(&2, Fl.Val, Fl.Val.at(e, i)), Nat.is_lt(i, Fl.Val.length(e)), False{}, at.some(e, i), h))

def or.r(a: Bool, -b: Bool, h: T(Bool.or(a, b)), g: F(a)) -> T(b):
  match a:
    case True{}:
      K.ft(T(b), g)
    case False{}:
      h

def same.at.if(b: Bool, +hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +i: Nat, +l: {Nat.is_lt(i, Fl.Val.length(e)) == b : Bool}, h: Same(hs, e, u), g: F(Nc.Holes.has(hs, i))) ->
  {Fl.Val.at(e, i) == Fl.Val.at(u, i) : MV()}:
  match b:
    case True{}:
      (_, a) = h
      may.eq(Fl.Val.at(e, i), Fl.Val.at(u, i), or.r(Nc.Holes.has(hs, i), May.same(Fl.Val.at(e, i), Fl.Val.at(u, i)), all.at(Fl.Val.length(e), i, Ask.near{hs, e, u}, l, a), g))
    case False{}:
      (n, _) = h
      Equal.trans(MV(), Fl.Val.at(e, i), None{}, Fl.Val.at(u, i), out.at(e, i, l),
        Equal.sym(MV(), Fl.Val.at(u, i), None{}, out.at(u, i, (%n : F(Nat.is_lt(i, _)); l))))

def same.at(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +i: Nat, h: Same(hs, e, u), g: F(Nc.Holes.has(hs, i))) -> {Fl.Val.at(e, i) == Fl.Val.at(u, i) : MV()}:
  same.at.if(Nat.is_lt(i, Fl.Val.length(e)), hs, e, u, i, {==}, h, g)

def alike.of(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +h: Same(hs, e, u)) -> Nc.Alike(hs, e, u):
  (K.p2.fst({Fl.Val.length(e) == Fl.Val.length(u) : Nat}, T(All(Fl.Val.length(e), Ask.near{hs, e, u})), h), +i => g => same.at(hs, e, u, i, h, g))

def same.refl(+hs: Nc.Holes(), +e: Fl.Val) -> Same(hs, e, e):
  same.of(hs, e, e, ({==}, +i => _ => {==}))

def same.length(-hs: Nc.Holes(), -e: Fl.Val, -u: Fl.Val, h: Same(hs, e, u)) -> {Fl.Val.length(e) == Fl.Val.length(u) : Nat}:
  (n, _) = h
  n

# More values
# -----------

def length.both(+e: Fl.Val, +u: Fl.Val, +xs: Fl.Val, +ys: Fl.Val, n: {Fl.Val.length(e) == Fl.Val.length(u) : Nat}, m: {Fl.Val.length(xs) == Fl.Val.length(ys) : Nat}) ->
  {Fl.Val.length(Fl.Val.append(e, xs)) == Fl.Val.length(Fl.Val.append(u, ys)) : Nat}:
  %Equal.sym(Nat, Fl.Val.length(Fl.Val.append(e, xs)), Nat.add(Fl.Val.length(e), Fl.Val.length(xs)), Vs.length.append(e, xs)) : {_ == Fl.Val.length(Fl.Val.append(u, ys)) : Nat}
  %Equal.sym(Nat, Fl.Val.length(Fl.Val.append(u, ys)), Nat.add(Fl.Val.length(u), Fl.Val.length(ys)), Vs.length.append(u, ys)) : {Nat.add(Fl.Val.length(e), Fl.Val.length(xs)) == _ : Nat}
  %n : {Nat.add(Fl.Val.length(e), Fl.Val.length(xs)) == Nat.add(_, Fl.Val.length(ys)) : Nat}
  %m : {Nat.add(Fl.Val.length(e), Fl.Val.length(xs)) == Nat.add(Fl.Val.length(e), _) : Nat}
  {==}

def at.append(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +vs: Fl.Val, +i: Nat, +h: Same(hs, e, u), g: F(Nc.Holes.has(hs, i))) ->
  {Fl.Val.at(Fl.Val.append(e, vs), i) == Fl.Val.at(Fl.Val.append(u, vs), i) : MV()}:
  %Equal.sym(MV(), Fl.Val.at(Fl.Val.append(e, vs), i), Picked(e, vs, i), at.picked(e, vs, i)) : {_ == Fl.Val.at(Fl.Val.append(u, vs), i) : MV()}
  %Equal.sym(MV(), Fl.Val.at(Fl.Val.append(u, vs), i), Picked(u, vs, i), at.picked(u, vs, i)) : {Picked(e, vs, i) == _ : MV()}
  %same.length(hs, e, u, h) : {Picked(e, vs, i) == Fl.Pick.val(Nat.is_lt(i, _), Fl.Val.at(u, i), Fl.Val.at(vs, Nat.sub(i, _))) : MV()}
  %same.at(hs, e, u, i, h, g) : {Picked(e, vs, i) == Fl.Pick.val(Nat.is_lt(i, Fl.Val.length(e)), _, Fl.Val.at(vs, Nat.sub(i, Fl.Val.length(e)))) : MV()}
  {==}

def same.append(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +vs: Fl.Val, +h: Same(hs, e, u)) -> Same(hs, Fl.Val.append(e, vs), Fl.Val.append(u, vs)):
  same.of(hs, Fl.Val.append(e, vs), Fl.Val.append(u, vs), (length.both(e, u, vs, vs, same.length(hs, e, u, h), {==}), +i => g => at.append(hs, e, u, vs, i, h, g)))

def One(+v: Fl.Val) -> Fl.Val:
  Fl.Val.con{v, Fl.Val.nil{}}

# the level after the last one
def one.at(n: Nat, i: Nat, -X: MV(), +v: Fl.Val, +w: Fl.Val, h: F(Nat.is_eq(n, i))) ->
  {Fl.Pick.val(Nat.is_lt(i, n), X, Fl.Val.at(One(v), Nat.sub(i, n))) == Fl.Pick.val(Nat.is_lt(i, n), X, Fl.Val.at(One(w), Nat.sub(i, n))) : MV()}:
  match n i:
    case 0n 0n:
      K.ft({Some{v} == Some{w} : MV()}, h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+m 1n+j:
      one.at(m, j, X, v, w, h)

def or.fl(a: Bool, b: Bool, h: F(Bool.or(a, b))) -> F(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.fr(a: Bool, -b: Bool, h: F(Bool.or(a, b))) -> F(b):
  match a:
    case True{}:
      K.ft(F(b), h)
    case False{}:
      h

def at.cell(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +v: Fl.Val, +w: Fl.Val, +i: Nat, +h: Same(hs, e, u), +g: F(Nc.Holes.has(Con{Fl.Val.length(e), hs}, i))) ->
  {Fl.Val.at(Fl.Val.append(e, One(v)), i) == Fl.Val.at(Fl.Val.append(u, One(w)), i) : MV()}:
  %Equal.sym(MV(), Fl.Val.at(Fl.Val.append(e, One(v)), i), Picked(e, One(v), i), at.picked(e, One(v), i)) : {_ == Fl.Val.at(Fl.Val.append(u, One(w)), i) : MV()}
  %Equal.sym(MV(), Fl.Val.at(Fl.Val.append(u, One(w)), i), Picked(u, One(w), i), at.picked(u, One(w), i)) : {Picked(e, One(v), i) == _ : MV()}
  %same.length(hs, e, u, h) : {Picked(e, One(v), i) == Fl.Pick.val(Nat.is_lt(i, _), Fl.Val.at(u, i), Fl.Val.at(One(w), Nat.sub(i, _))) : MV()}
  %same.at(hs, e, u, i, h, or.fr(Nat.is_eq(Fl.Val.length(e), i), Nc.Holes.has(hs, i), g)) : {Picked(e, One(v), i) == Fl.Pick.val(Nat.is_lt(i, Fl.Val.length(e)), _, Fl.Val.at(One(w), Nat.sub(i, Fl.Val.length(e)))) : MV()}
  one.at(Fl.Val.length(e), i, Fl.Val.at(e, i), v, w, or.fl(Nat.is_eq(Fl.Val.length(e), i), Nc.Holes.has(hs, i), g))

def same.cell(+hs: Nc.Holes(), +e: Fl.Val, +u: Fl.Val, +v: Fl.Val, +w: Fl.Val, +h: Same(hs, e, u)) ->
  Same(Con{Fl.Val.length(e), hs}, Fl.Val.append(e, One(v)), Fl.Val.append(u, One(w))):
  same.of(Con{Fl.Val.length(e), hs}, Fl.Val.append(e, One(v)), Fl.Val.append(u, One(w)),
    (length.both(e, u, One(v), One(w), same.length(hs, e, u, h), {==}), +i => g => at.cell(hs, e, u, v, w, i, h, g)))
