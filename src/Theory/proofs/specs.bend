import Base
import ../../Shared/proofs/kit.bend as K
import ../specs.bend as S
import ../../Shared/proofs/order.bend as Ord

# Specifications: the proofs of their laws
# ========================================

def Us() -> Data:
  List<&2, U32>

def len(xs: Us()) -> Nat:
  List.length(&2, U32, xs)

# Numbers
# -------

def B(b: Bool) -> Data:
  {b == True{} : Bool}

def eq.cmp(c: Cmp, h: B(Cmp.is_eq(c))) -> {c == EQ{} : Cmp}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      K.ff({LT{} == EQ{} : Cmp}, h)
    case GT{}:
      K.ff({GT{} == EQ{} : Cmp}, h)

def anti.cmp(c: Cmp, h: B(Cmp.is_le(c)), g: B(Cmp.is_le(Ord.flip(c)))) -> {c == EQ{} : Cmp}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      K.ff({LT{} == EQ{} : Cmp}, g)
    case GT{}:
      K.ff({GT{} == EQ{} : Cmp}, h)

def eq.of(+x: U32, +y: U32, h: B(U32.is_eq(x, y))) -> {x == y : U32}:
  Ord.u32.eq(x, y, eq.cmp(U32.cmp(x, y), h))

def le.refl(+x: U32) -> B(U32.is_le(x, x)):
  %Equal.sym(Cmp, U32.cmp(x, x), EQ{}, Ord.u32.refl(x)) :
    {Cmp.is_le(_) == True{} : Bool}
  {==}

def le.anti(+x: U32, +y: U32, h: B(U32.is_le(x, y)), g: B(U32.is_le(y, x))) -> {x == y : U32}:
  Ord.u32.eq(x, y, anti.cmp(U32.cmp(x, y), h, (%Ord.u32.flip(x, y) : B(Cmp.is_le(_)); g)))

# with c the order of x and y, and d that of y and z
def trans.go(+x: U32, +y: U32, +z: U32, c: Cmp, d: Cmp, ec: {U32.cmp(x, y) == c : Cmp}, ed: {U32.cmp(y, z) == d : Cmp}, h: B(Cmp.is_le(c)), g: B(Cmp.is_le(d)), +hy: B(U32.is_le(x, y)), +gy: B(U32.is_le(y, z))) -> B(U32.is_le(x, z)):
  match c d:
    case EQ{} _:
      %Equal.sym(U32, x, y, Ord.u32.eq(x, y, ec)) : B(U32.is_le(_, z))
      gy
    case LT{} EQ{}:
      %Ord.u32.eq(y, z, ed) : B(U32.is_le(x, _))
      hy
    case LT{} LT{}:
      %Equal.sym(Cmp, U32.cmp(x, z), LT{}, Ord.u32.trans(x, y, z, ec, ed)) : B(Cmp.is_le(_))
      {==}
    case LT{} GT{}:
      K.ff(B(U32.is_le(x, z)), g)
    case GT{} _:
      K.ff(B(U32.is_le(x, z)), h)

def le.trans(+x: U32, +y: U32, +z: U32, +h: B(U32.is_le(x, y)), +g: B(U32.is_le(y, z))) -> B(U32.is_le(x, z)):
  trans.go(x, y, z, U32.cmp(x, y), U32.cmp(y, z), {==}, {==}, h, g, h, g)

# Lists
# -----

# z is in xs
def In(+z: U32, xs: Us()) -> Data:
  B(K.Maybe.is(Us(), S.U32s.remove(z, xs)))

def sorted.tail(+x: U32, r: Us(), h: B(S.U32s.is_sorted(Con{x, r}))) -> B(S.U32s.is_sorted(r)):
  match r:
    case Nil{}:
      {==}
    case Con{head, tail}:
      K.and.r(Cmp.is_le(U32.cmp(x, head)), S.U32s.is_sorted(head <> tail), h)

def then.is(+y: U32, m: Maybe<&2, Us()>) -> {K.Maybe.is(Us(), S.U32s.remove.then(y, m)) == K.Maybe.is(Us(), m) : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# z is x, or z is in r, where each number is at least x (k)
def head.go(b: Bool, +x: U32, r: Us(), +z: U32, eb: {U32.is_eq(z, x) == b : Bool}, m: B(K.Maybe.is(Us(), S.U32s.remove.if(b, x, r, u => S.U32s.remove(z, r)))), k: In(z, r) -> B(U32.is_le(x, z))) -> B(U32.is_le(x, z)):
  match b:
    case True{}:
      %Equal.sym(U32, z, x, eq.of(z, x, eb)) : B(U32.is_le(x, _))
      le.refl(x)
    case False{}:
      k((%then.is(x, S.U32s.remove(z, r)) : B(_); m))

# the first number of a sorted list is at most each of its numbers
def sorted.head(r: Us(), +x: U32, +z: U32, +h: B(S.U32s.is_sorted(Con{x, r})), m: In(z, Con{x, r})) -> B(U32.is_le(x, z)):
  match r:
    case Nil{}:
      head.go(U32.is_eq(z, x), x, Nil{}, z, {==}, m, n => K.ff(B(U32.is_le(x, z)), n))
    case Con{+y, +t}:
      +l = K.and.l(U32.is_le(x, y), S.U32s.is_sorted(Con{y, t}), h)
      +st = K.and.r(U32.is_le(x, y), S.U32s.is_sorted(Con{y, t}), h)
      head.go(U32.is_eq(z, x), x, Con{y, t}, z, {==}, m, n => le.trans(x, y, z, l, sorted.head(t, y, z, st, n)))

def eq.refl(+x: U32) -> B(U32.is_eq(x, x)):
  %Equal.sym(Cmp, U32.cmp(x, x), EQ{}, Ord.u32.refl(x)) :
    {Cmp.is_eq(_) == True{} : Bool}
  {==}

# Removal
# -------

def Mi(m: Maybe<&2, Us()>) -> Bool:
  K.Maybe.is(Us(), m)

def then.back(+y: U32, m: Maybe<&2, Us()>, h: B(Mi(m))) -> B(Mi(S.U32s.remove.then(y, m))):
  (%Equal.sym(Bool, Mi(S.U32s.remove.then(y, m)), Mi(m), then.is(y, m)) : B(_); h)

def then.of(+y: U32, m: Maybe<&2, Us()>, h: B(Mi(S.U32s.remove.then(y, m)))) -> B(Mi(m)):
  (%then.is(y, m) : B(_); h)

# z is the first number, or it is in t
def in.at(b: Bool, +y: U32, t: Us(), +z: U32, k: {b == False{} : Bool} -> In(z, t)) -> B(Mi(S.U32s.remove.if(b, y, t, u => S.U32s.remove(z, t)))):
  match b:
    case True{}:
      {==}
    case False{}:
      then.back(y, S.U32s.remove(z, t), k({==}))

# z is not the first number, so it is in t
def in.miss(+y: U32, t: Us(), +z: U32, nz: {U32.is_eq(z, y) == False{} : Bool}, i: In(z, Con{y, t})) -> In(z, t):
  then.of(y, S.U32s.remove(z, t), (%nz : B(Mi(S.U32s.remove.if(_, y, t, u => S.U32s.remove(z, t)))); i))

def in.head(+y: U32, t: Us()) -> In(y, Con{y, t}):
  (%Equal.sym(Bool, U32.is_eq(y, y), True{}, eq.refl(y)) : B(Mi(S.U32s.remove.if(_, y, t, u => S.U32s.remove(y, t)))); {==})

def not.of(b: Bool, h: {b == False{} : Bool}) -> B(Bool.not(b)):
  (%Equal.sym(Bool, b, False{}, h) : B(Bool.not(_)); {==})

def eq.flip.cmp(c: Cmp) -> {Cmp.is_eq(Ord.flip(c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def eq.flip(+x: U32, +y: U32) -> {U32.is_eq(y, x) == U32.is_eq(x, y) : Bool}:
  %Equal.sym(Cmp, U32.cmp(y, x), Ord.flip(U32.cmp(x, y)), Ord.u32.flip(x, y)) : {Cmp.is_eq(_) == U32.is_eq(x, y) : Bool}
  eq.flip.cmp(U32.cmp(x, y))

# Removal
# -------

def keep.miss(m: Maybe<&2, Us()>, +y: U32, t: Us(), +z: U32, -zs: Us(), e: {S.U32s.remove.then(y, m) == Some{zs} : Maybe<&2, Us()>}, i: In(z, Con{y, t}),
  k: @+w: Us() -> @ew: {m == Some{w} : Maybe<&2, Us()>} -> @it: In(z, t) -> In(z, w)) -> In(z, zs):
  match m:
    case None{}:
      K.none.some(Us(), In(z, zs), zs, e)
    case Some{+w}:
      %K.some.inj(Us(), Con{y, w}, zs, e) : In(z, _)
      in.at(U32.is_eq(z, y), y, w, z, nz => k(w, {==}, in.miss(y, t, z, nz, i)))

def keep.hit(c: Bool, +x: U32, +y: U32, +t: Us(), +z: U32, -zs: Us(), ec: {U32.is_eq(x, y) == c : Bool}, e: {S.U32s.remove.if(c, y, t, u => S.U32s.remove(x, t)) == Some{zs} : Maybe<&2, Us()>},
  +ne: B(Bool.not(U32.is_eq(z, x))), i: In(z, Con{y, t}), k: @+w: Us() -> @ew: {S.U32s.remove(x, t) == Some{w} : Maybe<&2, Us()>} -> @it: In(z, t) -> In(z, w)) -> In(z, zs):
  match c:
    case True{}:
      +xy = eq.of(x, y, ec)
      +nz = {(%xy : {U32.is_eq(z, _) == False{} : Bool}; K.not.t(U32.is_eq(z, x), ne)) : {U32.is_eq(z, y) == False{} : Bool}}
      %K.some.inj(Us(), t, zs, e) : In(z, _)
      in.miss(y, t, z, nz, i)
    case False{}:
      keep.miss(S.U32s.remove(x, t), y, t, z, zs, e, i, w => ew => it => k(w, ew, it))

# what is not x stays in xs when x goes
def remove.keep(ys: Us(), +x: U32, +z: U32, -zs: Us(), e: {S.U32s.remove(x, ys) == Some{zs} : Maybe<&2, Us()>}, +ne: B(Bool.not(U32.is_eq(z, x))), i: In(z, ys)) -> In(z, zs):
  match ys:
    case Nil{}:
      K.none.some(Us(), In(z, zs), zs, e)
    case Con{+y, +t}:
      keep.hit(U32.is_eq(x, y), x, y, t, z, zs, {==}, e, ne, i, w => ew => it => remove.keep(t, x, z, w, ew, ne, it))

# a number of zs is in ys, when zs is ys without an x
def back.at(b: Bool, +y: U32, t: Us(), w: Us(), +z: U32, eb: {U32.is_eq(z, y) == b : Bool}, i: B(Mi(S.U32s.remove.if(b, y, w, u => S.U32s.remove(z, w)))), k: In(z, w) -> In(z, t)) -> B(Mi(S.U32s.remove.if(b, y, t, u => S.U32s.remove(z, t)))):
  match b:
    case True{}:
      {==}
    case False{}:
      then.back(y, S.U32s.remove(z, t), k(then.of(y, S.U32s.remove(z, w), i)))

def back.miss(m: Maybe<&2, Us()>, +y: U32, t: Us(), +z: U32, -zs: Us(), e: {S.U32s.remove.then(y, m) == Some{zs} : Maybe<&2, Us()>}, i: In(z, zs),
  k: @+w: Us() -> @ew: {m == Some{w} : Maybe<&2, Us()>} -> @iw: In(z, w) -> In(z, t)) -> In(z, Con{y, t}):
  match m:
    case None{}:
      K.none.some(Us(), In(z, Con{y, t}), zs, e)
    case Some{+w}:
      +iw = {(%Equal.sym(Us(), Con{y, w}, zs, K.some.inj(Us(), Con{y, w}, zs, e)) : In(z, _); i) : In(z, Con{y, w})}
      back.at(U32.is_eq(z, y), y, t, w, z, {==}, iw, iv => k(w, {==}, iv))

def back.hit(c: Bool, +x: U32, +y: U32, +t: Us(), +z: U32, -zs: Us(), ec: {U32.is_eq(x, y) == c : Bool}, e: {S.U32s.remove.if(c, y, t, u => S.U32s.remove(x, t)) == Some{zs} : Maybe<&2, Us()>},
  i: In(z, zs), k: @+w: Us() -> @ew: {S.U32s.remove(x, t) == Some{w} : Maybe<&2, Us()>} -> @iw: In(z, w) -> In(z, t)) -> In(z, Con{y, t}):
  match c:
    case True{}:
      +it = {(%Equal.sym(Us(), t, zs, K.some.inj(Us(), t, zs, e)) : In(z, _); i) : In(z, t)}
      in.at(U32.is_eq(z, y), y, t, z, nz => it)
    case False{}:
      back.miss(S.U32s.remove(x, t), y, t, z, zs, e, i, w => ew => iw => k(w, ew, iw))

# a number of zs is in ys, when zs is ys without an x
def remove.back(ys: Us(), +x: U32, +z: U32, -zs: Us(), e: {S.U32s.remove(x, ys) == Some{zs} : Maybe<&2, Us()>}, i: In(z, zs)) -> In(z, ys):
  match ys:
    case Nil{}:
      K.none.some(Us(), In(z, Nil{}), zs, e)
    case Con{+y, +t}:
      back.hit(U32.is_eq(x, y), x, y, t, z, zs, {==}, e, i, w => ew => iw => remove.back(t, x, z, w, ew, iw))

# Permutations
# ------------

def perm.hit(b: Bool, +x: U32, r: Us(), +z: U32, eb: {U32.is_eq(z, x) == b : Bool}, k: B(Bool.not(U32.is_eq(z, x))) -> In(z, r)) -> B(Mi(S.U32s.remove.if(b, x, r, u => S.U32s.remove(z, r)))):
  match b:
    case True{}:
      {==}
    case False{}:
      then.back(x, S.U32s.remove(z, r), k(not.of(U32.is_eq(z, x), eb)))

def perm.at(m: Maybe<&2, Us()>, +x: U32, r: Us(), ys: Us(), +z: U32, em: {S.U32s.remove(x, ys) == m : Maybe<&2, Us()>}, p: B(S.U32s.is_perm.of(m, zs => S.U32s.is_perm(r, zs))), i: In(z, ys),
  k: @+zs: Us() -> @pz: B(S.U32s.is_perm(r, zs)) -> @iz: In(z, zs) -> In(z, r)) -> In(z, Con{x, r}):
  match m:
    case None{}:
      K.ff(In(z, Con{x, r}), p)
    case Some{+zs}:
      perm.hit(U32.is_eq(z, x), x, r, z, {==}, ne => k(zs, p, remove.keep(ys, x, z, zs, em, ne, i)))

# a number of ys is in xs, when ys has each number as many times as xs has it
def perm.in(xs: Us(), +ys: Us(), +z: U32, p: B(S.U32s.is_perm(xs, ys)), i: In(z, ys)) -> In(z, xs):
  match xs ys:
    case Nil{} Nil{}:
      K.ff(In(z, Nil{}), i)
    case Nil{} Con{y, t}:
      K.ff(In(z, Nil{}), p)
    case Con{+x, +r} ys:
      perm.at(S.U32s.remove(x, ys), x, r, ys, z, {==}, p, i, zs => pz => iz => perm.in(r, zs, z, pz, iz))

def perm.l.hit(b: Bool, +x: U32, r: Us(), ys: Us(), +z: U32, -zs: Us(), eb: {U32.is_eq(z, x) == b : Bool}, em: {S.U32s.remove(x, ys) == Some{zs} : Maybe<&2, Us()>},
  i: B(Mi(S.U32s.remove.if(b, x, r, u => S.U32s.remove(z, r)))), k: In(z, r) -> In(z, ys)) -> In(z, ys):
  match b:
    case True{}:
      %Equal.sym(U32, z, x, eq.of(z, x, eb)) : In(_, ys)
      (%Equal.sym(Maybe<&2, Us()>, S.U32s.remove(x, ys), Some{zs}, em) : B(Mi(_)); {==})
    case False{}:
      k(then.of(x, S.U32s.remove(z, r), i))

# a number of xs is in ys, when ys has each number as many times as xs has it

def perm.at.l(m: Maybe<&2, Us()>, +x: U32, r: Us(), +ys: Us(), +z: U32, +em: {S.U32s.remove(x, ys) == m : Maybe<&2, Us()>}, p: B(S.U32s.is_perm.of(m, zs => S.U32s.is_perm(r, zs))), i: In(z, Con{x, r}),
  k: @+zs: Us() -> @pz: B(S.U32s.is_perm(r, zs)) -> @iz: In(z, r) -> In(z, zs)) -> In(z, ys):
  match m:
    case None{}:
      K.ff(In(z, ys), p)
    case Some{+zs}:
      perm.l.hit(U32.is_eq(z, x), x, r, ys, z, zs, {==}, em, i, iz => remove.back(ys, x, z, zs, em, k(zs, p, iz)))

def perm.in.l(xs: Us(), +ys: Us(), +z: U32, p: B(S.U32s.is_perm(xs, ys)), i: In(z, xs)) -> In(z, ys):
  match xs:
    case Nil{}:
      K.ff(In(z, ys), i)
    case Con{+x, +r}:
      perm.at.l(S.U32s.remove(x, ys), x, r, ys, z, {==}, p, i, zs => pz => iz => perm.in.l(r, zs, z, pz, iz))

def cons.two(m1: Maybe<&2, Us()>, m2: Maybe<&2, Us()>, +x: U32, +w: U32, +r: Us(), rest: Us(), -zs: Us(), em1: {S.U32s.remove(w, r) == m1 : Maybe<&2, Us()>}, em2: {S.U32s.remove(x, rest) == m2 : Maybe<&2, Us()>},
  p: B(S.U32s.is_perm.of(S.U32s.remove.then(x, m1), ys => S.U32s.is_perm(rest, ys))), e: {S.U32s.remove.then(w, m2) == Some{zs} : Maybe<&2, Us()>},
  k: @+r1: Us() -> @+r2: Us() -> @e2: {S.U32s.remove(x, rest) == Some{r2} : Maybe<&2, Us()>} -> @p1: B(S.U32s.is_perm(rest, Con{x, r1})) -> B(S.U32s.is_perm(r2, r1))) -> B(S.U32s.is_perm(zs, r)):
  match m1 m2:
    case None{} _:
      K.ff(B(S.U32s.is_perm(zs, r)), p)
    case Some{_} None{}:
      K.none.some(Us(), B(S.U32s.is_perm(zs, r)), zs, e)
    case Some{+r1} Some{+r2}:
      %K.some.inj(Us(), Con{w, r2}, zs, e) : B(S.U32s.is_perm(_, r))
      %Equal.sym(Maybe<&2, Us()>, S.U32s.remove(w, r), Some{r1}, em1) : B(S.U32s.is_perm.of(_, ys => S.U32s.is_perm(r2, ys)))
      k(r1, r2, em2, p)

def cons.hit(c: Bool, +x: U32, +w: U32, +r: Us(), +rest: Us(), -zs: Us(), p: B(S.U32s.is_perm.of(S.U32s.remove.if(c, x, r, u => S.U32s.remove(w, r)), ys => S.U32s.is_perm(rest, ys))),
  e: {S.U32s.remove.if(c, w, rest, u => S.U32s.remove(x, rest)) == Some{zs} : Maybe<&2, Us()>},
  k: @+r1: Us() -> @+r2: Us() -> @e2: {S.U32s.remove(x, rest) == Some{r2} : Maybe<&2, Us()>} -> @p1: B(S.U32s.is_perm(rest, Con{x, r1})) -> B(S.U32s.is_perm(r2, r1))) -> B(S.U32s.is_perm(zs, r)):
  match c:
    case True{}:
      %K.some.inj(Us(), rest, zs, e) : B(S.U32s.is_perm(_, r))
      p
    case False{}:
      cons.two(S.U32s.remove(w, r), S.U32s.remove(x, rest), x, w, r, rest, zs, {==}, {==}, p, e, r1 => r2 => e2 => p1 => k(r1, r2, e2, p1))

# without its first number x, ys has each number as many times as the rest of xs has it
def perm.cons(xs: Us(), +x: U32, +r: Us(), -zs: Us(), p: B(S.U32s.is_perm(xs, Con{x, r})), e: {S.U32s.remove(x, xs) == Some{zs} : Maybe<&2, Us()>}) -> B(S.U32s.is_perm(zs, r)):
  match xs:
    case Nil{}:
      K.none.some(Us(), B(S.U32s.is_perm(zs, r)), zs, e)
    case Con{+w, +rest}:
      cons.hit(U32.is_eq(x, w), x, w, r, rest, zs, (%eq.flip(x, w) : B(S.U32s.is_perm.of(S.U32s.remove.if(_, x, r, u => S.U32s.remove(w, r)), ys => S.U32s.is_perm(rest, ys))); p), e,
        r1 => r2 => e2 => p1 => perm.cons(rest, x, r1, r2, p1, e2))

# Sort
# ----

def sort.step(m: Maybe<&2, Us()>, +x: U32, +ra: Us(), +rb: Us(), +xs: Us(), +em: {S.U32s.remove(x, xs) == m : Maybe<&2, Us()>}, hm: B(Mi(m)), pa: B(S.U32s.is_perm(xs, Con{x, ra})), pb: B(S.U32s.is_perm(xs, Con{x, rb})),
  k: @+ys: Us() -> @qa: B(S.U32s.is_perm(ys, ra)) -> @qb: B(S.U32s.is_perm(ys, rb)) -> {ra == rb : Us()}) -> {ra == rb : Us()}:
  match m:
    case None{}:
      K.ff({ra == rb : Us()}, hm)
    case Some{+ys}:
      k(ys, perm.cons(xs, x, ra, ys, pa, em), perm.cons(xs, x, rb, ys, pb, em))

def sort.go(a: Us(), b: Us(), +xs: Us(), +sa: B(S.U32s.is_sorted(a)), +pa: B(S.U32s.is_perm(xs, a)), +sb: B(S.U32s.is_sorted(b)), +pb: B(S.U32s.is_perm(xs, b))) -> {a == b : Us()}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +rb}:
      K.ff({Nil{} == Con{y, rb} : Us()}, perm.in.l(xs, Nil{}, y, pa, perm.in(xs, Con{y, rb}, y, pb, in.head(y, rb))))
    case Con{+x, +ra} Nil{}:
      K.ff({Con{x, ra} == Nil{} : Us()}, perm.in.l(xs, Nil{}, x, pb, perm.in(xs, Con{x, ra}, x, pa, in.head(x, ra))))
    case Con{+x, +ra} Con{+y, +rb}:
      +lxy = sorted.head(ra, x, y, sa, perm.in.l(xs, Con{x, ra}, y, pa, perm.in(xs, Con{y, rb}, y, pb, in.head(y, rb))))
      +lyx = sorted.head(rb, y, x, sb, perm.in.l(xs, Con{y, rb}, x, pb, perm.in(xs, Con{x, ra}, x, pa, in.head(x, ra))))
      +exy = le.anti(x, y, lxy, lyx)
      +pb2 = {(%Equal.sym(U32, x, y, exy) : B(S.U32s.is_perm(xs, Con{_, rb})); pb) : B(S.U32s.is_perm(xs, Con{x, rb}))}
      +era = {sort.step(S.U32s.remove(x, xs), x, ra, rb, xs, {==}, perm.in(xs, Con{x, ra}, x, pa, in.head(x, ra)), pa, pb2,
        ys => qa => qb => sort.go(ra, rb, ys, sorted.tail(x, ra, sa), qa, sorted.tail(y, rb, sb), qb)) : {ra == rb : Us()}}
      %Equal.sym(U32, x, y, exy) : {Con{_, ra} == Con{y, rb} : Us()}
      %Equal.sym(Us(), ra, rb, era) : {Con{y, _} == Con{y, rb} : Us()}
      {==}

def S.sort_unique(xs, a, b, ha, hb):
  (sa, pa) = ha
  (sb, pb) = hb
  sort.go(a, b, xs, sa, pa, sb, pb)

def perm.nil(a: Us(), h: B(S.U32s.is_perm(a, Nil{}))) -> {a == Nil{} : Us()}:
  match a:
    case Nil{}:
      {==}
    case Con{x, r}:
      K.ff({Con{x, r} == Nil{} : Us()}, h)

# Permutations, as an order of lists
# ----------------------------------

def P(a: Us(), b: Us()) -> Data:
  B(S.U32s.is_perm(a, b))

def app(a: Us(), b: Us()) -> Us():
  List.append(&2, U32, a, b)

def remove.head(+w: U32, t: Us()) -> {S.U32s.remove(w, Con{w, t}) == Some{t} : Maybe<&2, Us()>}:
  (%Equal.sym(Bool, U32.is_eq(w, w), True{}, eq.refl(w)) : {S.U32s.remove.if(_, w, t, u => S.U32s.remove(w, t)) == Some{t} : Maybe<&2, Us()>}; {==})

def perm.cons.of(+x: U32, +r: Us(), s: Us(), h: P(r, s)) -> P(Con{x, r}, Con{x, s}):
  (%Equal.sym(Maybe<&2, Us()>, S.U32s.remove(x, Con{x, s}), Some{s}, remove.head(x, s)) : B(S.U32s.is_perm.of(_, zs => S.U32s.is_perm(r, zs))); h)

def perm.refl(xs: Us()) -> P(xs, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      perm.cons.of(x, r, r, perm.refl(r))

def mid.hit(c: Bool, +w: U32, +y: U32, +r: Us(), +b: Us(), ec: {U32.is_eq(w, y) == c : Bool}, ih: P(app(r, Con{y, b}), Con{y, app(r, b)})) ->
  B(S.U32s.is_perm.of(S.U32s.remove.if(c, y, Con{w, app(r, b)}, u => S.U32s.remove(w, Con{w, app(r, b)})), zs => S.U32s.is_perm(app(r, Con{y, b}), zs))):
  match c:
    case True{}:
      (%Equal.sym(U32, w, y, eq.of(w, y, ec)) : B(S.U32s.is_perm(app(r, Con{y, b}), Con{_, app(r, b)})); ih)
    case False{}:
      (%Equal.sym(Maybe<&2, Us()>, S.U32s.remove(w, Con{w, app(r, b)}), Some{app(r, b)}, remove.head(w, app(r, b))) : B(S.U32s.is_perm.of(S.U32s.remove.then(y, _), zs => S.U32s.is_perm(app(r, Con{y, b}), zs))); ih)

# y may come first
def perm.mid(a: Us(), +y: U32, +b: Us()) -> P(app(a, Con{y, b}), Con{y, app(a, b)}):
  match a:
    case Nil{}:
      perm.refl(Con{y, b})
    case Con{+w, +r}:
      mid.hit(U32.is_eq(w, y), w, y, r, b, {==}, perm.mid(r, y, b))

def app.miss(m: Maybe<&2, Us()>, +w: U32, +r: Us(), +b: Us(), +x: U32, -a2: Us(), em: {S.U32s.remove(x, r) == m : Maybe<&2, Us()>}, e: {S.U32s.remove.then(w, m) == Some{a2} : Maybe<&2, Us()>},
  k: @+a3: Us() -> @e3: {S.U32s.remove(x, r) == Some{a3} : Maybe<&2, Us()>} -> {S.U32s.remove(x, app(r, b)) == Some{app(a3, b)} : Maybe<&2, Us()>}) ->
  {S.U32s.remove.then(w, S.U32s.remove(x, app(r, b))) == Some{app(a2, b)} : Maybe<&2, Us()>}:
  match m:
    case None{}:
      K.none.some(Us(), {S.U32s.remove.then(w, S.U32s.remove(x, app(r, b))) == Some{app(a2, b)} : Maybe<&2, Us()>}, a2, e)
    case Some{+a3}:
      %K.some.inj(Us(), Con{w, a3}, a2, e) : {S.U32s.remove.then(w, S.U32s.remove(x, app(r, b))) == Some{app(_, b)} : Maybe<&2, Us()>}
      %Equal.sym(Maybe<&2, Us()>, S.U32s.remove(x, app(r, b)), Some{app(a3, b)}, k(a3, em)) : {S.U32s.remove.then(w, _) == Some{app(Con{w, a3}, b)} : Maybe<&2, Us()>}
      {==}

def app.hit(c: Bool, +w: U32, +r: Us(), +b: Us(), +x: U32, -a2: Us(), e: {S.U32s.remove.if(c, w, r, u => S.U32s.remove(x, r)) == Some{a2} : Maybe<&2, Us()>},
  k: @+a3: Us() -> @e3: {S.U32s.remove(x, r) == Some{a3} : Maybe<&2, Us()>} -> {S.U32s.remove(x, app(r, b)) == Some{app(a3, b)} : Maybe<&2, Us()>}) ->
  {S.U32s.remove.if(c, w, app(r, b), u => S.U32s.remove(x, app(r, b))) == Some{app(a2, b)} : Maybe<&2, Us()>}:
  match c:
    case True{}:
      %K.some.inj(Us(), r, a2, e) : {Some{app(r, b)} == Some{app(_, b)} : Maybe<&2, Us()>}
      {==}
    case False{}:
      app.miss(S.U32s.remove(x, r), w, r, b, x, a2, {==}, e, k)

# taking x out of a, before b, takes it out of a
def remove.app(a: Us(), +x: U32, -a2: Us(), +b: Us(), e: {S.U32s.remove(x, a) == Some{a2} : Maybe<&2, Us()>}) -> {S.U32s.remove(x, app(a, b)) == Some{app(a2, b)} : Maybe<&2, Us()>}:
  match a:
    case Nil{}:
      K.none.some(Us(), {S.U32s.remove(x, app(Nil{}, b)) == Some{app(a2, b)} : Maybe<&2, Us()>}, a2, e)
    case Con{+w, +r}:
      app.hit(U32.is_eq(x, w), w, r, b, x, a2, e, a3 => e3 => remove.app(r, x, a3, b, e3))

def nil.of(a: Us(), h: B(S.U32s.is_nil(a))) -> {a == Nil{} : Us()}:
  match a:
    case Nil{}:
      {==}
    case Con{x, r}:
      K.ff({Con{x, r} == Nil{} : Us()}, h)

def app.at(m: Maybe<&2, Us()>, +x: U32, +r: Us(), +a2: Us(), +b: Us(), +b2: Us(), em: {S.U32s.remove(x, a2) == m : Maybe<&2, Us()>}, h: B(S.U32s.is_perm.of(m, zs => S.U32s.is_perm(r, zs))),
  k: @+a3: Us() -> @h3: P(r, a3) -> P(app(r, b), app(a3, b2))) -> P(Con{x, app(r, b)}, app(a2, b2)):
  match m:
    case None{}:
      K.ff(P(Con{x, app(r, b)}, app(a2, b2)), h)
    case Some{+a3}:
      (%Equal.sym(Maybe<&2, Us()>, S.U32s.remove(x, app(a2, b2)), Some{app(a3, b2)}, remove.app(a2, x, a3, b2, em)) : B(S.U32s.is_perm.of(_, zs => S.U32s.is_perm(app(r, b), zs))); k(a3, h))

# permutations of the parts give a permutation of the whole
def perm.app(a: Us(), +a2: Us(), +b: Us(), +b2: Us(), h: P(a, a2), g: P(b, b2)) -> P(app(a, b), app(a2, b2)):
  match a:
    case Nil{}:
      (%Equal.sym(Us(), a2, Nil{}, nil.of(a2, h)) : P(b, app(_, b2)); g)
    case Con{+x, +r}:
      app.at(S.U32s.remove(x, a2), x, r, a2, b, b2, {==}, h, a3 => h3 => perm.app(r, a3, b, b2, h3, g))

def sym.at(m: Maybe<&2, Us()>, +y: U32, +t: Us(), +a: Us(), +em: {S.U32s.remove(y, a) == m : Maybe<&2, Us()>}, hm: B(Mi(m)), +h: P(a, Con{y, t}), k: @+a2: Us() -> @h2: P(a2, t) -> P(t, a2)) ->
  B(S.U32s.is_perm.of(m, zs => S.U32s.is_perm(t, zs))):
  match m:
    case None{}:
      K.ff(B(S.U32s.is_perm.of(None{}, zs => S.U32s.is_perm(t, zs))), hm)
    case Some{+a2}:
      k(a2, perm.cons(a, y, t, a2, h, em))

def perm.sym(b: Us(), +a: Us(), +h: P(a, b)) -> P(b, a):
  match b:
    case Nil{}:
      (%Equal.sym(Us(), a, Nil{}, perm.nil(a, h)) : P(Nil{}, _); {==})
    case Con{+y, +t}:
      sym.at(S.U32s.remove(y, a), y, t, a, {==}, perm.in(a, Con{y, t}, y, h, in.head(y, t)), h, a2 => h2 => perm.sym(t, a2, h2))

# taking out x and taking out w, in either order, leave the same list
def Comm(+x: U32, +w: U32, zs1: Us(), zs2: Us()) -> Data:
  Sigma<&2, &2, Us(), z3 => K.P2({S.U32s.remove(x, zs1) == Some{z3} : Maybe<&2, Us()>}, {S.U32s.remove(w, zs2) == Some{z3} : Maybe<&2, Us()>})>

def is.some(m: Maybe<&2, Us()>, +a: Us(), e: {m == Some{a} : Maybe<&2, Us()>}) -> B(Mi(m)):
  (%Equal.sym(Maybe<&2, Us()>, m, Some{a}, e) : B(Mi(_)); {==})

def comm.tf(m2: Maybe<&2, Us()>, +x: U32, +w: U32, +v: U32, +t: Us(), -zs1: Us(), -zs2: Us(), em2: {S.U32s.remove(x, t) == m2 : Maybe<&2, Us()>}, i1: {t == zs1 : Us()},
  e2: {S.U32s.remove.then(v, m2) == Some{zs2} : Maybe<&2, Us()>}, ecw: {U32.is_eq(w, v) == True{} : Bool}) -> Comm(x, w, zs1, zs2):
  match m2:
    case None{}:
      K.none.some(Us(), Comm(x, w, zs1, zs2), zs2, e2)
    case Some{+t2}:
      +q = {(%Equal.sym(Bool, U32.is_eq(w, v), True{}, ecw) : {S.U32s.remove.if(_, v, t2, u => S.U32s.remove(w, t2)) == Some{t2} : Maybe<&2, Us()>}; {==}) : {S.U32s.remove(w, Con{v, t2}) == Some{t2} : Maybe<&2, Us()>}}
      (%i1 : Comm(x, w, _, zs2); (%K.some.inj(Us(), Con{v, t2}, zs2, e2) : Comm(x, w, t, _); (t2, em2, q)))

def comm.ft(m1: Maybe<&2, Us()>, +x: U32, +w: U32, +v: U32, +t: Us(), -zs1: Us(), -zs2: Us(), em1: {S.U32s.remove(w, t) == m1 : Maybe<&2, Us()>},
  e1: {S.U32s.remove.then(v, m1) == Some{zs1} : Maybe<&2, Us()>}, i2: {t == zs2 : Us()}, ecx: {U32.is_eq(x, v) == True{} : Bool}) -> Comm(x, w, zs1, zs2):
  match m1:
    case None{}:
      K.none.some(Us(), Comm(x, w, zs1, zs2), zs1, e1)
    case Some{+t1}:
      +q = {(%Equal.sym(Bool, U32.is_eq(x, v), True{}, ecx) : {S.U32s.remove.if(_, v, t1, u => S.U32s.remove(x, t1)) == Some{t1} : Maybe<&2, Us()>}; {==}) : {S.U32s.remove(x, Con{v, t1}) == Some{t1} : Maybe<&2, Us()>}}
      (%i2 : Comm(x, w, zs1, _); (%K.some.inj(Us(), Con{v, t1}, zs1, e1) : Comm(x, w, _, t); (t1, q, em1)))

def comm.next(+x: U32, +v: U32, +t1: Us(), +z: Us(), ec: {U32.is_eq(x, v) == False{} : Bool}, r: {S.U32s.remove(x, t1) == Some{z} : Maybe<&2, Us()>}) -> {S.U32s.remove(x, Con{v, t1}) == Some{Con{v, z}} : Maybe<&2, Us()>}:
  %Equal.sym(Bool, U32.is_eq(x, v), False{}, ec) : {S.U32s.remove.if(_, v, t1, u => S.U32s.remove(x, t1)) == Some{Con{v, z}} : Maybe<&2, Us()>}
  %Equal.sym(Maybe<&2, Us()>, S.U32s.remove(x, t1), Some{z}, r) : {S.U32s.remove.then(v, _) == Some{Con{v, z}} : Maybe<&2, Us()>}
  {==}

def comm.cons(+x: U32, +w: U32, +v: U32, +t1: Us(), +t2: Us(), ecw: {U32.is_eq(w, v) == False{} : Bool}, ecx: {U32.is_eq(x, v) == False{} : Bool}, c: Comm(x, w, t1, t2)) -> Comm(x, w, Con{v, t1}, Con{v, t2}):
  (+z, rs) = c
  (r1, r2) = rs
  (Con{v, z}, comm.next(x, v, t1, z, ecx, r1), comm.next(w, v, t2, z, ecw, r2))

def comm.ff(m1: Maybe<&2, Us()>, m2: Maybe<&2, Us()>, +x: U32, +w: U32, +v: U32, +t: Us(), -zs1: Us(), -zs2: Us(), em1: {S.U32s.remove(w, t) == m1 : Maybe<&2, Us()>}, em2: {S.U32s.remove(x, t) == m2 : Maybe<&2, Us()>},
  e1: {S.U32s.remove.then(v, m1) == Some{zs1} : Maybe<&2, Us()>}, e2: {S.U32s.remove.then(v, m2) == Some{zs2} : Maybe<&2, Us()>}, +ecw: {U32.is_eq(w, v) == False{} : Bool}, +ecx: {U32.is_eq(x, v) == False{} : Bool},
  k: @+t1: Us() -> @+t2: Us() -> @f1: {S.U32s.remove(w, t) == Some{t1} : Maybe<&2, Us()>} -> @f2: {S.U32s.remove(x, t) == Some{t2} : Maybe<&2, Us()>} -> Comm(x, w, t1, t2)) -> Comm(x, w, zs1, zs2):
  match m1 m2:
    case None{} _:
      K.none.some(Us(), Comm(x, w, zs1, zs2), zs1, e1)
    case Some{_} None{}:
      K.none.some(Us(), Comm(x, w, zs1, zs2), zs2, e2)
    case Some{+t1} Some{+t2}:
      (%K.some.inj(Us(), Con{v, t1}, zs1, e1) : Comm(x, w, _, zs2); (%K.some.inj(Us(), Con{v, t2}, zs2, e2) : Comm(x, w, Con{v, t1}, _); comm.cons(x, w, v, t1, t2, ecw, ecx, k(t1, t2, em1, em2))))

def comm.hit(cw: Bool, cx: Bool, +x: U32, +w: U32, +v: U32, +t: Us(), -zs1: Us(), -zs2: Us(), +ne: {U32.is_eq(x, w) == False{} : Bool}, ecw: {U32.is_eq(w, v) == cw : Bool}, ecx: {U32.is_eq(x, v) == cx : Bool},
  e1: {S.U32s.remove.if(cw, v, t, u => S.U32s.remove(w, t)) == Some{zs1} : Maybe<&2, Us()>}, e2: {S.U32s.remove.if(cx, v, t, u => S.U32s.remove(x, t)) == Some{zs2} : Maybe<&2, Us()>},
  k: @+t1: Us() -> @+t2: Us() -> @f1: {S.U32s.remove(w, t) == Some{t1} : Maybe<&2, Us()>} -> @f2: {S.U32s.remove(x, t) == Some{t2} : Maybe<&2, Us()>} -> Comm(x, w, t1, t2)) -> Comm(x, w, zs1, zs2):
  match cw cx:
    case True{} True{}:
      +n1 = {(%eq.of(x, v, ecx) : {U32.is_eq(_, w) == False{} : Bool}; ne) : {U32.is_eq(v, w) == False{} : Bool}}
      +n2 = {(%eq.of(w, v, ecw) : {U32.is_eq(v, _) == False{} : Bool}; n1) : {U32.is_eq(v, v) == False{} : Bool}}
      K.ft(Comm(x, w, zs1, zs2), Equal.trans(Bool, True{}, U32.is_eq(v, v), False{}, Equal.sym(Bool, U32.is_eq(v, v), True{}, eq.refl(v)), n2))
    case True{} False{}:
      comm.tf(S.U32s.remove(x, t), x, w, v, t, zs1, zs2, {==}, K.some.inj(Us(), t, zs1, e1), e2, ecw)
    case False{} True{}:
      comm.ft(S.U32s.remove(w, t), x, w, v, t, zs1, zs2, {==}, e1, K.some.inj(Us(), t, zs2, e2), ecx)
    case False{} False{}:
      comm.ff(S.U32s.remove(w, t), S.U32s.remove(x, t), x, w, v, t, zs1, zs2, {==}, {==}, e1, e2, ecw, ecx, k)

# when x is not w, taking out x and then w leaves what taking out w and then x leaves
def remove.comm(zs: Us(), +x: U32, +w: U32, +ne: {U32.is_eq(x, w) == False{} : Bool}, -zs1: Us(), -zs2: Us(), e1: {S.U32s.remove(w, zs) == Some{zs1} : Maybe<&2, Us()>}, e2: {S.U32s.remove(x, zs) == Some{zs2} : Maybe<&2, Us()>}) ->
  Comm(x, w, zs1, zs2):
  match zs:
    case Nil{}:
      K.none.some(Us(), Comm(x, w, zs1, zs2), zs1, e1)
    case Con{+v, +t}:
      comm.hit(U32.is_eq(w, v), U32.is_eq(x, v), x, w, v, t, zs1, zs2, ne, {==}, {==}, e1, e2, t1 => t2 => f1 => f2 => remove.comm(t, x, w, ne, t1, t2, f1, f2))

def rem.got(+x: U32, +w: U32, +rest2: Us(), -zs2: Us(), -zs1: Us(), c: Comm(x, w, zs1, zs2), k: @+z3: Us() -> @r1: {S.U32s.remove(x, zs1) == Some{z3} : Maybe<&2, Us()>} -> P(rest2, z3)) -> P(Con{w, rest2}, zs2):
  (+z3, rs) = c
  (r1, r2) = rs
  (%Equal.sym(Maybe<&2, Us()>, S.U32s.remove(w, zs2), Some{z3}, r2) : B(S.U32s.is_perm.of(_, q => S.U32s.is_perm(rest2, q))); k(z3, r1))

def rem.ff(m: Maybe<&2, Us()>, m1: Maybe<&2, Us()>, +x: U32, +w: U32, +rest: Us(), +zs: Us(), -ys2: Us(), -zs2: Us(), +ne: {U32.is_eq(x, w) == False{} : Bool},
  em: {S.U32s.remove(x, rest) == m : Maybe<&2, Us()>}, em1: {S.U32s.remove(w, zs) == m1 : Maybe<&2, Us()>}, e1: {S.U32s.remove.then(w, m) == Some{ys2} : Maybe<&2, Us()>}, e2: {S.U32s.remove(x, zs) == Some{zs2} : Maybe<&2, Us()>},
  p: B(S.U32s.is_perm.of(m1, q => S.U32s.is_perm(rest, q))),
  k: @+zs1: Us() -> @+rest2: Us() -> @+z3: Us() -> @pq: P(rest, zs1) -> @f1: {S.U32s.remove(x, rest) == Some{rest2} : Maybe<&2, Us()>} -> @f2: {S.U32s.remove(x, zs1) == Some{z3} : Maybe<&2, Us()>} -> P(rest2, z3)) -> P(ys2, zs2):
  match m m1:
    case None{} _:
      K.none.some(Us(), P(ys2, zs2), ys2, e1)
    case Some{_} None{}:
      K.ff(P(ys2, zs2), p)
    case Some{+rest2} Some{+zs1}:
      (%K.some.inj(Us(), Con{w, rest2}, ys2, e1) : P(_, zs2); rem.got(x, w, rest2, zs2, zs1, remove.comm(zs, x, w, ne, zs1, zs2, em1, e2), z3 => r1 => k(zs1, rest2, z3, p, em, r1)))

def rem.hit(c: Bool, +x: U32, +w: U32, +rest: Us(), +zs: Us(), -ys2: Us(), -zs2: Us(), ec: {U32.is_eq(x, w) == c : Bool}, e1: {S.U32s.remove.if(c, w, rest, u => S.U32s.remove(x, rest)) == Some{ys2} : Maybe<&2, Us()>},
  +e2: {S.U32s.remove(x, zs) == Some{zs2} : Maybe<&2, Us()>}, p: B(S.U32s.is_perm.of(S.U32s.remove(w, zs), q => S.U32s.is_perm(rest, q))),
  k: @+zs1: Us() -> @+rest2: Us() -> @+z3: Us() -> @pq: P(rest, zs1) -> @f1: {S.U32s.remove(x, rest) == Some{rest2} : Maybe<&2, Us()>} -> @f2: {S.U32s.remove(x, zs1) == Some{z3} : Maybe<&2, Us()>} -> P(rest2, z3)) -> P(ys2, zs2):
  match c:
    case True{}:
      +p1 = {(%Equal.sym(U32, x, w, eq.of(x, w, ec)) : B(S.U32s.is_perm.of(S.U32s.remove(_, zs), q => S.U32s.is_perm(rest, q))); p) : B(S.U32s.is_perm.of(S.U32s.remove(x, zs), q => S.U32s.is_perm(rest, q)))}
      (%K.some.inj(Us(), rest, ys2, e1) : P(_, zs2); (%e2 : B(S.U32s.is_perm.of(_, q => S.U32s.is_perm(rest, q))); p1))
    case False{}:
      rem.ff(S.U32s.remove(x, rest), S.U32s.remove(w, zs), x, w, rest, zs, ys2, zs2, ec, {==}, {==}, e1, e2, p, k)

# taking x out of two lists that have each number as many times leaves two that do
def perm.remove(ys: Us(), +zs: Us(), +x: U32, -ys2: Us(), -zs2: Us(), p: P(ys, zs), e1: {S.U32s.remove(x, ys) == Some{ys2} : Maybe<&2, Us()>}, +e2: {S.U32s.remove(x, zs) == Some{zs2} : Maybe<&2, Us()>}) -> P(ys2, zs2):
  match ys:
    case Nil{}:
      K.none.some(Us(), P(ys2, zs2), ys2, e1)
    case Con{+w, +rest}:
      rem.hit(U32.is_eq(x, w), x, w, rest, zs, ys2, zs2, {==}, e1, e2, p, zs1 => rest2 => z3 => pq => f1 => f2 => perm.remove(rest, zs1, x, rest2, z3, pq, f1, f2))

def trans.two(m2: Maybe<&2, Us()>, +x: U32, +r: Us(), +b2: Us(), +c: Us(), em2: {S.U32s.remove(x, c) == m2 : Maybe<&2, Us()>}, hm: B(Mi(m2)), k: @+c2: Us() -> @e: {S.U32s.remove(x, c) == Some{c2} : Maybe<&2, Us()>} -> P(r, c2)) ->
  B(S.U32s.is_perm.of(m2, zs => S.U32s.is_perm(r, zs))):
  match m2:
    case None{}:
      K.ff(B(S.U32s.is_perm.of(None{}, zs => S.U32s.is_perm(r, zs))), hm)
    case Some{+c2}:
      k(c2, em2)

def trans.one(m1: Maybe<&2, Us()>, +x: U32, +r: Us(), +b: Us(), +c: Us(), +em1: {S.U32s.remove(x, b) == m1 : Maybe<&2, Us()>}, h: B(S.U32s.is_perm.of(m1, zs => S.U32s.is_perm(r, zs))), +g: P(b, c),
  k: @+b2: Us() -> @+c2: Us() -> @h2: P(r, b2) -> @g2: P(b2, c2) -> P(r, c2)) -> P(Con{x, r}, c):
  match m1:
    case None{}:
      K.ff(P(Con{x, r}, c), h)
    case Some{+b2}:
      trans.two(S.U32s.remove(x, c), x, r, b2, c, {==}, perm.in.l(b, c, x, g, is.some(S.U32s.remove(x, b), b2, em1)), c2 => e => k(b2, c2, h, perm.remove(b, c, x, b2, c2, g, em1, e)))

def perm.trans(a: Us(), +b: Us(), +c: Us(), h: P(a, b), +g: P(b, c)) -> P(a, c):
  match a:
    case Nil{}:
      (%nil.of(b, h) : P(_, c); g)
    case Con{+x, +r}:
      trans.one(S.U32s.remove(x, b), x, r, b, c, {==}, h, g, b2 => c2 => h2 => g2 => perm.trans(r, b2, c2, h2, g2))

# The fast sort
# -------------

def perm.app.nil(a: Us()) -> {app(a, Nil{}) == a : Us()}:
  K.app.nil(U32, a)

# the two parts in the other order
def perm.comm(a: Us(), +b: Us()) -> P(app(a, b), app(b, a)):
  match a:
    case Nil{}:
      (%Equal.sym(Us(), app(b, Nil{}), b, perm.app.nil(b)) : P(b, _); perm.refl(b))
    case Con{+x, +r}:
      perm.trans(Con{x, app(r, b)}, Con{x, app(b, r)}, app(b, Con{x, r}), perm.cons.of(x, app(r, b), app(b, r), perm.comm(r, b)), perm.sym(Con{x, app(b, r)}, app(b, Con{x, r}), perm.mid(b, x, r)))

def merge.hit.perm(c: Bool, +x: U32, +a: Us(), +y: U32, +b: Us(), +p: Nat, ih1: P(app(a, Con{y, b}), S.Sort.merge.go(p, a, Con{y, b})), ih2: P(app(Con{x, a}, b), S.Sort.merge.go(p, Con{x, a}, b))) ->
  P(Con{x, app(a, Con{y, b})}, S.Sort.merge.if(c, x, y, u => S.Sort.merge.go(p, a, Con{y, b}), u => S.Sort.merge.go(p, Con{x, a}, b))):
  match c:
    case True{}:
      perm.cons.of(x, app(a, Con{y, b}), S.Sort.merge.go(p, a, Con{y, b}), ih1)
    case False{}:
      perm.trans(Con{x, app(a, Con{y, b})}, Con{y, app(Con{x, a}, b)}, Con{y, S.Sort.merge.go(p, Con{x, a}, b)},
        perm.mid(Con{x, a}, y, b), perm.cons.of(y, app(Con{x, a}, b), S.Sort.merge.go(p, Con{x, a}, b), ih2))

def mgo.perm(n: Nat, xs: Us(), ys: Us()) -> P(app(xs, ys), S.Sort.merge.go(n, xs, ys)):
  match n xs ys:
    case _ Nil{} ys:
      perm.refl(ys)
    case _ Con{+x, +a} Nil{}:
      (%Equal.sym(Us(), app(Con{x, a}, Nil{}), Con{x, a}, perm.app.nil(Con{x, a})) : P(_, Con{x, a}); perm.refl(Con{x, a}))
    case 0n Con{+x, +a} Con{+y, +b}:
      perm.refl(app(Con{x, a}, Con{y, b}))
    case 1n++p Con{+x, +a} Con{+y, +b}:
      merge.hit.perm(U32.is_le(x, y), x, a, y, b, p, mgo.perm(p, a, Con{y, b}), mgo.perm(p, Con{x, a}, b))

# z is at most the first number of l
def Low(+z: U32, l: Us()) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{h, _}:
      U32.is_le(z, h)

def Sorted(l: Us()) -> Data:
  B(S.U32s.is_sorted(l))

def sorted.cons(+z: U32, l: Us(), lo: B(Low(z, l)), s: Sorted(l)) -> Sorted(Con{z, l}):
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      K.and.i(U32.is_le(z, h), S.U32s.is_sorted(Con{h, t}), lo, s)

def sorted.low(+x: U32, a: Us(), s: Sorted(Con{x, a})) -> B(Low(x, a)):
  match a:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      K.and.l(U32.is_le(x, h), S.U32s.is_sorted(Con{h, t}), s)

def total.cmp(c: Cmp, h: {Cmp.is_le(c) == False{} : Bool}) -> B(Cmp.is_le(Ord.flip(c))):
  match c:
    case LT{}:
      K.ft(B(Cmp.is_le(Ord.flip(LT{}))), h)
    case EQ{}:
      K.ft(B(Cmp.is_le(Ord.flip(EQ{}))), h)
    case GT{}:
      {==}

# when x is not at most y, y is at most x
def le.total(+x: U32, +y: U32, h: {U32.is_le(x, y) == False{} : Bool}) -> B(U32.is_le(y, x)):
  (%Equal.sym(Cmp, U32.cmp(y, x), Ord.flip(U32.cmp(x, y)), Ord.u32.flip(x, y)) : B(Cmp.is_le(_)); total.cmp(U32.cmp(x, y), h))

def low.hit(c: Bool, +x: U32, +a: Us(), +y: U32, +b: Us(), +p: Nat, +z: U32, lx: B(U32.is_le(z, x)), ly: B(U32.is_le(z, y))) ->
  B(Low(z, S.Sort.merge.if(c, x, y, u => S.Sort.merge.go(p, a, Con{y, b}), u => S.Sort.merge.go(p, Con{x, a}, b)))):
  match c:
    case True{}:
      lx
    case False{}:
      ly

# the first number of a merge is the first of one of the lists
def mgo.low(n: Nat, xs: Us(), ys: Us(), +z: U32, lx: B(Low(z, xs)), ly: B(Low(z, ys))) -> B(Low(z, S.Sort.merge.go(n, xs, ys))):
  match n xs ys:
    case _ Nil{} ys:
      ly
    case _ Con{+x, +a} Nil{}:
      lx
    case 0n Con{+x, +a} Con{+y, +b}:
      lx
    case 1n++p Con{+x, +a} Con{+y, +b}:
      low.hit(U32.is_le(x, y), x, a, y, b, p, z, lx, ly)

def Fits(xs: Us(), ys: Us(), n: Nat) -> Data:
  B(Nat.is_le(Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)), n))

def sorted.hit(c: Bool, +x: U32, +a: Us(), +y: U32, +b: Us(), +p: Nat, ec: {U32.is_le(x, y) == c : Bool}, +sa: Sorted(Con{x, a}), +sy: Sorted(Con{y, b}),
  s1: Sorted(S.Sort.merge.go(p, a, Con{y, b})), s2: Sorted(S.Sort.merge.go(p, Con{x, a}, b))) ->
  Sorted(S.Sort.merge.if(c, x, y, u => S.Sort.merge.go(p, a, Con{y, b}), u => S.Sort.merge.go(p, Con{x, a}, b))):
  match c:
    case True{}:
      sorted.cons(x, S.Sort.merge.go(p, a, Con{y, b}), mgo.low(p, a, Con{y, b}, x, sorted.low(x, a, sa), ec), s1)
    case False{}:
      sorted.cons(y, S.Sort.merge.go(p, Con{x, a}, b), mgo.low(p, Con{x, a}, b, y, le.total(x, y, ec), sorted.low(y, b, sy)), s2)

def fits.r(+la: Nat, +lb: Nat, +p: Nat, f: B(Nat.is_le(Nat.add(1n+la, 1n+lb), 1n+p))) -> B(Nat.is_le(Nat.add(1n+la, lb), p)):
  (%K.add.succ(la, lb) : B(Nat.is_le(_, p)); f)

# a merge of sorted lists, with fuel enough, is sorted
def mgo.sorted(n: Nat, xs: Us(), ys: Us(), +sx: Sorted(xs), +sy: Sorted(ys), +f: Fits(xs, ys, n)) -> Sorted(S.Sort.merge.go(n, xs, ys)):
  match n xs ys:
    case _ Nil{} ys:
      sy
    case _ Con{+x, +a} Nil{}:
      sx
    case 0n Con{+x, +a} Con{+y, +b}:
      K.ff(Sorted(S.Sort.merge.go(0n, Con{x, a}, Con{y, b})), f)
    case 1n++p Con{+x, +a} Con{+y, +b}:
      sorted.hit(U32.is_le(x, y), x, a, y, b, p, {==}, sx, sy,
        mgo.sorted(p, a, Con{y, b}, sorted.tail(x, a, sx), sy, f),
        mgo.sorted(p, Con{x, a}, b, sx, sorted.tail(y, b, sy), fits.r(List.length(&2, U32, a), List.length(&2, U32, b), p, f)))

def len.hit(c: Bool, +x: U32, +a: Us(), +y: U32, +b: Us(), +p: Nat, l1: {len(S.Sort.merge.go(p, a, Con{y, b})) == Nat.add(len(a), 1n+len(b)) : Nat},
  l2: {len(S.Sort.merge.go(p, Con{x, a}, b)) == Nat.add(1n+len(a), len(b)) : Nat}) ->
  {len(S.Sort.merge.if(c, x, y, u => S.Sort.merge.go(p, a, Con{y, b}), u => S.Sort.merge.go(p, Con{x, a}, b))) == Nat.add(1n+len(a), 1n+len(b)) : Nat}:
  match c:
    case True{}:
      Equal.cong(Nat, Nat, k => 1n+k, len(S.Sort.merge.go(p, a, Con{y, b})), Nat.add(len(a), 1n+len(b)), l1)
    case False{}:
      %Equal.sym(Nat, Nat.add(len(a), 1n+len(b)), 1n+Nat.add(len(a), len(b)), K.add.succ(len(a), len(b))) : {1n+len(S.Sort.merge.go(p, Con{x, a}, b)) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, len(S.Sort.merge.go(p, Con{x, a}, b)), Nat.add(1n+len(a), len(b)), l2)

# a merge has as many numbers as both lists
def mgo.len(n: Nat, xs: Us(), ys: Us()) -> {len(S.Sort.merge.go(n, xs, ys)) == Nat.add(len(xs), len(ys)) : Nat}:
  match n xs ys:
    case _ Nil{} ys:
      {==}
    case _ Con{+x, +a} Nil{}:
      Equal.cong(Nat, Nat, k => 1n+k, len(a), Nat.add(len(a), 0n), Equal.sym(Nat, Nat.add(len(a), 0n), len(a), K.add.zero(len(a))))
    case 0n Con{+x, +a} Con{+y, +b}:
      K.len.app(U32, Con{x, a}, Con{y, b})
    case 1n++p Con{+x, +a} Con{+y, +b}:
      len.hit(U32.is_le(x, y), x, a, y, b, p, mgo.len(p, a, Con{y, b}), mgo.len(p, Con{x, a}, b))

def Size(+n: Nat, xs: Us()) -> Data:
  B(Nat.is_eq(n, len(xs)))

def fits.of(+m: Nat, +n: Nat, +xs: Us(), +ys: Us(), em: Size(m, xs), en: Size(n, ys)) -> Fits(xs, ys, Nat.add(m, n)):
  +e1 = K.eq.nat(m, len(xs), em)
  +e2 = K.eq.nat(n, len(ys), en)
  (%Equal.sym(Nat, n, len(ys), e2) : B(Nat.is_le(Nat.add(len(xs), len(ys)), Nat.add(m, _))); (%Equal.sym(Nat, m, len(xs), e1) : B(Nat.is_le(Nat.add(len(xs), len(ys)), Nat.add(_, len(ys)))); K.le.refl(Nat.add(len(xs), len(ys)))))

def size.of(+m: Nat, +n: Nat, +xs: Us(), +ys: Us(), em: Size(m, xs), en: Size(n, ys)) -> Size(Nat.add(m, n), S.Sort.merge.go(Nat.add(m, n), xs, ys)):
  +e1 = K.eq.nat(m, len(xs), em)
  +e2 = K.eq.nat(n, len(ys), en)
  +r = {(%e2 : B(Nat.is_eq(Nat.add(m, n), Nat.add(len(xs), _))); (%e1 : B(Nat.is_eq(Nat.add(m, n), Nat.add(_, n))); K.eq.refl(Nat.add(m, n)))) : B(Nat.is_eq(Nat.add(m, n), Nat.add(len(xs), len(ys))))}
  (%Equal.sym(Nat, len(S.Sort.merge.go(Nat.add(m, n), xs, ys)), Nat.add(len(xs), len(ys)), mgo.len(Nat.add(m, n), xs, ys)) : B(Nat.is_eq(Nat.add(m, n), _)); r)

# the lists of a stack, one after the other
def cat(ls: List<&2, S.Sort.Sized()>) -> Us():
  match ls:
    case Nil{}:
      Nil{}
    case Con{(_, b), r}:
      app(b, cat(r))

# each list of the stack is sorted, and has its size beside it
def all.ok(ls: List<&2, S.Sort.Sized()>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{(+m, +b), r}:
      (S.U32s.is_sorted(b) && Nat.is_eq(m, len(b))) && all.ok(r)

def Pushed(st: List<&2, S.Sort.Sized()>, +n: Nat, +a: Us()) -> Data:
  K.P2(B(all.ok(S.Sort.push(st, n, a))), P(app(a, cat(st)), cat(S.Sort.push(st, n, a))))

def push.hit(c: Bool, +n: Nat, +a: Us(), +m: Nat, +b: Us(), +rest: List<&2, S.Sort.Sized()>, +sa: Sorted(a), +ea: Size(n, a), +ss: B(all.ok(Con{(m, b), rest})),
  k: @+s: Nat -> @+d: Us() -> @sd: Sorted(d) -> @ed: Size(s, d) -> Pushed(rest, s, d)) ->
  K.P2(B(all.ok(S.Sort.push.if(c, n, a, m, b, rest, s => d => S.Sort.push(rest, s, d)))), P(app(a, cat(Con{(m, b), rest})), cat(S.Sort.push.if(c, n, a, m, b, rest, s => d => S.Sort.push(rest, s, d))))):
  match c:
    case True{}:
      +hb = K.and.l(Bool.and(S.U32s.is_sorted(b), Nat.is_eq(m, len(b))), all.ok(rest), ss)
      +sb = K.and.l(S.U32s.is_sorted(b), Nat.is_eq(m, len(b)), hb)
      +eb = K.and.r(S.U32s.is_sorted(b), Nat.is_eq(m, len(b)), hb)
      +s = Nat.add(m, n)
      +d = S.Sort.merge.go(s, b, a)
      +rs = k(s, d, mgo.sorted(s, b, a, sb, sa, fits.of(m, n, b, a, eb, ea)), size.of(m, n, b, a, eb, ea))
      +R = cat(rest)
      +p1 = {(%K.app.assoc(U32, a, b, R) : P(_, app(d, R)); perm.app(app(a, b), d, R, R, perm.trans(app(a, b), app(b, a), d, perm.comm(a, b), mgo.perm(s, b, a)), perm.refl(R))) : P(app(a, app(b, R)), app(d, R))}
      (K.p2.fst(B(all.ok(S.Sort.push(rest, s, d))), P(app(d, R), cat(S.Sort.push(rest, s, d))), rs),
        perm.trans(app(a, app(b, R)), app(d, R), cat(S.Sort.push(rest, s, d)), p1, K.p2.snd(B(all.ok(S.Sort.push(rest, s, d))), P(app(d, R), cat(S.Sort.push(rest, s, d))), rs)))
    case False{}:
      (K.and.i(Bool.and(S.U32s.is_sorted(a), Nat.is_eq(n, len(a))), all.ok(Con{(m, b), rest}), K.and.i(S.U32s.is_sorted(a), Nat.is_eq(n, len(a)), sa, ea), ss), perm.refl(app(a, cat(Con{(m, b), rest}))))

# a sorted list of its size on the stack: the lists stay sorted and sized, and have the same numbers
def push.ok(st: List<&2, S.Sort.Sized()>, +n: Nat, +a: Us(), +sa: Sorted(a), +ea: Size(n, a), +ss: B(all.ok(st))) -> Pushed(st, n, a):
  match st:
    case Nil{}:
      (K.and.i(Bool.and(S.U32s.is_sorted(a), Nat.is_eq(n, len(a))), True{}, K.and.i(S.U32s.is_sorted(a), Nat.is_eq(n, len(a)), sa, ea), {==}), perm.refl(app(a, Nil{})))
    case Con{(+m, +b), +rest}:
      push.hit(Nat.is_le(m, n), n, a, m, b, rest, sa, ea, ss, s => d => sd => ed => push.ok(rest, s, d, sd, ed, K.and.r(Bool.and(S.U32s.is_sorted(b), Nat.is_eq(m, len(b))), all.ok(rest), ss)))

# what is known of the run r after the numbers xs
def Inv(xs: Us(), r: S.Sort.Run()) -> Data:
  match r:
    case ((n, cur), st):
      K.P2(Sorted(cur), K.P2(Size(n, cur), K.P2(B(all.ok(st)), P(xs, app(cur, cat(st))))))

def step.hit(cb: Bool, +x: U32, +r: Us(), +n: Nat, +c: U32, +t: Us(), +st: List<&2, S.Sort.Sized()>, ec: {U32.is_le(x, c) == cb : Bool}, sc: Sorted(Con{c, t}), en: Size(n, Con{c, t}),
  ss: B(all.ok(st)), p: P(r, app(Con{c, t}, cat(st)))) -> Inv(Con{x, r}, S.Sort.step.if(cb, x, n, Con{c, t}, st)):
  match cb:
    case True{}:
      (K.and.i(U32.is_le(x, c), S.U32s.is_sorted(Con{c, t}), ec, sc), (en, (ss, perm.cons.of(x, r, app(Con{c, t}, cat(st)), p))))
    case False{}:
      +ok = push.ok(st, n, Con{c, t}, sc, en, ss)
      +q = S.Sort.push(st, n, Con{c, t})
      ({==}, ({==}, (K.p2.fst(B(all.ok(q)), P(app(Con{c, t}, cat(st)), cat(q)), ok),
        perm.cons.of(x, r, cat(q), perm.trans(r, app(Con{c, t}, cat(st)), cat(q), p, K.p2.snd(B(all.ok(q)), P(app(Con{c, t}, cat(st)), cat(q)), ok))))))

def step.inv(+x: U32, +r: Us(), run: S.Sort.Run(), inv: Inv(r, run)) -> Inv(Con{x, r}, S.Sort.step(x, run)):
  match run:
    case ((_, Nil{}), st):
      (_, rest) = inv
      (_, rest) = rest
      (ss, p) = rest
      ({==}, ({==}, (ss, perm.cons.of(x, r, cat(st), p))))
    case ((+n, Con{+c, +t}), +st):
      (sc, rest) = inv
      (en, rest) = rest
      (ss, p) = rest
      step.hit(U32.is_le(x, c), x, r, n, c, t, st, {==}, sc, en, ss, p)

# what the scan of xs gives
def scan.inv(xs: Us()) -> Inv(xs, S.Sort.scan(xs)):
  match xs:
    case Nil{}:
      ({==}, ({==}, ({==}, {==})))
    case Con{+x, +r}:
      step.inv(x, r, S.Sort.scan(r), scan.inv(r))

# what is known of the merge r of the lists ls
def Merged(ls: List<&2, S.Sort.Sized()>, r: S.Sort.Sized()) -> Data:
  match r:
    case (n, b):
      K.P2(Sorted(b), K.P2(Size(n, b), P(cat(ls), b)))

def with.ok(+m: Nat, +a: Us(), +rest: List<&2, S.Sort.Sized()>, r: S.Sort.Sized(), ih: Merged(rest, r), +sa: Sorted(a), +ea: Size(m, a)) -> Merged(Con{(m, a), rest}, S.Sort.merge.with(m, a, r)):
  match r:
    case (+n, +b):
      (sb, more) = ih
      (+eb, pb) = more
      +s = Nat.add(m, n)
      (mgo.sorted(s, a, b, sa, sb, fits.of(m, n, a, b, ea, eb)), (size.of(m, n, a, b, ea, eb),
        perm.trans(app(a, cat(rest)), app(a, b), S.Sort.merge.go(s, a, b), perm.app(a, a, cat(rest), b, perm.refl(a), pb), mgo.perm(s, a, b))))

def merge.all.ok(ls: List<&2, S.Sort.Sized()>, +ss: B(all.ok(ls))) -> Merged(ls, S.Sort.merge.all(ls)):
  match ls:
    case Nil{}:
      ({==}, ({==}, {==}))
    case Con{(+m, +a), +rest}:
      +h = K.and.l(Bool.and(S.U32s.is_sorted(a), Nat.is_eq(m, len(a))), all.ok(rest), ss)
      with.ok(m, a, rest, S.Sort.merge.all(rest), merge.all.ok(rest, K.and.r(Bool.and(S.U32s.is_sorted(a), Nat.is_eq(m, len(a))), all.ok(rest), ss)),
        K.and.l(S.U32s.is_sorted(a), Nat.is_eq(m, len(a)), h), K.and.r(S.U32s.is_sorted(a), Nat.is_eq(m, len(a)), h))

def spec.of(+xs: Us(), +ls: List<&2, S.Sort.Sized()>, r: S.Sort.Sized(), ok: Merged(ls, r), p: P(xs, cat(ls))) -> S.Sort.Spec(xs, S.Sort.list(r)):
  match r:
    case (_, +b):
      (sb, more) = ok
      (_, pb) = more
      (sb, perm.trans(xs, cat(ls), b, p, pb))

def meets.run(+xs: Us(), run: S.Sort.Run(), inv: Inv(xs, run)) -> S.Sort.Spec(xs, S.Sort.merge.run(run)):
  match run:
    case ((+n, +cur), +st):
      (sc, rest) = inv
      (en, rest) = rest
      (ss, p) = rest
      +ls = {Con{(n, cur), st} : List<&2, S.Sort.Sized()>}
      spec.of(xs, ls, S.Sort.merge.all(ls), merge.all.ok(ls, K.and.i(Bool.and(S.U32s.is_sorted(cur), Nat.is_eq(n, len(cur))), all.ok(st), K.and.i(S.U32s.is_sorted(cur), Nat.is_eq(n, len(cur)), sc, en), ss)), p)

def S.sort_fast_meets(xs):
  meets.run(xs, S.Sort.scan(xs), scan.inv(xs))

# Set
# ---

def Has(+z: U32, l: Us()) -> Data:
  B(S.U32s.has(z, l))

def lt.cmp(c: Cmp, h: B(Cmp.is_lt(c))) -> {c == LT{} : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.ff({EQ{} == LT{} : Cmp}, h)
    case GT{}:
      K.ff({GT{} == LT{} : Cmp}, h)

def lt.trans(+x: U32, +y: U32, +z: U32, h: B(U32.is_lt(x, y)), g: B(U32.is_lt(y, z))) -> B(U32.is_lt(x, z)):
  (%Equal.sym(Cmp, U32.cmp(x, z), LT{}, Ord.u32.trans(x, y, z, lt.cmp(U32.cmp(x, y), h), lt.cmp(U32.cmp(y, z), g))) : B(Cmp.is_lt(_)); {==})

def lt.irr(-G: Type, +x: U32, h: B(U32.is_lt(x, x))) -> G:
  K.ff(G, (%Ord.u32.refl(x) : B(Cmp.is_lt(_)); h))

def or.r(a: Bool, -b: Bool, ea: {a == False{} : Bool}, h: B(Bool.or(a, b))) -> B(b):
  match a:
    case True{}:
      K.ft(B(b), ea)
    case False{}:
      h

def strict.tail(+x: U32, r: Us(), h: B(S.U32s.is_strict(Con{x, r}))) -> B(S.U32s.is_strict(r)):
  match r:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      K.and.r(U32.is_lt(x, y), S.U32s.is_strict(Con{y, t}), h)

def gt.hit(c: Bool, +x: U32, +y: U32, t: Us(), +z: U32, ec: {U32.is_eq(z, y) == c : Bool}, +lxy: B(U32.is_lt(x, y)), m: B(Bool.or(c, S.U32s.has(z, t))), k: Has(z, t) -> B(U32.is_lt(y, z))) -> B(U32.is_lt(x, z)):
  match c:
    case True{}:
      (%Equal.sym(U32, z, y, eq.of(z, y, ec)) : B(U32.is_lt(x, _)); lxy)
    case False{}:
      lt.trans(x, y, z, lxy, k(m))

# each later number of a strict list is above its first one
def strict.gt(r: Us(), +x: U32, +z: U32, +s: B(S.U32s.is_strict(Con{x, r})), m: Has(z, r)) -> B(U32.is_lt(x, z)):
  match r:
    case Nil{}:
      K.ff(B(U32.is_lt(x, z)), m)
    case Con{+y, +t}:
      gt.hit(U32.is_eq(z, y), x, y, t, z, {==}, K.and.l(U32.is_lt(x, y), S.U32s.is_strict(Con{y, t}), s), m, n => strict.gt(t, y, z, strict.tail(x, Con{y, t}, s), n))

def has.hit(c: Bool, +y: U32, t: Us(), +m: Us(), +z: U32, ec: {U32.is_eq(z, y) == c : Bool}, hy: Has(y, m), i: B(Bool.or(c, S.U32s.has(z, t))), k: Has(z, t) -> Has(z, m)) -> Has(z, m):
  match c:
    case True{}:
      (%Equal.sym(U32, z, y, eq.of(z, y, ec)) : Has(_, m); hy)
    case False{}:
      k(i)

# a number of l is in m, when each number of l is
def within.has(l: Us(), +m: Us(), +z: U32, +w: B(S.U32s.within(l, m)), i: Has(z, l)) -> Has(z, m):
  match l:
    case Nil{}:
      K.ff(Has(z, m), i)
    case Con{+y, +t}:
      has.hit(U32.is_eq(z, y), y, t, m, z, {==}, K.and.l(S.U32s.has(y, m), S.U32s.within(t, m), w), i, j => within.has(t, m, z, K.and.r(S.U32s.has(y, m), S.U32s.within(t, m), w), j))

def within.trans(l1: Us(), +l2: Us(), +l3: Us(), w12: B(S.U32s.within(l1, l2)), +w23: B(S.U32s.within(l2, l3))) -> B(S.U32s.within(l1, l3)):
  match l1:
    case Nil{}:
      {==}
    case Con{+z, +r}:
      +w12 = w12
      K.and.i(S.U32s.has(z, l3), S.U32s.within(r, l3), within.has(l2, l3, z, w23, K.and.l(S.U32s.has(z, l2), S.U32s.within(r, l2), w12)),
        within.trans(r, l2, l3, K.and.r(S.U32s.has(z, l2), S.U32s.within(r, l2), w12), w23))

def lt.ne(+x: U32, +z: U32, h: B(U32.is_lt(x, z))) -> {U32.is_eq(z, x) == False{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(z, x), Ord.flip(U32.cmp(x, z)), Ord.u32.flip(x, z)) : {Cmp.is_eq(_) == False{} : Bool}
  %Equal.sym(Cmp, U32.cmp(x, z), LT{}, lt.cmp(U32.cmp(x, z), h)) : {Cmp.is_eq(Ord.flip(_)) == False{} : Bool}
  {==}

def strict.skip(+x: U32, +z: U32, t: Us(), +lxz: B(U32.is_lt(x, z)), s: B(S.U32s.is_strict(Con{z, t}))) -> B(S.U32s.is_strict(Con{x, t})):
  match t:
    case Nil{}:
      {==}
    case Con{+w, +u}:
      +s = s
      K.and.i(U32.is_lt(x, w), S.U32s.is_strict(Con{w, u}), lt.trans(x, z, w, lxz, K.and.l(U32.is_lt(z, w), S.U32s.is_strict(Con{w, u}), s)), K.and.r(U32.is_lt(z, w), S.U32s.is_strict(Con{w, u}), s))

# what is above x and in x, then rb, is in rb
def within.drop(ra: Us(), +x: U32, +rb: Us(), +s: B(S.U32s.is_strict(Con{x, ra})), w: B(S.U32s.within(ra, Con{x, rb}))) -> B(S.U32s.within(ra, rb)):
  match ra:
    case Nil{}:
      {==}
    case Con{+z, +t}:
      +w = w
      +lxz = K.and.l(U32.is_lt(x, z), S.U32s.is_strict(Con{z, t}), s)
      K.and.i(S.U32s.has(z, rb), S.U32s.within(t, rb), or.r(U32.is_eq(z, x), S.U32s.has(z, rb), lt.ne(x, z, lxz), K.and.l(S.U32s.has(z, Con{x, rb}), S.U32s.within(t, Con{x, rb}), w)),
        within.drop(t, x, rb, strict.skip(x, z, t, lxz, K.and.r(U32.is_lt(x, z), S.U32s.is_strict(Con{z, t}), s)), K.and.r(S.U32s.has(z, Con{x, rb}), S.U32s.within(t, Con{x, rb}), w)))

def head.two(c2: Bool, +x: U32, +y: U32, +ra: Us(), ec2: {U32.is_eq(y, x) == c2 : Bool}, +sa: B(S.U32s.is_strict(Con{x, ra})), hy: B(Bool.or(c2, S.U32s.has(y, ra))), lyx: B(U32.is_lt(y, x))) -> {x == y : U32}:
  match c2:
    case True{}:
      Equal.sym(U32, y, x, eq.of(y, x, ec2))
    case False{}:
      lt.irr({x == y : U32}, x, lt.trans(x, y, x, strict.gt(ra, x, y, sa, hy), lyx))

def head.one(c1: Bool, +x: U32, +y: U32, +ra: Us(), +rb: Us(), ec1: {U32.is_eq(x, y) == c1 : Bool}, +sa: B(S.U32s.is_strict(Con{x, ra})), +sb: B(S.U32s.is_strict(Con{y, rb})),
  hx: B(Bool.or(c1, S.U32s.has(x, rb))), hy: B(S.U32s.has(y, Con{x, ra}))) -> {x == y : U32}:
  match c1:
    case True{}:
      eq.of(x, y, ec1)
    case False{}:
      head.two(U32.is_eq(y, x), x, y, ra, {==}, sa, hy, strict.gt(rb, y, x, sb, hx))

def set.go(a: Us(), b: Us(), +wab: B(S.U32s.within(a, b)), +wba: B(S.U32s.within(b, a)), +sa: B(S.U32s.is_strict(a)), +sb: B(S.U32s.is_strict(b))) -> {a == b : Us()}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +rb}:
      K.ff({Nil{} == Con{y, rb} : Us()}, K.and.l(S.U32s.has(y, Nil{}), S.U32s.within(rb, Nil{}), wba))
    case Con{+x, +ra} Nil{}:
      K.ff({Con{x, ra} == Nil{} : Us()}, K.and.l(S.U32s.has(x, Nil{}), S.U32s.within(ra, Nil{}), wab))
    case Con{+x, +ra} Con{+y, +rb}:
      +exy = head.one(U32.is_eq(x, y), x, y, ra, rb, {==}, sa, sb, K.and.l(S.U32s.has(x, Con{y, rb}), S.U32s.within(ra, Con{y, rb}), wab), K.and.l(S.U32s.has(y, Con{x, ra}), S.U32s.within(rb, Con{x, ra}), wba))
      +w1 = {(%Equal.sym(U32, x, y, exy) : B(S.U32s.within(ra, Con{_, rb})); K.and.r(S.U32s.has(x, Con{y, rb}), S.U32s.within(ra, Con{y, rb}), wab)) : B(S.U32s.within(ra, Con{x, rb}))}
      +w2 = {(%exy : B(S.U32s.within(rb, Con{_, ra})); K.and.r(S.U32s.has(y, Con{x, ra}), S.U32s.within(rb, Con{x, ra}), wba)) : B(S.U32s.within(rb, Con{y, ra}))}
      +er = {set.go(ra, rb, within.drop(ra, x, rb, sa, w1), within.drop(rb, y, ra, sb, w2), strict.tail(x, ra, sa), strict.tail(y, rb, sb)) : {ra == rb : Us()}}
      %Equal.sym(U32, x, y, exy) : {Con{_, ra} == Con{y, rb} : Us()}
      %Equal.sym(Us(), ra, rb, er) : {Con{y, _} == Con{y, rb} : Us()}
      {==}

def S.set_unique(xs, a, b, ha, hb):
  (sa, wa) = ha
  (sb, wb) = hb
  +wa = wa
  +wb = wb
  set.go(a, b,
    within.trans(a, xs, b, K.and.r(S.U32s.within(xs, a), S.U32s.within(a, xs), wa), K.and.l(S.U32s.within(xs, b), S.U32s.within(b, xs), wb)),
    within.trans(b, xs, a, K.and.r(S.U32s.within(xs, b), S.U32s.within(b, xs), wb), K.and.l(S.U32s.within(xs, a), S.U32s.within(a, xs), wa)), sa, sb)

# The fast set
# ------------

def hin.hit(c: Bool, +y: U32, +t: Us(), +z: U32, ih: {S.U32s.has(z, t) == Mi(S.U32s.remove(z, t)) : Bool}) ->
  {Bool.or(c, S.U32s.has(z, t)) == Mi(S.U32s.remove.if(c, y, t, u => S.U32s.remove(z, t))) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, Mi(S.U32s.remove.then(y, S.U32s.remove(z, t))), Mi(S.U32s.remove(z, t)), then.is(y, S.U32s.remove(z, t))) : {S.U32s.has(z, t) == _ : Bool}
      ih

# being in a list, said two ways
def has.in(+z: U32, l: Us()) -> {S.U32s.has(z, l) == Mi(S.U32s.remove(z, l)) : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      hin.hit(U32.is_eq(z, y), y, t, z, has.in(z, t))

def or.true(a: Bool, -b: Bool, h: B(b)) -> B(Bool.or(a, b)):
  (%Equal.sym(Bool, b, True{}, h) : B(Bool.or(a, _)); K.or.t(a))

def has.head(+x: U32, t: Us()) -> Has(x, Con{x, t}):
  (%Equal.sym(Bool, U32.is_eq(x, x), True{}, eq.refl(x)) : B(Bool.or(_, S.U32s.has(x, t))); {==})

def within.cons(l: Us(), +y: U32, +m: Us(), w: B(S.U32s.within(l, m))) -> B(S.U32s.within(l, Con{y, m})):
  match l:
    case Nil{}:
      {==}
    case Con{+z, +r}:
      +w = w
      K.and.i(S.U32s.has(z, Con{y, m}), S.U32s.within(r, Con{y, m}), or.true(U32.is_eq(z, y), S.U32s.has(z, m), K.and.l(S.U32s.has(z, m), S.U32s.within(r, m), w)),
        within.cons(r, y, m, K.and.r(S.U32s.has(z, m), S.U32s.within(r, m), w)))

def within.refl(l: Us()) -> B(S.U32s.within(l, l)):
  match l:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      K.and.i(S.U32s.has(x, Con{x, r}), S.U32s.within(r, Con{x, r}), has.head(x, r), within.cons(r, x, r, within.refl(r)))

# what is in a list is in a permutation of it
def perm.within(l: Us(), +xs: Us(), +F: Us(), +w: B(S.U32s.within(l, xs)), +p: P(xs, F)) -> B(S.U32s.within(l, F)):
  match l:
    case Nil{}:
      {==}
    case Con{+z, +r}:
      +i = {(%has.in(z, xs) : B(_); K.and.l(S.U32s.has(z, xs), S.U32s.within(r, xs), w)) : In(z, xs)}
      K.and.i(S.U32s.has(z, F), S.U32s.within(r, F), (%Equal.sym(Bool, S.U32s.has(z, F), Mi(S.U32s.remove(z, F)), has.in(z, F)) : B(_); perm.in.l(xs, F, z, p, i)),
        perm.within(r, xs, F, K.and.r(S.U32s.has(z, xs), S.U32s.within(r, xs), w), p))

def lt.of.cmp(c: Cmp, h: B(Cmp.is_le(c)), ne: {Cmp.is_eq(c) == False{} : Bool}) -> B(Cmp.is_lt(c)):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.ft(B(Cmp.is_lt(EQ{})), ne)
    case GT{}:
      K.ff(B(Cmp.is_lt(GT{})), h)

def lt.of.le(+x: U32, +y: U32, h: B(U32.is_le(x, y)), ne: {U32.is_eq(x, y) == False{} : Bool}) -> B(U32.is_lt(x, y)):
  lt.of.cmp(U32.cmp(x, y), h, ne)

# z is below the first number of l
def SLow(+z: U32, l: Us()) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{h, _}:
      U32.is_lt(z, h)

def strict.cons(+z: U32, l: Us(), lo: B(SLow(z, l)), s: B(S.U32s.is_strict(l))) -> B(S.U32s.is_strict(Con{z, l})):
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      K.and.i(U32.is_lt(z, h), S.U32s.is_strict(Con{h, t}), lo, s)

def sup.hit(c: Bool, +x: U32, +y: U32, +r: Us(), ec: {U32.is_eq(x, y) == c : Bool}, +ih: B(S.U32s.within(Con{y, r}, S.Set.dedup(Con{y, r})))) ->
  B(S.U32s.within(Con{x, Con{y, r}}, S.Set.dedup.if(c, x, u => S.Set.dedup(Con{y, r})))):
  match c:
    case True{}:
      +D = S.Set.dedup(Con{y, r})
      K.and.i(S.U32s.has(x, D), S.U32s.within(Con{y, r}, D), (%Equal.sym(U32, x, y, eq.of(x, y, ec)) : Has(_, D); K.and.l(S.U32s.has(y, D), S.U32s.within(r, D), ih)), ih)
    case False{}:
      +D = S.Set.dedup(Con{y, r})
      K.and.i(S.U32s.has(x, Con{x, D}), S.U32s.within(Con{y, r}, Con{x, D}), has.head(x, D), within.cons(Con{y, r}, x, D, ih))

# each number of s is in its dedup
def dedup.super(s: Us()) -> B(S.U32s.within(s, S.Set.dedup(s))):
  match s:
    case Nil{}:
      {==}
    case Con{+x, Nil{}}:
      within.refl([x])
    case Con{+x, Con{+y, +r}}:
      sup.hit(U32.is_eq(x, y), x, y, r, {==}, dedup.super(Con{y, r}))

def sub.hit(c: Bool, +x: U32, +y: U32, +r: Us(), ih: B(S.U32s.within(S.Set.dedup(Con{y, r}), Con{y, r}))) ->
  B(S.U32s.within(S.Set.dedup.if(c, x, u => S.Set.dedup(Con{y, r})), Con{x, Con{y, r}})):
  match c:
    case True{}:
      within.cons(S.Set.dedup(Con{y, r}), x, Con{y, r}, ih)
    case False{}:
      K.and.i(S.U32s.has(x, Con{x, Con{y, r}}), S.U32s.within(S.Set.dedup(Con{y, r}), Con{x, Con{y, r}}), has.head(x, Con{y, r}), within.cons(S.Set.dedup(Con{y, r}), x, Con{y, r}, ih))

# each number of the dedup of s is in s
def dedup.sub(s: Us()) -> B(S.U32s.within(S.Set.dedup(s), s)):
  match s:
    case Nil{}:
      {==}
    case Con{+x, Nil{}}:
      within.refl([x])
    case Con{+x, Con{+y, +r}}:
      sub.hit(U32.is_eq(x, y), x, y, r, dedup.sub(Con{y, r}))

def low.d.hit(c: Bool, +y: U32, +w: U32, +r2: Us(), +x: U32, ec: {U32.is_eq(y, w) == c : Bool}, h: B(U32.is_lt(x, y)), k: B(U32.is_lt(x, w)) -> B(SLow(x, S.Set.dedup(Con{w, r2})))) ->
  B(SLow(x, S.Set.dedup.if(c, y, u => S.Set.dedup(Con{w, r2})))):
  match c:
    case True{}:
      k((%eq.of(y, w, ec) : B(U32.is_lt(x, _)); h))
    case False{}:
      h

# the dedup of a list begins with its first number
def dedup.low(r: Us(), +y: U32, +x: U32, h: B(U32.is_lt(x, y))) -> B(SLow(x, S.Set.dedup(Con{y, r}))):
  match r:
    case Nil{}:
      h
    case Con{+w, +r2}:
      low.d.hit(U32.is_eq(y, w), y, w, r2, x, {==}, h, g => dedup.low(r2, w, x, g))

def str.hit(c: Bool, +x: U32, +y: U32, +r: Us(), ec: {U32.is_eq(x, y) == c : Bool}, lxy: B(U32.is_le(x, y)), ih: B(S.U32s.is_strict(S.Set.dedup(Con{y, r})))) ->
  B(S.U32s.is_strict(S.Set.dedup.if(c, x, u => S.Set.dedup(Con{y, r})))):
  match c:
    case True{}:
      ih
    case False{}:
      strict.cons(x, S.Set.dedup(Con{y, r}), dedup.low(r, y, x, lt.of.le(x, y, lxy, ec)), ih)

# the dedup of a sorted list is strict
def dedup.strict(s: Us(), +ss: Sorted(s)) -> B(S.U32s.is_strict(S.Set.dedup(s))):
  match s:
    case Nil{}:
      {==}
    case Con{+x, Nil{}}:
      {==}
    case Con{+x, Con{+y, +r}}:
      str.hit(U32.is_eq(x, y), x, y, r, {==}, K.and.l(U32.is_le(x, y), S.U32s.is_sorted(Con{y, r}), ss), dedup.strict(Con{y, r}, sorted.tail(x, Con{y, r}, ss)))

def set.of(+xs: Us(), +F: Us(), h: S.Sort.Spec(xs, F)) -> S.Set.Spec(xs, S.Set.dedup(F)):
  (sF, pF) = h
  +sF = sF
  +pF = pF
  +D = S.Set.dedup(F)
  (dedup.strict(F, sF), K.and.i(S.U32s.within(xs, D), S.U32s.within(D, xs),
    within.trans(xs, F, D, perm.within(xs, xs, F, within.refl(xs), pF), dedup.super(F)),
    within.trans(D, F, xs, dedup.sub(F), perm.within(F, F, xs, within.refl(F), perm.sym(F, xs, pF)))))

def S.set_fast_meets(xs):
  set.of(xs, S.Sort.fast(xs), S.sort_fast_meets(xs))

# Lemmas of the library
# ---------------------
#
# What the law suggester (measure/lawsuggest) uses to prove that a composition meets a specification.

def rev.go(xs: Us(), +acc: Us()) -> P(app(xs, acc), List.reverse.go(&2, U32, xs, acc)):
  match xs:
    case Nil{}:
      perm.refl(acc)
    case Con{+x, +r}:
      perm.trans(Con{x, app(r, acc)}, app(r, Con{x, acc}), List.reverse.go(&2, U32, r, Con{x, acc}),
        perm.sym(Con{x, app(r, acc)}, app(r, Con{x, acc}), perm.mid(r, x, acc)), rev.go(r, Con{x, acc}))

# a list in the other order has the same numbers
def perm.reverse(+xs: Us()) -> P(xs, List.reverse(&2, U32, xs)):
  (%perm.app.nil(xs) : P(_, List.reverse(&2, U32, xs)); rev.go(xs, Nil{}))

# a sort is a permutation
def spec.perm(-xs: Us(), -ys: Us(), h: S.Sort.Spec(xs, ys)) -> P(xs, ys):
  (_, p) = h
  p

def sort.after.of(+x: Us(), +y: Us(), +p: P(x, y), h: S.Sort.Spec(y, S.Sort.fast(y))) -> S.Sort.Spec(x, S.Sort.fast(y)):
  (s, q) = h
  (s, perm.trans(x, y, S.Sort.fast(y), p, q))

# the fast sort of a permutation of x is a sort of x
def sort.after(+x: Us(), +y: Us(), +p: P(x, y)) -> S.Sort.Spec(x, S.Sort.fast(y)):
  sort.after.of(x, y, p, S.sort_fast_meets(y))

# the fast set of a permutation of x is the set of x
def set.after(+x: Us(), +y: Us(), +p: P(x, y)) -> S.Set.Spec(x, S.Set.fast(y)):
  set.of(x, S.Sort.fast(y), sort.after(x, y, p))

# a sort of a permutation of x is a sort of x
def spec.after(+x: Us(), +y: Us(), +z: Us(), +p: P(x, y), h: S.Sort.Spec(y, z)) -> S.Sort.Spec(x, z):
  (s, q) = h
  (s, perm.trans(x, y, z, p, q))

# Prefix sums
# -----------

def sums.go(xs: Us(), a: Us(), b: Us(), +s: U32, ha: B(S.U32s.is_sums(xs, a, s)), hb: B(S.U32s.is_sums(xs, b, s))) -> {a == b : Us()}:
  match xs a b:
    case Nil{} Nil{} Nil{}:
      {==}
    case Nil{} Nil{} Con{z, w}:
      K.ff({Nil{} == Con{z, w} : Us()}, hb)
    case Nil{} Con{y, t} b:
      K.ff({Con{y, t} == b : Us()}, ha)
    case Con{x, r} Nil{} b:
      K.ff({Nil{} == b : Us()}, ha)
    case Con{x, r} Con{y, t} Nil{}:
      K.ff({Con{y, t} == Nil{} : Us()}, hb)
    case Con{+x, r} Con{+y, t} Con{+z, w}:
      +u = U32.add(s, x)
      +ha = ha
      +hb = hb
      +ey = {eq.of(y, u, K.and.l(U32.is_eq(y, u), S.U32s.is_sums(r, t, u), ha)) : {y == u : U32}}
      +ez = {eq.of(z, u, K.and.l(U32.is_eq(z, u), S.U32s.is_sums(r, w, u), hb)) : {z == u : U32}}
      +et = {sums.go(r, t, w, u, K.and.r(U32.is_eq(y, u), S.U32s.is_sums(r, t, u), ha), K.and.r(U32.is_eq(z, u), S.U32s.is_sums(r, w, u), hb)) : {t == w : Us()}}
      %Equal.sym(U32, y, u, ey) : {Con{_, t} == Con{z, w} : Us()}
      %Equal.sym(U32, z, u, ez) : {Con{u, t} == Con{_, w} : Us()}
      %et : {Con{u, t} == Con{u, _} : Us()}
      {==}

def S.sums_unique(xs, a, b, ha, hb):
  sums.go(xs, a, b, 0, ha, hb)
