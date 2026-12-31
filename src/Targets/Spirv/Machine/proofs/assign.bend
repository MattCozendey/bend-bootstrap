import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/max.bend as Mx

# Who gets which offer
# ====================
#
# xs: the word that each lane shows on its board, from lane 0 on, and 0 for a lane that does not count. The bit 0 says that the lane is free, and the
# bits 2 to 4 how many offers it has. The offers in the order of the lanes go to the free lanes in their order: the free lane with r free ones
# before it takes the offer with r ones before it. No lane is asked and none answers: all find this from the same words.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Word.bit(n: Nat, k: Nat, w: Word(n)) -> Bool:
  match n k w:
    case 0n _ WNil{}:
      False{}
    case 1n+p 0n WCon{b, _}:
      b
    case 1n+p 1n+q WCon{_, t}:
      Word.bit(p, q, t)

def Bit(k: Nat, w: U32) -> Bool:
  match w:
    case U32{x}:
      Word.bit(32n, k, x)

def One(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

def Free(w: U32) -> Bool:
  Bit(0n, w)

# how many offers the lane has
def Open(+w: U32) -> Nat:
  Nat.add(One(Bit(2n, w)), Nat.add(Nat.double(One(Bit(3n, w))), Nat.double(Nat.double(One(Bit(4n, w))))))

def Frees(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(One(Free(x)), Frees(rest))

def Opens(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      Nat.add(Open(x), Opens(rest))

# the first l of them
def First(l: Nat, xs: List<&2, U32>) -> List<&2, U32>:
  match l xs:
    case 0n _:
      Nil{}
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{x, rest}:
      Con{x, First(p, rest)}

# the lane l takes the offer k of the lane j
def Takes(+xs: List<&2, U32>, +l: Nat, +j: Nat, +k: Nat) -> Data:
  K.P2(Yes(Free(Gr.Nth(l, xs))), K.P2({Nat.add(Opens(First(j, xs)), k) == Frees(First(l, xs)) : Nat}, Yes(Nat.is_lt(k, Open(Gr.Nth(j, xs))))))

# how many of its offers the lane j gives: the first ones of them
def Gives(+xs: List<&2, U32>, +j: Nat) -> Nat:
  Nat.min(Open(Gr.Nth(j, xs)), Nat.sub(Frees(xs), Opens(First(j, xs))))

# What is to be proven of it
# --------------------------

# an offer goes to one lane at most
def One.lane() -> Type:
  @+xs: List<&2, U32> -> @+l: Nat -> @+m: Nat -> @+j: Nat -> @+k: Nat -> Takes(xs, l, j, k) -> Takes(xs, m, j, k) -> {l == m : Nat}

# and a lane takes one at most
def One.offer() -> Type:
  @+xs: List<&2, U32> -> @+l: Nat -> @+i: Nat -> @+h: Nat -> @+j: Nat -> @+k: Nat -> Takes(xs, l, i, h) -> Takes(xs, l, j, k) -> K.P2({i == j : Nat}, {h == k : Nat})

# who gives knows it: an offer that a lane takes is one that the other lane gives, and the other way round
def Taken.given() -> Type:
  @+xs: List<&2, U32> -> @+l: Nat -> @+j: Nat -> @+k: Nat -> Takes(xs, l, j, k) -> Yes(Nat.is_lt(k, Gives(xs, j)))

def Given.taken() -> Type:
  @+xs: List<&2, U32> -> @+j: Nat -> @+k: Nat -> Yes(Nat.is_lt(k, Gives(xs, j))) -> Sigma<Nat, l => Takes(xs, l, j, k)>

# Sums up to a place
# ------------------

def first.nil(m: Nat) -> {First(m, Nil{}) == Nil{} : List<&2, U32>}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def nth.nil(k: Nat) -> {Gr.Nth(k, Nil{}) == 0 : U32}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def one.true(+b: Bool, h: Yes(b)) -> {1n == One(b) : Nat}:
  %Equal.sym(Bool, b, True{}, h) : {1n == One(_) : Nat}
  {==}

# a free lane counts for each later place
def frees.step(l: Nat, m: Nat, xs: List<&2, U32>, h: Yes(Free(Gr.Nth(l, xs))), g: Li.Le(1n+l, m)) -> Li.Le(1n+Frees(First(l, xs)), Frees(First(m, xs))):
  match l m xs:
    case l m Nil{}:
      K.ff(Li.Le(1n+Frees(First(l, Nil{})), Frees(First(m, Nil{}))), (%nth.nil(l) : Yes(Free(_)); h))
    case l 0n Con{+x, +rest}:
      K.ff(Li.Le(1n+Frees(First(l, Con{x, rest})), 0n), g)
    case 0n 1n+(+m) Con{+x, +rest}:
      %one.true(Free(x), h) : Li.Le(1n, Nat.add(_, Frees(First(m, rest))))
      K.le.of_zero(Frees(First(m, rest)))
    case 1n+(+l) 1n+(+m) Con{+x, +rest}:
      +a = One(Free(x))
      Li.lin([a, Frees(First(l, rest)), Frees(First(m, rest))], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, {==}, (frees.step(l, m, rest, h, g), {==}))

def frees.all(l: Nat, xs: List<&2, U32>, h: Yes(Free(Gr.Nth(l, xs)))) -> Li.Le(1n+Frees(First(l, xs)), Frees(xs)):
  match l xs:
    case l Nil{}:
      K.ff(Li.Le(1n+Frees(First(l, Nil{})), 0n), (%nth.nil(l) : Yes(Free(_)); h))
    case 0n Con{+x, +rest}:
      %one.true(Free(x), h) : Li.Le(1n, Nat.add(_, Frees(rest)))
      K.le.of_zero(Frees(rest))
    case 1n+(+l) Con{+x, +rest}:
      +a = One(Free(x))
      Li.lin([a, Frees(First(l, rest)), Frees(rest)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
        Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, {==}, (frees.all(l, rest, h), {==}))

# the offers of a lane come before those of each later one
def opens.step(j: Nat, i: Nat, xs: List<&2, U32>, g: Li.Le(1n+j, i)) -> Li.Le(Nat.add(Opens(First(j, xs)), Open(Gr.Nth(j, xs))), Opens(First(i, xs))):
  match j i xs:
    case +j +i Nil{}:
      %Equal.sym(List<&2, U32>, First(j, Nil{}), Nil{}, first.nil(j)) : Li.Le(Nat.add(Opens(_), Open(Gr.Nth(j, Nil{}))), Opens(First(i, Nil{})))
      %Equal.sym(U32, Gr.Nth(j, Nil{}), 0, nth.nil(j)) : Li.Le(Open(_), Opens(First(i, Nil{})))
      K.le.of_zero(Opens(First(i, Nil{})))
    case j 0n Con{+x, +rest}:
      K.ff(Li.Le(Nat.add(Opens(First(j, Con{x, rest})), Open(Gr.Nth(j, Con{x, rest}))), 0n), g)
    case 0n 1n+(+i) Con{+x, +rest}:
      K.le.add(Open(x), Opens(First(i, rest)))
    case 1n+(+j) 1n+(+i) Con{+x, +rest}:
      Li.lin([Open(x), Opens(First(j, rest)), Open(Gr.Nth(j, rest)), Opens(First(i, rest))], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, {==}, (opens.step(j, i, rest, g), {==}))

# Two places are one when none is before the other
def same.place(l: Nat, m: Nat, h: Li.Le(1n+l, m) -> Empty, g: Li.Le(1n+m, l) -> Empty) -> {l == m : Nat}:
  match l m:
    case 0n 0n:
      {==}
    case 0n 1n+(+m):
      Empty.absurd({0n == 1n+m : Nat}, h(K.le.of_zero(m)))
    case 1n+(+l) 0n:
      Empty.absurd({1n+l == 0n : Nat}, g(K.le.of_zero(l)))
    case 1n+(+l) 1n+(+m):
      Equal.cong(Nat, Nat, n => 1n+n, l, m, same.place(l, m, h, g))

def never(+a: Nat, h: Li.Le(1n+a, a)) -> Empty:
  K.ff(Empty, Equal.trans(Bool, False{}, Nat.is_le(1n+a, a), True{}, Equal.sym(Bool, Nat.is_le(1n+a, a), False{}, Na.succ.not(a)), h))

def cancel(+a: Nat, +h: Nat, +k: Nat, e: {Nat.add(a, h) == Nat.add(a, k) : Nat}) -> {h == k : Nat}:
  Equal.trans(Nat, h, Nat.sub(Nat.add(a, h), a), k, Equal.sym(Nat, Nat.sub(Nat.add(a, h), a), h, K.sub.add(a, h)),
    (%Equal.sym(Nat, Nat.add(a, h), Nat.add(a, k), e) : {Nat.sub(_, a) == k : Nat}; K.sub.add(a, k)))

# The four facts
# --------------

def lane.before(+xs: List<&2, U32>, +l: Nat, +m: Nat, +j: Nat, +k: Nat, a: Takes(xs, l, j, k), b: Takes(xs, m, j, k), g: Li.Le(1n+l, m)) -> Empty:
  match a b:
    case Tuple{fa, (+ea, _)} Tuple{_, (+eb, _)}:
      never(Frees(First(l, xs)), (%Equal.trans(Nat, Frees(First(m, xs)), Nat.add(Opens(First(j, xs)), k), Frees(First(l, xs)), Equal.sym(Nat, Nat.add(Opens(First(j, xs)), k), Frees(First(m, xs)), eb), ea) :
        Li.Le(1n+Frees(First(l, xs)), _); frees.step(l, m, xs, fa, g)))

def one.lane() -> One.lane():
  +xs => +l => +m => +j => +k => +a => +b => same.place(l, m, g => lane.before(xs, l, m, j, k, a, b, g), g => lane.before(xs, m, l, j, k, b, a, g))

def offer.before(+xs: List<&2, U32>, +l: Nat, +i: Nat, +h: Nat, +j: Nat, +k: Nat, a: Takes(xs, l, i, h), b: Takes(xs, l, j, k), g: Li.Le(1n+i, j)) -> Empty:
  match a b:
    case Tuple{_, (+ea, la)} Tuple{_, (+eb, _)}:
      +oi = Opens(First(i, xs))
      +oj = Opens(First(j, xs))
      +e = Equal.trans(Nat, Nat.add(oj, k), Frees(First(l, xs)), Nat.add(oi, h), eb, Equal.sym(Nat, Nat.add(oi, h), Frees(First(l, xs)), ea))
      never(Nat.add(oi, h), (%e : Li.Le(1n+Nat.add(oi, h), _);
        Li.lin([oi, h, Open(Gr.Nth(i, xs)), oj, k], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, {==}, (K.lt.le(h, Open(Gr.Nth(i, xs)), la), (opens.step(i, j, xs, g), {==})))))

def offer.same(+xs: List<&2, U32>, +l: Nat, +i: Nat, +h: Nat, +j: Nat, +k: Nat, +e: {i == j : Nat}, a: Takes(xs, l, i, h), b: Takes(xs, l, j, k)) -> {h == k : Nat}:
  match a b:
    case Tuple{_, (+ea, _)} Tuple{_, (+eb, _)}:
      cancel(Opens(First(j, xs)), h, k, Equal.trans(Nat, Nat.add(Opens(First(j, xs)), h), Frees(First(l, xs)), Nat.add(Opens(First(j, xs)), k),
        (%e : {Nat.add(Opens(First(_, xs)), h) == Frees(First(l, xs)) : Nat}; ea), Equal.sym(Nat, Nat.add(Opens(First(j, xs)), k), Frees(First(l, xs)), eb)))

def one.offer() -> One.offer():
  +xs => +l => +i => +h => +j => +k => +a => +b =>
    (+e = same.place(i, j, g => offer.before(xs, l, i, h, j, k, a, b, g), g => offer.before(xs, l, j, k, i, h, b, a, g));
     (e, offer.same(xs, l, i, h, j, k, e, a, b)))

def lt.min(+k: Nat, a: Nat, b: Nat, h: Li.Le(1n+k, a), g: Li.Le(1n+k, b)) -> Li.Le(1n+k, Nat.min(a, b)):
  match k a b:
    case k 0n +b:
      h
    case k 1n+(+a) 0n:
      g
    case 0n 1n+(+a) 1n+(+b):
      K.le.of_zero(Nat.min(a, b))
    case 1n+(+k) 1n+(+a) 1n+(+b):
      lt.min(k, a, b, h, g)

def lt.sub(o: Nat, +k: Nat, f: Nat, h: Li.Le(1n+Nat.add(o, k), f)) -> Li.Le(1n+k, Nat.sub(f, o)):
  match o f:
    case 0n +f:
      %Equal.sym(Nat, Nat.sub(f, 0n), f, K.sub.zero(f)) : Li.Le(1n+k, _)
      h
    case 1n+(+o) 0n:
      K.ff(Li.Le(1n+k, 0n), h)
    case 1n+(+o) 1n+(+f):
      lt.sub(o, k, f, h)

def sub.lt(o: Nat, +k: Nat, f: Nat, h: Li.Le(1n+k, Nat.sub(f, o))) -> Li.Le(1n+Nat.add(o, k), f):
  match o f:
    case 0n +f:
      %K.sub.zero(f) : Li.Le(1n+k, _)
      h
    case 1n+(+o) 0n:
      K.ff(Li.Le(1n+Nat.add(1n+o, k), 0n), h)
    case 1n+(+o) 1n+(+f):
      sub.lt(o, k, f, h)

def taken.of(+xs: List<&2, U32>, +l: Nat, +j: Nat, +k: Nat, t: Takes(xs, l, j, k)) -> Yes(Nat.is_lt(k, Gives(xs, j))):
  match t:
    case (f, (e, h)):
      +o = Opens(First(j, xs))
      K.le.lt(k, Gives(xs, j), lt.min(k, Open(Gr.Nth(j, xs)), Nat.sub(Frees(xs), o), K.lt.le(k, Open(Gr.Nth(j, xs)), h),
        lt.sub(o, k, Frees(xs), (%Equal.sym(Nat, Nat.add(o, k), Frees(First(l, xs)), e) : Li.Le(1n+_, Frees(xs)); frees.all(l, xs, f)))))

def taken.given() -> Taken.given():
  +xs => +l => +j => +k => t => taken.of(xs, l, j, k, t)

# the place of the free lane with r free ones before it
def Place(+xs: List<&2, U32>, +r: Nat) -> Type:
  Sigma<Nat, l => K.P2(Yes(Free(Gr.Nth(l, xs))), {r == Frees(First(l, xs)) : Nat})>

def place.next(+x: U32, +rest: List<&2, U32>, +r: Nat, p: Place(rest, r)) -> Place(Con{x, rest}, Nat.add(One(Free(x)), r)):
  (+l, (f, e)) = p
  (1n+l, (f, Equal.cong(Nat, Nat, n => Nat.add(One(Free(x)), n), r, Frees(First(l, rest)), e)))

def place.if(b: Bool, +x: U32, +rest: List<&2, U32>, r: Nat, +e: {Free(x) == b : Bool}, h: Li.Le(1n+r, Nat.add(One(b), Frees(rest))), next: @+q: Nat -> Li.Le(1n+q, Frees(rest)) -> Place(rest, q)) -> Place(Con{x, rest}, r):
  match b r:
    case False{} +r:
      (%Equal.cong(Bool, Nat, c => Nat.add(One(c), r), Free(x), False{}, e) : Place(Con{x, rest}, _); place.next(x, rest, r, next(r)(h)))
    case True{} 0n:
      (0n, (e, {==}))
    case True{} 1n+(+q):
      (%Equal.cong(Bool, Nat, c => Nat.add(One(c), q), Free(x), True{}, e) : Place(Con{x, rest}, _); place.next(x, rest, q, next(q)(h)))

def place(xs: List<&2, U32>, +r: Nat, h: Li.Le(1n+r, Frees(xs))) -> Place(xs, r):
  match xs:
    case Nil{}:
      K.ff(Place(Nil{}, r), h)
    case Con{+x, +rest}:
      place.if(Free(x), x, rest, r, {==}, h, +q => g => place(rest, q, g))

def given.at(+xs: List<&2, U32>, +j: Nat, +k: Nat, +h: Li.Le(1n+k, Open(Gr.Nth(j, xs))), p: Place(xs, Nat.add(Opens(First(j, xs)), k))) -> Sigma<Nat, l => Takes(xs, l, j, k)>:
  match p:
    case (+l, (f, e)):
      (l, (f, (e, K.le.lt(k, Open(Gr.Nth(j, xs)), h))))

def given.of(+xs: List<&2, U32>, +j: Nat, +k: Nat, +h: Li.Le(1n+k, Gives(xs, j))) -> Sigma<Nat, l => Takes(xs, l, j, k)>:
  +o = Opens(First(j, xs))
  +a = Open(Gr.Nth(j, xs))
  +b = Nat.sub(Frees(xs), o)
  given.at(xs, j, k, K.le.trans(1n+k, Gives(xs, j), a, h, Mx.min.l(a, b)), place(xs, Nat.add(o, k), sub.lt(o, k, Frees(xs), K.le.trans(1n+k, Gives(xs, j), b, h, Mx.min.r(a, b)))))

def given.taken() -> Given.taken():
  +xs => +j => +k => h => given.of(xs, j, k, K.lt.le(k, Gives(xs, j), h))

# A lane does not take an offer of its own, as a free lane shows none: it has no task (Board.ids.fine of ../../Build/proofs/lanes_state.bend)
def Idle(+xs: List<&2, U32>) -> Type:
  @+l: Nat -> Yes(Free(Gr.Nth(l, xs))) -> {Open(Gr.Nth(l, xs)) == 0n : Nat}

def not.own(+xs: List<&2, U32>, +l: Nat, +k: Nat, i: Idle(xs), t: Takes(xs, l, l, k)) -> Empty:
  match t:
    case (f, (_, h)):
      K.lt.zero(Empty, k, (%i(l)(f) : Yes(Nat.is_lt(k, _)); h))
