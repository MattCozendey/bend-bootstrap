import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./assign.bend as A
import ./board_text.bend as Bt
import ./columns.bend as C

# The search for the lane that has an offer
# =========================================

def Xs() -> Data:
  List<&2, U32>

# Sums in parts
# -------------

def opens.parts(a: Nat, +b: Nat, xs: Xs()) -> {A.Opens(A.First(Nat.add(a, b), xs)) == Nat.add(A.Opens(A.First(a, xs)), A.Opens(A.First(b, Bt.After(a, xs)))) : Nat}:
  match a xs:
    case 0n +xs:
      {==}
    case 1n+(+a) Nil{}:
      %Equal.sym(Xs(), A.First(b, Nil{}), Nil{}, A.first.nil(b)) : {0n == A.Opens(_) : Nat}
      {==}
    case 1n+(+a) Con{+x, +rest}:
      %Equal.sym(Nat, A.Opens(A.First(Nat.add(a, b), rest)), Nat.add(A.Opens(A.First(a, rest)), A.Opens(A.First(b, Bt.After(a, rest)))), opens.parts(a, b, rest)) :
        {Nat.add(A.Open(x), _) == Nat.add(Nat.add(A.Open(x), A.Opens(A.First(a, rest))), A.Opens(A.First(b, Bt.After(a, rest)))) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(A.Open(x), A.Opens(A.First(a, rest))), A.Opens(A.First(b, Bt.After(a, rest)))), Nat.add(A.Open(x), Nat.add(A.Opens(A.First(a, rest)), A.Opens(A.First(b, Bt.After(a, rest))))),
        K.add.assoc(A.Open(x), A.Opens(A.First(a, rest)), A.Opens(A.First(b, Bt.After(a, rest)))))

def opens.halves(a: Nat, xs: Xs()) -> {A.Opens(xs) == Nat.add(A.Opens(A.First(a, xs)), A.Opens(Bt.After(a, xs))) : Nat}:
  match a xs:
    case 0n +xs:
      {==}
    case 1n+(+a) Nil{}:
      {==}
    case 1n+(+a) Con{+x, +rest}:
      %Equal.sym(Nat, A.Opens(rest), Nat.add(A.Opens(A.First(a, rest)), A.Opens(Bt.After(a, rest))), opens.halves(a, rest)) : {Nat.add(A.Open(x), _) == Nat.add(Nat.add(A.Open(x), A.Opens(A.First(a, rest))), A.Opens(Bt.After(a, rest))) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(A.Open(x), A.Opens(A.First(a, rest))), A.Opens(Bt.After(a, rest))), Nat.add(A.Open(x), Nat.add(A.Opens(A.First(a, rest)), A.Opens(Bt.After(a, rest)))), K.add.assoc(A.Open(x), A.Opens(A.First(a, rest)), A.Opens(Bt.After(a, rest))))

def after.after(j: Nat, +a: Nat, xs: Xs()) -> {Bt.After(a, Bt.After(j, xs)) == Bt.After(Nat.add(j, a), xs) : Xs()}:
  match j xs:
    case 0n +xs:
      {==}
    case 1n+(+j) Nil{}:
      C.after.nil(a)
    case 1n+(+j) Con{+x, +rest}:
      after.after(j, a, rest)

def nth.after(j: Nat, +i: Nat, xs: Xs()) -> {Gr.Nth(i, Bt.After(j, xs)) == Gr.Nth(Nat.add(j, i), xs) : U32}:
  match j xs:
    case 0n +xs:
      {==}
    case 1n+(+j) Nil{}:
      A.nth.nil(i)
    case 1n+(+j) Con{+x, +rest}:
      nth.after(j, i, rest)

def first.first(i: Nat, m: Nat, xs: Xs(), h: Li.Le(i, m)) -> {A.First(i, A.First(m, xs)) == A.First(i, xs) : Xs()}:
  match i m xs:
    case 0n +m +xs:
      {==}
    case 1n+(+i) 0n +xs:
      K.ff({A.First(1n+i, A.First(0n, xs)) == A.First(1n+i, xs) : Xs()}, h)
    case 1n+(+i) 1n+(+m) Nil{}:
      {==}
    case 1n+(+i) 1n+(+m) Con{+x, +rest}:
      Equal.cong(Xs(), Xs(), r => Con{x, r}, A.First(i, A.First(m, rest)), A.First(i, rest), first.first(i, m, rest, h))

def nth.first(i: Nat, m: Nat, xs: Xs(), h: Li.Le(1n+i, m)) -> {Gr.Nth(i, A.First(m, xs)) == Gr.Nth(i, xs) : U32}:
  match i m xs:
    case +i 0n +xs:
      K.ff({Gr.Nth(i, A.First(0n, xs)) == Gr.Nth(i, xs) : U32}, h)
    case +i 1n+(+m) Nil{}:
      {==}
    case 0n 1n+(+m) Con{+x, +rest}:
      {==}
    case 1n+(+i) 1n+(+m) Con{+x, +rest}:
      nth.first(i, m, rest, h)

def first.long(m: Nat, xs: Xs()) -> Li.Le(List.length(&2, U32, A.First(m, xs)), m):
  match m xs:
    case 0n +xs:
      {==}
    case 1n+(+m) Nil{}:
      {==}
    case 1n+(+m) Con{+x, +rest}:
      first.long(m, rest)

def after.long(m: Nat, +n: Nat, xs: Xs(), h: Li.Le(List.length(&2, U32, xs), Nat.add(m, n))) -> Li.Le(List.length(&2, U32, Bt.After(m, xs)), n):
  match m xs:
    case 0n +xs:
      h
    case 1n+(+m) Nil{}:
      K.le.of_zero(n)
    case 1n+(+m) Con{+x, +rest}:
      after.long(m, n, rest, h)

# all of a short list
def first.all(m: Nat, xs: Xs(), h: Li.Le(List.length(&2, U32, xs), m)) -> {A.First(m, xs) == xs : Xs()}:
  match m xs:
    case +m Nil{}:
      A.first.nil(m)
    case 0n Con{+x, +rest}:
      K.ff({Nil{} == Con{x, rest} : Xs()}, h)
    case 1n+(+m) Con{+x, +rest}:
      Equal.cong(Xs(), Xs(), r => Con{x, r}, A.First(m, rest), rest, first.all(m, rest, h))

# a column does not see what is past its bits
def column.first(n: Nat, +k: Nat, xs: Xs()) -> {Bt.Column(n, k, A.First(n, xs)) == Bt.Column(n, k, xs) : Word(n)}:
  match n xs:
    case 0n +xs:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+x, +rest}:
      Wd.con.eq(p, A.Bit(k, x), Bt.Column(p, k, A.First(p, rest)), Bt.Column(p, k, rest), column.first(p, k, rest))

# How large
# ---------

def one.le(b: Bool) -> Li.Le(A.One(b), 1n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def open.le(+x: U32) -> Li.Le(A.Open(x), 7n):
  +a = A.One(A.Bit(2n, x))
  +b = A.One(A.Bit(3n, x))
  +c = A.One(A.Bit(4n, x))
  Li.le([a, b, c], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}, Li.Two{Li.E.d{Li.E.v{1n}}, Li.E.k{2n}}, Li.Two{Li.E.d{Li.E.d{Li.E.v{2n}}}, Li.E.k{4n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.d{Li.E.d{Li.E.v{2n}}}}}, Li.E.k{7n},
    (one.le(A.Bit(2n, x)), (Li.le([b], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}, Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.k{2n}, (one.le(A.Bit(3n, x)), (one.le(A.Bit(3n, x)), Unit{})), {==}),
      (Li.le([c], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}, Li.Two{Li.E.v{0n}, Li.E.k{1n}}, Li.Two{Li.E.v{0n}, Li.E.k{1n}}, Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.d{Li.E.d{Li.E.v{0n}}}, Li.E.k{4n},
        (one.le(A.Bit(4n, x)), (one.le(A.Bit(4n, x)), (one.le(A.Bit(4n, x)), (one.le(A.Bit(4n, x)), Unit{})))), {==}), Unit{}))), {==})

def opens.le(xs: Xs()) -> Li.Le(A.Opens(xs), Nat.mul(List.length(&2, U32, xs), 7n)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +m = Nat.mul(List.length(&2, U32, rest), 7n)
      Li.lin([A.Open(x), A.Opens(rest), m], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{7n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{7n}, Li.Ex.v{2n}}, {==}, (open.le(x), (opens.le(rest), {==})))

def frees.le(xs: Xs()) -> Li.Le(A.Frees(xs), List.length(&2, U32, xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Li.lin([A.One(A.Free(x)), A.Frees(rest), List.length(&2, U32, rest)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, {==}, (one.le(A.Free(x)), (frees.le(rest), {==})))

def mul.le(a: Nat, b: Nat, +c: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.mul(a, c), Nat.mul(b, c)):
  match a b:
    case 0n +b:
      K.le.of_zero(Nat.mul(b, c))
    case 1n+(+a) 0n:
      K.ff(Li.Le(Nat.mul(1n+a, c), 0n), h)
    case 1n+(+a) 1n+(+b):
      K.le.mono(c, Nat.mul(a, c), Nat.mul(b, c), mul.le(a, b, c, h))

# a number of at most 448 fits in a word
def Small(+n: Nat) -> Data:
  Li.Le(n, 448n)

def small.fits(+n: Nat, h: Small(n)) -> {N.fits(Nu.n32(), n) == True{} : Bool}:
  N.fits.le(Nu.n32(), n, 448n, h, {==})

def opens.small(+xs: Xs(), h: Li.Le(List.length(&2, U32, xs), 64n)) -> Small(A.Opens(xs)):
  K.le.trans(A.Opens(xs), Nat.mul(List.length(&2, U32, xs), 7n), 448n, opens.le(xs), mul.le(List.length(&2, U32, xs), 64n, 7n, h))

def first.small(+m: Nat, +xs: Xs(), h: Small(A.Opens(xs))) -> Small(A.Opens(A.First(m, xs))):
  K.le.trans(A.Opens(A.First(m, xs)), A.Opens(xs), 448n, (%Equal.sym(Nat, A.Opens(xs), Nat.add(A.Opens(A.First(m, xs)), A.Opens(Bt.After(m, xs))), opens.halves(m, xs)) : Li.Le(A.Opens(A.First(m, xs)), _); K.le.add(A.Opens(A.First(m, xs)), A.Opens(Bt.After(m, xs)))), h)

def after.small(+m: Nat, +xs: Xs(), h: Small(A.Opens(xs))) -> Small(A.Opens(Bt.After(m, xs))):
  K.le.trans(A.Opens(Bt.After(m, xs)), A.Opens(xs), 448n, (%Equal.sym(Nat, A.Opens(xs), Nat.add(A.Opens(A.First(m, xs)), A.Opens(Bt.After(m, xs))), opens.halves(m, xs)) : Li.Le(A.Opens(Bt.After(m, xs)), _); K.le.right(A.Opens(A.First(m, xs)), A.Opens(Bt.After(m, xs)))), h)

# The search
# ----------

# the offer r is the one with t before it among the next m lanes from the lane j on
def Near(+xs: Xs(), +r: Nat, +j: Nat, +t: Nat, +m: Nat) -> Data:
  K.P2({Nat.add(A.Opens(A.First(j, xs)), t) == r : Nat}, Li.Le(1n+t, A.Opens(A.First(m, Bt.After(j, xs)))))

def near.low(+xs: Xs(), +r: Nat, +j: Nat, +t: Nat, +m: Nat, -b: Nat, h: Near(xs, r, j, t, b), g: Li.Le(1n+t, A.Opens(A.First(m, Bt.After(j, xs))))) -> Near(xs, r, j, t, m):
  match h:
    case (e, _):
      (e, g)

def near.high(+xs: Xs(), +r: Nat, +j: Nat, +t: Nat, +a: Nat, +b: Nat, h: Near(xs, r, j, t, Nat.add(a, b)), +g: Li.Le(A.Opens(A.First(a, Bt.After(j, xs))), t)) ->
    Near(xs, r, Nat.add(j, a), Nat.sub(t, A.Opens(A.First(a, Bt.After(j, xs)))), b):
  match h:
    case (e, l):
      +o = A.Opens(A.First(a, Bt.After(j, xs)))
      +s = Nat.sub(t, o)
      +i = K.le.sub(o, t, g)
      ((%Equal.sym(Nat, A.Opens(A.First(Nat.add(j, a), xs)), Nat.add(A.Opens(A.First(j, xs)), o), opens.parts(j, a, xs)) : {Nat.add(_, s) == r : Nat};
        %Equal.sym(Nat, Nat.add(Nat.add(A.Opens(A.First(j, xs)), o), s), Nat.add(A.Opens(A.First(j, xs)), Nat.add(o, s)), K.add.assoc(A.Opens(A.First(j, xs)), o, s)) : {_ == r : Nat};
        %Equal.sym(Nat, Nat.add(o, s), t, i) : {Nat.add(A.Opens(A.First(j, xs)), _) == r : Nat}; e),
       (%after.after(j, a, xs) : Li.Le(1n+s, A.Opens(A.First(b, _)));
        Li.lin([o, s, A.Opens(A.First(b, Bt.After(a, Bt.After(j, xs))))], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==},
          ((%opens.parts(a, b, Bt.After(j, xs)) : Li.Le(1n+Nat.add(o, s), _); %Equal.sym(Nat, Nat.add(o, s), t, i) : Li.Le(1n+_, A.Opens(A.First(Nat.add(a, b), Bt.After(j, xs)))); l), {==}))))

def opens.one(ys: Xs()) -> {A.Opens(A.First(1n, ys)) == A.Open(Gr.Nth(0n, ys)) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.add.zero(A.Open(x))

# with one lane left, it is the one
def near.end(+xs: Xs(), +r: Nat, +j: Nat, +t: Nat, h: Near(xs, r, j, t, 1n)) -> K.P2({Nat.add(A.Opens(A.First(j, xs)), t) == r : Nat}, Li.Le(1n+t, A.Open(Gr.Nth(j, xs)))):
  match h:
    case (e, l):
      (e, (%K.add.zero(j) : Li.Le(1n+t, A.Open(Gr.Nth(_, xs))); %nth.after(j, 0n, xs) : Li.Le(1n+t, A.Open(_)); %opens.one(Bt.After(j, xs)) : Li.Le(1n+t, _); l))

# a lane with an offer is one of them
def open.in(j: Nat, xs: Xs(), +t: Nat, h: Li.Le(1n+t, A.Open(Gr.Nth(j, xs)))) -> Li.Le(1n+j, List.length(&2, U32, xs)):
  match j xs:
    case +j Nil{}:
      K.ff(Li.Le(1n+j, 0n), (%A.nth.nil(j) : Li.Le(1n+t, A.Open(_)); h))
    case 0n Con{+x, +rest}:
      K.le.of_zero(List.length(&2, U32, rest))
    case 1n+(+j) Con{+x, +rest}:
      open.in(j, rest, t, h)
