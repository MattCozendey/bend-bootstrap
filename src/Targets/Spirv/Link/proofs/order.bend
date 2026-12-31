# The same functions in another order
# ===================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Ns
import ../../Code/impl.bend as Cd
import ../relocation.bend as Re

def Fns() -> Data:
  List<&2, Cd.Body>

def Ord(-xs: Fns(), -ys: Fns()) -> Data:
  Re.Order<xs, ys>

def Cat(xs: Fns(), ys: Fns()) -> Fns():
  K.app(Cd.Body, xs, ys)

def refl(-xs: Fns()) -> Ord(xs, xs):
  Re.Order.same{{==}}

def of.eq(-xs: Fns(), -ys: Fns(), e: {xs == ys : Fns()}) -> Ord(xs, ys):
  Re.Order.same{e}

def then(-xs: Fns(), +ys: Fns(), -zs: Fns(), a: Ord(xs, ys), b: Ord(ys, zs)) -> Ord(xs, zs):
  Re.Order.then{ys, a, b}

def cons(+b: Cd.Body, +xs: Fns(), +ys: Fns(), h: Ord(xs, ys)) -> Ord(Con{b, xs}, Con{b, ys}):
  Re.Order.keep{b, xs, ys, {==}, {==}, h}

def swap(+a: Cd.Body, +b: Cd.Body, +zs: Fns()) -> Ord(Con{a, Con{b, zs}}, Con{b, Con{a, zs}}):
  Re.Order.swap{a, b, zs, {==}, {==}}

def sym(-xs: Fns(), -ys: Fns(), h: Ord(xs, ys)) -> Ord(ys, xs):
  match h:
    case Re.Order.same{e}:
      Re.Order.same{Equal.sym(Fns(), xs, ys, e)}
    case Re.Order.keep{b, +x, +y, left, right, rest}:
      Re.Order.keep{b, y, x, right, left, sym(x, y, rest)}
    case Re.Order.swap{a, b, z, left, right}:
      Re.Order.swap{b, a, z, right, left}
    case Re.Order.then{+mid, first, last}:
      Re.Order.then{mid, sym(mid, ys, last), sym(xs, mid, first)}

# Appends
# -------

def app.l(zs: Fns(), +xs: Fns(), +ys: Fns(), h: Ord(xs, ys)) -> Ord(Cat(zs, xs), Cat(zs, ys)):
  match zs:
    case Nil{}:
      h
    case Con{+b, +rest}:
      cons(b, Cat(rest, xs), Cat(rest, ys), app.l(rest, xs, ys, h))

def app.r(-xs: Fns(), -ys: Fns(), +zs: Fns(), h: Ord(xs, ys)) -> Ord(Cat(xs, zs), Cat(ys, zs)):
  match h:
    case Re.Order.same{e}:
      %e : Ord(Cat(xs, zs), Cat(_, zs))
      refl(Cat(xs, zs))
    case Re.Order.keep{+b, +x, +y, left, right, rest}:
      %Equal.sym(Fns(), xs, Con{b, x}, left) : Ord(Cat(_, zs), Cat(ys, zs))
      %Equal.sym(Fns(), ys, Con{b, y}, right) : Ord(Con{b, Cat(x, zs)}, Cat(_, zs))
      cons(b, Cat(x, zs), Cat(y, zs), app.r(x, y, zs, rest))
    case Re.Order.swap{+a, +b, +z, left, right}:
      %Equal.sym(Fns(), xs, Con{a, Con{b, z}}, left) : Ord(Cat(_, zs), Cat(ys, zs))
      %Equal.sym(Fns(), ys, Con{b, Con{a, z}}, right) : Ord(Con{a, Con{b, Cat(z, zs)}}, Cat(_, zs))
      swap(a, b, Cat(z, zs))
    case Re.Order.then{+mid, first, last}:
      Re.Order.then{Cat(mid, zs), app.r(xs, mid, zs, first), app.r(mid, ys, zs, last)}

# b goes past zs
def move(zs: Fns(), +b: Cd.Body, +xs: Fns()) -> Ord(Con{b, Cat(zs, xs)}, Cat(zs, Con{b, xs})):
  match zs:
    case Nil{}:
      refl(Con{b, xs})
    case Con{+c, +rest}:
      then(Con{b, Con{c, Cat(rest, xs)}}, Con{c, Con{b, Cat(rest, xs)}}, Con{c, Cat(rest, Con{b, xs})},
        swap(b, c, Cat(rest, xs)), cons(c, Con{b, Cat(rest, xs)}, Cat(rest, Con{b, xs}), move(rest, b, xs)))

# as goes past bs
def past(as: Fns(), +bs: Fns(), +xs: Fns()) -> Ord(Cat(as, Cat(bs, xs)), Cat(bs, Cat(as, xs))):
  match as:
    case Nil{}:
      refl(Cat(bs, xs))
    case Con{+a, +rest}:
      then(Con{a, Cat(rest, Cat(bs, xs))}, Con{a, Cat(bs, Cat(rest, xs))}, Cat(bs, Con{a, Cat(rest, xs)}),
        cons(a, Cat(rest, Cat(bs, xs)), Cat(bs, Cat(rest, xs)), past(rest, bs, xs)), move(bs, a, Cat(rest, xs)))

# Equal functions
# ---------------

def Word.eq(x: Cd.Word32, y: Cd.Word32) -> Bool:
  match x y:
    case Cd.Word32.k{a} Cd.Word32.k{b}:
      U32.is_eq(a, b)
    case Cd.Word32.label{i} Cd.Word32.label{j}:
      Sd.Name.is_eq(i, j)
    case Cd.Word32.high{i, a} Cd.Word32.high{j, b}:
      U32.is_eq(a, b) && Sd.Name.is_eq(i, j)
    case Cd.Word32.fn{f} Cd.Word32.fn{g}:
      Nt.Fn.is_eq(f, g)
    case _ _:
      False{}

def Words.eq(xs: List<&2, Cd.Word32>, ys: List<&2, Cd.Word32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, as} Con{y, bs}:
      Word.eq(x, y) && Words.eq(as, bs)
    case _ _:
      False{}

def Body.eq(a: Cd.Body, b: Cd.Body) -> Bool:
  match a b:
    case Cd.Body{f, k, m, ws} Cd.Body{g, l, n, vs}:
      Nt.Fn.is_eq(f, g) && (Nat.is_eq(k, l) && (U32.is_eq(m, n) && Words.eq(ws, vs)))

def word.is(x: Cd.Word32, y: Cd.Word32, +h: {Word.eq(x, y) == True{} : Bool}) -> {x == y : Cd.Word32}:
  match x y:
    case Cd.Word32.k{+a} Cd.Word32.k{+b}:
      Equal.cong(U32, Cd.Word32, c => Cd.Word32.k{c}, a, b, U.u32.eq(a, b, h))
    case Cd.Word32.label{+i} Cd.Word32.label{+j}:
      Equal.cong(List<&2, Word(8n)>, Cd.Word32, c => Cd.Word32.label{c}, i, j, Np.name.eq(i, j, h))
    case Cd.Word32.high{+i, +a} Cd.Word32.high{+j, +b}:
      K.cong2(List<&2, Word(8n)>, U32, Cd.Word32, c => d => Cd.Word32.high{c, d}, i, j, a, b,
        Np.name.eq(i, j, K.and.r(U32.is_eq(a, b), Sd.Name.is_eq(i, j), h)), U.u32.eq(a, b, K.and.l(U32.is_eq(a, b), Sd.Name.is_eq(i, j), h)))
    case Cd.Word32.fn{+f} Cd.Word32.fn{+g}:
      Equal.cong(Nt.Fn, Cd.Word32, c => Cd.Word32.fn{c}, f, g, Ns.fn.eq(f, g, h))
    case Cd.Word32.k{+p} Cd.Word32.label{+p1}:
      K.ff({Cd.Word32.k{p} == Cd.Word32.label{p1} : Cd.Word32}, h)
    case Cd.Word32.k{+p} Cd.Word32.high{+p1, +q1}:
      K.ff({Cd.Word32.k{p} == Cd.Word32.high{p1, q1} : Cd.Word32}, h)
    case Cd.Word32.k{+p} Cd.Word32.fn{+p1}:
      K.ff({Cd.Word32.k{p} == Cd.Word32.fn{p1} : Cd.Word32}, h)
    case Cd.Word32.label{+p} Cd.Word32.k{+p1}:
      K.ff({Cd.Word32.label{p} == Cd.Word32.k{p1} : Cd.Word32}, h)
    case Cd.Word32.label{+p} Cd.Word32.high{+p1, +q1}:
      K.ff({Cd.Word32.label{p} == Cd.Word32.high{p1, q1} : Cd.Word32}, h)
    case Cd.Word32.label{+p} Cd.Word32.fn{+p1}:
      K.ff({Cd.Word32.label{p} == Cd.Word32.fn{p1} : Cd.Word32}, h)
    case Cd.Word32.high{+p, +q} Cd.Word32.k{+p1}:
      K.ff({Cd.Word32.high{p, q} == Cd.Word32.k{p1} : Cd.Word32}, h)
    case Cd.Word32.high{+p, +q} Cd.Word32.label{+p1}:
      K.ff({Cd.Word32.high{p, q} == Cd.Word32.label{p1} : Cd.Word32}, h)
    case Cd.Word32.high{+p, +q} Cd.Word32.fn{+p1}:
      K.ff({Cd.Word32.high{p, q} == Cd.Word32.fn{p1} : Cd.Word32}, h)
    case Cd.Word32.fn{+p} Cd.Word32.k{+p1}:
      K.ff({Cd.Word32.fn{p} == Cd.Word32.k{p1} : Cd.Word32}, h)
    case Cd.Word32.fn{+p} Cd.Word32.label{+p1}:
      K.ff({Cd.Word32.fn{p} == Cd.Word32.label{p1} : Cd.Word32}, h)
    case Cd.Word32.fn{+p} Cd.Word32.high{+p1, +q1}:
      K.ff({Cd.Word32.fn{p} == Cd.Word32.high{p1, q1} : Cd.Word32}, h)

def word.refl(x: Cd.Word32) -> {Word.eq(x, x) == True{} : Bool}:
  match x:
    case Cd.Word32.k{+a}:
      Np.u32.refl(a)
    case Cd.Word32.label{+i}:
      Np.name.refl(i)
    case Cd.Word32.high{+i, +a}:
      K.and.i(U32.is_eq(a, a), Sd.Name.is_eq(i, i), Np.u32.refl(a), Np.name.refl(i))
    case Cd.Word32.fn{+f}:
      Ns.fn.refl(f)

def words.is(xs: List<&2, Cd.Word32>, ys: List<&2, Cd.Word32>, +h: {Words.eq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, Cd.Word32>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +bs}:
      K.ff({Nil{} == Con{y, bs} : List<&2, Cd.Word32>}, h)
    case Con{+x, +as} Nil{}:
      K.ff({Con{x, as} == Nil{} : List<&2, Cd.Word32>}, h)
    case Con{+x, +as} Con{+y, +bs}:
      K.cong2(Cd.Word32, List<&2, Cd.Word32>, List<&2, Cd.Word32>, c => d => Con{c, d}, x, y, as, bs, word.is(x, y, K.and.l(Word.eq(x, y), Words.eq(as, bs), h)), words.is(as, bs, K.and.r(Word.eq(x, y), Words.eq(as, bs), h)))

def words.refl(xs: List<&2, Cd.Word32>) -> {Words.eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +as}:
      K.and.i(Word.eq(x, x), Words.eq(as, as), word.refl(x), words.refl(as))

def body.is(a: Cd.Body, b: Cd.Body, +h: {Body.eq(a, b) == True{} : Bool}) -> {a == b : Cd.Body}:
  match a b:
    case Cd.Body{+f, +k, +m, +ws} Cd.Body{+g, +l, +n, +vs}:
      +h1 = K.and.r(Nt.Fn.is_eq(f, g), Nat.is_eq(k, l) && (U32.is_eq(m, n) && Words.eq(ws, vs)), h)
      +h2 = K.and.r(Nat.is_eq(k, l), U32.is_eq(m, n) && Words.eq(ws, vs), h1)
      %Ns.fn.eq(f, g, K.and.l(Nt.Fn.is_eq(f, g), Nat.is_eq(k, l) && (U32.is_eq(m, n) && Words.eq(ws, vs)), h)) : {Cd.Body{f, k, m, ws} == Cd.Body{_, l, n, vs} : Cd.Body}
      %K.eq.nat(k, l, K.and.l(Nat.is_eq(k, l), U32.is_eq(m, n) && Words.eq(ws, vs), h1)) : {Cd.Body{f, k, m, ws} == Cd.Body{f, _, n, vs} : Cd.Body}
      %U.u32.eq(m, n, K.and.l(U32.is_eq(m, n), Words.eq(ws, vs), h2)) : {Cd.Body{f, k, m, ws} == Cd.Body{f, k, _, vs} : Cd.Body}
      %words.is(ws, vs, K.and.r(U32.is_eq(m, n), Words.eq(ws, vs), h2)) : {Cd.Body{f, k, m, ws} == Cd.Body{f, k, m, _} : Cd.Body}
      {==}

def body.refl(a: Cd.Body) -> {Body.eq(a, a) == True{} : Bool}:
  match a:
    case Cd.Body{+f, +k, +m, +ws}:
      K.and.i(Nt.Fn.is_eq(f, f), Nat.is_eq(k, k) && (U32.is_eq(m, m) && Words.eq(ws, ws)), Ns.fn.refl(f),
        K.and.i(Nat.is_eq(k, k), U32.is_eq(m, m) && Words.eq(ws, ws), K.eq.refl(k), K.and.i(U32.is_eq(m, m), Words.eq(ws, ws), Np.u32.refl(m), words.refl(ws))))

# One function less
# -----------------

def Less(here: Bool, b: Cd.Body, rest: Fns(), more: Fns()) -> Fns():
  match here:
    case True{}:
      rest
    case False{}:
      Con{b, more}

# xs without the first a
def Del(+a: Cd.Body, xs: Fns()) -> Fns():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+b, +rest}:
      Less(Body.eq(a, b), b, rest, Del(a, rest))

def del.keep(c: Bool, +b: Cd.Body, +x: Fns(), +y: Fns(), +dx: Fns(), +dy: Fns(), h: Ord(x, y), g: Ord(dx, dy)) -> Ord(Less(c, b, x, dx), Less(c, b, y, dy)):
  match c:
    case True{}:
      h
    case False{}:
      cons(b, dx, dy, g)

def del.swap(c: Bool, d: Bool, +a: Cd.Body, +x: Cd.Body, +y: Cd.Body, +z: Fns(), +ec: {Body.eq(a, x) == c : Bool}, +ed: {Body.eq(a, y) == d : Bool}) ->
  Ord(Less(c, x, Con{y, z}, Less(d, y, z, Del(a, z))), Less(d, y, Con{x, z}, Less(c, x, z, Del(a, z)))):
  match c d:
    case True{} True{}:
      %body.is(a, x, ec) : Ord(Con{y, z}, Con{_, z})
      %body.is(a, y, ed) : Ord(Con{_, z}, Con{a, z})
      refl(Con{a, z})
    case True{} False{}:
      refl(Con{y, z})
    case False{} True{}:
      refl(Con{x, z})
    case False{} False{}:
      swap(x, y, Del(a, z))

def del(-xs: Fns(), -ys: Fns(), +a: Cd.Body, h: Ord(xs, ys)) -> Ord(Del(a, xs), Del(a, ys)):
  match h:
    case Re.Order.same{e}:
      %e : Ord(Del(a, xs), Del(a, _))
      refl(Del(a, xs))
    case Re.Order.keep{+b, +x, +y, left, right, +rest}:
      %Equal.sym(Fns(), xs, Con{b, x}, left) : Ord(Del(a, _), Del(a, ys))
      %Equal.sym(Fns(), ys, Con{b, y}, right) : Ord(Del(a, Con{b, x}), Del(a, _))
      del.keep(Body.eq(a, b), b, x, y, Del(a, x), Del(a, y), rest, del(x, y, a, rest))
    case Re.Order.swap{+b, +c, +z, left, right}:
      %Equal.sym(Fns(), xs, Con{b, Con{c, z}}, left) : Ord(Del(a, _), Del(a, ys))
      %Equal.sym(Fns(), ys, Con{c, Con{b, z}}, right) : Ord(Del(a, Con{b, Con{c, z}}), Del(a, _))
      del.swap(Body.eq(a, b), Body.eq(a, c), a, b, c, z, {==}, {==})
    case Re.Order.then{+mid, first, last}:
      Re.Order.then{Del(a, mid), del(xs, mid, a, first), del(mid, ys, a, last)}

def cancel.one(+a: Cd.Body, +xs: Fns(), +ys: Fns(), h: Ord(Con{a, xs}, Con{a, ys})) -> Ord(xs, ys):
  %body.refl(a) : Ord(Less(_, a, xs, Del(a, xs)), ys)
  %body.refl(a) : Ord(Del(a, Con{a, xs}), Less(_, a, ys, Del(a, ys)))
  del(Con{a, xs}, Con{a, ys}, a, h)

# FACT: what is the same after the same functions is the same
def cancel(as: Fns(), +xs: Fns(), +ys: Fns(), h: Ord(Cat(as, xs), Cat(as, ys))) -> Ord(xs, ys):
  match as:
    case Nil{}:
      h
    case Con{+a, +rest}:
      cancel(rest, xs, ys, cancel.one(a, Cat(rest, xs), Cat(rest, ys), h))
