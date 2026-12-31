# A number for each state of a run
# ================================
#
# A state is the variables and the picture of the buffers. Key gives it a number. LEMMA keeps: a code changes neither how many variables there are nor the sizes of the buffers. LEMMA same: states with as many variables and the same number are the same
# state, also when the buffers of one are longer. LEMMA small: the number is below Most, which knows only how many variables there are: no buffer has more words than a U32 can say.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/count_states.bend as Co
import ../../../../Shared/proofs/bits.bend as B
import ../../Model/shared/memory.bend as Mm
import ../impl.bend as Sh
import ../../Machine/proofs/writes.bend as W
import ./meaning.bend as Me
import ./picture.bend as P

def Vs() -> Data:
  List<&2, U32>

def Len(-A: Data, xs: List<&2, A>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, r}:
      1n+Len(A, r)

# What stays
# ----------

def Sizes(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2({W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>}, K.P2({W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, K.P2({W.Size(u, 2) == W.Size(v, 2) : Maybe<&2, U32>}, {W.Size(u, 3) == W.Size(v, 3) : Maybe<&2, U32>})))

def Shape(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  K.P2({Len(U32, ws) == Len(U32, vs) : Nat}, Sizes(v, u))

def Keeps(+vs: Vs(), +v: Mm.Buffers, m: Maybe<&2, Me.St>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Me.St{+ws, +u}}:
      Shape(vs, v, ws, u)

def shape.refl(+vs: Vs(), +v: Mm.Buffers) -> Shape(vs, v, vs, v):
  ({==}, ({==}, ({==}, ({==}, {==}))))

def shape.then(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xs: Vs(), +t: Mm.Buffers, a: Shape(vs, v, ws, u), b: Shape(ws, u, xs, t)) -> Shape(vs, v, xs, t):
  (l, (s0, (s1, (s2, s3)))) = a
  (m, (t0, (t1, (t2, t3)))) = b
  (Equal.trans(Nat, Len(U32, xs), Len(U32, ws), Len(U32, vs), m, l), (Equal.trans(Maybe<&2, U32>, W.Size(t, 0), W.Size(u, 0), W.Size(v, 0), t0, s0), (Equal.trans(Maybe<&2, U32>, W.Size(t, 1), W.Size(u, 1), W.Size(v, 1), t1, s1),
    (Equal.trans(Maybe<&2, U32>, W.Size(t, 2), W.Size(u, 2), W.Size(v, 2), t2, s2), Equal.trans(Maybe<&2, U32>, W.Size(t, 3), W.Size(u, 3), W.Size(v, 3), t3, s3)))))

def shape.back(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, a: Shape(vs, v, ws, u)) -> Shape(ws, u, vs, v):
  (l, (s0, (s1, (s2, s3)))) = a
  (Equal.sym(Nat, Len(U32, ws), Len(U32, vs), l), (Equal.sym(Maybe<&2, U32>, W.Size(u, 0), W.Size(v, 0), s0), (Equal.sym(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), s1), (Equal.sym(Maybe<&2, U32>, W.Size(u, 2), W.Size(v, 2), s2), Equal.sym(Maybe<&2, U32>, W.Size(u, 3), W.Size(v, 3), s3)))))

def after(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, a: Shape(vs, v, ws, u), m: Maybe<&2, Me.St>, h: Keeps(ws, u, m)) -> Keeps(vs, v, m):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+xs, +t}}:
      shape.then(vs, v, ws, u, xs, t, a, h)

def with.if(b: Bool, +x: U32, +y: U32, +r: Vs(), +l: Vs(), h: {Len(U32, l) == Len(U32, r) : Nat}) -> {Len(U32, Bool.pick(Vs(), b, Con{x, r}, Con{y, l})) == 1n+Len(U32, r) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, z => 1n+z, Len(U32, l), Len(U32, r), h)

def with.len(xs: Vs(), +i: U32, +j: U32, +x: U32) -> {Len(U32, Me.With(U32, xs, i, j, x)) == Len(U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      with.if(U32.is_eq(j, i), x, y, r, Me.With(U32, r, i, U32.inc(j), x), with.len(r, i, U32.inc(j), x))

def with.shape(+vs: Vs(), +v: Mm.Buffers, +i: U32, +x: U32) -> Shape(vs, v, Me.With(U32, vs, i, 0, x), v):
  (with.len(vs, i, 0, x), ({==}, ({==}, ({==}, {==}))))

def write.shape(+vs: Vs(), +v: Mm.Buffers, +b: U32, +j: U32, +x: U32, +u: Mm.Buffers, +h: {Me.Write(v, b, j, x) == Some{u} : Maybe<&2, Mm.Buffers>}) -> Shape(vs, v, vs, u):
  ({==}, (W.size(v, b, j, x, u, 0, h), (W.size(v, b, j, x, u, 1, h), (W.size(v, b, j, x, u, 2, h), W.size(v, b, j, x, u, 3, h)))))

def keep.bind(a: Maybe<&2, U32>, +vs: Vs(), +v: Mm.Buffers, -f: U32 -> Maybe<&2, Me.St>, h: @+x: U32 -> Keeps(vs, v, f(x))) -> Keeps(vs, v, Maybe.bind(&2, U32, Me.St, a, f)):
  match a:
    case None{}:
      Unit{}
    case Some{+x}:
      h(x)

def keep.write(a: Maybe<&2, Mm.Buffers>, +vs: Vs(), +v: Mm.Buffers, +b: U32, +j: U32, +x: U32, f: Mm.Buffers -> Maybe<&2, Me.St>, e: {Me.Write(v, b, j, x) == a : Maybe<&2, Mm.Buffers>}, h: @+u: Mm.Buffers -> Keeps(vs, u, f(u))) -> Keeps(vs, v, Maybe.bind(&2, Mm.Buffers, Me.St, a, f)):
  match a:
    case None{}:
      Unit{}
    case Some{+u}:
      after(vs, v, vs, u, write.shape(vs, v, b, j, x, u, e), f(u), h(u))

def keep.then(m: Maybe<&2, Me.St>, +vs: Vs(), +v: Mm.Buffers, f: Vs() -> Mm.Buffers -> Maybe<&2, Me.St>, k: Keeps(vs, v, m), h: @+ws: Vs() -> @+u: Mm.Buffers -> Keeps(ws, u, f(ws)(u))) -> Keeps(vs, v, Me.St.then(m, f)):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +u}}:
      after(vs, v, ws, u, k, f(ws)(u), h(ws)(u))

def keep.pick(b: Bool, +vs: Vs(), +v: Mm.Buffers, -x: Maybe<&2, Me.St>, -y: Maybe<&2, Me.St>, p: Keeps(vs, v, x), q: Keeps(vs, v, y)) -> Keeps(vs, v, Bool.pick(Maybe<&2, Me.St>, b, x, y)):
  match b:
    case True{}:
      p
    case False{}:
      q

# LEMMA
def keeps(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> Keeps(vs, v, Me.Code.run(c, n, k, i, vs, v)):
  match c:
    case Sh.Code.end{}:
      shape.refl(vs, v)
    case Sh.Code.set{+y, +e, +d}:
      keep.bind(Me.Exp.eval(e, n, vs, v), vs, v, x => Me.Code.run(d, n, k, i, Me.With(U32, vs, y, 0, x), v), +x => after(vs, v, Me.With(U32, vs, y, 0, x), v, with.shape(vs, v, y, x), Me.Code.run(d, n, k, i, Me.With(U32, vs, y, 0, x), v), keeps(d, n, k, i, Me.With(U32, vs, y, 0, x), v)))
    case Sh.Code.put{+b, +at, +e, +d}:
      keep.bind(Me.Exp.eval(at, n, vs, v), vs, v, +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), u => Me.Code.run(d, n, k, i, vs, u))),
        +j => keep.bind(Me.Exp.eval(e, n, vs, v), vs, v, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), u => Me.Code.run(d, n, k, i, vs, u)),
          +x => keep.write(Me.Write(v, b, j, x), vs, v, b, j, x, u => Me.Code.run(d, n, k, i, vs, u), {==}, +u => keeps(d, n, k, i, vs, u))))
    case Sh.Code.if{+t, +a, +b, +d}:
      keep.bind(Me.Exp.eval(t, n, vs, v), vs, v, x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), ws => u => Me.Code.run(d, n, k, i, ws, u)),
        +x => keep.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), vs, v, ws => u => Me.Code.run(d, n, k, i, ws, u),
          keep.pick(U32.is_ne(x, 0), vs, v, Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v), keeps(a, n, k, i, vs, v), keeps(b, n, k, i, vs, v)), +ws => +u => keeps(d, n, k, i, ws, u)))
    case Sh.Code.switch{+e, +cs, +d}:
      keep.bind(Me.Exp.eval(e, n, vs, v), vs, v, x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, v), ws => u => Me.Code.run(d, n, k, i, ws, u)),
        +x => keep.then(Me.Code.run(cs, n, x, 0, vs, v), vs, v, ws => u => Me.Code.run(d, n, k, i, ws, u), keeps(cs, n, x, 0, vs, v), +ws => +u => keeps(d, n, k, i, ws, u)))
    case Sh.Code.case{+a, +cs}:
      keep.pick(U32.is_eq(i, k), vs, v, Me.Code.run(a, n, k, i, vs, v), Me.Code.run(cs, n, k, U32.inc(i), vs, v), keeps(a, n, k, i, vs, v), keeps(cs, n, k, U32.inc(i), vs, v))

# Digits
# ------

def Two(w: Nat) -> Nat:
  match w:
    case 0n:
      1n
    case 1n+(+p):
      Nat.add(Two(p), Two(p))

def double.add(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.double(p), Nat.add(p, 1n+p), Equal.trans(Nat, 1n+Nat.double(p), 1n+Nat.add(p, p), Nat.add(p, 1n+p), Equal.cong(Nat, Nat, z => 1n+z, Nat.double(p), Nat.add(p, p), double.add(p)), Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p))))

def word.small(w: Nat, x: Word(w)) -> Co.Le(1n+N.to(w, x), Two(w)):
  match w x:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +t}:
      +i = {word.small(p, t) : Co.Le(1n+N.to(p, t), Two(p))}
      %Equal.sym(Nat, Nat.double(N.to(p, t)), Nat.add(N.to(p, t), N.to(p, t)), double.add(N.to(p, t))) : Co.Le(2n+_, Nat.add(Two(p), Two(p)))
      %K.add.succ(1n+N.to(p, t), N.to(p, t)) : Co.Le(_, Nat.add(Two(p), Two(p)))
      B.le.add2(1n+N.to(p, t), 1n+N.to(p, t), Two(p), Two(p), i, i)
    case 1n+(+p) WCon{False{}, +t}:
      +i = {word.small(p, t) : Co.Le(1n+N.to(p, t), Two(p))}
      %Equal.sym(Nat, Nat.double(N.to(p, t)), Nat.add(N.to(p, t), N.to(p, t)), double.add(N.to(p, t))) : Co.Le(1n+_, Nat.add(Two(p), Two(p)))
      B.le.add2(1n+N.to(p, t), N.to(p, t), Two(p), Two(p), i, K.le.trans(N.to(p, t), 1n+N.to(p, t), Two(p), K.le.succ(N.to(p, t), N.to(p, t), K.le.refl(N.to(p, t))), i))

# a word, and no word
def Digit(m: Maybe<&2, U32>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{x}:
      1n+U32.to_nat(x)

def Base() -> Nat:
  1n+Two(32n)

def nat.small(x: U32) -> Co.Le(1n+U32.to_nat(x), Two(32n)):
  match x:
    case U32{+w}:
      word.small(32n, w)

def digit.le(+t: Nat, m: Maybe<&2, U32>, h: @+x: U32 -> Co.Le(1n+U32.to_nat(x), t)) -> Co.Le(1n+Digit(m), 1n+t):
  match m:
    case None{}:
      K.le.of_zero(t)
    case Some{+x}:
      h(x)

def digit.small(m: Maybe<&2, U32>) -> Co.Le(1n+Digit(m), Base()):
  digit.le(Two(32n), m, +x => nat.small(x))

def nat.inj(+x: U32, +y: U32, h: {U32.to_nat(x) == U32.to_nat(y) : Nat}) -> {x == y : U32}:
  %Equal.sym(U32, y, Gr.U(U32.to_nat(y)), Dv.U32.nat(y)) : {x == _ : U32}
  %h : {x == Gr.U(_) : U32}
  Dv.U32.nat(x)

def digit.inj(a: Maybe<&2, U32>, b: Maybe<&2, U32>, h: {Digit(a) == Digit(b) : Nat}) -> {a == b : Maybe<&2, U32>}:
  match a b:
    case None{} None{}:
      {==}
    case Some{+x} Some{+y}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, x, y, nat.inj(x, y, K.succ.inj(U32.to_nat(x), U32.to_nat(y), h)))
    case None{} Some{+y}:
      K.zero.succ({None{} == Some{y} : Maybe<&2, U32>}, U32.to_nat(y), h)
    case Some{+x} None{}:
      K.zero.succ({Some{x} == None{} : Maybe<&2, U32>}, U32.to_nat(x), Equal.sym(Nat, 1n+U32.to_nat(x), 0n, h))

# the digits of the words, and then those of ds
def Digits(ws: P.Ws(), ds: Co.Ns()) -> Co.Ns():
  match ws:
    case Nil{}:
      ds
    case Con{w, r}:
      Con{Digit(w), Digits(r, ds)}

def Some.all(vs: Vs()) -> P.Ws():
  match vs:
    case Nil{}:
      Nil{}
    case Con{x, r}:
      Con{Some{x}, Some.all(r)}

def Pic.ws(q: P.Pic) -> P.Ws():
  match q:
    case P.Pic.none{}:
      Nil{}
    case P.Pic.some{_, ws}:
      ws

def At(+v: Mm.Buffers, +b: U32) -> P.Ws():
  Pic.ws(P.Pic.of(Mm.Buffers.at(v, b)))

# t digits: those of the words, and then 0
def Pads(t: Nat, ws: P.Ws(), ds: Co.Ns()) -> Co.Ns():
  match t ws:
    case 0n _:
      ds
    case 1n+p Nil{}:
      Con{0n, Pads(p, Nil{}, ds)}
    case 1n+p Con{w, r}:
      Con{Digit(w), Pads(p, r, ds)}

# the sizes of the buffers
def Sizes.ws(+v: Mm.Buffers) -> P.Ws():
  [W.Size(v, 0), W.Size(v, 1), W.Size(v, 2), W.Size(v, 3)]

def Words.ds(+t: Nat, +v: Mm.Buffers) -> Co.Ns():
  Pads(t, At(v, 0), Pads(t, At(v, 1), Pads(t, At(v, 2), Pads(t, At(v, 3), Nil{}))))

# t: no buffer has more words
def State(+t: Nat, +vs: Vs(), +v: Mm.Buffers) -> Co.Ns():
  Digits(Sizes.ws(v), Digits(Some.all(vs), Words.ds(t, v)))

# the number of a state
def Key(+t: Nat, +vs: Vs(), +v: Mm.Buffers) -> Nat:
  Co.Code(State(t, vs, v), Base())

def digits.small(ws: P.Ws(), +ds: Co.Ns(), h: Co.Digits(ds, Base())) -> Co.Digits(Digits(ws, ds), Base()):
  match ws:
    case Nil{}:
      h
    case Con{+w, +r}:
      (digit.small(w), digits.small(r, ds, h))

def pads.small(t: Nat, ws: P.Ws(), +ds: Co.Ns(), +z: Co.Le(1n, Base()), h: Co.Digits(ds, Base())) -> Co.Digits(Pads(t, ws, ds), Base()):
  match t ws:
    case 0n _:
      h
    case 1n+(+p) Nil{}:
      (z, pads.small(p, Nil{}, ds, z, h))
    case 1n+(+p) Con{+w, +r}:
      (digit.small(w), pads.small(p, r, ds, z, h))

def state.small(+t: Nat, +vs: Vs(), +v: Mm.Buffers) -> Co.Digits(State(t, vs, v), Base()):
  +z = {digit.small(None{}) : Co.Le(1n, Base())}
  +d3 = Pads(t, At(v, 3), Nil{})
  +d2 = Pads(t, At(v, 2), d3)
  +d1 = Pads(t, At(v, 1), d2)
  digits.small(Sizes.ws(v), Digits(Some.all(vs), Words.ds(t, v)), digits.small(Some.all(vs), Words.ds(t, v), pads.small(t, At(v, 0), d1, z, pads.small(t, At(v, 1), d2, z, pads.small(t, At(v, 2), d3, z, pads.small(t, At(v, 3), Nil{}, z, Unit{}))))))

def digits.len(ws: P.Ws(), +ds: Co.Ns()) -> {Co.Len(Digits(ws, ds)) == Nat.add(Len(P.MU(), ws), Co.Len(ds)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, Co.Len(Digits(r, ds)), Nat.add(Len(P.MU(), r), Co.Len(ds)), digits.len(r, ds))

# Two states
# ----------

def head(+d: Nat, ds: Co.Ns()) -> Nat:
  match ds:
    case Nil{}:
      d
    case Con{x, _}:
      x

def tail(ds: Co.Ns()) -> Co.Ns():
  match ds:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def one(ws: P.Ws()) -> P.MU():
  match ws:
    case Nil{}:
      None{}
    case Con{w, _}:
      w

def rest(ws: P.Ws()) -> P.Ws():
  match ws:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def split.con(+a: P.MU(), +b: P.MU(), +r: P.Ws(), +q: P.Ws(), -ds: Co.Ns(), -es: Co.Ns(), e: {Digit(a) == Digit(b) : Nat}, h: K.P2({r == q : P.Ws()}, {ds == es : Co.Ns()})) -> K.P2({Con{a, r} == Con{b, q} : P.Ws()}, {ds == es : Co.Ns()}):
  (x, y) = h
  ((%digit.inj(a, b, e) : {Con{a, r} == Con{_, q} : P.Ws()}; Equal.cong(P.Ws(), P.Ws(), l => Con{a, l}, r, q, x)), y)

def split(xs: P.Ws(), ys: P.Ws(), +ds: Co.Ns(), +es: Co.Ns(), l: {Len(P.MU(), xs) == Len(P.MU(), ys) : Nat}, +h: {Digits(xs, ds) == Digits(ys, es) : Co.Ns()}) -> K.P2({xs == ys : P.Ws()}, {ds == es : Co.Ns()}):
  match xs ys:
    case Nil{} Nil{}:
      ({==}, h)
    case Con{+a, +r} Con{+b, +q}:
      split.con(a, b, r, q, ds, es, Equal.cong(Co.Ns(), Nat, z => head(0n, z), Con{Digit(a), Digits(r, ds)}, Con{Digit(b), Digits(q, es)}, h),
        split(r, q, ds, es, K.succ.inj(Len(P.MU(), r), Len(P.MU(), q), l), Equal.cong(Co.Ns(), Co.Ns(), z => tail(z), Con{Digit(a), Digits(r, ds)}, Con{Digit(b), Digits(q, es)}, h)))
    case Nil{} Con{+b, +q}:
      K.zero.succ(K.P2({Nil{} == Con{b, q} : P.Ws()}, {ds == es : Co.Ns()}), Len(P.MU(), q), l)
    case Con{+a, +r} Nil{}:
      K.zero.succ(K.P2({Con{a, r} == Nil{} : P.Ws()}, {ds == es : Co.Ns()}), Len(P.MU(), r), Equal.sym(Nat, 1n+Len(P.MU(), r), 0n, l))

def rest.of(+a: Co.Ns(), +b: Co.Ns(), +x: Nat, +y: Nat, h: {Con{x, a} == Con{y, b} : Co.Ns()}) -> {a == b : Co.Ns()}:
  Equal.cong(Co.Ns(), Co.Ns(), z => tail(z), Con{x, a}, Con{y, b}, h)

def pads.split(t: Nat, xs: P.Ws(), ys: P.Ws(), +ds: Co.Ns(), +es: Co.Ns(), l: {Len(P.MU(), xs) == Len(P.MU(), ys) : Nat}, k: Co.Le(Len(P.MU(), xs), t), +h: {Pads(t, xs, ds) == Pads(t, ys, es) : Co.Ns()}) -> K.P2({xs == ys : P.Ws()}, {ds == es : Co.Ns()}):
  match t xs ys:
    case 0n Nil{} Nil{}:
      ({==}, h)
    case 0n Con{+a, +r} +ys:
      K.ff(K.P2({Con{a, r} == ys : P.Ws()}, {ds == es : Co.Ns()}), k)
    case 1n+(+p) Nil{} Nil{}:
      pads.split(p, Nil{}, Nil{}, ds, es, {==}, K.le.of_zero(p), rest.of(Pads(p, Nil{}, ds), Pads(p, Nil{}, es), 0n, 0n, h))
    case 1n+(+p) Con{+a, +r} Con{+b, +q}:
      split.con(a, b, r, q, ds, es, Equal.cong(Co.Ns(), Nat, z => head(0n, z), Con{Digit(a), Pads(p, r, ds)}, Con{Digit(b), Pads(p, q, es)}, h),
        pads.split(p, r, q, ds, es, K.succ.inj(Len(P.MU(), r), Len(P.MU(), q), l), k, rest.of(Pads(p, r, ds), Pads(p, q, es), Digit(a), Digit(b), h)))
    case _ Nil{} Con{+b, +q}:
      K.zero.succ(K.P2({Nil{} == Con{b, q} : P.Ws()}, {ds == es : Co.Ns()}), Len(P.MU(), q), l)
    case _ Con{+a, +r} Nil{}:
      K.zero.succ(K.P2({Con{a, r} == Nil{} : P.Ws()}, {ds == es : Co.Ns()}), Len(P.MU(), r), Equal.sym(Nat, 1n+Len(P.MU(), r), 0n, l))

def words.len(n: Nat, +d: Mm.Buffer) -> {Len(P.MU(), P.Words(n, d)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, Len(P.MU(), P.Words(p, d)), p, words.len(p, d))

def Size.nat(m: Maybe<&2, U32>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{n}:
      U32.to_nat(n)

def pic.len(a: Maybe<&2, Mm.Buffer>) -> {Len(P.MU(), Pic.ws(P.Pic.of(a))) == Size.nat(W.Size.of(a)) : Nat}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      words.len(U32.to_nat(Mm.Buffer.size(d)), d)

def size.of(a: Maybe<&2, Mm.Buffer>) -> {W.Size.of(a) == Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), a) : Maybe<&2, U32>}:
  match a:
    case None{}:
      {==}
    case Some{_}:
      {==}

def at.len(+v: Mm.Buffers, +b: U32) -> {Len(P.MU(), At(v, b)) == Size.nat(W.Size(v, b)) : Nat}:
  %size.of(Mm.Buffers.at(v, b)) : {Len(P.MU(), At(v, b)) == Size.nat(_) : Nat}
  pic.len(Mm.Buffers.at(v, b))

def at.same(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, e: {W.Size(u, b) == W.Size(v, b) : Maybe<&2, U32>}) -> {Len(P.MU(), At(u, b)) == Len(P.MU(), At(v, b)) : Nat}:
  Equal.trans(Nat, Len(P.MU(), At(u, b)), Size.nat(W.Size(u, b)), Len(P.MU(), At(v, b)), at.len(u, b), Equal.trans(Nat, Size.nat(W.Size(u, b)), Size.nat(W.Size(v, b)), Len(P.MU(), At(v, b)), Equal.cong(Maybe<&2, U32>, Nat, z => Size.nat(z), W.Size(u, b), W.Size(v, b), e),
    Equal.sym(Nat, Len(P.MU(), At(v, b)), Size.nat(W.Size(v, b)), at.len(v, b))))

# a picture is its size and its words
def Pic.make(m: Maybe<&2, U32>, ws: P.Ws()) -> P.Pic:
  match m:
    case None{}:
      P.Pic.none{}
    case Some{n}:
      P.Pic.some{n, ws}

def pic.make(a: Maybe<&2, Mm.Buffer>) -> {P.Pic.of(a) == Pic.make(W.Size.of(a), Pic.ws(P.Pic.of(a))) : P.Pic}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      {==}

def pic.same(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, e: {W.Size(u, b) == W.Size(v, b) : Maybe<&2, U32>}, w: {At(u, b) == At(v, b) : P.Ws()}) -> {P.Pic.of(Mm.Buffers.at(u, b)) == P.Pic.of(Mm.Buffers.at(v, b)) : P.Pic}:
  %Equal.sym(P.Pic, P.Pic.of(Mm.Buffers.at(u, b)), Pic.make(W.Size.of(Mm.Buffers.at(u, b)), At(u, b)), pic.make(Mm.Buffers.at(u, b))) : {_ == P.Pic.of(Mm.Buffers.at(v, b)) : P.Pic}
  %Equal.sym(P.Pic, P.Pic.of(Mm.Buffers.at(v, b)), Pic.make(W.Size.of(Mm.Buffers.at(v, b)), At(v, b)), pic.make(Mm.Buffers.at(v, b))) : {Pic.make(W.Size.of(Mm.Buffers.at(u, b)), At(u, b)) == _ : P.Pic}
  %w : {Pic.make(W.Size.of(Mm.Buffers.at(u, b)), At(u, b)) == Pic.make(W.Size.of(Mm.Buffers.at(v, b)), _) : P.Pic}
  Equal.cong(Maybe<&2, U32>, P.Pic, z => Pic.make(z, At(u, b)), W.Size.of(Mm.Buffers.at(u, b)), W.Size.of(Mm.Buffers.at(v, b)), Equal.trans(Maybe<&2, U32>, W.Size.of(Mm.Buffers.at(u, b)), W.Size(u, b), W.Size.of(Mm.Buffers.at(v, b)), size.of(Mm.Buffers.at(u, b)),
    Equal.trans(Maybe<&2, U32>, W.Size(u, b), W.Size(v, b), W.Size.of(Mm.Buffers.at(v, b)), e, Equal.sym(Maybe<&2, U32>, W.Size.of(Mm.Buffers.at(v, b)), W.Size(v, b), size.of(Mm.Buffers.at(v, b))))))

# How many digits a state has. n: how many variables there are
def Room(+t: Nat, +n: Nat) -> Nat:
  4n+Nat.add(n, Nat.add(t, Nat.add(t, Nat.add(t, Nat.add(t, 0n)))))

def Most(+t: Nat, +n: Nat) -> Nat:
  Co.Pow(Base(), Room(t, n))

def some.all.len(vs: Vs()) -> {Len(P.MU(), Some.all(vs)) == Len(U32, vs) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, Len(P.MU(), Some.all(r)), Len(U32, r), some.all.len(r))

def some.len(+ws: Vs(), +vs: Vs(), l: {Len(U32, ws) == Len(U32, vs) : Nat}) -> {Len(P.MU(), Some.all(ws)) == Len(P.MU(), Some.all(vs)) : Nat}:
  Equal.trans(Nat, Len(P.MU(), Some.all(ws)), Len(U32, ws), Len(P.MU(), Some.all(vs)), some.all.len(ws), Equal.trans(Nat, Len(U32, ws), Len(U32, vs), Len(P.MU(), Some.all(vs)), l, Equal.sym(Nat, Len(P.MU(), Some.all(vs)), Len(U32, vs), some.all.len(vs))))

def Get(+d: U32, w: P.MU()) -> U32:
  match w:
    case None{}:
      d
    case Some{x}:
      x

def first(ws: P.Ws()) -> U32:
  match ws:
    case Nil{}:
      0
    case Con{w, _}:
      Get(0, w)

def some.con(+x: U32, +y: U32, +r: Vs(), +q: Vs(), a: {x == y : U32}, b: {r == q : Vs()}) -> {Con{x, r} == Con{y, q} : Vs()}:
  %a : {Con{x, r} == Con{_, q} : Vs()}
  Equal.cong(Vs(), Vs(), l => Con{x, l}, r, q, b)

def is.nil(ws: P.Ws()) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def some.inj(ws: Vs(), vs: Vs(), +h: {Some.all(ws) == Some.all(vs) : P.Ws()}) -> {ws == vs : Vs()}:
  match ws vs:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +r} Con{+y, +q}:
      some.con(x, y, r, q, Equal.cong(P.Ws(), U32, z => first(z), Con{Some{x}, Some.all(r)}, Con{Some{y}, Some.all(q)}, h), some.inj(r, q, Equal.cong(P.Ws(), P.Ws(), z => rest(z), Con{Some{x}, Some.all(r)}, Con{Some{y}, Some.all(q)}, h)))
    case Nil{} Con{+y, +q}:
      K.ft({Nil{} == Con{y, q} : Vs()}, Equal.cong(P.Ws(), Bool, z => is.nil(z), Nil{}, Con{Some{y}, Some.all(q)}, h))
    case Con{+x, +r} Nil{}:
      K.ff({Con{x, r} == Nil{} : Vs()}, Equal.cong(P.Ws(), Bool, z => is.nil(z), Con{Some{x}, Some.all(r)}, Nil{}, h))

def four(+v: Mm.Buffers, +u: Mm.Buffers, a: {P.Pic.of(Mm.Buffers.at(u, 0)) == P.Pic.of(Mm.Buffers.at(v, 0)) : P.Pic}, b: {P.Pic.of(Mm.Buffers.at(u, 1)) == P.Pic.of(Mm.Buffers.at(v, 1)) : P.Pic}, c: {P.Pic.of(Mm.Buffers.at(u, 2)) == P.Pic.of(Mm.Buffers.at(v, 2)) : P.Pic},
  d: {P.Pic.of(Mm.Buffers.at(u, 3)) == P.Pic.of(Mm.Buffers.at(v, 3)) : P.Pic}) -> {P.Pics.of(u) == P.Pics.of(v) : P.Pics}:
  %a : {P.Pics.of(u) == P.Pics{_, P.Pic.of(Mm.Buffers.at(v, 1)), P.Pic.of(Mm.Buffers.at(v, 2)), P.Pic.of(Mm.Buffers.at(v, 3))} : P.Pics}
  %b : {P.Pics.of(u) == P.Pics{P.Pic.of(Mm.Buffers.at(u, 0)), _, P.Pic.of(Mm.Buffers.at(v, 2)), P.Pic.of(Mm.Buffers.at(v, 3))} : P.Pics}
  %c : {P.Pics.of(u) == P.Pics{P.Pic.of(Mm.Buffers.at(u, 0)), P.Pic.of(Mm.Buffers.at(u, 1)), _, P.Pic.of(Mm.Buffers.at(v, 3))} : P.Pics}
  %d : {P.Pics.of(u) == P.Pics{P.Pic.of(Mm.Buffers.at(u, 0)), P.Pic.of(Mm.Buffers.at(u, 1)), P.Pic.of(Mm.Buffers.at(u, 2)), _} : P.Pics}
  {==}

def pads.len(t: Nat, ws: P.Ws(), +ds: Co.Ns(), +n: Nat, +h: {Co.Len(ds) == n : Nat}) -> {Co.Len(Pads(t, ws, ds)) == Nat.add(t, n) : Nat}:
  match t ws:
    case 0n _:
      h
    case 1n+(+p) Nil{}:
      Equal.cong(Nat, Nat, z => 1n+z, Co.Len(Pads(p, Nil{}, ds)), Nat.add(p, n), pads.len(p, Nil{}, ds, n, h))
    case 1n+(+p) Con{+w, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, Co.Len(Pads(p, r, ds)), Nat.add(p, n), pads.len(p, r, ds, n, h))

def words.ds.len(+t: Nat, +v: Mm.Buffers) -> {Co.Len(Words.ds(t, v)) == Nat.add(t, Nat.add(t, Nat.add(t, Nat.add(t, 0n)))) : Nat}:
  +d3 = Pads(t, At(v, 3), Nil{})
  +d2 = Pads(t, At(v, 2), d3)
  +n3 = Nat.add(t, 0n)
  +n2 = Nat.add(t, n3)
  pads.len(t, At(v, 0), Pads(t, At(v, 1), d2), Nat.add(t, n2), pads.len(t, At(v, 1), d2, n2, pads.len(t, At(v, 2), d3, n3, pads.len(t, At(v, 3), Nil{}, 0n, {==}))))

def state.len(+t: Nat, +vs: Vs(), +v: Mm.Buffers) -> {Co.Len(State(t, vs, v)) == Room(t, Len(U32, vs)) : Nat}:
  +m = Nat.add(t, Nat.add(t, Nat.add(t, Nat.add(t, 0n))))
  %some.all.len(vs) : {Co.Len(State(t, vs, v)) == 4n+Nat.add(_, m) : Nat}
  %words.ds.len(t, v) : {Co.Len(State(t, vs, v)) == 4n+Nat.add(Len(P.MU(), Some.all(vs)), _) : Nat}
  Equal.cong(Nat, Nat, z => 4n+z, Co.Len(Digits(Some.all(vs), Words.ds(t, v))), Nat.add(Len(P.MU(), Some.all(vs)), Co.Len(Words.ds(t, v))), digits.len(Some.all(vs), Words.ds(t, v)))

def len.state(+t: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, l: {Len(U32, ws) == Len(U32, vs) : Nat}) -> {Co.Len(State(t, ws, u)) == Co.Len(State(t, vs, v)) : Nat}:
  K.trans3(Nat, Co.Len(State(t, ws, u)), Room(t, Len(U32, ws)), Room(t, Len(U32, vs)), Co.Len(State(t, vs, v)), state.len(t, ws, u), Equal.cong(Nat, Nat, z => Room(t, z), Len(U32, ws), Len(U32, vs), l), Equal.sym(Nat, Co.Len(State(t, vs, v)), Room(t, Len(U32, vs)), state.len(t, vs, v)))

# no buffer has more than t words
def Wide(+t: Nat) -> Type:
  @+x: U32 -> Co.Le(1n+U32.to_nat(x), t)

def size.wide(m: Maybe<&2, U32>, +t: Nat, h: Wide(t)) -> Co.Le(Size.nat(m), t):
  match m:
    case None{}:
      K.le.of_zero(t)
    case Some{+n}:
      K.le.trans(U32.to_nat(n), 1n+U32.to_nat(n), t, K.le.right(1n, U32.to_nat(n)), h(n))

def at.wide(+t: Nat, +v: Mm.Buffers, +b: U32, h: Wide(t)) -> Co.Le(Len(P.MU(), At(v, b)), t):
  %Equal.sym(Nat, Len(P.MU(), At(v, b)), Size.nat(W.Size(v, b)), at.len(v, b)) : Co.Le(_, t)
  size.wide(W.Size(v, b), t, h)

def wide() -> Wide(Two(32n)):
  +x => nat.small(x)

def sizes.of(+v: Mm.Buffers, +u: Mm.Buffers, +h: {Sizes.ws(u) == Sizes.ws(v) : P.Ws()}) -> Sizes(v, u):
  +h1 = {Equal.cong(P.Ws(), P.Ws(), z => rest(z), Sizes.ws(u), Sizes.ws(v), h) : {[W.Size(u, 1), W.Size(u, 2), W.Size(u, 3)] == [W.Size(v, 1), W.Size(v, 2), W.Size(v, 3)] : P.Ws()}}
  +h2 = {Equal.cong(P.Ws(), P.Ws(), z => rest(z), [W.Size(u, 1), W.Size(u, 2), W.Size(u, 3)], [W.Size(v, 1), W.Size(v, 2), W.Size(v, 3)], h1) : {[W.Size(u, 2), W.Size(u, 3)] == [W.Size(v, 2), W.Size(v, 3)] : P.Ws()}}
  +h3 = {Equal.cong(P.Ws(), P.Ws(), z => rest(z), [W.Size(u, 2), W.Size(u, 3)], [W.Size(v, 2), W.Size(v, 3)], h2) : {[W.Size(u, 3)] == [W.Size(v, 3)] : P.Ws()}}
  (Equal.cong(P.Ws(), P.MU(), z => one(z), Sizes.ws(u), Sizes.ws(v), h), (Equal.cong(P.Ws(), P.MU(), z => one(z), [W.Size(u, 1), W.Size(u, 2), W.Size(u, 3)], [W.Size(v, 1), W.Size(v, 2), W.Size(v, 3)], h1),
    (Equal.cong(P.Ws(), P.MU(), z => one(z), [W.Size(u, 2), W.Size(u, 3)], [W.Size(v, 2), W.Size(v, 3)], h2), Equal.cong(P.Ws(), P.MU(), z => one(z), [W.Size(u, 3)], [W.Size(v, 3)], h3))))

def same.of(+t: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +l: {Len(U32, ws) == Len(U32, vs) : Nat}, w0: Co.Le(Len(P.MU(), At(u, 0)), t), w1: Co.Le(Len(P.MU(), At(u, 1)), t), w2: Co.Le(Len(P.MU(), At(u, 2)), t), w3: Co.Le(Len(P.MU(), At(u, 3)), t), s: Sizes(v, u),
  g: {Digits(Some.all(ws), Words.ds(t, u)) == Digits(Some.all(vs), Words.ds(t, v)) : Co.Ns()}) -> K.P2({ws == vs : Vs()}, {P.Pics.of(u) == P.Pics.of(v) : P.Pics}):
  (+s0, (+s1, (+s2, +s3))) = s
  +d3 = Pads(t, At(v, 3), Nil{})
  +e3 = Pads(t, At(u, 3), Nil{})
  +d2 = Pads(t, At(v, 2), d3)
  +e2 = Pads(t, At(u, 2), e3)
  +d1 = Pads(t, At(v, 1), d2)
  +e1 = Pads(t, At(u, 1), e2)
  +d0 = Words.ds(t, v)
  +e0 = Words.ds(t, u)
  +a = {split(Some.all(ws), Some.all(vs), e0, d0, some.len(ws, vs, l), g) : K.P2({Some.all(ws) == Some.all(vs) : P.Ws()}, {e0 == d0 : Co.Ns()})}
  +b = {pads.split(t, At(u, 0), At(v, 0), e1, d1, at.same(v, u, 0, s0), w0, K.p2.snd({Some.all(ws) == Some.all(vs) : P.Ws()}, {e0 == d0 : Co.Ns()}, a)) : K.P2({At(u, 0) == At(v, 0) : P.Ws()}, {e1 == d1 : Co.Ns()})}
  +c = {pads.split(t, At(u, 1), At(v, 1), e2, d2, at.same(v, u, 1, s1), w1, K.p2.snd({At(u, 0) == At(v, 0) : P.Ws()}, {e1 == d1 : Co.Ns()}, b)) : K.P2({At(u, 1) == At(v, 1) : P.Ws()}, {e2 == d2 : Co.Ns()})}
  +d = {pads.split(t, At(u, 2), At(v, 2), e3, d3, at.same(v, u, 2, s2), w2, K.p2.snd({At(u, 1) == At(v, 1) : P.Ws()}, {e2 == d2 : Co.Ns()}, c)) : K.P2({At(u, 2) == At(v, 2) : P.Ws()}, {e3 == d3 : Co.Ns()})}
  +e = {pads.split(t, At(u, 3), At(v, 3), Nil{}, Nil{}, at.same(v, u, 3, s3), w3, K.p2.snd({At(u, 2) == At(v, 2) : P.Ws()}, {e3 == d3 : Co.Ns()}, d)) : K.P2({At(u, 3) == At(v, 3) : P.Ws()}, {Nil{} == Nil{} : Co.Ns()})}
  (some.inj(ws, vs, K.p2.fst({Some.all(ws) == Some.all(vs) : P.Ws()}, {e0 == d0 : Co.Ns()}, a)), four(v, u, pic.same(v, u, 0, s0, K.p2.fst({At(u, 0) == At(v, 0) : P.Ws()}, {e1 == d1 : Co.Ns()}, b)), pic.same(v, u, 1, s1, K.p2.fst({At(u, 1) == At(v, 1) : P.Ws()}, {e2 == d2 : Co.Ns()}, c)),
    pic.same(v, u, 2, s2, K.p2.fst({At(u, 2) == At(v, 2) : P.Ws()}, {e3 == d3 : Co.Ns()}, d)), pic.same(v, u, 3, s3, K.p2.fst({At(u, 3) == At(v, 3) : P.Ws()}, {Nil{} == Nil{} : Co.Ns()}, e))))

# LEMMA. The four premises w say that no buffer has more than t words
def same(+t: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +l: {Len(U32, ws) == Len(U32, vs) : Nat}, w0: Co.Le(Len(P.MU(), At(u, 0)), t), w1: Co.Le(Len(P.MU(), At(u, 1)), t), w2: Co.Le(Len(P.MU(), At(u, 2)), t), w3: Co.Le(Len(P.MU(), At(u, 3)), t), h: {Key(t, ws, u) == Key(t, vs, v) : Nat}) ->
  K.P2({ws == vs : Vs()}, {P.Pics.of(u) == P.Pics.of(v) : P.Pics}):
  +dv = Digits(Some.all(vs), Words.ds(t, v))
  +ev = Digits(Some.all(ws), Words.ds(t, u))
  +g = {Co.inj(State(t, ws, u), State(t, vs, v), Base(), len.state(t, vs, v, ws, u, l), state.small(t, ws, u), state.small(t, vs, v), h) : {State(t, ws, u) == State(t, vs, v) : Co.Ns()}}
  +z = {split(Sizes.ws(u), Sizes.ws(v), ev, dv, {==}, g) : K.P2({Sizes.ws(u) == Sizes.ws(v) : P.Ws()}, {ev == dv : Co.Ns()})}
  same.of(t, vs, v, ws, u, l, w0, w1, w2, w3, sizes.of(v, u, K.p2.fst({Sizes.ws(u) == Sizes.ws(v) : P.Ws()}, {ev == dv : Co.Ns()}, z)), K.p2.snd({Sizes.ws(u) == Sizes.ws(v) : P.Ws()}, {ev == dv : Co.Ns()}, z))

# LEMMA
def small(+t: Nat, +vs: Vs(), +v: Mm.Buffers) -> Co.Le(1n+Key(t, vs, v), Most(t, Len(U32, vs))):
  %state.len(t, vs, v) : Co.Le(1n+Key(t, vs, v), Co.Pow(Base(), _))
  Co.small(State(t, vs, v), Base(), state.small(t, vs, v))
