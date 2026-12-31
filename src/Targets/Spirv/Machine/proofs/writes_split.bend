# Some written words last
# =======================
#
# Two writes at different places have no order (./together_writes.bend). So a list of written words (./known_writes.bend) can be done in two steps: first all but those at the words 0, 3 and 4 of control, which are for the host, and
# then these.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./writes.bend as W
import ./together.bend as T
import ./together_writes.bend as Tw
import ./known_writes.bend as Kw

def Mb() -> Data:
  Maybe<&2, Mm.Buffers>

# Two writes
# ----------

def put.of(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: Mm.Buffers, h: W.Changed(m, b, i, x, k)) -> {k == Tw.Put(m, b, i, Me.Word.of(x)) : Mm.Buffers}:
  match h:
    case (+d, (+a, (_, +e))):
      Equal.trans(Mm.Buffers, k, W.Written(m, b, i, x, d), Tw.Put(m, b, i, Me.Word.of(x)), Equal.sym(Mm.Buffers, W.Written(m, b, i, x, d), k, e), Equal.sym(Mm.Buffers, Tw.Put(m, b, i, Me.Word.of(x)), W.Written(m, b, i, x, d), Tw.put.some(m, b, i, Me.Word.of(x), d, a)))

def put(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: Mm.Buffers, +h: {Me.Write(m, b, i, x) == Some{k} : Mb()}) -> {k == Tw.Put(m, b, i, Me.Word.of(x)) : Mm.Buffers}:
  put.of(m, b, i, x, k, W.changed(m, b, i, x, k, h))

def in.changed(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: Mm.Buffers, h: W.Changed(m, b, i, x, k)) -> W.In(m, b, i):
  match h:
    case (+d, (+a, (+g, _))):
      (Mm.Buffer.size(d), ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, a) : {W.Size.of(_) == Some{Mm.Buffer.size(d)} : Maybe<&2, U32>}; {==}), g))

def in.write(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: Mm.Buffers, +h: {Me.Write(m, b, i, x) == Some{k} : Mb()}) -> W.In(m, b, i):
  in.changed(m, b, i, x, k, W.changed(m, b, i, x, k, h))

# the second one can be first
def Swapped(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, +j: U32, +y: U32, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, k => K.P2({Me.Write(m, c, j, y) == Some{k} : Mb()}, {Me.Write(k, b, i, x) == Some{u} : Mb()})>

def Far(+b: U32, +i: U32, +c: U32, +j: U32) -> Data:
  {T.Touch.is_apart(T.Touch{True{}, b, i}, T.Touch{True{}, c, j}) == True{} : Bool}

def swap.end(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, +j: U32, +y: U32, +k: Mm.Buffers, +u: Mm.Buffers, +k2: Mm.Buffers, +h1: {Me.Write(m, b, i, x) == Some{k} : Mb()}, +h2: {Me.Write(k, c, j, y) == Some{u} : Mb()}, +e2: {Me.Write(m, c, j, y) == Some{k2} : Mb()}, +f: Far(b, i, c, j), a: W.Can(k2, b, i, x)) -> Swapped(m, b, i, x, c, j, y, u):
  match a:
    case (+u2, +e3):
      +X = Me.Word.of(x)
      +Y = Me.Word.of(y)
      +p1 = {Equal.trans(Mm.Buffers, u, Tw.Put(k, c, j, Y), Tw.Put(Tw.Put(m, b, i, X), c, j, Y), put(k, c, j, y, u, h2), Equal.cong(Mm.Buffers, Mm.Buffers, z => Tw.Put(z, c, j, Y), k, Tw.Put(m, b, i, X), put(m, b, i, x, k, h1))) : {u == Tw.Put(Tw.Put(m, b, i, X), c, j, Y) : Mm.Buffers}}
      +p2 = {Equal.trans(Mm.Buffers, u2, Tw.Put(k2, b, i, X), Tw.Put(Tw.Put(m, c, j, Y), b, i, X), put(k2, b, i, x, u2, e3), Equal.cong(Mm.Buffers, Mm.Buffers, z => Tw.Put(z, b, i, X), k2, Tw.Put(m, c, j, Y), put(m, c, j, y, k2, e2))) : {u2 == Tw.Put(Tw.Put(m, c, j, Y), b, i, X) : Mm.Buffers}}
      +e = {K.trans3(Mm.Buffers, u2, Tw.Put(Tw.Put(m, c, j, Y), b, i, X), Tw.Put(Tw.Put(m, b, i, X), c, j, Y), u, p2, Equal.sym(Mm.Buffers, Tw.Put(Tw.Put(m, b, i, X), c, j, Y), Tw.Put(Tw.Put(m, c, j, Y), b, i, X), Tw.do.swap(Tw.Ev.write{b, i, X}, Tw.Ev.write{c, j, Y}, m, f)),
        Equal.sym(Mm.Buffers, u, Tw.Put(Tw.Put(m, b, i, X), c, j, Y), p1)) : {u2 == u : Mm.Buffers}}
      (k2, (e2, (%e : {Me.Write(k2, b, i, x) == Some{_} : Mb()}; e3)))

def swap.next(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, +j: U32, +y: U32, +k: Mm.Buffers, +u: Mm.Buffers, +h1: {Me.Write(m, b, i, x) == Some{k} : Mb()}, +h2: {Me.Write(k, c, j, y) == Some{u} : Mb()}, +f: Far(b, i, c, j), a: W.Can(m, c, j, y)) -> Swapped(m, b, i, x, c, j, y, u):
  match a:
    case (+k2, +e2):
      swap.end(m, b, i, x, c, j, y, k, u, k2, h1, h2, e2, f, W.can(k2, b, i, x, W.in.move(m, k2, b, i, W.size(m, c, j, y, k2, b, e2), in.write(m, b, i, x, k, h1))))

def swap(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, +j: U32, +y: U32, +k: Mm.Buffers, +u: Mm.Buffers, +h1: {Me.Write(m, b, i, x) == Some{k} : Mb()}, +h2: {Me.Write(k, c, j, y) == Some{u} : Mb()}, +f: Far(b, i, c, j)) -> Swapped(m, b, i, x, c, j, y, u):
  swap.next(m, b, i, x, c, j, y, k, u, h1, h2, f, W.can(m, c, j, y, W.in.move(k, m, c, j, Equal.sym(Maybe<&2, U32>, W.Size(k, c), W.Size(m, c), W.size(m, b, i, x, k, c, h1)), in.write(k, c, j, y, u, h2))))

# The words for the host
# ----------------------

def Host(+b: U32, +i: U32) -> Data:
  K.P2({b == 0 : U32}, Either<&2, &2, {i == 0 : U32}, Either<&2, &2, {i == 3 : U32}, {i == 4 : U32}>>)

def Off(+b: U32, +i: U32) -> Data:
  K.P2(Far(0, 0, b, i), K.P2(Far(0, 3, b, i), Far(0, 4, b, i)))

def host.far(+b: U32, +i: U32, +c: U32, +j: U32, h: Host(b, i), o: Off(c, j)) -> Far(b, i, c, j):
  match h o:
    case Tuple{+e, Inl{+f}} Tuple{o0, _}:
      %Equal.sym(U32, b, 0, e) : Far(_, i, c, j)
      %Equal.sym(U32, i, 0, f) : Far(0, _, c, j)
      o0
    case Tuple{+e, Inr{Inl{+f}}} Tuple{_, Tuple{o3, _}}:
      %Equal.sym(U32, b, 0, e) : Far(_, i, c, j)
      %Equal.sym(U32, i, 3, f) : Far(0, _, c, j)
      o3
    case Tuple{+e, Inr{Inr{+f}}} Tuple{_, Tuple{_, o4}}:
      %Equal.sym(U32, b, 0, e) : Far(_, i, c, j)
      %Equal.sym(U32, i, 4, f) : Far(0, _, c, j)
      o4

def Puts() -> Data:
  List<&2, Kw.Put>

# each word of the list is for the host, or it is none of these and one of zs
def Sorted(ps: Puts(), +zs: Kw.Places(), +ss: Kw.Us()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Kw.Put{+b, +i, _}, rest}:
      K.P2(Either<&2, &2, Host(b, i), K.P2(Off(b, i), Kw.At(zs, b, i, ss))>, Sorted(rest, zs, ss))

def All.off(ps: Puts()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Kw.Put{+b, +i, _}, rest}:
      K.P2(Off(b, i), All.off(rest))

def All.host(ps: Puts()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Kw.Put{+b, +i, _}, rest}:
      K.P2(Host(b, i), All.host(rest))

# k: when the others are written
def Split(+zs: Kw.Places(), +ss: Kw.Us(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Puts(), qs => Sigma<&2, &2, Puts(), hs => Sigma<&2, &2, Mm.Buffers, k => K.P2(K.P2({Kw.Puts(qs, m) == Some{k} : Mb()}, {Kw.Puts(hs, k) == Some{u} : Mb()}), K.P2(K.P2(All.off(qs), Kw.Puts.in(qs, zs, ss)), All.host(hs)))>>>

# a word for the host goes behind the others
def Past(+qs: Puts(), +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, k => K.P2({Kw.Puts(qs, m) == Some{k} : Mb()}, {Me.Write(k, b, i, x) == Some{u} : Mb()})>

def past.con(+c: U32, +j: U32, +y: U32, +rest: Puts(), +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, +z: Mm.Buffers, +a: {Me.Write(m, c, j, y) == Some{z} : Mb()}, p: Past(rest, z, b, i, x, u)) -> Past(Con{Kw.Put{c, j, y}, rest}, m, b, i, x, u):
  match p:
    case (+k, (e, d)):
      (k, ((%Equal.sym(Mb(), Me.Write(m, c, j, y), Some{z}, a) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, u => Kw.Puts(rest, u)) == Some{k} : Mb()}; e), d))

def past.in(+c: U32, +j: U32, +y: U32, +rest: Puts(), +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, +w: Mm.Buffers, g: {Kw.Puts(rest, w) == Some{u} : Mb()}, next: @+z: Mm.Buffers -> @+w: Mm.Buffers -> {Me.Write(z, b, i, x) == Some{w} : Mb()} -> {Kw.Puts(rest, w) == Some{u} : Mb()} -> Past(rest, z, b, i, x, u), s: Swapped(m, b, i, x, c, j, y, w)) -> Past(Con{Kw.Put{c, j, y}, rest}, m, b, i, x, u):
  match s:
    case (+z, (+a, d)):
      past.con(c, j, y, rest, m, b, i, x, u, z, a, next(z)(w)(d)(g))

def past.of(+c: U32, +j: U32, +y: U32, +rest: Puts(), +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: Mm.Buffers, +u: Mm.Buffers, +h: {Me.Write(m, b, i, x) == Some{k} : Mb()}, +f: Far(b, i, c, j), n: Mb(), +e: {Me.Write(k, c, j, y) == n : Mb()}, g: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => Kw.Puts(rest, z)) == Some{u} : Mb()},
    next: @+z: Mm.Buffers -> @+w: Mm.Buffers -> {Me.Write(z, b, i, x) == Some{w} : Mb()} -> {Kw.Puts(rest, w) == Some{u} : Mb()} -> Past(rest, z, b, i, x, u)) -> Past(Con{Kw.Put{c, j, y}, rest}, m, b, i, x, u):
  match n:
    case None{}:
      K.none.some(Mm.Buffers, Past(Con{Kw.Put{c, j, y}, rest}, m, b, i, x, u), u, g)
    case Some{+w}:
      past.in(c, j, y, rest, m, b, i, x, u, w, g, next, swap(m, b, i, x, c, j, y, k, w, h, e, f))

def past(qs: Puts(), +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: Mm.Buffers, +u: Mm.Buffers, +h: {Me.Write(m, b, i, x) == Some{k} : Mb()}, +o: Host(b, i), a: All.off(qs), g: {Kw.Puts(qs, k) == Some{u} : Mb()}) -> Past(qs, m, b, i, x, u):
  match qs a:
    case Nil{} _:
      (m, ({==}, (%K.some.inj(Mm.Buffers, k, u, g) : {Me.Write(m, b, i, x) == Some{_} : Mb()}; h)))
    case Con{Kw.Put{+c, +j, +y}, +rest} Tuple{a0, +a1}:
      past.of(c, j, y, rest, m, b, i, x, k, u, h, host.far(b, i, c, j, o, a0), Me.Write(k, c, j, y), {==}, g, +z => +w => +e => g1 => past(rest, z, b, i, x, w, u, e, o, a1, g1))

# The law
# -------

def split.host(+b: U32, +i: U32, +x: U32, +zs: Kw.Places(), +ss: Kw.Us(), +m: Mm.Buffers, +qs: Puts(), +hs: Puts(), +l: Mm.Buffers, +u: Mm.Buffers, +o: Host(b, i), +g: {Kw.Puts(hs, l) == Some{u} : Mb()}, +a: K.P2(All.off(qs), Kw.Puts.in(qs, zs, ss)), +b1: All.host(hs), p: Past(qs, m, b, i, x, l)) -> Split(zs, ss, m, u):
  match p:
    case (+k, (+e, +d)):
      (qs, (Con{Kw.Put{b, i, x}, hs}, (k, ((e, (%Equal.sym(Mb(), Me.Write(k, b, i, x), Some{l}, d) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, u => Kw.Puts(hs, u)) == Some{u} : Mb()}; g)), (a, (o, b1))))))

def split.con(+b: U32, +i: U32, +x: U32, +zs: Kw.Places(), +ss: Kw.Us(), +m: Mm.Buffers, +z: Mm.Buffers, +u: Mm.Buffers, +w: {Me.Write(m, b, i, x) == Some{z} : Mb()}, o: Either<&2, &2, Host(b, i), K.P2(Off(b, i), Kw.At(zs, b, i, ss))>, s: Split(zs, ss, z, u)) -> Split(zs, ss, m, u):
  match o s:
    case Inl{+h} Tuple{+qs, Tuple{+hs, Tuple{+k, Tuple{Tuple{+e, +g}, Tuple{Tuple{+a, +a2}, +c}}}}}:
      split.host(b, i, x, zs, ss, m, qs, hs, k, u, h, g, (a, a2), c, past(qs, m, b, i, x, z, k, w, h, a, e))
    case Inr{(+f, +t)} Tuple{+qs, Tuple{+hs, Tuple{+k, Tuple{Tuple{+e, +g}, Tuple{Tuple{+a, +a2}, +c}}}}}:
      (Con{Kw.Put{b, i, x}, qs}, (hs, (k, (((%Equal.sym(Mb(), Me.Write(m, b, i, x), Some{z}, w) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, u => Kw.Puts(qs, u)) == Some{k} : Mb()}; e), g), (((f, a), (t, a2)), c)))))

def split.of(n: Mb(), +b: U32, +i: U32, +x: U32, +rest: Puts(), +zs: Kw.Places(), +ss: Kw.Us(), +m: Mm.Buffers, +u: Mm.Buffers, +w: {Me.Write(m, b, i, x) == n : Mb()}, o: Either<&2, &2, Host(b, i), K.P2(Off(b, i), Kw.At(zs, b, i, ss))>, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => Kw.Puts(rest, z)) == Some{u} : Mb()},
    next: @+z: Mm.Buffers -> {Kw.Puts(rest, z) == Some{u} : Mb()} -> Split(zs, ss, z, u)) -> Split(zs, ss, m, u):
  match n:
    case None{}:
      K.none.some(Mm.Buffers, Split(zs, ss, m, u), u, h)
    case Some{+z}:
      split.con(b, i, x, zs, ss, m, z, u, w, o, next(z)(h))

# LAW
def split(ps: Puts(), +zs: Kw.Places(), +ss: Kw.Us(), +m: Mm.Buffers, +u: Mm.Buffers, h: {Kw.Puts(ps, m) == Some{u} : Mb()}, o: Sorted(ps, zs, ss)) -> Split(zs, ss, m, u):
  match ps o:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, m, u, h) : Split(zs, ss, m, _)
      (Nil{}, (Nil{}, (m, (({==}, {==}), ((Unit{}, Unit{}), Unit{})))))
    case Con{Kw.Put{+b, +i, +x}, +rest} Tuple{a, +r}:
      split.of(Me.Write(m, b, i, x), b, i, x, rest, zs, ss, m, u, {==}, a, h, +z => e => split(rest, zs, ss, z, u, e, r))
