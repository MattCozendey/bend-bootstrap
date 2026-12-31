import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../group.bend as G
import ./slice.bend as Sc

# The first lane without slices
# =============================
#
# ./slice.bend: the slice of a code on a lane does what the code does on the view of this lane. The slice of the first lane is at the word 0. So there the code itself, as the first module runs it, does on all buffers what it does on the view,
# and it leaves the words behind the slice.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Z() -> U32:
  Gr.U(0n)

def View(+v: Mm.Buffers, +bs: Mm.Buffers, +size: Nat) -> Data:
  Sc.View(v, bs, Z(), size)

def zero.add(+i: U32) -> {U32.add(Z(), i) == i : U32}:
  %Na.from.to(i) : {U32.add(Z(), _) == _ : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(i)), Gr.U(U32.to_nat(i)), N.u32.from(U32.to_nat(i))) : {U32.add(Z(), _) == _ : U32}
  Gr.add.nat(0n, U32.to_nat(i))

# a word has the same place in both
def slot(+b: U32, +j: U32, k: Yes(Sc.Buffer.is_known(b))) -> {Sc.Slot(b, Z(), j) == j : U32}:
  Sc.known(b, c => {Sc.Slot(c, Z(), j) == j : U32}, k, zero.add(j), {==}, {==}, {==})

def read(+b: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +size: Nat, +j: U32, +x: U32, +fits: Yes(N.fits(Nu.n32(), size)), +view: View(v, bs, size), +k: Yes(Sc.Buffer.is_known(b)), h: {Me.Read(v, b, j) == Some{x} : Mu()}) -> {Me.Read(bs, b, j) == Some{x} : Mu()}:
  %slot(b, j, k) : {Me.Read(bs, b, _) == Some{x} : Mu()}
  Sc.read(b, v, bs, Z(), size, j, x, fits, view, k, h)

def Wrote(+b: U32, +v2: Mm.Buffers, +bs: Mm.Buffers, +size: Nat, +j: U32, +x: U32, +q: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({Me.Write(bs, b, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, K.P2(View(v2, cs, size), Sc.Kept(Z(), size, bs, cs, q)))>

def write(+b: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +size: Nat, +j: U32, +x: U32, +v2: Mm.Buffers, +q: U32, +fits: Yes(N.fits(Nu.n32(), size)), +view: View(v, bs, size), +k: Yes(Sc.Buffer.is_known(b)), h: {Me.Write(v, b, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>}) -> Wrote(b, v2, bs, size, j, x, q):
  %slot(b, j, k) : Sigma<&2, &2, Mm.Buffers, cs => K.P2({Me.Write(bs, b, _, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, K.P2(View(v2, cs, size), Sc.Kept(Z(), size, bs, cs, q)))>
  Sc.write(b, v, bs, Z(), size, j, x, v2, q, fits, view, k, h)

# Expressions
# -----------

def Ev(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +x: U32) -> Data:
  {Me.Exp.eval(e, n, vs, bs) == Some{x} : Mu()}

def bound(+m: Mu(), +x: U32, -g: U32 -> Mu(), +y: U32, e: {m == Some{x} : Mu()}, h: {g(x) == Some{y} : Mu()}) -> {Maybe.bind(&2, U32, U32, m, g) == Some{y} : Mu()}:
  %Equal.sym(Mu(), m, Some{x}, e) : {Maybe.bind(&2, U32, U32, _, g) == Some{y} : Mu()}
  h

# LEMMA: an expression has the same value
def exp(e: Sh.Exp, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +size: Nat, +x: U32, +fits: Yes(N.fits(Nu.n32(), size)), +ok: Yes(Sc.Exp.is_local(e)), +view: View(v, bs, size), h: Ev(e, n, vs, v, x)) -> Ev(e, n, vs, bs, x):
  match e:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{_}:
      h
    case Sh.Exp.lane{}:
      h
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, Ev(Sh.Exp.at{b, i}, n, vs, bs, x), Me.Exp.eval(i, n, vs, v), j => Me.Read(v, b, j), x, h, j => p => r =>
        bound(Me.Exp.eval(i, n, vs, bs), j, j => Me.Read(bs, b, j), x, exp(i, n, vs, v, bs, size, j, fits, K.and.r(Sc.Buffer.is_known(b), Sc.Exp.is_local(i), ok), view, p), read(b, v, bs, size, j, x, fits, view, K.and.l(Sc.Buffer.is_known(b), Sc.Exp.is_local(i), ok), r)))
    case Sh.Exp.op{+o, +a, +c}:
      X.given(U32, U32, Ev(Sh.Exp.op{o, a, c}, n, vs, bs, x), Me.Exp.eval(a, n, vs, v), +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(c, n, vs, v), z => Me.Bin.eval(o, y, z)), x, h, y => p => r =>
        X.given(U32, U32, Ev(Sh.Exp.op{o, a, c}, n, vs, bs, x), Me.Exp.eval(c, n, vs, v), z => Me.Bin.eval(o, y, z), x, r, z => p2 => r2 =>
          bound(Me.Exp.eval(a, n, vs, bs), y, +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(c, n, vs, bs), z => Me.Bin.eval(o, y, z)), x, exp(a, n, vs, v, bs, size, y, fits, K.and.l(Sc.Exp.is_local(a), Sc.Exp.is_local(c), ok), view, p),
            bound(Me.Exp.eval(c, n, vs, bs), z, z => Me.Bin.eval(o, y, z), x, exp(c, n, vs, v, bs, size, z, fits, K.and.r(Sc.Exp.is_local(a), Sc.Exp.is_local(c), ok), view, p2), r2))))
    case Sh.Exp.ones{+a}:
      X.given(U32, U32, Ev(Sh.Exp.ones{a}, n, vs, bs, x), Me.Exp.eval(a, n, vs, v), y => Some{Me.Ones(y)}, x, h, y => p => r => bound(Me.Exp.eval(a, n, vs, bs), y, y => Some{Me.Ones(y)}, x, exp(a, n, vs, v, bs, size, y, fits, ok, view, p), r))
    case Sh.Exp.pick{+t, +a, +c}:
      +k2 = K.and.r(Sc.Exp.is_local(t), Sc.Exp.is_local(a) && Sc.Exp.is_local(c), ok)
      X.given(U32, U32, Ev(Sh.Exp.pick{t, a, c}, n, vs, bs, x), Me.Exp.eval(t, n, vs, v), +s => Maybe.bind(&2, U32, U32, Me.Exp.eval(a, n, vs, v), +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(c, n, vs, v), z => Some{Me.Pick(s, y, z)})), x, h, s => p => r =>
        X.given(U32, U32, Ev(Sh.Exp.pick{t, a, c}, n, vs, bs, x), Me.Exp.eval(a, n, vs, v), +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(c, n, vs, v), z => Some{Me.Pick(s, y, z)}), x, r, y => p2 => r2 =>
          X.given(U32, U32, Ev(Sh.Exp.pick{t, a, c}, n, vs, bs, x), Me.Exp.eval(c, n, vs, v), z => Some{Me.Pick(s, y, z)}, x, r2, z => p3 => r3 =>
            bound(Me.Exp.eval(t, n, vs, bs), s, +s => Maybe.bind(&2, U32, U32, Me.Exp.eval(a, n, vs, bs), +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(c, n, vs, bs), z => Some{Me.Pick(s, y, z)})), x, exp(t, n, vs, v, bs, size, s, fits, K.and.l(Sc.Exp.is_local(t), Sc.Exp.is_local(a) && Sc.Exp.is_local(c), ok), view, p),
              bound(Me.Exp.eval(a, n, vs, bs), y, +y => Maybe.bind(&2, U32, U32, Me.Exp.eval(c, n, vs, bs), z => Some{Me.Pick(s, y, z)}), x, exp(a, n, vs, v, bs, size, y, fits, K.and.l(Sc.Exp.is_local(a), Sc.Exp.is_local(c), k2), view, p2),
                bound(Me.Exp.eval(c, n, vs, bs), z, z => Some{Me.Pick(s, y, z)}, x, exp(c, n, vs, v, bs, size, z, fits, K.and.r(Sc.Exp.is_local(a), Sc.Exp.is_local(c), k2), view, p3), r3))))))

# Code
# ----

# r ends with the variables ws, and u is the view of what it leaves. q: any word of control: behind the slice it stays
def Ends(+r: Mst(), +size: Nat, +bs: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +q: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({r == Some{Me.St{ws, cs}} : Mst()}, K.P2(View(u, cs, size), Sc.Kept(Z(), size, bs, cs, q)))>

def ends.bind(-A: Data, +m: Maybe<&2, A>, +x: A, -g: A -> Mst(), +size: Nat, +bs: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +q: U32, e: {m == Some{x} : Maybe<&2, A>}, h: Ends(g(x), size, bs, ws, u, q)) -> Ends(Maybe.bind(&2, A, Me.St, m, g), size, bs, ws, u, q):
  %Equal.sym(Maybe<&2, A>, m, Some{x}, e) : Ends(Maybe.bind(&2, A, Me.St, _, g), size, bs, ws, u, q)
  h

# from the buffers cs on, which keep the word q of bs
def ends.on(-r: Mst(), +size: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +q: U32, k: Sc.Kept(Z(), size, bs, cs, q), h: Ends(r, size, cs, ws, u, q)) -> Ends(r, size, bs, ws, u, q):
  (+ds, (e, (w, g))) = h
  (ds, (e, (w, Sc.kept.trans(Sc.Slice.has(Z(), size, q), bs, cs, ds, q, k, g))))

def ends.then(+r: Mst(), -f: Vs() -> Mm.Buffers -> Mst(), +size: Nat, +bs: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +q: U32, h: Ends(r, size, bs, us, y, q), go: @+cs: Mm.Buffers -> View(y, cs, size) -> Ends(f(us)(cs), size, cs, ws, u, q)) -> Ends(Me.St.then(r, f), size, bs, ws, u, q):
  (+cs, (+e, (+w, +k))) = h
  %Equal.sym(Mst(), r, Some{Me.St{us, cs}}, e) : Ends(Me.St.then(_, f), size, bs, ws, u, q)
  ends.on(f(us)(cs), size, bs, cs, ws, u, q, k, go(cs)(w))

def ends.pick(t: Bool, -A: Mst(), -B: Mst(), +r1: Mst(), +r2: Mst(), +size: Nat, +bs: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +q: U32, h: {Bool.pick(Mst(), t, A, B) == Some{Me.St{ws, u}} : Mst()}, a: {A == Some{Me.St{ws, u}} : Mst()} -> Ends(r1, size, bs, ws, u, q),
  b: {B == Some{Me.St{ws, u}} : Mst()} -> Ends(r2, size, bs, ws, u, q)) -> Ends(Bool.pick(Mst(), t, r1, r2), size, bs, ws, u, q):
  match t:
    case True{}:
      a(h)
    case False{}:
      b(h)

def ends.now(+vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +size: Nat, +ws: Vs(), +u: Mm.Buffers, +q: U32, view: View(v, bs, size), h: {Me.St{vs, v} == Me.St{ws, u} : Me.St}) -> Ends(Some{Me.St{vs, bs}}, size, bs, ws, u, q):
  %h : Ends(Some{Me.St{vs, bs}}, size, bs, C.St.vs(_), C.St.bs(_), q)
  (bs, ({==}, (view, Sc.kept.refl(Sc.Slice.has(Z(), size, q), bs, q))))

def ends.put(+b: U32, +j: U32, +x: U32, -f: Mm.Buffers -> Mst(), +size: Nat, +bs: Mm.Buffers, +y: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +q: U32, h: Wrote(b, y, bs, size, j, x, q), go: @+cs: Mm.Buffers -> View(y, cs, size) -> Ends(f(cs), size, cs, ws, u, q)) -> Ends(Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), f), size, bs, ws, u, q):
  (+cs, (+e, (+w, +k))) = h
  ends.bind(Mm.Buffers, Me.Write(bs, b, j, x), cs, f, size, bs, ws, u, q, e, ends.on(f(cs), size, bs, cs, ws, u, q, k, go(cs)(w)))

# LEMMA: a code does the same on all buffers as on the view
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +size: Nat, +ws: Vs(), +u: Mm.Buffers, +q: U32, +fits: Yes(N.fits(Nu.n32(), size)), +ok: Yes(Sc.Code.is_local(c)), +view: View(v, bs, size), run: {Me.Code.run(c, n, k, i, vs, v) == Some{Me.St{ws, u}} : Mst()}) ->
  Ends(Me.Code.run(c, n, k, i, vs, bs), size, bs, ws, u, q):
  match c:
    case Sh.Code.end{}:
      ends.now(vs, v, bs, size, ws, u, q, view, K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, run))
    case Sh.Code.set{+w, +e, +d}:
      +o2 = Sc.Exp.is_local(e)
      +o3 = Sc.Code.is_local(d)
      +k2 = K.and.r(Bool.not(U32.is_eq(w, G.Base())), o2 && o3, ok)
      X.given(U32, Me.St, Ends(Me.Code.run(Sh.Code.set{w, e, d}, n, k, i, vs, bs), size, bs, ws, u, q), Me.Exp.eval(e, n, vs, v), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, w, 0, x), v), Me.St{ws, u}, run, x => p => r =>
        ends.bind(U32, Me.Exp.eval(e, n, vs, bs), x, x => Me.Code.run(d, n, k, i, Me.With(U32, vs, w, 0, x), bs), size, bs, ws, u, q, exp(e, n, vs, v, bs, size, x, fits, K.and.l(o2, o3, k2), view, p),
          code(d, n, k, i, Me.With(U32, vs, w, 0, x), v, bs, size, ws, u, q, fits, K.and.r(o2, o3, k2), view, r)))
    case Sh.Code.put{+b, +at, +e, +d}:
      +o1 = Sc.Buffer.is_known(b)
      +o2 = Sc.Exp.is_local(at)
      +o3 = Sc.Exp.is_local(e)
      +o4 = Sc.Code.is_local(d)
      +k2 = K.and.r(o1, o2 && (o3 && o4), ok)
      +k3 = K.and.r(o2, o3 && o4, k2)
      X.given(U32, Me.St, Ends(Me.Code.run(Sh.Code.put{b, at, e, d}, n, k, i, vs, bs), size, bs, ws, u, q), Me.Exp.eval(at, n, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs))), Me.St{ws, u}, run, j => p => r =>
        X.given(U32, Me.St, Ends(Me.Code.run(Sh.Code.put{b, at, e, d}, n, k, i, vs, bs), size, bs, ws, u, q), Me.Exp.eval(e, n, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)), Me.St{ws, u}, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Ends(Me.Code.run(Sh.Code.put{b, at, e, d}, n, k, i, vs, bs), size, bs, ws, u, q), Me.Write(v, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs), Me.St{ws, u}, r2, y => p3 => r3 =>
            ends.bind(U32, Me.Exp.eval(at, n, vs, bs), j, +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs))), size, bs, ws, u, q, exp(at, n, vs, v, bs, size, j, fits, K.and.l(o2, o3 && o4, k2), view, p),
              ends.bind(U32, Me.Exp.eval(e, n, vs, bs), x, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)), size, bs, ws, u, q, exp(e, n, vs, v, bs, size, x, fits, K.and.l(o3, o4, k3), view, p2),
                ends.put(b, j, x, cs => Me.Code.run(d, n, k, i, vs, cs), size, bs, y, ws, u, q, write(b, v, bs, size, j, x, y, q, fits, view, K.and.l(o1, o2 && (o3 && o4), ok), p3),
                  cs => w => code(d, n, k, i, vs, y, cs, size, ws, u, q, fits, K.and.r(o3, o4, k3), w, r3)))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +o1 = Sc.Exp.is_local(t)
      +o2 = Sc.Code.is_local(a)
      +o3 = Sc.Code.is_local(b)
      +o4 = Sc.Code.is_local(d)
      +k2 = K.and.r(o1, o2 && (o3 && o4), ok)
      +k3 = K.and.r(o2, o3 && o4, k2)
      X.given(U32, Me.St, Ends(Me.Code.run(Sh.Code.if{t, a, b, d}, n, k, i, vs, bs), size, bs, ws, u, q), Me.Exp.eval(t, n, vs, v), x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), us => cs => Me.Code.run(d, n, k, i, us, cs)), Me.St{ws, u}, run, x => p => r =>
        ends.bind(U32, Me.Exp.eval(t, n, vs, bs), x, x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => cs => Me.Code.run(d, n, k, i, us, cs)), size, bs, ws, u, q, exp(t, n, vs, v, bs, size, x, fits, K.and.l(o1, o2 && (o3 && o4), ok), view, p),
          C.ran(Ends(Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => cs => Me.Code.run(d, n, k, i, us, cs)), size, bs, ws, u, q),
            Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), us => cs => Me.Code.run(d, n, k, i, us, cs), Me.St{ws, u}, r, us => y => p2 => r2 =>
              ends.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => cs => Me.Code.run(d, n, k, i, us, cs), size, bs, ws, u, us, y, q,
                ends.pick(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs), size, bs, us, y, q, p2,
                  g => code(a, n, k, i, vs, v, bs, size, us, y, q, fits, K.and.l(o2, o3 && o4, k2), view, g), g => code(b, n, k, i, vs, v, bs, size, us, y, q, fits, K.and.l(o3, o4, k3), view, g)),
                cs => w => code(d, n, k, i, us, y, cs, size, ws, u, q, fits, K.and.r(o3, o4, k3), w, r2)))))
    case Sh.Code.switch{+e, +a, +d}:
      +o1 = Sc.Exp.is_local(e)
      +o2 = Sc.Code.is_local(a)
      +o3 = Sc.Code.is_local(d)
      +k2 = K.and.r(o1, o2 && o3, ok)
      X.given(U32, Me.St, Ends(Me.Code.run(Sh.Code.switch{e, a, d}, n, k, i, vs, bs), size, bs, ws, u, q), Me.Exp.eval(e, n, vs, v), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, v), us => cs => Me.Code.run(d, n, k, i, us, cs)), Me.St{ws, u}, run, x => p => r =>
        ends.bind(U32, Me.Exp.eval(e, n, vs, bs), x, x => Me.St.then(Me.Code.run(a, n, x, 0, vs, bs), us => cs => Me.Code.run(d, n, k, i, us, cs)), size, bs, ws, u, q, exp(e, n, vs, v, bs, size, x, fits, K.and.l(o1, o2 && o3, ok), view, p),
          C.ran(Ends(Me.St.then(Me.Code.run(a, n, x, 0, vs, bs), us => cs => Me.Code.run(d, n, k, i, us, cs)), size, bs, ws, u, q), Me.Code.run(a, n, x, 0, vs, v), us => cs => Me.Code.run(d, n, k, i, us, cs), Me.St{ws, u}, r, us => y => p2 => r2 =>
            ends.then(Me.Code.run(a, n, x, 0, vs, bs), us => cs => Me.Code.run(d, n, k, i, us, cs), size, bs, ws, u, us, y, q, code(a, n, x, 0, vs, v, bs, size, us, y, q, fits, K.and.l(o2, o3, k2), view, p2),
              cs => w => code(d, n, k, i, us, y, cs, size, ws, u, q, fits, K.and.r(o2, o3, k2), w, r2)))))
    case Sh.Code.case{+a, +d}:
      +o1 = Sc.Code.is_local(a)
      +o2 = Sc.Code.is_local(d)
      ends.pick(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(d, n, k, U32.inc(i), vs, v), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(d, n, k, U32.inc(i), vs, bs), size, bs, ws, u, q, run,
        g => code(a, n, k, i, vs, v, bs, size, ws, u, q, fits, K.and.l(o1, o2, ok), view, g), g => code(d, n, k, U32.inc(i), vs, v, bs, size, ws, u, q, fits, K.and.r(o1, o2, ok), view, g))

# LEMMA: and so does a loop
def loop(m: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +size: Nat, +ws: Vs(), +u: Mm.Buffers, +q: U32, +fits: Yes(N.fits(Nu.n32(), size)), +ot: Yes(Sc.Exp.is_local(t)), +ob: Yes(Sc.Code.is_local(b)), +view: View(v, bs, size), run: {Lo.Loop.run(m, t, b, n, vs, v) == Some{Me.St{ws, u}} : Mst()}) ->
  Ends(Lo.Loop.run(m, t, b, n, vs, bs), size, bs, ws, u, q):
  match m:
    case 0n:
      X.given(U32, Me.St, Ends(Lo.Loop.run(0n, t, b, n, vs, bs), size, bs, ws, u, q), Me.Exp.eval(t, n, vs, v), x => Bool.pick(Mst(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, v}}), Me.St{ws, u}, run, x => p => r =>
        ends.bind(U32, Me.Exp.eval(t, n, vs, bs), x, x => Bool.pick(Mst(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, bs}}), size, bs, ws, u, q, exp(t, n, vs, v, bs, size, x, fits, ot, view, p),
          ends.pick(U32.is_ne(x, 0), None{}, Some{Me.St{vs, v}}, None{}, Some{Me.St{vs, bs}}, size, bs, ws, u, q, r, g => K.none.some(Me.St, Ends(None{}, size, bs, ws, u, q), Me.St{ws, u}, g), g => ends.now(vs, v, bs, size, ws, u, q, view, K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, g)))))
    case 1n++p:
      X.given(U32, Me.St, Ends(Lo.Loop.run(1n+p, t, b, n, vs, bs), size, bs, ws, u, q), Me.Exp.eval(t, n, vs, v), x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, v), us => ds => Lo.Loop.run(p, t, b, n, us, ds)), Some{Me.St{vs, v}}), Me.St{ws, u}, run, x => e => r =>
        ends.bind(U32, Me.Exp.eval(t, n, vs, bs), x, x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, bs), us => ds => Lo.Loop.run(p, t, b, n, us, ds)), Some{Me.St{vs, bs}}), size, bs, ws, u, q, exp(t, n, vs, v, bs, size, x, fits, ot, view, e),
          ends.pick(U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, v), us => ds => Lo.Loop.run(p, t, b, n, us, ds)), Some{Me.St{vs, v}}, Me.St.then(Me.Code.run(b, n, 0, 0, vs, bs), us => ds => Lo.Loop.run(p, t, b, n, us, ds)), Some{Me.St{vs, bs}}, size, bs, ws, u, q, r,
            g => C.ran(Ends(Me.St.then(Me.Code.run(b, n, 0, 0, vs, bs), us => ds => Lo.Loop.run(p, t, b, n, us, ds)), size, bs, ws, u, q), Me.Code.run(b, n, 0, 0, vs, v), us => ds => Lo.Loop.run(p, t, b, n, us, ds), Me.St{ws, u}, g, us => y => p2 => r2 =>
              ends.then(Me.Code.run(b, n, 0, 0, vs, bs), us => ds => Lo.Loop.run(p, t, b, n, us, ds), size, bs, ws, u, us, y, q, code(b, n, 0, 0, vs, v, bs, size, us, y, q, fits, ob, view, p2), cs => w => loop(p, t, b, n, us, y, cs, size, ws, u, q, fits, ot, ob, w, r2))),
            g => ends.now(vs, v, bs, size, ws, u, q, view, K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, g)))))
