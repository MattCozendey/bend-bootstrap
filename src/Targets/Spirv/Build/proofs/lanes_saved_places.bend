# What a lane does not write is as before
# =======================================
#
# For Saved.law of ./lanes_saved.bend. LEMMA keeps: a word that no zone lets the lane write is the same in both buffers, which are of the same size.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/areas.bend as Ar
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/run.bend as R
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_saved.bend as Sa

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def mid(m: O.Ms(), +rest: O.Ps(), +z: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, +j: U32, +e: {Me.Write(z, b, i, x) == m : O.Ms()}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, k => O.Puts(rest, k)) == Some{u} : O.Ms()}, +a: Yes(W.Apart(b, i, c, j)),
  next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : O.Ms()} -> Sp.Same(k, u, c, j)) -> Sp.Same(z, u, c, j):
  match m:
    case None{}:
      K.none.some(Mm.Buffers, Sp.Same(z, u, c, j), u, h)
    case Some{+k}:
      Sp.same.then(z, k, u, c, j, (W.other(z, b, i, x, k, c, j, e, a), W.size(z, b, i, x, k, c, e)), next(k)(h))

def puts(ps: O.Ps(), +zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers, +c: U32, +j: U32, +n: {Tt.Writes(zs, c, j) == False{} : Bool}, h: {O.Puts(ps, z) == Some{u} : O.Ms()}, g: Sa.Puts.in(ps, zs)) -> Sp.Same(z, u, c, j):
  match ps g:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, z, u, h) : Sp.Same(z, _, c, j)
      ({==}, {==})
    case Con{Nc.Note{+b, +i, +x}, +rest} Tuple{a, r}:
      mid(Me.Write(z, b, i, x), rest, z, u, b, i, x, c, j, {==}, h, Tt.apart.if(U32.is_eq(c, b), U32.is_eq(j, i), b, i, c, j, zs, {==}, {==}, a, n), +k => q => puts(rest, zs, k, u, c, j, n, q, r))

def back(+z: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, +j: U32, h: Sp.Same(z, u, c, j), g: Sp.Same(z, w, c, j)) -> Sp.Same(u, w, c, j):
  match h g:
    case Tuple{a, b} Tuple{d, e}:
      (Equal.trans(Sp.Mu(), Me.Read(w, c, j), Me.Read(z, c, j), Me.Read(u, c, j), d, Equal.sym(Sp.Mu(), Me.Read(u, c, j), Me.Read(z, c, j), a)), Equal.trans(Sp.Mu(), W.Size(w, c), W.Size(z, c), W.Size(u, c), e, Equal.sym(Sp.Mu(), W.Size(u, c), W.Size(z, c), b)))

# Buffers that are alike
# ----------------------

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def like.pick(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +c: U32, +k: Yes(Sc.Buffer.is_known(c)), h: Sa.Like(zs, z, y)) -> Sa.Like.at(zs, z, y, c):
  match h:
    case Tuple{a, Tuple{b, Tuple{d, e}}}:
      Sc.known(c, i => Sa.Like.at(zs, z, y, i), k, a, b, d, e)

# past the end of a buffer nothing is read
def and.no(a: Bool, +b: Bool, h: {b == False{} : Bool}) -> {a && b == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def read.over(a: Mb(), +j: U32, h: {U32.is_lt(j, Maybe.default(&2, U32, W.Size.of(a), 0)) == False{} : Bool}) -> {W.Read.at(a, j) == None{} : Mu()}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      %Equal.sym(Bool, Me.Has(d, j), False{}, and.no(U32.is_lt(j, 1073741824), U32.is_lt(j, Mm.Buffer.size(d)), h)) : {Bool.pick(Mu(), _, Some{U32{Mm.Buffer.word(d, j)}}, None{}) == None{} : Mu()}
      {==}

def Same.but(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +c: U32, +j: U32) -> Data:
  Gc.Alt({Tt.Writes(zs, c, j) == True{} : Bool}, {Me.Read(z, c, j) == Me.Read(y, c, j) : Mu()})

def but.at.if(q: Bool, +p: Nat, +i: Nat, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +c: U32, +e: {Nat.is_eq(i, p) == q : Bool}, h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, x: Same.but(zs, z, y, c, Gr.U(p)), r: {Nat.is_lt(i, p) == True{} : Bool} -> Same.but(zs, z, y, c, Gr.U(i))) -> Same.but(zs, z, y, c, Gr.U(i)):
  match q:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : Same.but(zs, z, y, c, Gr.U(_))
      x
    case False{}:
      r(K.lt.before(i, p, h, e))

def but.at(n: Nat, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +c: U32, +i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}, w: Sa.Words.but(n, zs, z, y, c)) -> Same.but(zs, z, y, c, Gr.U(i)):
  match n w:
    case 0n _:
      K.lt.zero(Same.but(zs, z, y, c, Gr.U(i)), i, h)
    case 1n+(+p) Tuple{x, rest}:
      but.at.if(Nat.is_eq(i, p), p, i, zs, z, y, c, {==}, h, x, g => but.at(p, zs, z, y, c, i, g, rest))

def but.free(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +c: U32, +j: U32, n: {Tt.Writes(zs, c, j) == False{} : Bool}, h: Same.but(zs, z, y, c, j)) -> {Me.Read(z, c, j) == Me.Read(y, c, j) : Mu()}:
  match h:
    case Inl{e}:
      K.ff({Me.Read(z, c, j) == Me.Read(y, c, j) : Mu()}, Equal.trans(Bool, False{}, Tt.Writes(zs, c, j), True{}, Equal.sym(Bool, Tt.Writes(zs, c, j), False{}, n), e))
    case Inr{e}:
      e

# in the buffer or past its end
def but.word(q: Bool, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +c: U32, +j: U32, +n: {Tt.Writes(zs, c, j) == False{} : Bool}, +s: {W.Size(z, c) == W.Size(y, c) : Mu()}, w: Sa.Words.but(Sa.Long(z, c), zs, z, y, c), +e: {U32.is_lt(j, Maybe.default(&2, U32, W.Size(z, c), 0)) == q : Bool}) -> {Me.Read(z, c, j) == Me.Read(y, c, j) : Mu()}:
  match q:
    case True{}:
      but.free(zs, z, y, c, j, n, (%Ar.as.nat(j) : Same.but(zs, z, y, c, _); but.at(Sa.Long(z, c), zs, z, y, c, U32.to_nat(j), Q.lt.nat(j, Maybe.default(&2, U32, W.Size(z, c), 0), e), w)))
    case False{}:
      Equal.trans(Mu(), Me.Read(z, c, j), None{}, Me.Read(y, c, j), read.over(Mm.Buffers.at(z, c), j, e), Equal.sym(Mu(), Me.Read(y, c, j), None{}, read.over(Mm.Buffers.at(y, c), j, (%s : {U32.is_lt(j, Maybe.default(&2, U32, _, 0)) == False{} : Bool}; e))))

def like.at(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +c: U32, +j: U32, +n: {Tt.Writes(zs, c, j) == False{} : Bool}, h: Sa.Like.at(zs, z, y, c)) -> Sp.Same(z, y, c, j):
  match h:
    case Inl{+e}:
      (Equal.sym(Mu(), Me.Read(z, c, j), Me.Read(y, c, j), Equal.cong(Mb(), Mu(), a => W.Read.at(a, j), Mm.Buffers.at(z, c), Mm.Buffers.at(y, c), e)), Equal.sym(Mu(), W.Size(z, c), W.Size(y, c), Equal.cong(Mb(), Mu(), a => W.Size.of(a), Mm.Buffers.at(z, c), Mm.Buffers.at(y, c), e)))
    case Inr{Tuple{_, Tuple{+s, w}}}:
      (Equal.sym(Mu(), Me.Read(z, c, j), Me.Read(y, c, j), but.word(U32.is_lt(j, Maybe.default(&2, U32, W.Size(z, c), 0)), zs, z, y, c, j, n, s, w, {==})), Equal.sym(Mu(), W.Size(z, c), W.Size(y, c), s))

def like.size(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +c: U32, h: Sa.Like.at(zs, z, y, c)) -> {W.Size(z, c) == W.Size(y, c) : Mu()}:
  match h:
    case Inl{e}:
      Equal.cong(Mb(), Mu(), a => W.Size.of(a), Mm.Buffers.at(z, c), Mm.Buffers.at(y, c), e)
    case Inr{Tuple{_, Tuple{s, _}}}:
      s

# LEMMA: buffers are like themselves, so writes in the zones from the same buffers keep the rest
def like.self(+zs: Zo.Zones(), +z: Mm.Buffers) -> Sa.Like(zs, z, z):
  (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Inl{{==}})))

def keeps.from(+zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, a: Sa.From(zs, z, u), b: Sa.From(zs, z, w)) -> Sa.Keeps(zs, u, w):
  (z, (z, (like.self(zs, z), (a, b))))

# LEMMA. k: the contract has the buffer
def keeps(+zs: Zo.Zones(), +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, +j: U32, +n: {Tt.Writes(zs, c, j) == False{} : Bool}, h: Sa.Keeps(zs, u, w), +k: Yes(Sc.Buffer.is_known(c))) -> Sp.Same(u, w, c, j):
  match h:
    case Tuple{+z, Tuple{+y, Tuple{l, Tuple{Tuple{+ps, Tuple{a, b}}, Tuple{+qs, Tuple{d, e}}}}}}:
      back(z, u, w, c, j, puts(ps, zs, z, u, c, j, n, a, b), Sp.same.then(z, y, w, c, j, like.at(zs, z, y, c, j, n, like.pick(zs, z, y, c, k, l)), puts(qs, zs, y, w, c, j, n, d, e)))

# From a run
# ----------

def from.none(+zs: Zo.Zones(), +z: Mm.Buffers) -> Sa.From(zs, z, z):
  (Nil{}, ({==}, Unit{}))

def in.app(ps: O.Ps(), +qs: O.Ps(), +zs: Zo.Zones(), h: Sa.Puts.in(ps, zs), g: Sa.Puts.in(qs, zs)) -> Sa.Puts.in(List.append(&2, Nc.Note, ps, qs), zs):
  match ps h:
    case Nil{} _:
      g
    case Con{Nc.Note{_, _, _}, +rest} Tuple{a, r}:
      (a, in.app(rest, qs, zs, r, g))

# LEMMA: one after the other
def from.then(+zs: Zo.Zones(), +z: Mm.Buffers, +k: Mm.Buffers, +u: Mm.Buffers, h: Sa.From(zs, z, k), g: Sa.From(zs, k, u)) -> Sa.From(zs, z, u):
  match h g:
    case Tuple{+ps, Tuple{+a, b}} Tuple{+qs, Tuple{c, d}}:
      (List.append(&2, Nc.Note, ps, qs), (Equal.trans(O.Ms(), O.Puts(List.append(&2, Nc.Note, ps, qs), z), On.After(O.Puts(ps, z), qs), Some{u}, On.puts.app(ps, qs, z),
        (%Equal.sym(O.Ms(), O.Puts(ps, z), Some{k}, a) : {On.After(_, qs) == Some{u} : O.Ms()}; c)), in.app(ps, qs, zs, b, d)))

def from.put(+zs: Zo.Zones(), +z: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: Mm.Buffers, +w: {Me.Write(z, b, i, x) == Some{k} : O.Ms()}, h: {Tt.Writes(zs, b, i) == True{} : Bool}) -> Sa.From(zs, z, k):
  ([Nc.Note{b, i, x}], ((%Equal.sym(O.Ms(), Me.Write(z, b, i, x), Some{k}, w) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, u => Some{u}) == Some{k} : O.Ms()}; {==}), (h, Unit{})))

# the touches of two parts
def in.left(xs: T.Touches(), +ys: T.Touches(), +zs: Zo.Zones(), h: Zo.Inside(T.Both(xs, ys), zs)) -> Zo.Inside(xs, zs):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{a, r}:
      (a, in.left(rest, ys, zs, r))

def in.right(xs: T.Touches(), +ys: T.Touches(), +zs: Zo.Zones(), h: Zo.Inside(T.Both(xs, ys), zs)) -> Zo.Inside(ys, zs):
  match xs h:
    case Nil{} h:
      h
    case Con{_, +rest} Tuple{_, r}:
      in.right(rest, ys, zs, r)

def in.next(+m: Maybe<&2, U32>, +x: U32, -f: U32 -> T.Touches(), +zs: Zo.Zones(), +e: {m == Some{x} : Maybe<&2, U32>}, h: Zo.Inside(T.Next(m, f), zs)) -> Zo.Inside(f(x), zs):
  (%e : Zo.Inside(T.Next(_, f), zs); h)

def in.after(+m: Maybe<&2, Me.St>, +us: List<&2, U32>, +cs: Mm.Buffers, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +zs: Zo.Zones(), +e: {m == Some{Me.St{us, cs}} : Maybe<&2, Me.St>}, h: Zo.Inside(T.After(m, f), zs)) -> Zo.Inside(f(us)(cs), zs):
  (%e : Zo.Inside(T.After(_, f), zs); h)

def in.wrote(+m: O.Ms(), +vs: List<&2, U32>, +cs: Mm.Buffers, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +zs: Zo.Zones(), +e: {m == Some{cs} : O.Ms()}, h: Zo.Inside(T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, m), f), zs)) -> Zo.Inside(f(vs)(cs), zs):
  (%e : Zo.Inside(T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, _), f), zs); h)

def picked(b: Bool, +A: R.End(), +B: R.End(), +TA: T.Touches(), +TB: T.Touches(), +zs: Zo.Zones(), +s: Me.St, -P: Data, h: {Bool.pick(R.End(), b, A, B) == Some{s} : R.End()}, o: Zo.Inside(Bool.pick(T.Touches(), b, TA, TB), zs),
  f: @+h: {A == Some{s} : R.End()} -> @+o: Zo.Inside(TA, zs) -> P, g: @+h: {B == Some{s} : R.End()} -> @+o: Zo.Inside(TB, zs) -> P) -> P:
  match b:
    case True{}:
      f(h)(o)
    case False{}:
      g(h)(o)

# after the write of a put
def Rest.of(+at: Sh.Exp, +b: U32, +j: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers) -> T.Touches():
  T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))

def put.in(+at: Sh.Exp, +b: U32, +j: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +zs: Zo.Zones(), +p: {Me.Exp.eval(at, n, vs, m) == Some{j} : Maybe<&2, U32>}, o: Zo.Inside(T.Code.touches(Sh.Code.put{b, at, e, d}, n, k, i, vs, m), zs)) ->
  K.P2({Tt.Writes(zs, b, j) == True{} : Bool}, Zo.Inside(Rest.of(at, b, j, e, d, n, k, i, vs, m), zs)):
  +N = T.Next(Me.Exp.eval(at, n, vs, m), +j => Con{T.Touch{True{}, b, j}, Rest.of(at, b, j, e, d, n, k, i, vs, m)})
  in.next(Me.Exp.eval(at, n, vs, m), j, +j => Con{T.Touch{True{}, b, j}, Rest.of(at, b, j, e, d, n, k, i, vs, m)}, zs, p, in.right(T.Exp.touches(e, n, vs, m), N, zs, in.right(T.Exp.touches(at, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), N), zs, o)))

# LEMMA: a run whose touches are in the zones writes only there
def run(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +zs: Zo.Zones(), +h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : R.End()}, +o: Zo.Inside(T.Code.touches(c, n, k, i, vs, m), zs)) -> Sa.From(zs, m, C.St.bs(s)):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, m}, s, h) : Sa.From(zs, m, C.St.bs(_))
      from.none(zs, m)
    case Sh.Code.set{+j, +e, +d}:
      X.given(U32, Me.St, Sa.From(zs, m, C.St.bs(s)), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, j, 0, x), m), s, h,
        +x => +p => +q => run(d, n, k, i, Me.With(U32, vs, j, 0, x), m, s, zs, q, in.next(Me.Exp.eval(e, n, vs, m), x, x => T.Code.touches(d, n, k, i, Me.With(U32, vs, j, 0, x), m), zs, p, in.right(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, j, 0, x), m)), zs, o))))
    case Sh.Code.put{+b, +at, +e, +d}:
      X.given(U32, Me.St, Sa.From(zs, m, C.St.bs(s)), Me.Exp.eval(at, n, vs, m), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs))), s, h,
        +j => +p => +q => X.given(U32, Me.St, Sa.From(zs, m, C.St.bs(s)), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)), s, q,
          +x => +p2 => +q2 => X.given(Mm.Buffers, Me.St, Sa.From(zs, m, C.St.bs(s)), Me.Write(m, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs), s, q2,
            +cs => +p3 => +q3 => from.then(zs, m, cs, C.St.bs(s),
              from.put(zs, m, b, j, x, cs, p3, K.p2.fst({Tt.Writes(zs, b, j) == True{} : Bool}, Zo.Inside(Rest.of(at, b, j, e, d, n, k, i, vs, m), zs), put.in(at, b, j, e, d, n, k, i, vs, m, zs, p, o))),
              run(d, n, k, i, vs, cs, s, zs, q3, in.wrote(Me.Write(m, b, j, x), vs, cs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), zs, p3,
                in.next(Me.Exp.eval(e, n, vs, m), x, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), zs, p2,
                  K.p2.snd({Tt.Writes(zs, b, j) == True{} : Bool}, Zo.Inside(Rest.of(at, b, j, e, d, n, k, i, vs, m), zs), put.in(at, b, j, e, d, n, k, i, vs, m, zs, p, o)))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, Sa.From(zs, m, C.St.bs(s)), Me.Exp.eval(t, n, vs, m), +x => Me.St.then(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        +x => +p => +q => (+o2 = in.next(Me.Exp.eval(t, n, vs, m), x, +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), zs, p,
            in.right(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), zs, o));
          +xs = Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m));
          +r = Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m));
          C.ran(Sa.From(zs, m, C.St.bs(s)), r, us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
            +us => +cs => +p2 => +q2 => from.then(zs, m, cs, C.St.bs(s),
              picked(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), zs, Me.St{us, cs}, Sa.From(zs, m, cs), p2, in.left(xs, T.After(r, ws => cs => T.Code.touches(d, n, k, i, ws, cs)), zs, o2),
                +h1 => +o1 => run(a, n, k, i, vs, m, Me.St{us, cs}, zs, h1, o1), +h1 => +o1 => run(b, n, k, i, vs, m, Me.St{us, cs}, zs, h1, o1)),
              run(d, n, k, i, us, cs, s, zs, q2, in.after(r, us, cs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), zs, p2, in.right(xs, T.After(r, ws => cs => T.Code.touches(d, n, k, i, ws, cs)), zs, o2)))))))
    case Sh.Code.switch{+e, +a, +d}:
      X.given(U32, Me.St, Sa.From(zs, m, C.St.bs(s)), Me.Exp.eval(e, n, vs, m), +x => Me.St.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        +x => +p => +q => (+o2 = in.next(Me.Exp.eval(e, n, vs, m), x, +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), zs, p,
            in.right(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)))), zs, o));
          C.ran(Sa.From(zs, m, C.St.bs(s)), Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
            +us => +cs => +p2 => +q2 => from.then(zs, m, cs, C.St.bs(s),
              run(a, n, x, 0, vs, m, Me.St{us, cs}, zs, p2, in.left(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)), zs, o2)),
              run(d, n, k, i, us, cs, s, zs, q2, in.after(Me.Code.run(a, n, x, 0, vs, m), us, cs, ws => ds => T.Code.touches(d, n, k, i, ws, ds), zs, p2, in.right(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)), zs, o2)))))))
    case Sh.Code.case{+a, +a2}:
      picked(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(a2, n, k, U32.inc(i), vs, m), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(a2, n, k, U32.inc(i), vs, m), zs, s, Sa.From(zs, m, C.St.bs(s)), h, o,
        +h1 => +o1 => run(a, n, k, i, vs, m, s, zs, h1, o1), +h1 => +o1 => run(a2, n, k, U32.inc(i), vs, m, s, zs, h1, o1))

# LEMMA: Keeps, when the turn takes x to y, and the lane saves u and w from them. All touches of the three runs are in the zones
def of.runs(+n: U32, +c: Sh.Code, +d: Sh.Code, +x: Me.St, +y: Me.St, +u: Me.St, +w: Me.St, +zs: Zo.Zones(), +turn: {Me.Code.run(c, n, 0, 0, C.St.vs(x), C.St.bs(x)) == Some{y} : R.End()}, +su: {Me.Code.run(d, n, 0, 0, C.St.vs(x), C.St.bs(x)) == Some{u} : R.End()},
  +sw: {Me.Code.run(d, n, 0, 0, C.St.vs(y), C.St.bs(y)) == Some{w} : R.End()}, +o: Zo.Inside(T.Code.touches(c, n, 0, 0, C.St.vs(x), C.St.bs(x)), zs), +ou: Zo.Inside(T.Code.touches(d, n, 0, 0, C.St.vs(x), C.St.bs(x)), zs), +ow: Zo.Inside(T.Code.touches(d, n, 0, 0, C.St.vs(y), C.St.bs(y)), zs)) ->
  Sa.Keeps(zs, C.St.bs(u), C.St.bs(w)):
  keeps.from(zs, C.St.bs(x), C.St.bs(u), C.St.bs(w), run(d, n, 0, 0, C.St.vs(x), C.St.bs(x), u, zs, su, ou), from.then(zs, C.St.bs(x), C.St.bs(y), C.St.bs(w), run(c, n, 0, 0, C.St.vs(x), C.St.bs(x), y, zs, turn, o), run(d, n, 0, 0, C.St.vs(y), C.St.bs(y), w, zs, sw, ow)))
