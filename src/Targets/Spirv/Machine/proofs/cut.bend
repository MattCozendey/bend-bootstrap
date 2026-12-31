import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Nq
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./floats/numbers.bend as Fn
import ./slice.bend as Sc
import ./together.bend as T
import ./together_marks.bend as Tm
import ./together_same.bend as Sm
import ./touched_there.bend as Th
import ../../Build/proofs/lanes_own_view.bend as O

# Control that ends earlier
# =========================
#
# The buffers u are the buffers m, but u ends control after the first z words. LEMMA code: a code that has an end from u on has the same end from m on, with the same touches, and touches no word of control from z on.
# So one run on the shorter control says how far a run reads.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mt() -> Data:
  Maybe<&2, Me.St>

# the first n words of control
def Low(n: Nat, +u: Mm.Buffers, +m: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      K.P2({Me.Read(u, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : Mu()}, Low(p, u, m))

def Cut(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers) -> Data:
  K.P2({Tm.Size(Mm.Buffers.at(u, 0)) == Some{z} : Mu()}, K.P2(Low(U32.to_nat(z), u, m), Sc.Shared.same(u, m)))

# the touch is before the end
def In(+z: U32, t: T.Touch) -> Bool:
  match t:
    case T.Touch{_, b, i}:
      Bool.not(U32.is_eq(b, 0)) || U32.is_lt(i, z)

def Each(ts: T.Touches(), +z: U32) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      In(z, t) && Each(rest, z)

# Only the four buffers
# ---------------------

def Four(+b: U32) -> Bool:
  U32.is_eq(b, 0) || (U32.is_eq(b, 1) || (U32.is_eq(b, 2) || U32.is_eq(b, 3)))

def Exp.four(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{b, i}:
      Four(b) && Exp.four(i)
    case Sh.Exp.op{_, x, y}:
      Exp.four(x) && Exp.four(y)
    case Sh.Exp.ones{x}:
      Exp.four(x)
    case Sh.Exp.pick{c, x, y}:
      Exp.four(c) && (Exp.four(x) && Exp.four(y))
    case _:
      True{}

def Code.four(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, e, d}:
      Exp.four(e) && Code.four(d)
    case Sh.Code.put{b, i, e, d}:
      Four(b) && (Exp.four(i) && (Exp.four(e) && Code.four(d)))
    case Sh.Code.if{t, a, b, d}:
      Exp.four(t) && (Code.four(a) && (Code.four(b) && Code.four(d)))
    case Sh.Code.switch{e, cs, d}:
      Exp.four(e) && (Code.four(cs) && Code.four(d))
    case Sh.Code.case{a, cs}:
      Code.four(a) && Code.four(cs)

# One word
# --------

def or.l(a: Bool, +b: Bool, h: Yes(a)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(b), h)

def low.if(b: Bool, +p: Nat, +q: Nat, +u: Mm.Buffers, +m: Mm.Buffers, +e: {Nat.is_eq(p, q) == b : Bool}, l: {Nat.is_le(1n+p, 1n+q) == True{} : Bool}, h: {Me.Read(u, 0, Gr.U(q)) == Me.Read(m, 0, Gr.U(q)) : Mu()},
  next: {Nat.is_le(1n+p, q) == True{} : Bool} -> {Me.Read(u, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : Mu()}) -> {Me.Read(u, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : Mu()}:
  match b:
    case True{}:
      %Equal.sym(Nat, p, q, K.eq.nat(p, q, e)) : {Me.Read(u, 0, Gr.U(_)) == Me.Read(m, 0, Gr.U(_)) : Mu()}
      h
    case False{}:
      next(O.le.drop(p, q, l, e))

def low.at(n: Nat, +p: Nat, +u: Mm.Buffers, +m: Mm.Buffers, l: {Nat.is_le(1n+p, n) == True{} : Bool}, h: Low(n, u, m)) -> {Me.Read(u, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : Mu()}:
  match n l h:
    case 0n l _:
      K.ff({Me.Read(u, 0, Gr.U(p)) == Me.Read(m, 0, Gr.U(p)) : Mu()}, l)
    case 1n++q l Tuple{b, r}:
      low.if(Nat.is_eq(p, q), p, q, u, m, {==}, l, b, k => low.at(q, p, u, m, k, r))

# what a read of u says
def Same(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +b: U32, +j: U32) -> Data:
  K.P2({Me.Read(u, b, j) == Me.Read(m, b, j) : Mu()}, Yes(Bool.not(U32.is_eq(b, 0)) || U32.is_lt(j, z)))

def zero.same(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +j: U32, a: Cut(z, u, m), h: Yes(Maybe.is_some(&2, U32, Me.Read(u, 0, j)))) -> Same(z, u, m, 0, j):
  match a:
    case Tuple{+s, Tuple{+l, _}}:
      +i : Yes(U32.is_lt(j, z)) = (%s : Yes(Th.Before(_, j)); Th.read.of(Mm.Buffers.at(u, 0), j, h))
      +g = low.at(U32.to_nat(z), U32.to_nat(j), u, m, K.lt.le(U32.to_nat(j), U32.to_nat(z), Nq.lt.nat(j, z, i)), l)
      ((%Equal.sym(U32, j, Gr.U(U32.to_nat(j)), Fn.of(j)) : {Me.Read(u, 0, _) == Me.Read(m, 0, _) : Mu()}; g), i)

def far.same(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +b: U32, +c: U32, +j: U32, +e: {b == c : U32}, +n: Yes(Bool.not(U32.is_eq(c, 0))), h: Sc.Buffer.same(u, m, c)) -> Same(z, u, m, b, j):
  %Equal.sym(U32, b, c, e) : Same(z, u, m, _, j)
  (O.buffer.read(u, m, c, j, h), or.l(Bool.not(U32.is_eq(c, 0)), U32.is_lt(j, z), n))

def same.of(p: Bool, q: Bool, r: Bool, s: Bool, +z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +b: U32, +j: U32, +e0: {U32.is_eq(b, 0) == p : Bool}, +e1: {U32.is_eq(b, 1) == q : Bool}, +e2: {U32.is_eq(b, 2) == r : Bool}, +e3: {U32.is_eq(b, 3) == s : Bool},
  +f: Yes(p || (q || (r || s))), +a: Cut(z, u, m), +h: Yes(Maybe.is_some(&2, U32, Me.Read(u, b, j)))) -> Same(z, u, m, b, j):
  match p q r s:
    case True{} _ _ _:
      +o = U.u32.eq(b, 0, e0)
      %Equal.sym(U32, b, 0, o) : Same(z, u, m, _, j)
      zero.same(z, u, m, j, a, (%o : Yes(Maybe.is_some(&2, U32, Me.Read(u, _, j))); h))
    case False{} True{} _ _:
      (_, (_, (g, _))) = a
      far.same(z, u, m, b, 1, j, U.u32.eq(b, 1, e1), {==}, g)
    case False{} False{} True{} _:
      (_, (_, (_, (g, _)))) = a
      far.same(z, u, m, b, 2, j, U.u32.eq(b, 2, e2), {==}, g)
    case False{} False{} False{} True{}:
      (_, (_, (_, (_, g)))) = a
      far.same(z, u, m, b, 3, j, U.u32.eq(b, 3, e3), {==}, g)
    case False{} False{} False{} False{}:
      K.ff(Same(z, u, m, b, j), f)

def same(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +b: U32, +j: U32, +f: Yes(Four(b)), +a: Cut(z, u, m), +h: Yes(Maybe.is_some(&2, U32, Me.Read(u, b, j)))) -> Same(z, u, m, b, j):
  same.of(U32.is_eq(b, 0), U32.is_eq(b, 1), U32.is_eq(b, 2), U32.is_eq(b, 3), z, u, m, b, j, {==}, {==}, {==}, {==}, f, a, h)

def low.after(n: Nat, +u: Mm.Buffers, +m: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +m2: Mm.Buffers, +p: Sm.Wrote(u, c, j, y, u2), +q: Sm.Wrote(m, c, j, y, m2), h: Low(n, u, m)) -> Low(n, u2, m2):
  match n h:
    case 0n _:
      Unit{}
    case 1n++k Tuple{+b, r}:
      (O.word.after(u, m, c, j, y, u2, m2, p, q, 0, Gr.U(k), b), low.after(k, u, m, c, j, y, u2, m2, p, q, r))

def size.after(+u: Mm.Buffers, +c: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +z: U32, +p: Sm.Wrote(u, c, j, y, u2), h: {Tm.Size(Mm.Buffers.at(u, 0)) == Some{z} : Mu()}) -> {Tm.Size(Mm.Buffers.at(u2, 0)) == Some{z} : Mu()}:
  %Tm.size.at(u2, 0) : {_ == Some{z} : Mu()}
  %Equal.sym(Tr.Tree<U32>, Tm.Sizes(u2), Tm.Sizes(u), Th.write.size(u, c, j, y, u2, p)) : {Tr.Tree.get(U32, _, 0) == Some{z} : Mu()}
  %Equal.sym(Mu(), Tr.Tree.get(U32, Tm.Sizes(u), 0), Tm.Size(Mm.Buffers.at(u, 0)), Tm.size.at(u, 0)) : {_ == Some{z} : Mu()}
  h

def Wrote(+z: U32, +m: Mm.Buffers, +b: U32, +j: U32, +y: U32, +u2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, m2 => K.P2({Me.Write(m, b, j, y) == Some{m2} : Maybe<&2, Mm.Buffers>}, Cut(z, u2, m2))>

def write.of(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +b: U32, +j: U32, +y: U32, +u2: Mm.Buffers, a: Cut(z, u, m), +p: Sm.Wrote(u, b, j, y, u2), h: Sm.Writes(m, b, j, y)) -> Wrote(z, m, b, j, y, u2):
  match a h:
    case Tuple{s, Tuple{l, Tuple{b1, Tuple{b2, b3}}}} Tuple{+m2, Tuple{e, +q}}:
      (m2, (e, (size.after(u, b, j, y, u2, z, p, s), (low.after(U32.to_nat(z), u, m, b, j, y, u2, m2, p, q, l),
        (O.buffer.after(u, m, b, j, y, u2, m2, p, q, 1, b1), (O.buffer.after(u, m, b, j, y, u2, m2, p, q, 2, b2), O.buffer.after(u, m, b, j, y, u2, m2, p, q, 3, b3)))))))

def write(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +b: U32, +j: U32, +y: U32, +u2: Mm.Buffers, +f: Yes(Four(b)), +a: Cut(z, u, m), +e: {Me.Write(u, b, j, y) == Some{u2} : Maybe<&2, Mm.Buffers>}) -> K.P2(Wrote(z, m, b, j, y, u2), Yes(In(z, T.Touch{True{}, b, j}))):
  +w = Sm.wrote(Mm.Buffers.at(u, b), u, b, j, y, u2, {==}, e)
  +r = K.p2.snd(Sm.Wrote(u, b, j, y, u2), Yes(Maybe.is_some(&2, U32, Me.Read(u, b, j))), w)
  +s = same(z, u, m, b, j, f, a, r)
  (write.of(z, u, m, b, j, y, u2, a, K.p2.fst(Sm.Wrote(u, b, j, y, u2), Yes(Maybe.is_some(&2, U32, Me.Read(u, b, j))), w),
    Sm.writes(Mm.Buffers.at(m, b), m, b, j, y, {==}, Sm.some.yes(Me.Read(u, b, j), Me.Read(m, b, j), K.p2.fst({Me.Read(u, b, j) == Me.Read(m, b, j) : Mu()}, Yes(In(z, T.Touch{True{}, b, j})), s), r))),
   K.p2.snd({Me.Read(u, b, j) == Me.Read(m, b, j) : Mu()}, Yes(In(z, T.Touch{True{}, b, j})), s))

# The two lists of touches
# ------------------------

def Two(+z: U32, +a: T.Touches(), +b: T.Touches()) -> Data:
  K.P2({a == b : T.Touches()}, Yes(Each(a, z)))

def each.both(xs: T.Touches(), +ys: T.Touches(), +z: U32, h: Yes(Each(xs, z)), g: Yes(Each(ys, z))) -> Yes(Each(T.Both(xs, ys), z)):
  match xs h:
    case Nil{} _:
      g
    case Con{+t, +rest} +h0:
      K.and.i(In(z, t), Each(T.Both(rest, ys), z), K.and.l(In(z, t), Each(rest, z), h0), each.both(rest, ys, z, K.and.r(In(z, t), Each(rest, z), h0), g))

def two.both(+z: U32, +a: T.Touches(), +a2: T.Touches(), +b: T.Touches(), +b2: T.Touches(), h: Two(z, a, a2), g: Two(z, b, b2)) -> Two(z, T.Both(a, b), T.Both(a2, b2)):
  match h g:
    case Tuple{+e, i} Tuple{+f, k}:
      (%e : {T.Both(a, b) == T.Both(_, b2) : T.Touches()}; (%f : {T.Both(a, b) == T.Both(a, _) : T.Touches()}; {==}), each.both(a, b, z, i, k))

def two.next(-q: Mu(), -r: Mu(), -f: U32 -> T.Touches(), -g: U32 -> T.Touches(), +z: U32, +v: U32, +e: {q == Some{v} : Mu()}, +d: {r == Some{v} : Mu()}, h: Two(z, f(v), g(v))) -> Two(z, T.Next(q, f), T.Next(r, g)):
  %Equal.sym(Mu(), q, Some{v}, e) : Two(z, T.Next(_, f), T.Next(r, g))
  %Equal.sym(Mu(), r, Some{v}, d) : Two(z, T.Next(Some{v}, f), T.Next(_, g))
  h

def two.after(-q: Mt(), -r: Mt(), -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -g: List<&2, U32> -> Mm.Buffers -> T.Touches(), +z: U32, +vs: List<&2, U32>, +c: Mm.Buffers, +d: Mm.Buffers,
  +e: {q == Some{Me.St{vs, c}} : Mt()}, +i: {r == Some{Me.St{vs, d}} : Mt()}, h: Two(z, f(vs)(c), g(vs)(d))) -> Two(z, T.After(q, f), T.After(r, g)):
  %Equal.sym(Mt(), q, Some{Me.St{vs, c}}, e) : Two(z, T.After(_, f), T.After(r, g))
  %Equal.sym(Mt(), r, Some{Me.St{vs, d}}, i) : Two(z, T.After(Some{Me.St{vs, c}}, f), T.After(_, g))
  h

def two.wrote(-q: Maybe<&2, Mm.Buffers>, -r: Maybe<&2, Mm.Buffers>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -g: List<&2, U32> -> Mm.Buffers -> T.Touches(), +z: U32, +vs: List<&2, U32>, +c: Mm.Buffers, +d: Mm.Buffers,
  +e: {q == Some{c} : Maybe<&2, Mm.Buffers>}, +i: {r == Some{d} : Maybe<&2, Mm.Buffers>}, h: Two(z, f(vs)(c), g(vs)(d))) ->
  Two(z, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, q), f), T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, r), g)):
  %Equal.sym(Maybe<&2, Mm.Buffers>, q, Some{c}, e) : Two(z, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), f), T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, r), g))
  %Equal.sym(Maybe<&2, Mm.Buffers>, r, Some{d}, i) : Two(z, f(vs)(c), T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), g))
  h

def two.con(+z: U32, +t: T.Touch, +a: T.Touches(), +b: T.Touches(), i: Yes(In(z, t)), h: Two(z, a, b)) -> Two(z, Con{t, a}, Con{t, b}):
  match h:
    case Tuple{+e, g}:
      (%e : {Con{t, a} == Con{t, _} : T.Touches()}; {==}, K.and.i(In(z, t), Each(a, z), i, g))

def bind.to(-A: Data, -B: Data, -q: Maybe<&2, A>, -f: A -> Maybe<&2, B>, -v: A, +y: B, +e: {q == Some{v} : Maybe<&2, A>}, h: {f(v) == Some{y} : Maybe<&2, B>}) -> {Maybe.bind(&2, A, B, q, f) == Some{y} : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, A>, q, Some{v}, e) : {Maybe.bind(&2, A, B, _, f) == Some{y} : Maybe<&2, B>}
  h

def then.to(-q: Mt(), -f: List<&2, U32> -> Mm.Buffers -> Mt(), -vs: List<&2, U32>, -c: Mm.Buffers, +y: Me.St, +e: {q == Some{Me.St{vs, c}} : Mt()}, h: {f(vs)(c) == Some{y} : Mt()}) -> {Me.St.then(q, f) == Some{y} : Mt()}:
  %Equal.sym(Mt(), q, Some{Me.St{vs, c}}, e) : {Me.St.then(_, f) == Some{y} : Mt()}
  h

# Expressions
# -----------

def Ev(+z: U32, +e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +x: U32) -> Data:
  K.P2({Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, Two(z, T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m)))

def read(+z: U32, +u: Mm.Buffers, +m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +e: {Me.Read(u, b, j) == Some{x} : Mu()}, h: Same(z, u, m, b, j)) -> K.P2({Me.Read(m, b, j) == Some{x} : Mu()}, Yes(In(z, T.Touch{False{}, b, j}))):
  match h:
    case Tuple{s, i}:
      (Equal.trans(Mu(), Me.Read(m, b, j), Me.Read(u, b, j), Some{x}, Equal.sym(Mu(), Me.Read(u, b, j), Me.Read(m, b, j), s), e), i)

def ev.at(+z: U32, +b: U32, +i: Sh.Exp, +n: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +x: U32, +j: U32, +p: {Me.Exp.eval(i, n, vs, u) == Some{j} : Mu()}, h: Ev(z, i, n, vs, u, m, j),
  r: K.P2({Me.Read(m, b, j) == Some{x} : Mu()}, Yes(In(z, T.Touch{False{}, b, j})))) -> Ev(z, Sh.Exp.at{b, i}, n, vs, u, m, x):
  match h r:
    case Tuple{+e, t} Tuple{q, +o}:
      (bind.to(U32, U32, Me.Exp.eval(i, n, vs, m), v => Me.Read(m, b, v), j, x, e, q),
       two.both(z, T.Exp.touches(i, n, vs, u), T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, u), v => [T.Touch{False{}, b, v}]), T.Next(Me.Exp.eval(i, n, vs, m), v => [T.Touch{False{}, b, v}]), t,
         two.next(Me.Exp.eval(i, n, vs, u), Me.Exp.eval(i, n, vs, m), v => [T.Touch{False{}, b, v}], v => [T.Touch{False{}, b, v}], z, j, p, e, ({==}, K.and.i(In(z, T.Touch{False{}, b, j}), True{}, o, {==})))))

def ev.op(+z: U32, +o: Sh.Bin, +y: Sh.Exp, +w: Sh.Exp, +n: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +x: U32, +a: U32, +b: U32, +q: {Me.Bin.eval(o, a, b) == Some{x} : Mu()}, h: Ev(z, y, n, vs, u, m, a), g: Ev(z, w, n, vs, u, m, b)) -> Ev(z, Sh.Exp.op{o, y, w}, n, vs, u, m, x):
  match h g:
    case Tuple{+e, t} Tuple{+f, r}:
      (bind.to(U32, U32, Me.Exp.eval(y, n, vs, m), +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(w, n, vs, m), d => Me.Bin.eval(o, c, d)), a, x, e, bind.to(U32, U32, Me.Exp.eval(w, n, vs, m), d => Me.Bin.eval(o, a, d), b, x, f, q)),
       two.both(z, T.Exp.touches(y, n, vs, u), T.Exp.touches(y, n, vs, m), T.Exp.touches(w, n, vs, u), T.Exp.touches(w, n, vs, m), t, r))

def ev.ones(+z: U32, +y: Sh.Exp, +n: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +x: U32, +a: U32, +q: {Some{Me.Ones(a)} == Some{x} : Mu()}, h: Ev(z, y, n, vs, u, m, a)) -> Ev(z, Sh.Exp.ones{y}, n, vs, u, m, x):
  match h:
    case Tuple{+e, t}:
      (bind.to(U32, U32, Me.Exp.eval(y, n, vs, m), c => Some{Me.Ones(c)}, a, x, e, q), t)

def ev.pick(+z: U32, +c: Sh.Exp, +y: Sh.Exp, +w: Sh.Exp, +n: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +x: U32, +t: U32, +a: U32, +b: U32, +q: {Some{Me.Pick(t, a, b)} == Some{x} : Mu()},
  k: Ev(z, c, n, vs, u, m, t), h: Ev(z, y, n, vs, u, m, a), g: Ev(z, w, n, vs, u, m, b)) -> Ev(z, Sh.Exp.pick{c, y, w}, n, vs, u, m, x):
  match k h g:
    case Tuple{+d, s} Tuple{+e, t1} Tuple{+f, r}:
      (bind.to(U32, U32, Me.Exp.eval(c, n, vs, m), +i => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(w, n, vs, m), l => Some{Me.Pick(i, j, l)})), t, x, d,
         bind.to(U32, U32, Me.Exp.eval(y, n, vs, m), +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(w, n, vs, m), l => Some{Me.Pick(t, j, l)}), a, x, e, bind.to(U32, U32, Me.Exp.eval(w, n, vs, m), l => Some{Me.Pick(t, a, l)}, b, x, f, q))),
       two.both(z, T.Exp.touches(c, n, vs, u), T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(y, n, vs, u), T.Exp.touches(w, n, vs, u)), T.Both(T.Exp.touches(y, n, vs, m), T.Exp.touches(w, n, vs, m)), s,
         two.both(z, T.Exp.touches(y, n, vs, u), T.Exp.touches(y, n, vs, m), T.Exp.touches(w, n, vs, u), T.Exp.touches(w, n, vs, m), t1, r)))

def exp(e: Sh.Exp, +z: U32, +n: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +x: U32, +f: Yes(Exp.four(e)), +a: Cut(z, u, m), h: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}) -> Ev(z, e, n, vs, u, m, x):
  match e:
    case Sh.Exp.k{_}:
      (h, ({==}, {==}))
    case Sh.Exp.var{_}:
      (h, ({==}, {==}))
    case Sh.Exp.lane{}:
      (h, ({==}, {==}))
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, Ev(z, Sh.Exp.at{b, i}, n, vs, u, m, x), Me.Exp.eval(i, n, vs, u), v => Me.Read(u, b, v), x, h, j => p => q =>
        ev.at(z, b, i, n, vs, u, m, x, j, p, exp(i, z, n, vs, u, m, j, K.and.r(Four(b), Exp.four(i), f), a, p),
          read(z, u, m, b, j, x, q, same(z, u, m, b, j, K.and.l(Four(b), Exp.four(i), f), a, Th.got(Me.Read(u, b, j), x, q)))))
    case Sh.Exp.op{+o, +y, +w}:
      X.given(U32, U32, Ev(z, Sh.Exp.op{o, y, w}, n, vs, u, m, x), Me.Exp.eval(y, n, vs, u), +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(w, n, vs, u), d => Me.Bin.eval(o, c, d)), x, h, c => p => q =>
        X.given(U32, U32, Ev(z, Sh.Exp.op{o, y, w}, n, vs, u, m, x), Me.Exp.eval(w, n, vs, u), d => Me.Bin.eval(o, c, d), x, q, d => p2 => q2 =>
          ev.op(z, o, y, w, n, vs, u, m, x, c, d, q2, exp(y, z, n, vs, u, m, c, K.and.l(Exp.four(y), Exp.four(w), f), a, p), exp(w, z, n, vs, u, m, d, K.and.r(Exp.four(y), Exp.four(w), f), a, p2))))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, Ev(z, Sh.Exp.ones{y}, n, vs, u, m, x), Me.Exp.eval(y, n, vs, u), c => Some{Me.Ones(c)}, x, h, c => p => q => ev.ones(z, y, n, vs, u, m, x, c, q, exp(y, z, n, vs, u, m, c, f, a, p)))
    case Sh.Exp.pick{+c, +y, +w}:
      +f2 = K.and.r(Exp.four(c), Exp.four(y) && Exp.four(w), f)
      X.given(U32, U32, Ev(z, Sh.Exp.pick{c, y, w}, n, vs, u, m, x), Me.Exp.eval(c, n, vs, u), +i => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, u), +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(w, n, vs, u), l => Some{Me.Pick(i, j, l)})), x, h, i => p => q =>
        X.given(U32, U32, Ev(z, Sh.Exp.pick{c, y, w}, n, vs, u, m, x), Me.Exp.eval(y, n, vs, u), +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(w, n, vs, u), l => Some{Me.Pick(i, j, l)}), x, q, j => p2 => q2 =>
          X.given(U32, U32, Ev(z, Sh.Exp.pick{c, y, w}, n, vs, u, m, x), Me.Exp.eval(w, n, vs, u), l => Some{Me.Pick(i, j, l)}, x, q2, l => p3 => q3 =>
            ev.pick(z, c, y, w, n, vs, u, m, x, i, j, l, q3, exp(c, z, n, vs, u, m, i, K.and.l(Exp.four(c), Exp.four(y) && Exp.four(w), f), a, p), exp(y, z, n, vs, u, m, j, K.and.l(Exp.four(y), Exp.four(w), f2), a, p2),
              exp(w, z, n, vs, u, m, l, K.and.r(Exp.four(y), Exp.four(w), f2), a, p3)))))

# Codes
# -----

def Ran(+z: U32, +c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +s: Me.St) -> Data:
  Sigma<&2, &2, Mm.Buffers, m2 => K.P2({Me.Code.run(c, n, k, i, vs, m) == Some{Me.St{C.St.vs(s), m2}} : Mt()}, K.P2(Cut(z, C.St.bs(s), m2), Two(z, T.Code.touches(c, n, k, i, vs, u), T.Code.touches(c, n, k, i, vs, m))))>

def ran.set(+z: U32, +v: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +s: Me.St, +x: U32, +p: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, h: Ev(z, e, n, vs, u, m, x), g: Ran(z, d, n, k, i, Me.With(U32, vs, v, 0, x), u, m, s)) ->
  Ran(z, Sh.Code.set{v, e, d}, n, k, i, vs, u, m, s):
  match h g:
    case Tuple{+q, t} Tuple{+m2, Tuple{r, Tuple{a, w}}}:
      (m2, (bind.to(U32, Me.St, Me.Exp.eval(e, n, vs, m), y => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, y), m), x, Me.St{C.St.vs(s), m2}, q, r), (a,
        two.both(z, T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, u), y => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, y), u)), T.Next(Me.Exp.eval(e, n, vs, m), y => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, y), m)), t,
          two.next(Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), y => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, y), u), y => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, y), m), z, x, p, q, w)))))

# what comes after the place and the value of a put
def Put.rest(+b: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +q: Mu(), +j: U32) -> T.Touches():
  Con{T.Touch{True{}, b, j}, T.Next(q, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}

def ran.put(+z: U32, +b: U32, +y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +s: Me.St, +j: U32, +x: U32, +u2: Mm.Buffers, +m1: Mm.Buffers,
  +p: {Me.Exp.eval(y, n, vs, u) == Some{j} : Mu()}, +p2: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, +p3: {Me.Write(u, b, j, x) == Some{u2} : Maybe<&2, Mm.Buffers>}, +q3: {Me.Write(m, b, j, x) == Some{m1} : Maybe<&2, Mm.Buffers>}, +o: Yes(In(z, T.Touch{True{}, b, j})),
  h: Ev(z, y, n, vs, u, m, j), h2: Ev(z, e, n, vs, u, m, x), g: Ran(z, d, n, k, i, vs, u2, m1, s)) -> Ran(z, Sh.Code.put{b, y, e, d}, n, k, i, vs, u, m, s):
  match h h2 g:
    case Tuple{+q, t} Tuple{+q2, t2} Tuple{+m2, Tuple{r, Tuple{a, w}}}:
      +E = Me.Exp.eval(e, n, vs, u)
      +F = Me.Exp.eval(e, n, vs, m)
      (m2, (bind.to(U32, Me.St, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, F, o => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, o), cs => Me.Code.run(d, n, k, i, vs, cs))), j, Me.St{C.St.vs(s), m2}, q,
          bind.to(U32, Me.St, F, o => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, o), cs => Me.Code.run(d, n, k, i, vs, cs)), x, Me.St{C.St.vs(s), m2}, q2,
            bind.to(Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs), m1, Me.St{C.St.vs(s), m2}, q3, r))), (a,
        two.both(z, T.Exp.touches(y, n, vs, u), T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(y, n, vs, u), +v => Put.rest(b, d, n, k, i, vs, u, E, v))), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Put.rest(b, d, n, k, i, vs, m, F, v))), t,
          two.both(z, T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, u), +v => Put.rest(b, d, n, k, i, vs, u, E, v)), T.Next(Me.Exp.eval(y, n, vs, m), +v => Put.rest(b, d, n, k, i, vs, m, F, v)), t2,
            two.next(Me.Exp.eval(y, n, vs, u), Me.Exp.eval(y, n, vs, m), +v => Put.rest(b, d, n, k, i, vs, u, E, v), +v => Put.rest(b, d, n, k, i, vs, m, F, v), z, j, p, q,
              two.con(z, T.Touch{True{}, b, j}, T.Next(E, o => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, o)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), T.Next(F, o => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, o)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), o,
                two.next(E, F, o => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, o)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), o => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, o)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), z, x, p2, q2,
                  two.wrote(Me.Write(u, b, j, x), Me.Write(m, b, j, x), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws => cs => T.Code.touches(d, n, k, i, ws, cs), z, vs, u2, m1, p3, q3, w)))))))))

def put.go(+z: U32, +b: U32, +y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +s: Me.St, +j: U32, +x: U32, +u2: Mm.Buffers,
  +p: {Me.Exp.eval(y, n, vs, u) == Some{j} : Mu()}, +p2: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, +p3: {Me.Write(u, b, j, x) == Some{u2} : Maybe<&2, Mm.Buffers>},
  h: Ev(z, y, n, vs, u, m, j), h2: Ev(z, e, n, vs, u, m, x), w: K.P2(Wrote(z, m, b, j, x, u2), Yes(In(z, T.Touch{True{}, b, j}))), go: @+m1: Mm.Buffers -> @+a: Cut(z, u2, m1) -> Ran(z, d, n, k, i, vs, u2, m1, s)) -> Ran(z, Sh.Code.put{b, y, e, d}, n, k, i, vs, u, m, s):
  match w:
    case Tuple{Tuple{+m1, Tuple{+q3, +a1}}, +o}:
      ran.put(z, b, y, e, d, n, k, i, vs, u, m, s, j, x, u2, m1, p, p2, p3, q3, o, h, h2, go(m1)(a1))

def Way(+z: U32, r: Mt(), +a: T.Touches(), +b: T.Touches(), +s: Me.St) -> Data:
  Sigma<&2, &2, Mm.Buffers, m2 => K.P2({r == Some{Me.St{C.St.vs(s), m2}} : Mt()}, K.P2(Cut(z, C.St.bs(s), m2), Two(z, a, b)))>

def branch(t: Bool, +z: U32, -A: Mt(), -B: Mt(), -A2: Mt(), -B2: Mt(), -TA: T.Touches(), -TB: T.Touches(), -TA2: T.Touches(), -TB2: T.Touches(), +s: Me.St, h: {Bool.pick(Mt(), t, A, B) == Some{s} : Mt()},
  f: @p: {A == Some{s} : Mt()} -> Way(z, A2, TA, TA2, s), g: @p: {B == Some{s} : Mt()} -> Way(z, B2, TB, TB2, s)) -> Way(z, Bool.pick(Mt(), t, A2, B2), Bool.pick(T.Touches(), t, TA, TB), Bool.pick(T.Touches(), t, TA2, TB2), s):
  match t:
    case True{}:
      f(h)
    case False{}:
      g(h)

# the part of a code before the rest: one of two, or a case of a chain
type Part is Data:
  Part.if{a: Sh.Code, b: Sh.Code}
  Part.switch{cs: Sh.Code}

def Part.run(w: Part, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +y: U32) -> Mt():
  match w:
    case Part.if{a, b}:
      Bool.pick(Mt(), U32.is_ne(y, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m))
    case Part.switch{cs}:
      Me.Code.run(cs, n, y, 0, vs, m)

def Part.touches(w: Part, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +y: U32) -> T.Touches():
  match w:
    case Part.if{a, b}:
      Bool.pick(T.Touches(), U32.is_ne(y, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m))
    case Part.switch{cs}:
      T.Code.touches(cs, n, y, 0, vs, m)

def ran.last(+z: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +s: Me.St, +x: U32, +ws: List<&2, U32>, +cs: Mm.Buffers, +w1: Part,
  +p: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, +p2: {Part.run(w1, n, k, i, vs, u, x) == Some{Me.St{ws, cs}} : Mt()}, +c2: Mm.Buffers, +q: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, t: Two(z, T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m)), +r: {Part.run(w1, n, k, i, vs, m, x) == Some{Me.St{ws, c2}} : Mt()}, w: Two(z, Part.touches(w1, n, k, i, vs, u, x), Part.touches(w1, n, k, i, vs, m, x)), go: Ran(z, d, n, k, i, ws, cs, c2, s)) ->
  Way(z, Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), y => Me.St.then(Part.run(w1, n, k, i, vs, m, y), us => ds => Me.Code.run(d, n, k, i, us, ds))),
    T.Both(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), +y => T.Both(Part.touches(w1, n, k, i, vs, u, y), T.After(Part.run(w1, n, k, i, vs, u, y), us => ds => T.Code.touches(d, n, k, i, us, ds))))),
    T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +y => T.Both(Part.touches(w1, n, k, i, vs, m, y), T.After(Part.run(w1, n, k, i, vs, m, y), us => ds => T.Code.touches(d, n, k, i, us, ds))))), s):
  match go:
    case Tuple{+m2, Tuple{+r2, Tuple{a2, w2}}}:
      (m2, (bind.to(U32, Me.St, Me.Exp.eval(e, n, vs, m), y => Me.St.then(Part.run(w1, n, k, i, vs, m, y), us => ds => Me.Code.run(d, n, k, i, us, ds)), x, Me.St{C.St.vs(s), m2}, q, then.to(Part.run(w1, n, k, i, vs, m, x), us => ds => Me.Code.run(d, n, k, i, us, ds), ws, c2, Me.St{C.St.vs(s), m2}, r, r2)), (a2,
        two.both(z, T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, u), +y => T.Both(Part.touches(w1, n, k, i, vs, u, y), T.After(Part.run(w1, n, k, i, vs, u, y), us => ds => T.Code.touches(d, n, k, i, us, ds)))),
          T.Next(Me.Exp.eval(e, n, vs, m), +y => T.Both(Part.touches(w1, n, k, i, vs, m, y), T.After(Part.run(w1, n, k, i, vs, m, y), us => ds => T.Code.touches(d, n, k, i, us, ds)))), t,
          two.next(Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), +y => T.Both(Part.touches(w1, n, k, i, vs, u, y), T.After(Part.run(w1, n, k, i, vs, u, y), us => ds => T.Code.touches(d, n, k, i, us, ds))), +y => T.Both(Part.touches(w1, n, k, i, vs, m, y), T.After(Part.run(w1, n, k, i, vs, m, y), us => ds => T.Code.touches(d, n, k, i, us, ds))), z, x, p, q,
            two.both(z, Part.touches(w1, n, k, i, vs, u, x), Part.touches(w1, n, k, i, vs, m, x), T.After(Part.run(w1, n, k, i, vs, u, x), us => ds => T.Code.touches(d, n, k, i, us, ds)), T.After(Part.run(w1, n, k, i, vs, m, x), us => ds => T.Code.touches(d, n, k, i, us, ds)), w,
              two.after(Part.run(w1, n, k, i, vs, u, x), Part.run(w1, n, k, i, vs, m, x), us => ds => T.Code.touches(d, n, k, i, us, ds), us => ds => T.Code.touches(d, n, k, i, us, ds), z, ws, cs, c2, p2, r, w2)))))))

# after a run from u to ws and cs, and from m to ws and c2, comes d
def ran.then(+z: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +s: Me.St, +x: U32, +ws: List<&2, U32>, +cs: Mm.Buffers, +w1: Part,
  +p: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, +p2: {Part.run(w1, n, k, i, vs, u, x) == Some{Me.St{ws, cs}} : Mt()}, h: Ev(z, e, n, vs, u, m, x), g: Way(z, Part.run(w1, n, k, i, vs, m, x), Part.touches(w1, n, k, i, vs, u, x), Part.touches(w1, n, k, i, vs, m, x), Me.St{ws, cs}), go: @+c2: Mm.Buffers -> @+a: Cut(z, cs, c2) -> Ran(z, d, n, k, i, ws, cs, c2, s)) ->
  Way(z, Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), y => Me.St.then(Part.run(w1, n, k, i, vs, m, y), us => ds => Me.Code.run(d, n, k, i, us, ds))),
    T.Both(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), +y => T.Both(Part.touches(w1, n, k, i, vs, u, y), T.After(Part.run(w1, n, k, i, vs, u, y), us => ds => T.Code.touches(d, n, k, i, us, ds))))),
    T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +y => T.Both(Part.touches(w1, n, k, i, vs, m, y), T.After(Part.run(w1, n, k, i, vs, m, y), us => ds => T.Code.touches(d, n, k, i, us, ds))))), s):
  match h g:
    case Tuple{+q, t} Tuple{+c2, Tuple{+r, Tuple{+a, w}}}:
      ran.last(z, e, d, n, k, i, vs, u, m, s, x, ws, cs, w1, p, p2, c2, q, t, r, w, go(c2)(a))

# LEMMA
def code(c: Sh.Code, +z: U32, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +m: Mm.Buffers, +s: Me.St, +f: Yes(Code.four(c)), +a: Cut(z, u, m), h: {Me.Code.run(c, n, k, i, vs, u) == Some{s} : Mt()}) -> Ran(z, c, n, k, i, vs, u, m, s):
  match c:
    case Sh.Code.end{}:
      +e = Tp.some.inj(Me.St, Me.St{vs, u}, s, h)
      %e : Ran(z, Sh.Code.end{}, n, k, i, vs, u, m, _)
      (m, ({==}, (a, ({==}, {==}))))
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Ran(z, Sh.Code.set{v, e, d}, n, k, i, vs, u, m, s), Me.Exp.eval(e, n, vs, u), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), u), s, h, x => p => q =>
        ran.set(z, v, e, d, n, k, i, vs, u, m, s, x, p, exp(e, z, n, vs, u, m, x, K.and.l(Exp.four(e), Code.four(d), f), a, p), code(d, z, n, k, i, Me.With(U32, vs, v, 0, x), u, m, s, K.and.r(Exp.four(e), Code.four(d), f), a, q)))
    case Sh.Code.put{+b, +y, +e, +d}:
      +f1 = K.and.l(Four(b), Exp.four(y) && (Exp.four(e) && Code.four(d)), f)
      +f2 = K.and.r(Four(b), Exp.four(y) && (Exp.four(e) && Code.four(d)), f)
      +f3 = K.and.r(Exp.four(y), Exp.four(e) && Code.four(d), f2)
      X.given(U32, Me.St, Ran(z, Sh.Code.put{b, y, e, d}, n, k, i, vs, u, m, s), Me.Exp.eval(y, n, vs, u), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, u), o => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, v, o), cs => Me.Code.run(d, n, k, i, vs, cs))), s, h, j => p => q =>
        X.given(U32, Me.St, Ran(z, Sh.Code.put{b, y, e, d}, n, k, i, vs, u, m, s), Me.Exp.eval(e, n, vs, u), o => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, o), cs => Me.Code.run(d, n, k, i, vs, cs)), s, q, x => p2 => q2 =>
          X.given(Mm.Buffers, Me.St, Ran(z, Sh.Code.put{b, y, e, d}, n, k, i, vs, u, m, s), Me.Write(u, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs), s, q2, u2 => p3 => q3 =>
            put.go(z, b, y, e, d, n, k, i, vs, u, m, s, j, x, u2, p, p2, p3, exp(y, z, n, vs, u, m, j, K.and.l(Exp.four(y), Exp.four(e) && Code.four(d), f2), a, p), exp(e, z, n, vs, u, m, x, K.and.l(Exp.four(e), Code.four(d), f3), a, p2),
              write(z, u, m, b, j, x, u2, f1, a, p3), +m1 => +a1 => code(d, z, n, k, i, vs, u2, m1, s, K.and.r(Exp.four(e), Code.four(d), f3), a1, q3)))))
    case Sh.Code.if{+e, +a1, +b1, +d}:
      +f1 = K.and.l(Exp.four(e), Code.four(a1) && (Code.four(b1) && Code.four(d)), f)
      +f2 = K.and.r(Exp.four(e), Code.four(a1) && (Code.four(b1) && Code.four(d)), f)
      +f3 = K.and.r(Code.four(a1), Code.four(b1) && Code.four(d), f2)
      X.given(U32, Me.St, Ran(z, Sh.Code.if{e, a1, b1, d}, n, k, i, vs, u, m, s), Me.Exp.eval(e, n, vs, u), x => Me.St.then(Bool.pick(Mt(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b1, n, k, i, vs, u)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h, x => p => q =>
        C.ran(Ran(z, Sh.Code.if{e, a1, b1, d}, n, k, i, vs, u, m, s), Bool.pick(Mt(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b1, n, k, i, vs, u)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q, ws => cs => p2 => q2 =>
          ran.then(z, e, d, n, k, i, vs, u, m, s, x, ws, cs, Part.if{a1, b1}, p, p2,
            exp(e, z, n, vs, u, m, x, f1, a, p),
            branch(U32.is_ne(x, 0), z, Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b1, n, k, i, vs, u), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b1, n, k, i, vs, m), T.Code.touches(a1, n, k, i, vs, u), T.Code.touches(b1, n, k, i, vs, u),
              T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b1, n, k, i, vs, m), Me.St{ws, cs}, p2, r => code(a1, z, n, k, i, vs, u, m, Me.St{ws, cs}, K.and.l(Code.four(a1), Code.four(b1) && Code.four(d), f2), a, r),
              r => code(b1, z, n, k, i, vs, u, m, Me.St{ws, cs}, K.and.l(Code.four(b1), Code.four(d), f3), a, r)),
            +c2 => +a2 => code(d, z, n, k, i, ws, cs, c2, s, K.and.r(Code.four(b1), Code.four(d), f3), a2, q2))))
    case Sh.Code.switch{+e, +c1, +d}:
      +f1 = K.and.l(Exp.four(e), Code.four(c1) && Code.four(d), f)
      +f2 = K.and.r(Exp.four(e), Code.four(c1) && Code.four(d), f)
      X.given(U32, Me.St, Ran(z, Sh.Code.switch{e, c1, d}, n, k, i, vs, u, m, s), Me.Exp.eval(e, n, vs, u), x => Me.St.then(Me.Code.run(c1, n, x, 0, vs, u), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h, x => p => q =>
        C.ran(Ran(z, Sh.Code.switch{e, c1, d}, n, k, i, vs, u, m, s), Me.Code.run(c1, n, x, 0, vs, u), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q, ws => cs => p2 => q2 =>
          ran.then(z, e, d, n, k, i, vs, u, m, s, x, ws, cs, Part.switch{c1}, p, p2, exp(e, z, n, vs, u, m, x, f1, a, p),
            code(c1, z, n, x, 0, vs, u, m, Me.St{ws, cs}, K.and.l(Code.four(c1), Code.four(d), f2), a, p2), +c2 => +a2 => code(d, z, n, k, i, ws, cs, c2, s, K.and.r(Code.four(c1), Code.four(d), f2), a2, q2))))
    case Sh.Code.case{+a1, +c1}:
      branch(U32.is_eq(i, k), z, Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(c1, n, k, U32.inc(i), vs, u), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(c1, n, k, U32.inc(i), vs, m), T.Code.touches(a1, n, k, i, vs, u), T.Code.touches(c1, n, k, U32.inc(i), vs, u),
        T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(c1, n, k, U32.inc(i), vs, m), s, h, r => code(a1, z, n, k, i, vs, u, m, s, K.and.l(Code.four(a1), Code.four(c1), f), a, r), r => code(c1, z, n, k, U32.inc(i), vs, u, m, s, K.and.r(Code.four(a1), Code.four(c1), f), a, r))
