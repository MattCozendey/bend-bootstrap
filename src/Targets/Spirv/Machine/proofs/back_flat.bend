import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./operand.bend as O
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
import ./lanes.bend as Ln
import ./still.bend as St
import ./spares.bend as Sp
import ./back_text.bend as Y
import ./back.bend as Ba
import ./back_flat_text.bend as F
import ./stores.bend as Sx
import ./writes.bend as Wr
import ./cells.bend as C
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No

# Back.go with flat arrays: up to them it is a computation, then it writes the words of the arrays, and goes on as without them
# =============================================================================================================================

# The words of the arrays
# -----------------------

def Each(n: Nat, +i: U32) -> Sh.Code:
  match n:
    case 0n:
      Ma.End()
    case 1n+p:
      G.Seq(G.When(Ma.Ne(G.K(U32.shrn(i, 1n)), G.K(1)), Ma.Put(2, G.K(i), G.K(0), Ma.End())), Each(p, U32.inc(i)))

def Left(n: Nat, +i: U32, +cs: Sx.Stores()) -> Sx.Stores():
  match n:
    case 0n:
      cs
    case 1n+p:
      Left(p, U32.inc(i), Bool.pick(Sx.Stores(), U32.is_ne(U32.shrn(i, 1n), 1), Con{Sx.Store{2, i, 0}, cs}, cs))

def Ins(n: Nat, +i: U32, +bs: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2(Wr.In(bs, 2, i), Ins(p, U32.inc(i), bs))

def More(+p: Nat, +i: U32, +n: U32, +ws: List<&2, U32>, +bs: Mm.Buffers) -> Type:
  @+cs: Sx.Stores() -> Sx.There(cs, bs) -> {T.Code(Each(p, U32.inc(i)), n, ws, Sx.After(cs, bs)) == Some{Me.St{ws, Sx.After(Left(p, U32.inc(i), cs), bs)}} : Maybe<&2, Me.St>}

def step(q: Bool, +p: Nat, +i: U32, +cs: Sx.Stores(), +n: U32, +ws: List<&2, U32>, +bs: Mm.Buffers, +t: Sx.There(cs, bs), +h: Wr.In(bs, 2, i), more: More(p, i, n, ws, bs)) ->
    {Me.St.then(Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(Me.Bit(q), 0), Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(Sx.After(cs, bs), 2, i, 0), ds => Some{Me.St{ws, ds}}), Some{Me.St{ws, Sx.After(cs, bs)}}), us => ds => Some{Me.St{us, ds}}), us => ds => T.Code(Each(p, U32.inc(i)), n, us, ds))
      == Some{Me.St{ws, Sx.After(Left(p, U32.inc(i), Bool.pick(Sx.Stores(), q, Con{Sx.Store{2, i, 0}, cs}, cs)), bs)}} : Maybe<&2, Me.St>}:
  match q:
    case True{}:
      %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(Sx.After(cs, bs), 2, i, 0), Some{Sx.After(Con{Sx.Store{2, i, 0}, cs}, bs)}, Sx.write(cs, bs, 2, i, 0, t, h)) :
        {Me.St.then(Me.St.then(Maybe.bind(&2, Mm.Buffers, Me.St, _, ds => Some{Me.St{ws, ds}}), us => ds => Some{Me.St{us, ds}}), us => ds => T.Code(Each(p, U32.inc(i)), n, us, ds)) == Some{Me.St{ws, Sx.After(Left(p, U32.inc(i), Con{Sx.Store{2, i, 0}, cs}), bs)}} : Maybe<&2, Me.St>}
      more(Con{Sx.Store{2, i, 0}, cs})((h, t))
    case False{}:
      more(cs)(t)

def steps(p: Nat, +i: U32, +cs: Sx.Stores(), +n: U32, +ws: List<&2, U32>, +bs: Mm.Buffers, +t: Sx.There(cs, bs), h: Ins(p, i, bs)) -> {T.Code(Each(p, i), n, ws, Sx.After(cs, bs)) == Some{Me.St{ws, Sx.After(Left(p, i, cs), bs)}} : Maybe<&2, Me.St>}:
  match p h:
    case 0n _:
      {==}
    case 1n+(+q) Tuple{+a, +rest}:
      step(U32.is_ne(U32.shrn(i, 1n), 1), q, i, cs, n, ws, bs, t, a, +ds => u => steps(q, U32.inc(i), ds, n, ws, bs, u, rest))

# the piece with the arrays, before the code r
def arrays(+r: Sh.Code, +n: U32, +ws: List<&2, U32>, +bs: Mm.Buffers, +h: Ins(14n, 0, bs), e: {V.Num(G.V(G.Flat()), n, ws, bs) == Some{1} : Maybe<&2, U32>}) ->
    {T.Code(G.Seq(G.Arrays.clear(), r), n, ws, bs) == T.Code(r, n, Me.With(U32, ws, G.Flat(), 0, 0), Sx.After(F.Zeros(), bs)) : Maybe<&2, Me.St>}:
  +w1 = Me.With(U32, ws, G.Flat(), 0, 0)
  %Equal.sym(Maybe<&2, U32>, V.Num(G.V(G.Flat()), n, ws, bs), Some{1}, e) :
    {Me.St.then(Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), T.Code(Each(14n, 0), n, w1, bs), Some{Me.St{ws, bs}}), us => ds => Some{Me.St{us, ds}})), us => ds => T.Code(r, n, us, ds)) == T.Code(r, n, w1, Sx.After(F.Zeros(), bs)) : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Me.St>, T.Code(Each(14n, 0), n, w1, bs), Some{Me.St{w1, Sx.After(F.Zeros(), bs)}}, steps(14n, 0, Nil{}, n, w1, bs, Unit{}, h)) :
    {Me.St.then(Me.St.then(_, us => ds => Some{Me.St{us, ds}}), us => ds => T.Code(r, n, us, ds)) == T.Code(r, n, w1, Sx.After(F.Zeros(), bs)) : Maybe<&2, Me.St>}
  {==}

# What stays
# ----------

def in(+bs: Mm.Buffers, +i: U32, +az: U32, +e: {Wr.Size(bs, 2) == Some{az} : Maybe<&2, U32>}, +h: {U32.is_lt(13, az) == True{} : Bool}, a: {U32.is_lt(i, 1073741824) == True{} : Bool}, +l: {U32.is_lt(i, 13) == True{} : Bool}) -> Wr.In(bs, 2, i):
  (az, (e, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, az), a, No.lt.trans(i, 13, az, l, h))))

def in.last(+bs: Mm.Buffers, +az: U32, +e: {Wr.Size(bs, 2) == Some{az} : Maybe<&2, U32>}, +h: {U32.is_lt(13, az) == True{} : Bool}) -> Wr.In(bs, 2, 13):
  (az, (e, h))

def ins(+bs: Mm.Buffers, +az: U32, +e: {Wr.Size(bs, 2) == Some{az} : Maybe<&2, U32>}, +h: {U32.is_lt(13, az) == True{} : Bool}) -> Ins(14n, 0, bs):
  (in(bs, 0, az, e, h, {==}, {==}), (in(bs, 1, az, e, h, {==}, {==}), (in(bs, 2, az, e, h, {==}, {==}), (in(bs, 3, az, e, h, {==}, {==}), (in(bs, 4, az, e, h, {==}, {==}), (in(bs, 5, az, e, h, {==}, {==}), (in(bs, 6, az, e, h, {==}, {==}), (in(bs, 7, az, e, h, {==}, {==}), (in(bs, 8, az, e, h, {==}, {==}), (in(bs, 9, az, e, h, {==}, {==}), (in(bs, 10, az, e, h, {==}, {==}), (in(bs, 11, az, e, h, {==}, {==}), (in(bs, 12, az, e, h, {==}, {==}), (in.last(bs, az, e, h), Unit{}))))))))))))))

def there(+bs: Mm.Buffers, +az: U32, +e: {Wr.Size(bs, 2) == Some{az} : Maybe<&2, U32>}, +h: {U32.is_lt(13, az) == True{} : Bool}) -> Sx.There(F.Zeros(), bs):
  (in.last(bs, az, e, h), (in(bs, 12, az, e, h, {==}, {==}), (in(bs, 11, az, e, h, {==}, {==}), (in(bs, 10, az, e, h, {==}, {==}), (in(bs, 9, az, e, h, {==}, {==}), (in(bs, 8, az, e, h, {==}, {==}), (in(bs, 7, az, e, h, {==}, {==}), (in(bs, 6, az, e, h, {==}, {==}), (in(bs, 5, az, e, h, {==}, {==}), (in(bs, 4, az, e, h, {==}, {==}), (in(bs, 1, az, e, h, {==}, {==}), (in(bs, 0, az, e, h, {==}, {==}), Unit{}))))))))))))

def buffer(c: Bool, +x: U32) -> {Sx.Not(F.Zeros(), Bool.pick(U32, c, 0, 1), x) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def all.on(ps: V.Cells(), +rs: A.Areas(), +s: U32, +bs: Mm.Buffers, +t: Sx.There(F.Zeros(), bs), al: V.All(ps, rs, s, bs)) -> V.All(ps, rs, s, Sx.After(F.Zeros(), bs)):
  match ps al:
    case Nil{} _:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{(a, b), more}:
      +u = A.Buf(rs, r)
      +x = A.Addr(rs, s, r, q)
      ((Equal.trans(Maybe<&2, U32>, Me.Read(Sx.After(F.Zeros(), bs), u, x), Me.Read(bs, u, x), Some{A.Real(v, rs)}, Sx.kept(F.Zeros(), bs, u, x, t, buffer(A.Area.c(A.Nth(rs, r)), x)), a), b), all.on(rest, rs, s, bs, t, more))

def sure.on(+us: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +t: Sx.There(F.Zeros(), bs), su: R.Sure(us, vs, fs, ps, bs, rs, s)) -> R.Sure(us, vs, fs, ps, Sx.After(F.Zeros(), bs), rs, s):
  (a, (b, (c, d))) = su
  (a, (b, (c, all.on(ps, rs, s, bs, t, d))))

# a word of the arrays, up to the end
def word(+i: U32, +x: Maybe<&2, U32>, +cs: Mm.Buffers, +es: Mm.Buffers, +t: Sx.There(F.Zeros(), cs), +e: {Mm.Buffers.at(es, 2) == Mm.Buffers.at(Sx.After(F.Zeros(), cs), 2) : Maybe<&2, Mm.Buffer>}, g: {Sx.Get(F.Zeros(), cs, 2, i) == x : Maybe<&2, U32>}) -> {Me.Read(es, 2, i) == x : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(es, 2, i), Me.Read(Sx.After(F.Zeros(), cs), 2, i), x, Sp.reads(es, Sx.After(F.Zeros(), cs), 2, i, e), Equal.trans(Maybe<&2, U32>, Me.Read(Sx.After(F.Zeros(), cs), 2, i), Sx.Get(F.Zeros(), cs, 2, i), x, Sx.get(F.Zeros(), cs, 2, i, t), g))

def size.at(+bs: Mm.Buffers, +cs: Mm.Buffers, +k: U32, e: {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}) -> {Wr.Size(cs, k) == Wr.Size(bs, k) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Wr.Size.of(m), Mm.Buffers.at(cs, k), Mm.Buffers.at(bs, k), e)

def clean(+bs: Mm.Buffers, +cs: Mm.Buffers, +es: Mm.Buffers, +t: Sx.There(F.Zeros(), cs), +a: {Mm.Buffers.at(cs, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, +e: {Mm.Buffers.at(es, 2) == Mm.Buffers.at(Sx.After(F.Zeros(), cs), 2) : Maybe<&2, Mm.Buffer>}) -> F.Clean(bs, es):
  (word(0, Some{0}, cs, es, t, e, {==}), (word(1, Some{0}, cs, es, t, e, {==}), (word(4, Some{0}, cs, es, t, e, {==}), (word(5, Some{0}, cs, es, t, e, {==}), (word(6, Some{0}, cs, es, t, e, {==}), (word(7, Some{0}, cs, es, t, e, {==}), (word(8, Some{0}, cs, es, t, e, {==}), (word(9, Some{0}, cs, es, t, e, {==}), (word(10, Some{0}, cs, es, t, e, {==}), (word(11, Some{0}, cs, es, t, e, {==}), (word(12, Some{0}, cs, es, t, e, {==}), (word(13, Some{0}, cs, es, t, e, {==}), (word(2, Me.Read(bs, 2, 2), cs, es, t, e, Sp.reads(cs, bs, 2, 2, a)), (word(3, Me.Read(bs, 2, 3), cs, es, t, e, Sp.reads(cs, bs, 2, 3, a)), Equal.trans(Maybe<&2, U32>, Wr.Size(es, 2), Wr.Size(Sx.After(F.Zeros(), cs), 2), Wr.Size(bs, 2), size.at(Sx.After(F.Zeros(), cs), es, 2, e), Equal.trans(Maybe<&2, U32>, Wr.Size(Sx.After(F.Zeros(), cs), 2), Wr.Size(cs, 2), Wr.Size(bs, 2), Sx.after.size(F.Zeros(), cs, 2, t), size.at(bs, cs, 2, a)))))))))))))))))

# The whole
# ---------

# up to the arrays
def Clears() -> Sh.Code:
  G.Hold(G.K(G.At.short()), G.K(0), G.Hold(G.K(G.At.last()), G.K(0), G.Hold(G.K(G.At.park()), G.K(0), G.Hold(G.K(G.At.solo()), G.K(0), G.Hold(G.K(17), G.K(0), Ma.Let(G.Aside(), G.K(0), G.Epoch.next(G.Mode.put(G.Mode.off(), Ma.Let(G.Allowed(), G.K(0), Ma.Let(G.Wish(), G.K(0), Ma.Let(G.Ent(), G.K(0),
    Ma.Put(0, G.K(G.Reg.start()), G.K(G.Start.bytes()), Ma.Put(0, G.K(G.Reg.lim()), G.K(G.Lim.bytes()), Ma.Put(0, G.K(16), G.K(G.Start.bytes()), Ma.Put(0, G.K(18), G.K(G.Lim.bytes()), G.Hold(G.K(G.At.ground()), G.K(0), G.Hold(G.K(G.At.hole()), G.K(0), Ma.Let(G.Early.var(), G.K(0), Ma.Put(0, G.K(G.Reg.slide()), G.K(G.Old.bytes()), Ma.Put(0, G.K(G.Reg.old()), G.K(G.Old.bytes()), Ma.Put(0, G.K(G.Reg.gaps()), G.K(0),
      Ma.Put(0, G.K(20), G.M(G.K(U32.add(G.At.back(), 2))), G.Ends.put(G.K(0), G.K(0), Ma.Put(0, G.K(22), G.M(G.K(U32.add(G.At.back(), 3))), Ma.Put(0, G.K(24), G.M(G.K(U32.add(G.At.back(), 4))), Ma.Put(0, G.K(26), G.M(G.K(U32.add(G.At.back(), 5))),
        G.Seq(G.Forget(), G.Seq(G.Tops(), Ma.End()))))))))))))))))))))))))))))

def Rest() -> Sh.Code:
  Ma.Let(Ma.Sp(), G.K(1), Ma.Let(Ma.Fp(), Ma.Deep(G.K(1)), T.Then(Ba.Enters(), Ba.Goes())))

def parts() -> {G.Back.go() == T.Then(Clears(), G.Seq(G.Arrays.clear(), Rest())) : Sh.Code}:
  {==}

def Sets() -> V.Facts():
  [V.Fact{G.Again(), A.Num{1}}, V.Fact{G.Ready(), A.Num{0}}, V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Late.var(), A.Num{0}}, V.Fact{G.Spec(), A.Num{0}}, V.Fact{G.Aged(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Early.var(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.Wish(), A.Num{0}}, V.Fact{G.Allowed(), A.Num{0}}, V.Fact{G.Mode(), A.Num{G.Mode.off()}}, V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Aside(), A.Num{0}}]

def clears(+links: Nat, +two: Nat, +s: U32, +qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32) -> {R.Go(Clears(), Nil{}, F.Facts(s, two), Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), Y.Areas(links, two)) == Some{R.State{Sets(), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3)}} : Maybe<&2, R.State>}:
  {==}

def enters(+links: Nat, +two: Nat, +s: U32, +qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32) -> {R.Go(Ba.Enters(), Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3), Y.Areas(links, two)) == Some{R.State{Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, b0, 0, b1, 1920)}} : Maybe<&2, R.State>}:
  {==}

def last(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +i: U32, +j: U32, +e: {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, +c1: {Me.Read(bs, 3, 1) == Some{tb} : Maybe<&2, U32>}, +c2: {Me.Read(bs, 3, b1) == Some{k} : Maybe<&2, U32>}, +c3: {Me.Read(bs, 3, U32.add(tb, U32.add(k, 42))) == Some{z} : Maybe<&2, U32>}, +fi: A.Areas.fine(Y.Areas(links, two)), +r: L.Room(vs), +su: R.Sure(Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, b0, 0, b1, 1920), cs, Y.Areas(links, two), s), +mi: R.Miss(Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, b0, 0, b1, 1920), Y.Areas(links, two), s, i, j)) -> R.Ends(R.Run(Ba.Goes(), n, Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, vs, cs, Y.Areas(links, two)), F.Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), vs, F.Facts(s, two), cs, Y.Areas(links, two), s, i, j):
  (cs, ((%Equal.sym(Maybe<&2, U32>, V.Num(Ba.Place(), n, L.Puts(V.Un(Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, Y.Areas(links, two)), vs), cs), Some{U32.add(z, 1)}, Ba.place(n, L.Puts(V.Un(Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, Y.Areas(links, two)), vs), cs, bs, tb, k, z, b1, e, R.value(G.V(G.T()), n, Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, b0, 0, b1, 1920), cs, Y.Areas(links, two), s, A.Num{b1}, r, fi, su, {==}), c1, c2, c3)) :
      {Maybe.bind(&2, U32, Me.St, _, x => Some{Me.St{Me.With(U32, L.Puts(V.Un(Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, Y.Areas(links, two)), vs), Ma.Next(), 0, x), cs}}) == Some{Me.St{L.Puts(V.Un(Con{V.Fact{Ma.Next(), A.Num{U32.add(z, 1)}}, Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}}, Y.Areas(links, two)), vs), cs}} : Maybe<&2, Me.St>}; {==}),
    (R.sure.set(Ma.Next(), A.Num{U32.add(z, 1)}, Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, b0, 0, b1, 1920), cs, Y.Areas(links, two), s, {==}, su), (mi, ({==}, {==})))))

def second(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +i: U32, +j: U32, +e: {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}, +c1: {Me.Read(bs, 3, 1) == Some{tb} : Maybe<&2, U32>}, +c2: {Me.Read(bs, 3, b1) == Some{k} : Maybe<&2, U32>}, +c3: {Me.Read(bs, 3, U32.add(tb, U32.add(k, 42))) == Some{z} : Maybe<&2, U32>}, +fi: A.Areas.fine(Y.Areas(links, two)), +r: L.Room(vs), x: R.Ends(R.Run(Ba.Enters(), n, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, vs, cs, Y.Areas(links, two)), R.State{Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, b0, 0, b1, 1920)}, vs, F.Facts(s, two), cs, Y.Areas(links, two), s, i, j)) -> R.Ends(R.Run(T.Then(Ba.Enters(), Ba.Goes()), n, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, vs, cs, Y.Areas(links, two)), F.Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), vs, F.Facts(s, two), cs, Y.Areas(links, two), s, i, j):
  match x:
    case (+ds, (+run, (+su, (+mi, +kp)))):
      +ws = L.Puts(V.Un(Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, Y.Areas(links, two)), vs)
      +e2 = {Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 3), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), Sp.spares(Ba.Enters(), 3, {==})(n)(ws)(cs)(L.Puts(V.Un(Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, Y.Areas(links, two)), vs))(ds)(run), e) : {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}}
      T.ends.from(R.Run(T.Then(Ba.Enters(), Ba.Goes()), n, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, vs, cs, Y.Areas(links, two)), R.Run(Ba.Goes(), n, Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, vs, ds, Y.Areas(links, two)), F.Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), vs, F.Facts(s, two), cs, ds, Y.Areas(links, two), s, i, j,
        Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(Ba.Enters(), Ba.Goes()), n, ws, cs), T.Goes(T.Code(Ba.Enters(), n, ws, cs), Ba.Goes(), n), R.Run(Ba.Goes(), n, Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, vs, ds, Y.Areas(links, two)), T.then(Ba.Enters(), Ba.Goes(), n, ws, cs, {==}), (%Equal.sym(Maybe<&2, Me.St>, T.Code(Ba.Enters(), n, ws, cs), Some{Me.St{L.Puts(V.Un(Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, Y.Areas(links, two)), vs), ds}}, run) : {T.Goes(_, Ba.Goes(), n) == R.Run(Ba.Goes(), n, Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, vs, ds, Y.Areas(links, two)) : Maybe<&2, Me.St>}; {==})),
        kp, last(vs, bs, ds, links, two, s, n, tb, k, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3, i, j, e2, c1, c2, c3, fi, r, su, mi))

# the writes leave another buffer
def To.not(cs: Sx.Stores(), +k: U32) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{Sx.Store{b, _, _}, rest}:
      Bool.and(Bool.not(U32.is_eq(k, b)), To.not(rest, k))

def others(cs: Sx.Stores(), +bs: Mm.Buffers, t: Sx.There(cs, bs), +h: {To.not(cs, 3) == True{} : Bool}) -> {Mm.Buffers.at(Sx.After(cs, bs), 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}:
  match cs t:
    case Nil{} _:
      {==}
    case Con{Sx.Store{+b, +i, +x}, +rest} Tuple{a, +u}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Sx.After(Con{Sx.Store{b, i, x}, rest}, bs), 3), Mm.Buffers.at(Sx.After(rest, bs), 3), Mm.Buffers.at(bs, 3),
        Sp.write.at(Mm.Buffers.at(Sx.After(rest, bs), b), Sx.After(rest, bs), b, i, x, Sx.After(Con{Sx.Store{b, i, x}, rest}, bs), 3, Sx.not.false(U32.is_eq(3, b), K.and.l(Bool.not(U32.is_eq(3, b)), To.not(rest, 3), h)), Sx.write(rest, bs, b, i, x, u, a)),
        others(rest, bs, u, K.and.r(Bool.not(U32.is_eq(3, b)), To.not(rest, 3), h)))

# nothing of the buffer 3 is written
def zeros.other(+cs: Mm.Buffers, +t: Sx.There(F.Zeros(), cs)) -> {Mm.Buffers.at(Sx.After(F.Zeros(), cs), 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>}:
  others(F.Zeros(), cs, t, {==})

def final(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +z: U32, +qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +i: U32, +j: U32, +t: Sx.There(F.Zeros(), cs), +e2: {Mm.Buffers.at(cs, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, +nz: {Sx.Not(F.Zeros(), i, j) == True{} : Bool}, kp: C.Kept(bs, cs, i, j),
    +e: {T.Code(G.Back.go(), n, vs, bs) == T.Code(T.Then(Ba.Enters(), Ba.Goes()), n, L.Puts(V.Un(Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, Y.Areas(links, two)), vs), Sx.After(F.Zeros(), cs)) : Maybe<&2, Me.St>}, x: R.Ends(R.Run(T.Then(Ba.Enters(), Ba.Goes()), n, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, vs, Sx.After(F.Zeros(), cs), Y.Areas(links, two)), F.Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), vs, F.Facts(s, two), Sx.After(F.Zeros(), cs), Y.Areas(links, two), s, i, j)) -> F.Ends(T.Code(G.Back.go(), n, vs, bs), F.Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), vs, F.Facts(s, two), bs, Y.Areas(links, two), s, i, j):
  match kp x:
    case Tuple{k1, k2} Tuple{+es, (+run, (su, (mi, (a1, a2))))}:
      +ds = Sx.After(F.Zeros(), cs)
      +w = L.Puts(V.Un(R.State.us(F.Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3)), Y.Areas(links, two)), vs)
      (es, (Equal.trans(Maybe<&2, Me.St>, T.Code(G.Back.go(), n, vs, bs), T.Code(T.Then(Ba.Enters(), Ba.Goes()), n, L.Puts(V.Un(Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, Y.Areas(links, two)), vs), ds), Some{Me.St{w, es}}, e, run), (su, (mi, (
        (Equal.trans(Maybe<&2, U32>, Me.Read(es, i, j), Me.Read(ds, i, j), Me.Read(bs, i, j), a1, Equal.trans(Maybe<&2, U32>, Me.Read(ds, i, j), Me.Read(cs, i, j), Me.Read(bs, i, j), Sx.kept(F.Zeros(), cs, i, j, t, nz), k1)),
         Equal.trans(Maybe<&2, U32>, Wr.Size(es, i), Wr.Size(ds, i), Wr.Size(bs, i), a2, Equal.trans(Maybe<&2, U32>, Wr.Size(ds, i), Wr.Size(cs, i), Wr.Size(bs, i), Sx.after.size(F.Zeros(), cs, i, t), k2))),
        clean(bs, cs, es, t, e2, Sp.spares(T.Then(Ba.Enters(), Ba.Goes()), 2, {==})(n)(L.Puts(V.Un(Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, Y.Areas(links, two)), vs))(ds)(w)(es)(run)))))))

def first(+vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +two: Nat, +s: U32, +n: U32, +tb: U32, +k: U32, +z: U32, +qs: U32, +la: U32, +pk: U32, +so: U32, +wk: U32, +ep: U32, +md: U32, +gd: U32, +ho: U32, +ec: U32, +us: U32, +fu: U32, +aw: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +st: U32, +sa: U32, +li: U32, +r16: U32, +r18: U32, +sl: U32, +ol: U32, +ga: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +f0: U32, +f1: U32, +f2: U32, +f3: U32, +i: U32, +j: U32, +az: U32, +sz: {Wr.Size(bs, 2) == Some{az} : Maybe<&2, U32>}, +lz: {U32.is_lt(13, az) == True{} : Bool}, +nz: {Sx.Not(F.Zeros(), i, j) == True{} : Bool}, +c1: {Me.Read(bs, 3, 1) == Some{tb} : Maybe<&2, U32>}, +c2: {Me.Read(bs, 3, b1) == Some{k} : Maybe<&2, U32>}, +c3: {Me.Read(bs, 3, U32.add(tb, U32.add(k, 42))) == Some{z} : Maybe<&2, U32>}, +fi: A.Areas.fine(Y.Areas(links, two)), +r: L.Room(vs), x: R.Ends(T.Code(Clears(), n, vs, bs), R.State{Sets(), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3)}, vs, F.Facts(s, two), bs, Y.Areas(links, two), s, i, j)) -> F.Ends(T.Code(G.Back.go(), n, vs, bs), F.Back(two, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), vs, F.Facts(s, two), bs, Y.Areas(links, two), s, i, j):
  match x:
    case (+cs, (+run, (+su, (+mi, +kp)))):
      +v1 = L.Puts(V.Un(Sets(), Y.Areas(links, two)), vs)
      +e2 = {Sp.spares(Clears(), 2, {==})(n)(vs)(bs)(v1)(cs)(run) : {Mm.Buffers.at(cs, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}}
      +zs = {Equal.trans(Maybe<&2, U32>, Wr.Size(cs, 2), Wr.Size(bs, 2), Some{az}, size.at(bs, cs, 2, e2), sz) : {Wr.Size(cs, 2) == Some{az} : Maybe<&2, U32>}}
      +t = {there(cs, az, zs, lz) : Sx.There(F.Zeros(), cs)}
      +ds = Sx.After(F.Zeros(), cs)
      +v3 = L.Puts(V.Un(Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, Y.Areas(links, two)), vs)
      +su3 = {sure.on(F.Sets(), vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3), cs, Y.Areas(links, two), s, t, R.sure.set(Ma.Sp(), A.Num{1}, Con{V.Fact{G.Flat(), A.Num{0}}, Sets()}, vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3), cs, Y.Areas(links, two), s, {==}, R.sure.set(G.Flat(), A.Num{0}, Sets(), vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3), cs, Y.Areas(links, two), s, {==}, su))) : R.Sure(F.Sets(), vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3), ds, Y.Areas(links, two), s)}
      +e3 = {Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 3), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), zeros.other(cs, t), Sp.spares(Clears(), 3, {==})(n)(vs)(bs)(v1)(cs)(run)) : {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}}
      final(vs, bs, cs, links, two, s, n, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3, i, j, t, e2, nz, kp,
        (%Equal.sym(Sh.Code, G.Back.go(), T.Then(Clears(), G.Seq(G.Arrays.clear(), Rest())), parts()) : {T.Code(_, n, vs, bs) == T.Code(T.Then(Ba.Enters(), Ba.Goes()), n, v3, ds) : Maybe<&2, Me.St>};
         Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(Clears(), G.Seq(G.Arrays.clear(), Rest())), n, vs, bs), T.Goes(T.Code(Clears(), n, vs, bs), G.Seq(G.Arrays.clear(), Rest()), n), T.Code(T.Then(Ba.Enters(), Ba.Goes()), n, v3, ds), T.then(Clears(), G.Seq(G.Arrays.clear(), Rest()), n, vs, bs, {==}),
           (%Equal.sym(Maybe<&2, Me.St>, T.Code(Clears(), n, vs, bs), Some{Me.St{v1, cs}}, run) : {T.Goes(_, G.Seq(G.Arrays.clear(), Rest()), n) == T.Code(T.Then(Ba.Enters(), Ba.Goes()), n, v3, ds) : Maybe<&2, Me.St>};
            Equal.trans(Maybe<&2, Me.St>, T.Code(G.Seq(G.Arrays.clear(), Rest()), n, v1, cs), T.Code(Rest(), n, Me.With(U32, v1, G.Flat(), 0, 0), ds), T.Code(T.Then(Ba.Enters(), Ba.Goes()), n, v3, ds),
              arrays(Rest(), n, v1, cs, ins(cs, az, zs, lz), R.value(G.V(G.Flat()), n, Sets(), vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3), cs, Y.Areas(links, two), s, A.Num{1}, r, fi, su, {==})),
              St.set.by(Ma.Fp(), Ma.Deep(G.K(1)), T.Then(Ba.Enters(), Ba.Goes()), n, F.Sets(), vs, ds, Y.Areas(links, two), A.Hlf{2n}, (%Ba.depth(two) : {R.Num(Ma.Deep(G.K(1)), n, F.Sets(), vs, ds, Y.Areas(links, two)) == Some{_} : Maybe<&2, U32>}; R.value(Ma.Deep(G.K(1)), n, F.Sets(), vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3), ds, Y.Areas(links, two), s, A.Num{U32.add(64, U32.mul(1, Gr.U(two)))}, r, fi, su3, {==}))))))),
        second(vs, bs, ds, links, two, s, n, tb, k, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3, i, j, e3, c1, c2, c3, fi, r,
          R.go(Ba.Enters(), n, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}, vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3), ds, R.State{Con{V.Fact{G.T(), A.Num{b1}}, Con{V.Fact{G.U0(), A.Wrd{2n, 0}}, Con{V.Fact{Ma.Acc(), A.Num{4294967295}}, Con{V.Fact{Ma.Alt(), A.Num{Y.Alt(two)}}, Con{V.Fact{Ma.Fp(), A.Hlf{2n}}, F.Sets()}}}}}, Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, b0, 0, b1, 1920)}, Y.Areas(links, two), s, i, j, r, fi, R.sure.set(Ma.Fp(), A.Hlf{2n}, F.Sets(), vs, F.Facts(s, two), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3), ds, Y.Areas(links, two), s, {==}, su3), mi, enters(links, two, s, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3))))

def backs() -> F.Backs():
  +vs => +bs => +links => +two => +s => +n => +tb => +k => +z => +qs => +la => +pk => +so => +wk => +ep => +md => +gd => +ho => +ec => +us => +fu => +aw => +b0 => +b1 => +b2 => +b3 => +b4 => +b5 => +st => +sa => +li => +r16 => +r18 => +sl => +ol => +ga => +r20 => +r22 => +r23 => +r24 => +r26 => +r27 => +f0 => +f1 => +f2 => +f3 => +i => +j => +az => +c1 => +c2 => +c3 => +sz => +lz => +nz => +fi => +r => +ha => +al => +mi =>
    first(vs, bs, links, two, s, n, tb, k, z, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3, i, j, az, sz, lz, nz, c1, c2, c3, fi, r, R.go(Clears(), n, Nil{}, vs, F.Facts(s, two), Y.Words(qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3), bs, R.State{Sets(), Y.Words(0, 0, 0, 0, 0, U32.add(ep, 1), G.Mode.off(), 0, 0, 0, 0, 0, 0, b0, b1, b2, b3, b4, b5, U32.add(st, 1), G.Start.bytes(), G.Lim.bytes(), G.Start.bytes(), G.Lim.bytes(), G.Old.bytes(), G.Old.bytes(), 0, b2, b3, 0, b4, b5, 0, f0, f1, f2, f3)}, Y.Areas(links, two), s, i, j, r, fi, (ha, ({==}, (V.known(F.Facts(s, two), vs, G.Base(), A.Num{s}, Y.Areas(links, two), ha, {==}), al))), mi, clears(links, two, s, qs, la, pk, so, wk, ep, md, gd, ho, ec, us, fu, aw, b0, b1, b2, b3, b4, b5, st, sa, li, r16, r18, sl, ol, ga, r20, r22, r23, r24, r26, r27, f0, f1, f2, f3)))
