# The end of a pass
# =================
#
# What comes after the operation of a turn, when nothing more has to be done: Top, when the entries changed; then the values of a jump go into the frame (Given); then the lane goes to the next place, and counts its turns.
# LEMMA words: which words of the slice stay. LEMMA parts: Top, or nothing, and then the rest.

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./slice.bend as Sc
import ./writes.bend as W
import ./rooms.bend as Ro
import ./leaves.bend as Lv
import ./top_twice.bend as Tw

def Vs() -> Data:
  List<&2, U32>

# The text
# --------

def Step() -> Sh.Code:
  Ma.Let(Ma.Pc(), G.V(Ma.Next()), Sh.Code.if{G.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End()), Ma.Let(Ma.Run(), G.K(0), Ma.End()), Ma.End()})

def Behind() -> Sh.Code:
  G.Group.slice(Ma.Tested(Step()))

def Late() -> Sh.Code:
  G.When(G.V(G.Again()), Ma.Let(G.Again(), G.K(0), Tw.Top()))

def End() -> Sh.Code:
  G.Group.slice(G.Seq(Ma.Let(G.Goes(), G.K(0), Ma.End()), G.Seq(G.Top.late(), Ma.Tested(Step()))))

def Op() -> Sh.Exp:
  Ma.And(G.V(Ma.Code()), G.K(127))

def Test() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(Ma.Ok()), Ma.Shr(G.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(G.V(Ma.Pc()), G.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}

def Floats() -> Sh.Code:
  G.Group.slice(Ma.Floats())

# where the values go
def At() -> Sh.Exp:
  Ma.Shl(Ma.Add(G.V(Ma.To()), G.V(Ma.PD())), 1)

def Place(+k: U32) -> Sh.Exp:
  Ma.Add(G.V(G.Base()), Ma.Add(G.V(Ma.U()), G.K(k)))

def More() -> Sh.Code:
  Ma.Put(0, Place(2), Ma.Y(), Ma.Put(0, Place(3), Ma.YH(), Ma.End()))

def Second() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(Ma.Many.var()), G.K(2)), More(), Ma.End(), Ma.End()}

def Both() -> Sh.Code:
  Ma.Put(0, Ma.Add(G.V(G.Base()), G.V(Ma.U())), G.V(Ma.RL()), Ma.Put(0, Place(1), G.V(Ma.RH()), Second()))

def Given() -> Sh.Code:
  Sh.Code.if{G.V(Ma.Many.var()), Ma.Let(Ma.U(), At(), Both()), Ma.End(), Ma.End()}

def rest.is() -> {Behind() == Sh.Code.if{Ma.Lt(Op(), G.K(6)), Test(), Sh.Code.if{Ma.Lt(Op(), G.K(71)), Ma.End(), Floats(), Given()}, Step()} : Sh.Code}:
  {==}

# The words that stay
# -------------------

def Not(+q: U32, +j: U32) -> Data:
  {U32.is_eq(q, j) == False{} : Bool}

# the word q of control is none of those where the values go. s: where the slice begins, i: the first word, m: how many values
def Miss(+q: U32, +s: U32, +i: U32, +m: U32) -> Data:
  Gc.And(Not(q, U32.add(s, i)), Gc.And(Not(q, U32.add(s, U32.add(i, 1))), Gc.Alt({U32.is_eq(m, 2) == False{} : Bool}, Gc.And(Not(q, U32.add(s, U32.add(i, 2))), Not(q, U32.add(s, U32.add(i, 3)))))))

def Same(+bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  {Me.Read(cs, 0, q) == Me.Read(bs, 0, q) : Maybe<&2, U32>}

def same.to(+bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +q: U32, +a: Same(bs, ds, q), +b: Same(ds, cs, q)) -> Same(bs, cs, q):
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, q), Me.Read(ds, 0, q), Me.Read(bs, 0, q), b, a)

def put.same(+bs: Mm.Buffers, +j: U32, +x: U32, +ds: Mm.Buffers, +q: U32, ne: Not(q, j), w: {Me.Write(bs, 0, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> Same(bs, ds, q):
  W.other(bs, 0, j, x, ds, 0, q, w, Sc.apart.word(0, j, q, ne))

# as put.same, when the place is known
def put.at(+bs: Mm.Buffers, +j: U32, +x: U32, +ds: Mm.Buffers, +q: U32, +m: Maybe<&2, U32>, +k: U32, ne: Not(q, k), hk: {m == Some{k} : Maybe<&2, U32>}, hj: {m == Some{j} : Maybe<&2, U32>}, w: {Me.Write(bs, 0, j, x) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> Same(bs, ds, q):
  put.same(bs, j, x, ds, q, (%Tw.same(m, k, j, hk, hj) : Not(q, _); ne), w)

def place.first(+n: U32, +us: Vs(), +bs: Mm.Buffers, +s: U32, +i: U32, +hb: Tw.Is(us, G.Base(), s), +hi: Tw.Is(us, Ma.U(), i)) -> {Lv.Eval(Ma.Add(G.V(G.Base()), G.V(Ma.U())), n, us, bs) == Some{U32.add(s, i)} : Maybe<&2, U32>}:
  Lv.bind(U32, U32, Me.At(U32, us, G.Base(), 0), +a => Maybe.bind(&2, U32, U32, Me.At(U32, us, Ma.U(), 0), b => Some{U32.add(a, b)}), s, Some{U32.add(s, i)}, hb, Lv.bind(U32, U32, Me.At(U32, us, Ma.U(), 0), b => Some{U32.add(s, b)}, i, Some{U32.add(s, i)}, hi, {==}))

def place.at(+n: U32, +us: Vs(), +bs: Mm.Buffers, +s: U32, +i: U32, +k: U32, +hb: Tw.Is(us, G.Base(), s), +hi: Tw.Is(us, Ma.U(), i)) -> {Lv.Eval(Place(k), n, us, bs) == Some{U32.add(s, U32.add(i, k))} : Maybe<&2, U32>}:
  Lv.bind(U32, U32, Me.At(U32, us, G.Base(), 0), +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, us, Ma.U(), 0), b => Some{U32.add(b, k)}), b => Some{U32.add(a, b)}), s, Some{U32.add(s, U32.add(i, k))}, hb,
    (%Equal.sym(Maybe<&2, U32>, Me.At(U32, us, Ma.U(), 0), Some{i}, hi) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, b => Some{U32.add(b, k)}), b => Some{U32.add(s, b)}) == Some{U32.add(s, U32.add(i, k))} : Maybe<&2, U32>}; {==}))

def more.two(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +q: U32, +hb: Tw.Is(us, G.Base(), s), +hi: Tw.Is(us, Ma.U(), i), +n3: Not(q, U32.add(s, U32.add(i, 3))), a: Same(bs, ds, q), h: Lv.Wrote(0, Place(3), Ma.YH(), Ma.End(), n, us, ds, ws, cs)) -> Same(bs, cs, q):
  match h:
    case (+j, (+x, (+es, (+vj, (_, (+w, r)))))):
      %Lv.end.bs(us, es, ws, cs, r) : Same(bs, _, q)
      same.to(bs, ds, es, q, a, put.at(ds, j, x, es, q, Lv.Eval(Place(3), n, us, ds), U32.add(s, U32.add(i, 3)), n3, place.at(n, us, ds, s, i, 3, hb, hi), vj, w))

def more(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +q: U32, +hb: Tw.Is(us, G.Base(), s), +hi: Tw.Is(us, Ma.U(), i), +n2: Not(q, U32.add(s, U32.add(i, 2))), +n3: Not(q, U32.add(s, U32.add(i, 3))), h: Lv.Wrote(0, Place(2), Ma.Y(), Ma.Put(0, Place(3), Ma.YH(), Ma.End()), n, us, bs, ws, cs)) -> Same(bs, cs, q):
  match h:
    case (+j, (+x, (+ds, (+vj, (_, (+w, r)))))):
      more.two(n, us, bs, ds, ws, cs, s, i, q, hb, hi, n3, put.at(bs, j, x, ds, q, Lv.Eval(Place(2), n, us, bs), U32.add(s, U32.add(i, 2)), n2, place.at(n, us, bs, s, i, 2, hb, hi), vj, w), Lv.wrote(0, Place(3), Ma.YH(), Ma.End(), n, us, ds, ws, cs, r))

def second.arm(o: Bool, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +q: U32, +hb: Tw.Is(us, G.Base(), s), +hi: Tw.Is(us, Ma.U(), i), a: Gc.Alt({o == False{} : Bool}, Gc.And(Not(q, U32.add(s, U32.add(i, 2))), Not(q, U32.add(s, U32.add(i, 3))))), h: {Lv.Arm(U32.is_ne(Me.Bit(o), 0), More(), Ma.End(), n, us, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Same(bs, cs, q):
  match o a:
    case True{} Inl{e}:
      K.ft(Same(bs, cs, q), e)
    case True{} Inr{Tuple{+n2, +n3}}:
      more(n, us, bs, ws, cs, s, i, q, hb, hi, n2, n3, Lv.wrote(0, Place(2), Ma.Y(), Ma.Put(0, Place(3), Ma.YH(), Ma.End()), n, us, bs, ws, cs, h))
    case False{} _:
      %Lv.end.bs(us, bs, ws, cs, h) : Same(bs, _, q)
      {==}

def second(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +hb: Tw.Is(us, G.Base(), s), +hi: Tw.Is(us, Ma.U(), i), +hm: Tw.Is(us, Ma.Many.var(), m), a: Gc.Alt({U32.is_eq(m, 2) == False{} : Bool}, Gc.And(Not(q, U32.add(s, U32.add(i, 2))), Not(q, U32.add(s, U32.add(i, 3))))),
    h: Lv.Chose(Ma.Eq(G.V(Ma.Many.var()), G.K(2)), More(), Ma.End(), Ma.End(), n, us, bs, ws, cs)) -> Same(bs, cs, q):
  match h:
    case (+x, (+vs, (+ds, (+v, (+arm, r))))):
      %Lv.end.bs(vs, ds, ws, cs, r) : Same(bs, _, q)
      second.arm(U32.is_eq(m, 2), n, us, bs, vs, ds, s, i, q, hb, hi, a, (%Tw.same(Lv.Eval(Ma.Eq(G.V(Ma.Many.var()), G.K(2)), n, us, bs), x, Me.Bit(U32.is_eq(m, 2)), v, Lv.bind(U32, U32, Me.At(U32, us, Ma.Many.var(), 0), z => Some{Me.Bit(U32.is_eq(z, 2))}, m, Some{Me.Bit(U32.is_eq(m, 2))}, hm, {==})) :
        {Lv.Arm(U32.is_ne(_, 0), More(), Ma.End(), n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}; arm))

def both.two(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +hb: Tw.Is(us, G.Base(), s), +hi: Tw.Is(us, Ma.U(), i), +hm: Tw.Is(us, Ma.Many.var(), m), +n1: Not(q, U32.add(s, U32.add(i, 1))), a: Gc.Alt({U32.is_eq(m, 2) == False{} : Bool}, Gc.And(Not(q, U32.add(s, U32.add(i, 2))), Not(q, U32.add(s, U32.add(i, 3))))), +p: Same(bs, ds, q),
    h: Lv.Wrote(0, Place(1), G.V(Ma.RH()), Second(), n, us, ds, ws, cs)) -> Same(bs, cs, q):
  match h:
    case (+j, (+x, (+es, (+vj, (_, (+w, r)))))):
      same.to(bs, es, cs, q, same.to(bs, ds, es, q, p, put.at(ds, j, x, es, q, Lv.Eval(Place(1), n, us, ds), U32.add(s, U32.add(i, 1)), n1, place.at(n, us, ds, s, i, 1, hb, hi), vj, w)),
        second(n, us, es, ws, cs, s, i, m, q, hb, hi, hm, a, Lv.chose(Ma.Eq(G.V(Ma.Many.var()), G.K(2)), More(), Ma.End(), Ma.End(), n, us, es, ws, cs, r)))

def both(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +hb: Tw.Is(us, G.Base(), s), +hi: Tw.Is(us, Ma.U(), i), +hm: Tw.Is(us, Ma.Many.var(), m), a: Miss(q, s, i, m), h: Lv.Wrote(0, Ma.Add(G.V(G.Base()), G.V(Ma.U())), G.V(Ma.RL()), Ma.Put(0, Place(1), G.V(Ma.RH()), Second()), n, us, bs, ws, cs)) -> Same(bs, cs, q):
  match a h:
    case Tuple{+n0, Tuple{+n1, a2}} Tuple{+j, Tuple{+x, Tuple{+ds, Tuple{+vj, Tuple{_, Tuple{+w, r}}}}}}:
      both.two(n, us, bs, ds, ws, cs, s, i, m, q, hb, hi, hm, n1, a2, put.at(bs, j, x, ds, q, Lv.Eval(Ma.Add(G.V(G.Base()), G.V(Ma.U())), n, us, bs), U32.add(s, i), n0, place.first(n, us, bs, s, i, hb, hi), vj, w), Lv.wrote(0, Place(1), G.V(Ma.RH()), Second(), n, us, ds, ws, cs, r))

# what is known of the variables before Given
def Aims(+n: U32, +us: Vs(), +bs: Mm.Buffers, +s: U32, +i: U32, +m: U32) -> Data:
  Gc.And(Tw.Is(us, G.Base(), s), Gc.And({Lv.Eval(At(), n, us, bs) == Some{i} : Maybe<&2, U32>}, Tw.Is(us, Ma.Many.var(), m)))

def given.set(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(us), k: Aims(n, us, bs, s, i, m), a: Miss(q, s, i, m), h: Tw.Step(Ma.U(), At(), Both(), n, us, bs, ws, cs)) -> Same(bs, cs, q):
  match k h:
    case Tuple{+hb, Tuple{+hi, +hm}} Tuple{+x, Tuple{+v, r}}:
      +e = Tw.same(Lv.Eval(At(), n, us, bs), x, i, v, hi)
      both(n, Me.With(U32, us, Ma.U(), 0, x), bs, ws, cs, s, i, m, q, Lv.eval.to(G.V(G.Base()), Ma.U(), x, n, us, bs, s, {==}, hb), (%e : Tw.Is(Me.With(U32, us, Ma.U(), 0, x), Ma.U(), _); Tw.there(us, Ma.U(), x, rm, {==})), Lv.eval.to(G.V(Ma.Many.var()), Ma.U(), x, n, us, bs, m, {==}, hm), a,
        Lv.wrote(0, Ma.Add(G.V(G.Base()), G.V(Ma.U())), G.V(Ma.RL()), Ma.Put(0, Place(1), G.V(Ma.RH()), Second()), n, Me.With(U32, us, Ma.U(), 0, x), bs, ws, cs, r))

def given.arm(o: Bool, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(us), k: Aims(n, us, bs, s, i, m), a: Miss(q, s, i, m), h: {Lv.Arm(o, Ma.Let(Ma.U(), At(), Both()), Ma.End(), n, us, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Same(bs, cs, q):
  match o:
    case True{}:
      given.set(n, us, bs, ws, cs, s, i, m, q, rm, k, a, Tw.set.split(Ma.U(), At(), Both(), n, us, bs, ws, cs, h))
    case False{}:
      %Lv.end.bs(us, bs, ws, cs, h) : Same(bs, _, q)
      {==}

def given(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(us), k: Aims(n, us, bs, s, i, m), a: Miss(q, s, i, m), h: Lv.Chose(G.V(Ma.Many.var()), Ma.Let(Ma.U(), At(), Both()), Ma.End(), Ma.End(), n, us, bs, ws, cs)) -> Same(bs, cs, q):
  match h:
    case (+x, (+vs, (+ds, (_, (arm, r))))):
      %Lv.end.bs(vs, ds, ws, cs, r) : Same(bs, _, q)
      given.arm(U32.is_ne(x, 0), n, us, bs, vs, ds, s, i, m, q, rm, k, a, arm)

def room(+c: Sh.Code, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), r: Lv.Ran(c, n, us, bs, ws, cs)) -> L.Room(ws):
  Ro.room(c, n, 0, 0, us, bs, ws, cs, rm, r)

# after an operation on floats, or none
def Middle() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Op(), G.K(71)), Ma.End(), Floats(), Ma.End()}

def middle(o: Bool, +n: U32, +us: Vs(), +bs: Mm.Buffers, +vs: Vs(), +ds: Mm.Buffers, +f: Lv.Fact, +w: {Lv.Leaves(Floats(), f) == True{} : Bool}, h: {Lv.Arm(o, Ma.End(), Floats(), n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}, p: Lv.Holds(f, us, bs)) -> Lv.Holds(f, vs, ds):
  match o:
    case True{}:
      Lv.after(Ma.End(), f, n, us, bs, vs, ds, {==}, h, p)
    case False{}:
      Lv.after(Floats(), f, n, us, bs, vs, ds, w, h, p)

def middle.room(o: Bool, +n: U32, +us: Vs(), +bs: Mm.Buffers, +vs: Vs(), +ds: Mm.Buffers, +rm: L.Room(us), h: {Lv.Arm(o, Ma.End(), Floats(), n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}) -> L.Room(vs):
  match o:
    case True{}:
      room(Ma.End(), n, us, bs, vs, ds, rm, h)
    case False{}:
      room(Floats(), n, us, bs, vs, ds, rm, h)

# an operation on floats gives one value
def Calc() -> Sh.Code:
  Lv.Code.arm(True{}, Floats())

def Others() -> Sh.Code:
  Lv.Code.arm(False{}, Floats())

def floats.is() -> {Floats() == Sh.Code.if{Ma.Until(1), Calc(), Others(), Ma.Let(Ma.Many.var(), G.K(1), Ma.End())} : Sh.Code}:
  {==}

def give.room(o: Bool, +n: U32, +us: Vs(), +bs: Mm.Buffers, +vs: Vs(), +ds: Mm.Buffers, +rm: L.Room(us), h: {Lv.Arm(o, Calc(), Others(), n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}) -> L.Room(vs):
  match o:
    case True{}:
      room(Calc(), n, us, bs, vs, ds, rm, h)
    case False{}:
      room(Others(), n, us, bs, vs, ds, rm, h)

def give.set(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), h: Tw.Step(Ma.Many.var(), G.K(1), Ma.End(), n, us, bs, ws, cs)) -> Tw.Is(ws, Ma.Many.var(), 1):
  match h:
    case (+x, (+v, r)):
      %Lv.end.vs(Me.With(U32, us, Ma.Many.var(), 0, x), bs, ws, cs, r) : Tw.Is(_, Ma.Many.var(), 1)
      %K.some.inj(U32, 1, x, v) : Tw.Is(Me.With(U32, us, Ma.Many.var(), 0, _), Ma.Many.var(), 1)
      Tw.there(us, Ma.Many.var(), 1, rm, {==})

def give(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +rm: L.Room(us), h: Lv.Chose(Ma.Until(1), Calc(), Others(), Ma.Let(Ma.Many.var(), G.K(1), Ma.End()), n, us, bs, ws, cs)) -> Tw.Is(ws, Ma.Many.var(), 1):
  match h:
    case (+x, (+vs, (+ds, (_, (+arm, r))))):
      give.set(n, vs, ds, ws, cs, give.room(U32.is_ne(x, 0), n, us, bs, vs, ds, rm, arm), Tw.set.split(Ma.Many.var(), G.K(1), Ma.End(), n, vs, ds, ws, cs, r))

# how many values there are now: as many as before, or one
def middle.many(o: Bool, +n: U32, +us: Vs(), +bs: Mm.Buffers, +vs: Vs(), +ds: Mm.Buffers, +m: U32, +rm: L.Room(us), h: {Lv.Arm(o, Ma.End(), Floats(), n, us, bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>}, p: Tw.Is(us, Ma.Many.var(), m)) -> Gc.Alt(Tw.Is(vs, Ma.Many.var(), m), Tw.Is(vs, Ma.Many.var(), 1)):
  match o:
    case True{}:
      Inl{Lv.after(Ma.End(), Lv.Fact.exp{G.V(Ma.Many.var()), n, bs, Some{m}}, n, us, bs, vs, ds, {==}, h, p)}
    case False{}:
      Inr{give(n, us, bs, vs, ds, rm, Lv.chose(Ma.Until(1), Calc(), Others(), Ma.Let(Ma.Many.var(), G.K(1), Ma.End()), n, us, bs, vs, ds, h))}

def values.one(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(vs), +hb: Tw.Is(vs, G.Base(), s), +hi: {Lv.Eval(At(), n, vs, bs) == Some{i} : Maybe<&2, U32>}, a: Miss(q, s, i, m), +r: Lv.Ran(Given(), n, vs, bs, ws, cs), +hm: Tw.Is(vs, Ma.Many.var(), 1)) -> Same(bs, cs, q):
  match a:
    case (n0, (n1, _)):
      given(n, vs, bs, ws, cs, s, i, 1, q, rm, (hb, (hi, hm)), (n0, (n1, Inl{{==}})), Lv.chose(G.V(Ma.Many.var()), Ma.Let(Ma.U(), At(), Both()), Ma.End(), Ma.End(), n, vs, bs, ws, cs, r))

def values.go(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(vs), +hb: Tw.Is(vs, G.Base(), s), +hi: {Lv.Eval(At(), n, vs, bs) == Some{i} : Maybe<&2, U32>}, a: Miss(q, s, i, m), +r: Lv.Ran(Given(), n, vs, bs, ws, cs), h: Gc.Alt(Tw.Is(vs, Ma.Many.var(), m), Tw.Is(vs, Ma.Many.var(), 1))) -> Same(bs, cs, q):
  match h:
    case Inl{hm}:
      given(n, vs, bs, ws, cs, s, i, m, q, rm, (hb, (hi, hm)), a, Lv.chose(G.V(Ma.Many.var()), Ma.Let(Ma.U(), At(), Both()), Ma.End(), Ma.End(), n, vs, bs, ws, cs, r))
    case Inr{hm}:
      values.one(n, vs, bs, ws, cs, s, i, m, q, rm, hb, hi, a, r, hm)

def values(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(us), k: Aims(n, us, bs, s, i, m), +a: Miss(q, s, i, m), h: Lv.Chose(Ma.Lt(Op(), G.K(71)), Ma.End(), Floats(), Given(), n, us, bs, ws, cs)) -> Same(bs, cs, q):
  match k h:
    case Tuple{+hb, Tuple{+hi, +hm}} Tuple{+x, Tuple{+vs, Tuple{+ds, Tuple{_, Tuple{+arm, +r}}}}}:
      +o = U32.is_ne(x, 0)
      %middle(U32.is_ne(x, 0), n, us, bs, vs, ds, Lv.Fact.all{bs}, {==}, arm, {==}) : Same(_, cs, q)
      values.go(n, vs, ds, ws, cs, s, i, m, q, middle.room(U32.is_ne(x, 0), n, us, bs, vs, ds, rm, arm), middle(U32.is_ne(x, 0), n, us, bs, vs, ds, Lv.Fact.exp{G.V(G.Base()), n, bs, Some{s}}, {==}, arm, hb), middle(U32.is_ne(x, 0), n, us, bs, vs, ds, Lv.Fact.exp{At(), n, bs, Some{i}}, {==}, arm, hi), a, r,
        middle.many(U32.is_ne(x, 0), n, us, bs, vs, ds, m, rm, arm, hm))

def behind.arm(o: Bool, +n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(us), k: Aims(n, us, bs, s, i, m), +a: Miss(q, s, i, m), h: {Lv.Arm(o, Test(), Sh.Code.if{Ma.Lt(Op(), G.K(71)), Ma.End(), Floats(), Given()}, n, us, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Same(bs, cs, q):
  match o:
    case True{}:
      %Equal.sym(Mm.Buffers, cs, bs, Lv.after(Test(), Lv.Fact.all{bs}, n, us, bs, ws, cs, {==}, h, {==})) : Same(bs, _, q)
      {==}
    case False{}:
      values(n, us, bs, ws, cs, s, i, m, q, rm, k, a, Lv.chose(Ma.Lt(Op(), G.K(71)), Ma.End(), Floats(), Given(), n, us, bs, ws, cs, h))

def behind.of(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(us), k: Aims(n, us, bs, s, i, m), +a: Miss(q, s, i, m), h: Lv.Chose(Ma.Lt(Op(), G.K(6)), Test(), Sh.Code.if{Ma.Lt(Op(), G.K(71)), Ma.End(), Floats(), Given()}, Step(), n, us, bs, ws, cs)) -> Same(bs, cs, q):
  match h:
    case (+x, (+vs, (+ds, (_, (arm, r))))):
      %Equal.sym(Mm.Buffers, cs, ds, Lv.after(Step(), Lv.Fact.all{ds}, n, vs, ds, ws, cs, {==}, r, {==})) : Same(bs, _, q)
      behind.arm(U32.is_ne(x, 0), n, us, bs, vs, ds, s, i, m, q, rm, k, a, arm)

def behind(+n: U32, +us: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(us), k: Aims(n, us, bs, s, i, m), +a: Miss(q, s, i, m), r: Lv.Ran(Behind(), n, us, bs, ws, cs)) -> Same(bs, cs, q):
  behind.of(n, us, bs, ws, cs, s, i, m, q, rm, k, a, Lv.chose(Ma.Lt(Op(), G.K(6)), Test(), Sh.Code.if{Ma.Lt(Op(), G.K(71)), Ma.End(), Floats(), Given()}, Step(), n, us, bs, ws, cs, r))

# The two parts
# -------------

# us, ds: after Top
def Parts(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, ds => Gc.And(Lv.Ran(Late(), n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds), Lv.Ran(Behind(), n, us, ds, ws, cs))))

def parts.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, s: Sigma<Vs(), us => Sigma<Mm.Buffers, ds => Lv.Ran(Late(), n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds) & Lv.Ran(Behind(), n, us, ds, ws, cs)>>) -> Parts(n, vs, bs, ws, cs):
  match s:
    case (+us, (+ds, (a, b))):
      (us, (ds, (a, b)))

# LEMMA
def parts(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, r: Lv.Ran(End(), n, vs, bs, ws, cs)) -> Parts(n, vs, bs, ws, cs):
  parts.of(n, vs, bs, ws, cs, Ro.then.split(Lv.Run(Late(), n, Me.With(U32, vs, G.Goes(), 0, 0), bs), us => ds => Lv.Run(Behind(), n, us, ds), Me.St{ws, cs}, r))

def buf.read(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +q: U32, e: {Mm.Buffers.at(cs, b) == Mm.Buffers.at(bs, b) : Maybe<&2, Mm.Buffer>}) -> {Me.Read(cs, b, q) == Me.Read(bs, b, q) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, q)), Mm.Buffers.at(cs, b), Mm.Buffers.at(bs, b), e)

def words.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(vs), k: Aims(n, vs, bs, s, i, m), +a: Miss(q, s, i, m), p: Parts(n, vs, bs, ws, cs)) -> Same(bs, cs, q):
  match k p:
    case Tuple{+hb, Tuple{+hi, +hm}} Tuple{+us, Tuple{+ds, Tuple{+r1, +r2}}}:
      +v0 = Me.With(U32, vs, G.Goes(), 0, 0)
      same.to(bs, ds, cs, q, buf.read(bs, ds, 0, q, Lv.after(Late(), Lv.Fact.buf{0, Mm.Buffers.at(bs, 0)}, n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds, {==}, r1, {==})),
        behind(n, us, ds, ws, cs, s, i, m, q, room(Late(), n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds, Tw.room(vs, G.Goes(), 0, rm), r1),
          (Lv.after(Late(), Lv.Fact.exp{G.V(G.Base()), n, bs, Some{s}}, n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds, {==}, r1, Lv.eval.to(G.V(G.Base()), G.Goes(), 0, n, vs, bs, s, {==}, hb)),
            (Lv.after(Late(), Lv.Fact.exp{At(), n, bs, Some{i}}, n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds, {==}, r1, Lv.eval.to(At(), G.Goes(), 0, n, vs, bs, i, {==}, hi)),
              Lv.after(Late(), Lv.Fact.exp{G.V(Ma.Many.var()), n, bs, Some{m}}, n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds, {==}, r1, Lv.eval.to(G.V(Ma.Many.var()), G.Goes(), 0, n, vs, bs, m, {==}, hm)))), a, r2))

# LEMMA: a word of control that is none of the values stays
def words(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +s: U32, +i: U32, +m: U32, +q: U32, +rm: L.Room(vs), k: Aims(n, vs, bs, s, i, m), +a: Miss(q, s, i, m), r: Lv.Ran(End(), n, vs, bs, ws, cs)) -> Same(bs, cs, q):
  words.of(n, vs, bs, ws, cs, s, i, m, q, rm, k, a, parts(n, vs, bs, ws, cs, r))

# The frame that the lane watches
# -------------------------------

# Top changes nothing in the variables ws, on the buffers bs. The same on the buffers cs, when the words that it reads are the same
def fix.move(+i: U32, +e: Sh.Exp, +n: U32, +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +g: {Lv.Eval(e, n, ws, cs) == Lv.Eval(e, n, ws, bs) : Maybe<&2, U32>}, f: Tw.Fix(i, e, n, ws, bs)) -> Tw.Fix(i, e, n, ws, cs):
  match f:
    case (+x, (v, a)):
      (x, (Equal.trans(Maybe<&2, U32>, Lv.Eval(e, n, ws, cs), Lv.Eval(e, n, ws, bs), Some{x}, g, v), a))

def phased.move(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32, +g: {Lv.Eval(Tw.Phase(), n, ws, cs) == Lv.Eval(Tw.Phase(), n, ws, bs) : Maybe<&2, U32>}, p: Tw.Phased(n, ws, bs, q)) -> Tw.Phased(n, ws, cs, q):
  match p:
    case Inl{a}:
      Inl{a}
    case Inr{(h, f)}:
      Inr{(h, fix.move(G.Phase(), Tw.Phase(), n, ws, bs, cs, g, f))}

def watched.move(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +gr: {Lv.Eval(Tw.Root(), n, ws, cs) == Lv.Eval(Tw.Root(), n, ws, bs) : Maybe<&2, U32>}, +g: {Lv.Eval(Tw.Phase(), n, ws, cs) == Lv.Eval(Tw.Phase(), n, ws, bs) : Maybe<&2, U32>}, p: Tw.Watched(n, ws, bs, e)) -> Tw.Watched(n, ws, cs, e):
  match p:
    case Inl{a}:
      Inl{a}
    case Inr{(h, (f, (+q, (v, r))))}:
      Inr{(h, (fix.move(G.Watch(), Tw.Root(), n, ws, bs, cs, gr, f), (q, (v, phased.move(n, ws, bs, cs, q, g, r)))))}

# the word of the last entry, from the first word of the memory of the lane
def root.sum(+m: Maybe<&2, U32>, +ws: Vs(), +cs: Mm.Buffers) -> Maybe<&2, U32>:
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, m, +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, ws, G.Ent(), 0), +x => Some{U32.sub(x, 1)}), +x => Me.Bin.eval(Sh.Bin.shl{}, x, 1)), b => Some{U32.add(a, b)})), +a => Some{U32.sub(a, 1918)}), j => Me.Read(cs, 1, j))

def root.is(+n: U32, +ws: Vs(), +cs: Mm.Buffers) -> {Lv.Eval(Tw.Root(), n, ws, cs) == root.sum(Lv.Eval(Tw.First(), n, ws, cs), ws, cs) : Maybe<&2, U32>}:
  {==}

def root.bufs(m: Maybe<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Mm.Buffers.at(cs, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}) -> {Maybe.bind(&2, U32, U32, m, j => Me.Read(cs, 1, j)) == Maybe.bind(&2, U32, U32, m, j => Me.Read(bs, 1, j)) : Maybe<&2, U32>}:
  match m:
    case None{}:
      {==}
    case Some{+j}:
      buf.read(bs, cs, 1, j, e)

def root.move(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Mm.Buffers.at(cs, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +g: {Lv.Eval(Tw.First(), n, ws, cs) == Lv.Eval(Tw.First(), n, ws, bs) : Maybe<&2, U32>}) -> {Lv.Eval(Tw.Root(), n, ws, cs) == Lv.Eval(Tw.Root(), n, ws, bs) : Maybe<&2, U32>}:
  +m = Lv.Eval(Tw.First(), n, ws, bs)
  %Equal.sym(Maybe<&2, U32>, Lv.Eval(Tw.First(), n, ws, cs), Lv.Eval(Tw.First(), n, ws, bs), g) : {root.sum(_, ws, cs) == root.sum(Lv.Eval(Tw.First(), n, ws, bs), ws, bs) : Maybe<&2, U32>}
  root.bufs(Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Lv.Eval(Tw.First(), n, ws, bs), +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Me.At(U32, ws, G.Ent(), 0), +x => Some{U32.sub(x, 1)}), +x => Me.Bin.eval(Sh.Bin.shl{}, x, 1)), b => Some{U32.add(a, b)})), +a => Some{U32.sub(a, 1918)}), bs, cs, e)

# LEMMA
def topped.move(+n: U32, +ws: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +e1: {Mm.Buffers.at(cs, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +g: {Lv.Eval(Tw.First(), n, ws, cs) == Lv.Eval(Tw.First(), n, ws, bs) : Maybe<&2, U32>}, +gp: {Lv.Eval(Tw.Phase(), n, ws, cs) == Lv.Eval(Tw.Phase(), n, ws, bs) : Maybe<&2, U32>}, h: Tw.Topped(n, ws, bs)) -> Tw.Topped(n, ws, cs):
  match h:
    case (+e, (he, ((+t, (ht, (h1, (+k, (hk, h2))))), (f, w)))):
      (e, (he, ((t, (Equal.trans(Maybe<&2, U32>, Lv.Eval(Tw.First(), n, ws, cs), Lv.Eval(Tw.First(), n, ws, bs), Some{t}, g, ht), (Lv.held.move(bs, cs, 1, U32.sub(t, 1920), e, e1, h1), (k, (hk, Lv.held.move(bs, cs, 1, U32.sub(t, 2), k, e1, h2)))))), (f, watched.move(n, ws, bs, cs, e, root.move(n, ws, bs, cs, e1, g), gp, w)))))
