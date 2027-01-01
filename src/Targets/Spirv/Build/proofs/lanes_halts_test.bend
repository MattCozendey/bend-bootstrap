# The end of a pass behind a test
# ===============================
#
# LEMMA test: when the instruction is a test that holds, the end of the pass goes on at the place that the instruction names. So what stood in Next before is lost, also the place of the collection that Halt put there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/pass_end.bend as Pe
import ../../Machine/proofs/rooms.bend as Ro
import ./lanes_lane.bend as L1
import ./lanes_lane_call.bend as Lc

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# the word of a variable, when it is asked with one number
def one(+o: Sh.Bin, +i: U32, +k: U32, +x: U32, +y: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +h: Tw.Is(vs, i, x), +e: {Me.Bin.eval(o, x, k) == Some{y} : Mu()}) -> {Lv.Eval(Sh.Exp.op{o, G.V(i), G.K(k)}, n, vs, bs) == Some{y} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, vs, i, 0), Some{x}, h) : {Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(o, a, k)) == Some{y} : Mu()}
  e

# the operation is the first one, eq, and its test holds
def Test(+vs: Vs(), +p: U32, +d: U32) -> Data:
  Gc.And(Gc.And(Tw.Is(vs, Ma.Code(), 0), Tw.Is(vs, Ma.Ok(), 0)), Gc.And(Tw.Is(vs, Ma.Pc(), p), Tw.Is(vs, Ma.PD(), d)))

def asks(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +h: Tw.Is(vs, Ma.Code(), 0)) -> {Lv.Eval(Ma.Lt(Pe.Op(), G.K(6)), n, vs, bs) == Some{1} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, vs, Ma.Code(), 0), Some{0}, h) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, a => Me.Bin.eval(Sh.Bin.and{}, a, 127)), a => Me.Bin.eval(Sh.Bin.lt{}, a, 6)) == Some{1} : Mu()}
  {==}

def holds(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +h: Tw.Is(vs, Ma.Code(), 0), +g: Tw.Is(vs, Ma.Ok(), 0)) -> {Lv.Eval(Ma.Eq(G.V(Ma.Ok()), Ma.Shr(G.V(Ma.Code()), 7)), n, vs, bs) == Some{1} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, vs, Ma.Ok(), 0), Some{0}, g) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Lv.Eval(Ma.Shr(G.V(Ma.Code()), 7), n, vs, bs), b => Me.Bin.eval(Sh.Bin.eq{}, a, b))) == Some{1} : Mu()}
  %Equal.sym(Mu(), Lv.Eval(Ma.Shr(G.V(Ma.Code()), 7), n, vs, bs), Some{0}, one(Sh.Bin.shr{}, Ma.Code(), 7, 0, 0, n, vs, bs, h, {==})) : {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.eq{}, 0, b)) == Some{1} : Mu()}
  {==}

def aim(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +p: U32, +d: U32, +h: Tw.Is(vs, Ma.Pc(), p), +g: Tw.Is(vs, Ma.PD(), d)) -> {Lv.Eval(Ma.Add(G.V(Ma.Pc()), G.V(Ma.PD())), n, vs, bs) == Some{U32.add(p, d)} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, vs, Ma.Pc(), 0), Some{p}, h) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.At(U32, vs, Ma.PD(), 0), b => Me.Bin.eval(Sh.Bin.add{}, a, b))) == Some{U32.add(p, d)} : Mu()}
  %Equal.sym(Mu(), Me.At(U32, vs, Ma.PD(), 0), Some{d}, g) : {Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.add{}, p, b)) == Some{U32.add(p, d)} : Mu()}
  {==}

def same(+m: Mu(), +x: U32, +y: U32, +a: {m == Some{x} : Mu()}, +b: {m == Some{y} : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, m, Some{y}, Equal.sym(Mu(), m, Some{x}, a), b))

# the arm of a question that is answered with 1
def first(+a: Sh.Code, +b: Sh.Code, +x: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +e: {x == 1 : U32}, +h: {Lv.Arm(U32.is_ne(x, 0), a, b, n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}) -> Lv.Ran(a, n, vs, bs, us, ds):
  (%e : {Lv.Arm(U32.is_ne(_, 0), a, b, n, vs, bs) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}; h)

# Next := Pc + PD
def moves(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +p: U32, +d: U32, +rm: Le.Room(vs), +e: {Lv.Eval(Ma.Add(G.V(Ma.Pc()), G.V(Ma.PD())), n, vs, bs) == Some{U32.add(p, d)} : Mu()}, h: Tw.Step(Ma.Next(), Ma.Add(G.V(Ma.Pc()), G.V(Ma.PD())), Ma.End(), n, vs, bs, us, ds)) -> Tw.Is(us, Ma.Next(), U32.add(p, d)):
  match h:
    case (+x, (+hx, r)):
      %Lv.end.vs(Me.With(U32, vs, Ma.Next(), 0, x), bs, us, ds, r) : Tw.Is(_, Ma.Next(), U32.add(p, d))
      %same(Lv.Eval(Ma.Add(G.V(Ma.Pc()), G.V(Ma.PD())), n, vs, bs), x, U32.add(p, d), hx, e) : Tw.Is(Me.With(U32, vs, Ma.Next(), 0, x), Ma.Next(), _)
      Tw.there(vs, Ma.Next(), x, rm, {==})

def inner(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +p: U32, +d: U32, +rm: Le.Room(vs), +t: Test(vs, p, d), h: Lv.Chose(Ma.Eq(G.V(Ma.Ok()), Ma.Shr(G.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(G.V(Ma.Pc()), G.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End(), n, vs, bs, us, ds)) -> Tw.Is(us, Ma.Next(), U32.add(p, d)):
  match t h:
    case Tuple{Tuple{+hc, +ho}, Tuple{+hp, +hd}} Tuple{+x, Tuple{+ys, Tuple{+es, Tuple{+hx, Tuple{+arm, r}}}}}:
      %Lv.end.vs(ys, es, us, ds, r) : Tw.Is(_, Ma.Next(), U32.add(p, d))
      moves(n, vs, bs, ys, es, p, d, rm, aim(n, vs, bs, p, d, hp, hd), Tw.set.split(Ma.Next(), Ma.Add(G.V(Ma.Pc()), G.V(Ma.PD())), Ma.End(), n, vs, bs, ys, es,
        first(Ma.Let(Ma.Next(), Ma.Add(G.V(Ma.Pc()), G.V(Ma.PD())), Ma.End()), Ma.End(), x, n, vs, bs, ys, es, same(Lv.Eval(Ma.Eq(G.V(Ma.Ok()), Ma.Shr(G.V(Ma.Code()), 7)), n, vs, bs), x, 1, hx, holds(n, vs, bs, hc, ho)), arm)))

def Lasts() -> Sh.Code:
  Sh.Code.if{G.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End()), Ma.Let(Ma.Run(), G.K(0), Ma.End()), Ma.End()}

def goes(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +y: U32, +rm: Le.Room(vs), +v: Tw.Is(vs, Ma.Next(), y), h: Tw.Step(Ma.Pc(), G.V(Ma.Next()), Lasts(), n, vs, bs, ws, cs)) -> Tw.Is(ws, Ma.Pc(), y):
  match h:
    case (+x, (+hx, +r)):
      %same(Me.At(U32, vs, Ma.Next(), 0), x, y, hx, v) : Tw.Is(ws, Ma.Pc(), _)
      Lv.after(Lasts(), Lv.Fact.exp{G.V(Ma.Pc()), n, bs, Some{x}}, n, Me.With(U32, vs, Ma.Pc(), 0, x), bs, ws, cs, {==}, r, Tw.there(vs, Ma.Pc(), x, rm, {==}))

def test.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +p: U32, +d: U32, +rm: Le.Room(vs), +t: Test(vs, p, d), h: Lv.Chose(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, Pe.Step(), n, vs, bs, ws, cs)) -> Tw.Is(ws, Ma.Pc(), U32.add(p, d)):
  match h:
    case (+x, (+us, (+ds, (+hx, (+arm, +r))))):
      +hc = L.fst(Tw.Is(vs, Ma.Code(), 0), Tw.Is(vs, Ma.Ok(), 0), L.fst(Gc.And(Tw.Is(vs, Ma.Code(), 0), Tw.Is(vs, Ma.Ok(), 0)), Gc.And(Tw.Is(vs, Ma.Pc(), p), Tw.Is(vs, Ma.PD(), d)), t))
      +a = first(Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, x, n, vs, bs, us, ds, same(Lv.Eval(Ma.Lt(Pe.Op(), G.K(6)), n, vs, bs), x, 1, hx, asks(n, vs, bs, hc)), arm)
      goes(n, us, ds, ws, cs, U32.add(p, d), Pe.room(Pe.Test(), n, vs, bs, us, ds, rm, a),
        inner(n, vs, bs, us, ds, p, d, rm, t, Lv.chose(Ma.Eq(G.V(Ma.Ok()), Ma.Shr(G.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(G.V(Ma.Pc()), G.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End(), n, vs, bs, us, ds, a)),
        Tw.set.split(Ma.Pc(), G.V(Ma.Next()), Lasts(), n, us, ds, ws, cs, r))

# LEMMA. Next of vs is not asked: the new place is Pc + PD
def test(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +p: U32, +d: U32, +rm: Le.Room(vs), +t: Test(vs, p, d), +h: Lv.Ran(Pe.Behind(), n, vs, bs, ws, cs)) -> Tw.Is(ws, Ma.Pc(), U32.add(p, d)):
  test.of(n, vs, bs, ws, cs, p, d, rm, t, Lv.chose(Ma.Lt(Pe.Op(), G.K(6)), Pe.Test(), Sh.Code.if{Ma.Lt(Pe.Op(), G.K(71)), Ma.End(), Pe.Floats(), Pe.Given()}, Pe.Step(), n, vs, bs, ws, cs, h))

def Before() -> Sh.Code:
  G.Group.slice(Lc.Due.code())

# what may come for a function that is known keeps them
def before(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +p: U32, +d: U32, +r: Lv.Ran(Before(), n, vs, bs, us, ds), t: Test(vs, p, d)) -> Test(us, p, d):
  match t:
    case ((+hc, +ho), (+hp, +hd)):
      ((Lv.after(Before(), Lv.Fact.exp{G.V(Ma.Code()), n, bs, Some{0}}, n, vs, bs, us, ds, {==}, r, hc), Lv.after(Before(), Lv.Fact.exp{G.V(Ma.Ok()), n, bs, Some{0}}, n, vs, bs, us, ds, {==}, r, ho)),
        (Lv.after(Before(), Lv.Fact.exp{G.V(Ma.Pc()), n, bs, Some{p}}, n, vs, bs, us, ds, {==}, r, hp), Lv.after(Before(), Lv.Fact.exp{G.V(Ma.PD()), n, bs, Some{d}}, n, vs, bs, us, ds, {==}, r, hd)))

# Top keeps the four too
def late(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +p: U32, +d: U32, +r: Lv.Ran(Pe.Late(), n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds), t: Test(vs, p, d)) -> Test(us, p, d):
  match t:
    case ((+hc, +ho), (+hp, +hd)):
      +ws = Me.With(U32, vs, G.Goes(), 0, 0)
      ((Lv.after(Pe.Late(), Lv.Fact.exp{G.V(Ma.Code()), n, bs, Some{0}}, n, ws, bs, us, ds, {==}, r, Lv.eval.to(G.V(Ma.Code()), G.Goes(), 0, n, vs, bs, 0, {==}, hc)), Lv.after(Pe.Late(), Lv.Fact.exp{G.V(Ma.Ok()), n, bs, Some{0}}, n, ws, bs, us, ds, {==}, r, Lv.eval.to(G.V(Ma.Ok()), G.Goes(), 0, n, vs, bs, 0, {==}, ho))),
        (Lv.after(Pe.Late(), Lv.Fact.exp{G.V(Ma.Pc()), n, bs, Some{p}}, n, ws, bs, us, ds, {==}, r, Lv.eval.to(G.V(Ma.Pc()), G.Goes(), 0, n, vs, bs, p, {==}, hp)), Lv.after(Pe.Late(), Lv.Fact.exp{G.V(Ma.PD()), n, bs, Some{d}}, n, ws, bs, us, ds, {==}, r, Lv.eval.to(G.V(Ma.PD()), G.Goes(), 0, n, vs, bs, d, {==}, hd))))

def ended(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +p: U32, +d: U32, +rm: Le.Room(vs), +t: Test(vs, p, d), h: Pe.Parts(n, vs, bs, ws, cs)) -> Tw.Is(ws, Ma.Pc(), U32.add(p, d)):
  match h:
    case (+us, (+ds, (+r, b))):
      test(n, us, ds, ws, cs, p, d, Pe.room(Pe.Late(), n, Me.With(U32, vs, G.Goes(), 0, 0), bs, us, ds, Tw.room(vs, G.Goes(), 0, rm), r), late(n, vs, bs, us, ds, p, d, r, t), b)

def rest.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +p: U32, +d: U32, +rm: Le.Room(vs), +t: Test(vs, p, d), h: Sigma<Vs(), us => Sigma<Mm.Buffers, ds => Lv.Ran(Before(), n, vs, bs, us, ds) & Lv.Ran(Pe.End(), n, us, ds, ws, cs)>>) -> Tw.Is(ws, Ma.Pc(), U32.add(p, d)):
  match h:
    case (+us, (+ds, (+a, r))):
      ended(n, us, ds, ws, cs, p, d, Pe.room(Before(), n, vs, bs, us, ds, rm, a), before(n, vs, bs, us, ds, p, d, a, t), Pe.parts(n, us, ds, ws, cs, r))

# LEMMA: the whole rest of the pass, whatever it does for a function that is known
def rest(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +p: U32, +d: U32, +rm: Le.Room(vs), +t: Test(vs, p, d), +h: {L1.Does(Lc.After.code(), n, Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Tw.Is(ws, Ma.Pc(), U32.add(p, d)):
  rest.of(n, vs, bs, ws, cs, p, d, rm, t, Ro.then.split(Lv.Run(Before(), n, vs, bs), us => ds => Lv.Run(Pe.End(), n, us, ds), Me.St{ws, cs}, h))
