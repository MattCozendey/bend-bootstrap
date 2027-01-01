# A turn of the first lane behind its head
# ========================================
#
# What the symbols of ./turn_zones.bend are, and that the rules hold. LEMMA special: a turn whose operation has its roads in ./turn_zones.bend touches what these say.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ../impl.bend as Ma
import ./first_known.bend as Fk
import ./first_zones.bend as Fz
import ./group.bend as Sl
import ./idle_known.bend as Ik
import ./idle_loops.bend as Ip
import ./idle_symbols.bend as Is
import ./known.bend as Kn
import ./known_control.bend as Kc
import ./known_mine.bend as Km
import ./known_paths.bend as Kp
import ./known_roads.bend as Kr
import ./lets.bend as L
import ./lanes.bend as Ln
import ./together.bend as T
import ./touches_seq.bend as Sq
import ./turn_must.bend as Mu
import ./turn_ops.bend as To
import ./turn_zones.bend as Tz

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Has(+xs: Vs(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, xs, i, 0) == Some{x} : Maybe<&2, U32>}

# The symbols
# -----------

# w: the word of the program at x
def Syms(+two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +w: U32, +x: U32) -> Vs():
  [0, 0, Is.Rel(two), 0, 0, Gr.U(two), 0, 0, Gr.U(Nat.mul(64n, Sl.Slice.size(two))), fp, alt, pd, pe, Mu.Spot(fp, pd), Mu.Spot(alt, pe), w, x, U32.add(fp, fp), U32.add(alt, alt)]

def Few() -> Kn.Fact:
  Tz.Few()

# at most 8, or at most 24 with no phase and no call beside
def Ents(+xs: Vs()) -> Data:
  Either<&2, &2, Ip.At(xs, Nil{}, G.Ent(), Few()), K.P2(Ip.At(xs, Nil{}, G.Ent(), Tz.Most()), K.P2(Has(xs, G.Phase(), 0), Has(xs, G.Join(), 0)))>

# what the lane has in its variables behind the head of a turn
def Stands(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +c: U32, +xs: Vs()) -> Data:
  K.P2(Has(xs, G.On(), 1), K.P2(Has(xs, G.Base(), 0), K.P2(Has(xs, G.Me(), 0), K.P2(Has(xs, G.Bank(), Fk.Bit(b)), K.P2(Has(xs, G.Rel(), Is.Rel(two)), K.P2(Has(xs, Ma.Two(), Gr.U(two)), K.P2(Has(xs, G.Fail(), 0), K.P2(Has(xs, G.Goes(), 0), K.P2(Has(xs, G.Again(), 0), K.P2(Has(xs, Ma.Run(), 1), K.P2(Has(xs, G.Stage(), 0), K.P2(Ents(xs), K.P2(Has(xs, Ma.Fp(), fp), K.P2(Has(xs, Ma.Alt(), alt), K.P2(Has(xs, Ma.To(), fp), K.P2(Has(xs, Ma.PD(), pd), K.P2(Has(xs, Ma.PE(), pe), K.P2(Has(xs, Ma.Many.var(), 0), K.P2(Has(xs, Ma.Code(), c), Unit)))))))))))))))))))

def ents(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +c: U32, +xs: Vs(), h: Stands(b, two, fp, alt, pd, pe, c, xs)) -> Ents(xs):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}}}}}}}}:
      e

def vars.at(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +c: U32, +w: U32, +x: U32, +f: Kn.Fact, +xs: Vs(), +r: L.Room(xs), h: Stands(b, two, fp, alt, pd, pe, c, xs), +hx: Ip.At(xs, Syms(two, fp, alt, pd, pe, w, x), Ma.XL(), f), +en: Kn.Fact, +ph: Kn.Fact, +he: Ip.At(xs, Syms(two, fp, alt, pd, pe, w, x), G.Ent(), en), +hj: Ip.At(xs, Syms(two, fp, alt, pd, pe, w, x), G.Join(), ph), +hp: Ip.At(xs, Syms(two, fp, alt, pd, pe, w, x), G.Phase(), ph)) -> Kn.Vars.hold(Tz.Vars(b, c, f, en, ph), xs, Syms(two, fp, alt, pd, pe, w, x)):
  match h:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, Tuple{+h8, Tuple{+h9, Tuple{+h10, Tuple{_, Tuple{+h12, Tuple{+h13, Tuple{+h14, Tuple{+h15, Tuple{+h16, Tuple{+h17, Tuple{+h18, _}}}}}}}}}}}}}}}}}}}:
      +ss = {Syms(two, fp, alt, pd, pe, w, x) : Vs()}
      (Ip.num(xs, ss, G.On(), 1, h0), (Ip.num(xs, ss, G.Base(), 0, h1), (Ip.num(xs, ss, G.Me(), 0, h2), (Ip.num(xs, ss, G.Bank(), Fk.Bit(b), h3), (Ip.sym(xs, ss, G.Rel(), 2, Is.Rel(two), h4, {==}), (Ip.sym(xs, ss, Ma.Two(), 5, Gr.U(two), h5, {==}), (Ip.num(xs, ss, G.Fail(), 0, h6), (Ip.num(xs, ss, G.Goes(), 0, h7), (Ip.num(xs, ss, G.Again(), 0, h8), (Ip.num(xs, ss, Ma.Run(), 1, h9), (Ip.num(xs, ss, G.Stage(), 0, h10), (he, (Ip.sym(xs, ss, Ma.Fp(), 9, fp, h12, {==}), (Ip.sym(xs, ss, Ma.Alt(), 10, alt, h13, {==}), (Ip.sym(xs, ss, Ma.To(), 9, fp, h14, {==}), (Ip.sym(xs, ss, Ma.PD(), 11, pd, h15, {==}), (Ip.sym(xs, ss, Ma.PE(), 12, pe, h16, {==}), (Ip.num(xs, ss, Ma.Many.var(), 0, h17), (Ip.num(xs, ss, Ma.Code(), c, h18), (hx, (Ip.free(xs, ss, G.Late.var(), r, {==}), (Ip.free(xs, ss, G.Wish(), r, {==}), (Ip.free(xs, ss, G.Flat(), r, {==}), (Ip.free(xs, ss, G.Taken(), r, {==}), (Ip.free(xs, ss, G.T2(), r, {==}), (Ip.free(xs, ss, G.U0(), r, {==}), (Ip.free(xs, ss, G.Watch(), r, {==}), (Ip.free(xs, ss, G.Fc(), r, {==}), (Ip.free(xs, ss, G.T(), r, {==}), (Ip.free(xs, ss, G.J(), r, {==}), (Ip.free(xs, ss, G.Aside(), r, {==}), (Ip.free(xs, ss, G.CH(), r, {==}), (Ip.free(xs, ss, G.CL(), r, {==}), (Ip.free(xs, ss, G.GL(), r, {==}), (Ip.free(xs, ss, G.GH(), r, {==}), (Ip.free(xs, ss, G.KL(), r, {==}), (Ip.free(xs, ss, G.KH(), r, {==}), (Ip.free(xs, ss, G.KF(), r, {==}), (Ip.free(xs, ss, G.Mode(), r, {==}), (hj, (Ip.free(xs, ss, G.Ripe(), r, {==}), (Ip.free(xs, ss, G.Spec(), r, {==}), (Ip.free(xs, ss, G.Ready(), r, {==}), (Ip.free(xs, ss, G.Early.var(), r, {==}), (Ip.free(xs, ss, G.Came(), r, {==}), (hp, (Ip.free(xs, ss, G.Stop(), r, {==}), (Ip.free(xs, ss, G.Aged(), r, {==}), (Ip.free(xs, ss, G.Allowed(), r, {==}), (Ip.free(xs, ss, G.Piece(), r, {==}), (Ip.free(xs, ss, G.Lo(), r, {==}), (Ip.free(xs, ss, Ma.U(), r, {==}), (Ip.free(xs, ss, Ma.W(), r, {==}), (Ip.free(xs, ss, Ma.Next(), r, {==}), (Ip.free(xs, ss, Ma.Sp(), r, {==}), (Ip.free(xs, ss, Ma.Acc(), r, {==}), (Ip.free(xs, ss, Ma.YL(), r, {==}), (Ip.free(xs, ss, Ma.XHi(), r, {==}), (Ip.free(xs, ss, Ma.YHi(), r, {==}), (Ip.free(xs, ss, Ma.RL(), r, {==}), (Ip.free(xs, ss, Ma.RH(), r, {==}), (Ip.free(xs, ss, Ma.Ok(), r, {==}), Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def vars.by(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +c: U32, +w: U32, +x: U32, +f: Kn.Fact, +xs: Vs(), +u: Mm.Buffers, +r: L.Room(xs), +h: Stands(b, two, fp, alt, pd, pe, c, xs), +hx: Ip.At(xs, Syms(two, fp, alt, pd, pe, w, x), Ma.XL(), f), e: Ents(xs)) -> Kp.Any(Tz.Envs(b, c, f), xs, u, Syms(two, fp, alt, pd, pe, w, x)):
  match e:
    case Inl{+a}:
      +ss = {Syms(two, fp, alt, pd, pe, w, x) : Vs()}
      Inl{(vars.at(b, two, fp, alt, pd, pe, c, w, x, f, xs, r, h, hx, Tz.Few(), Tz.No(), a, Ip.free(xs, ss, G.Join(), r, {==}), Ip.free(xs, ss, G.Phase(), r, {==})), Unit{})}
    case Inr{Tuple{+a, Tuple{+p, +j}}}:
      +ss = {Syms(two, fp, alt, pd, pe, w, x) : Vs()}
      Inr{Inl{(vars.at(b, two, fp, alt, pd, pe, c, w, x, f, xs, r, h, hx, Tz.Most(), Fk.Num(0), a, Ip.num(xs, ss, G.Join(), 0, j), Ip.num(xs, ss, G.Phase(), 0, p)), Unit{})}}

def vars(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +c: U32, +w: U32, +x: U32, +f: Kn.Fact, +xs: Vs(), +u: Mm.Buffers, +r: L.Room(xs), +h: Stands(b, two, fp, alt, pd, pe, c, xs), +hx: Ip.At(xs, Syms(two, fp, alt, pd, pe, w, x), Ma.XL(), f)) -> Kp.Any(Tz.Envs(b, c, f), xs, u, Syms(two, fp, alt, pd, pe, w, x)):
  vars.by(b, two, fp, alt, pd, pe, c, w, x, f, xs, u, r, h, hx, ents(b, two, fp, alt, pd, pe, c, xs, h))

# The rules
# ---------

def Gives(+x: U32, +n: U32, +z: U32) -> Data:
  {Me.Bin.eval(Sh.Bin.shl{}, x, n) == Some{z} : Maybe<&2, U32>}

def double(+x: U32, +z: U32, +e: {U32.add(x, x) == z : U32}) -> Gives(x, U32.add(0, 1), z):
  Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, x, 1), Some{U32.add(x, x)}, Some{z}, Kr.shl.one(x), Equal.cong(U32, Maybe<&2, U32>, q => Some{q}, U32.add(x, x), z, e))

# of a symbol, and of two
def twice.one(+a: U32) -> {U32.add(U32.add(U32.add(a, 0), 0), U32.add(U32.add(a, 0), 0)) == U32.add(U32.add(U32.add(a, a), 0), 0) : U32}:
  Gr.eq(Nil{}, [a], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.k{0}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.k{0}}}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{0n}}, Gr.G.k{0}}, Gr.G.k{0}}, {==})

def twice.both(+a: U32) -> {U32.add(U32.add(U32.add(a, 0), 0), U32.add(U32.add(a, 0), 0)) == U32.add(U32.add(a, U32.add(a, 0)), 0) : U32}:
  Gr.eq(Nil{}, [a], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.k{0}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, Gr.G.k{0}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}}, Gr.G.k{0}}, {==})

def twice.sum(+a: U32, +d: U32) -> {U32.add(U32.add(U32.add(a, U32.add(d, 0)), 0), U32.add(U32.add(a, U32.add(d, 0)), 0)) == U32.add(U32.add(Mu.Spot(a, d), 0), 0) : U32}:
  Gr.eq(Nil{}, [a, d], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.k{0}}}, Gr.G.k{0}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.k{0}}}, Gr.G.k{0}}}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}}, Gr.G.k{0}}, Gr.G.k{0}}, {==})

def once(+a: U32) -> {Me.Bin.eval(Sh.Bin.mul{}, U32.add(0, 1), U32.add(U32.add(a, 0), 0)) == Some{U32.add(U32.add(a, 0), 0)} : Maybe<&2, U32>}:
  Equal.cong(U32, Maybe<&2, U32>, q => Some{q}, U32.mul(1, U32.add(U32.add(a, 0), 0)), U32.add(U32.add(a, 0), 0), Ln.u32.mul1(U32.add(U32.add(a, 0), 0)))

def frames(+two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +w: U32, +x: U32, +more: List<&2, Kn.Rule>, +m: Kn.Rules.hold(more, Syms(two, fp, alt, pd, pe, w, x))) -> Kn.Rules.hold(Tz.Rules(more), Syms(two, fp, alt, pd, pe, w, x)):
  (once(Gr.U(two)), (double(U32.add(U32.add(Gr.U(two), 0), 0), U32.add(U32.add(Gr.U(two), U32.add(Gr.U(two), 0)), 0), twice.both(Gr.U(two))), (double(U32.add(U32.add(fp, 0), 0), U32.add(U32.add(U32.add(fp, fp), 0), 0), twice.one(fp)), (double(U32.add(U32.add(alt, 0), 0), U32.add(U32.add(U32.add(alt, alt), 0), 0), twice.one(alt)),
    Is.append(more, Fk.Rules(), Syms(two, fp, alt, pd, pe, w, x), m, Fz.rules(two))))))

def words(+two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +w: U32, +x: U32, +m: Mm.Buffers, +g: {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> Kn.Words.hold(Ik.Words(), m, Syms(two, fp, alt, pd, pe, w, x)):
  ((Gr.U(two), (g, Inl{Is.sym(Gr.U(two))})), Unit{})

def plain.side(+two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +w: U32, +x: U32, +m: Mm.Buffers, +g: {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> Kn.Side.holds(Tz.Plain.side(), m, Syms(two, fp, alt, pd, pe, w, x)):
  (Unit{}, (frames(two, fp, alt, pd, pe, w, x, Tz.Placed(), (double(U32.add(U32.add(fp, U32.add(pd, 0)), 0), U32.add(U32.add(Mu.Spot(fp, pd), 0), 0), twice.sum(fp, pd)), (double(U32.add(U32.add(alt, U32.add(pe, 0)), 0), U32.add(U32.add(Mu.Spot(alt, pe), 0), 0), twice.sum(alt, pe)), Unit{}))),
    words(two, fp, alt, pd, pe, w, x, m, g)))

def none.side(+two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +w: U32, +x: U32, +m: Mm.Buffers, +g: {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> Kn.Side.holds(Tz.Side(Nil{}, Nil{}), m, Syms(two, fp, alt, pd, pe, w, x)):
  (Unit{}, (frames(two, fp, alt, pd, pe, w, x, Nil{}, Unit{}), words(two, fp, alt, pd, pe, w, x, m, g)))

def differ(+w: U32, +pd: U32, +n: {U32.is_eq(w, pd) == False{} : Bool}) -> {Me.Bin.eval(Sh.Bin.eq{}, U32.add(U32.add(w, 0), 0), U32.add(U32.add(pd, 0), 0)) == Some{U32.add(0, 0)} : Maybe<&2, U32>}:
  %Is.sym(w) : {Me.Bin.eval(Sh.Bin.eq{}, _, U32.add(U32.add(pd, 0), 0)) == Some{U32.add(0, 0)} : Maybe<&2, U32>}
  %Is.sym(pd) : {Me.Bin.eval(Sh.Bin.eq{}, w, _) == Some{U32.add(0, 0)} : Maybe<&2, U32>}
  %Equal.sym(Bool, U32.is_eq(w, pd), False{}, n) : {Some{Me.Bit(_)} == Some{U32.add(0, 0)} : Maybe<&2, U32>}
  {==}

def wrong.side(+two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +w: U32, +x: U32, +m: Mm.Buffers, +g: {Me.Read(m, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +q: {Me.Read(m, 3, x) == Some{w} : Maybe<&2, U32>}, +n: {U32.is_eq(w, pd) == False{} : Bool}) -> Kn.Side.holds(Tz.Wrong.side(), m, Syms(two, fp, alt, pd, pe, w, x)):
  (Unit{}, (frames(two, fp, alt, pd, pe, w, x, [Kn.Rule{10, [15], 0, [11], 0, [], 0}], (differ(w, pd, n), Unit{})),
    ((w, ((%Is.sym(x) : {Me.Read(m, 3, _) == Some{w} : Maybe<&2, U32>}; q), Inl{Is.sym(w)})), words(two, fp, alt, pd, pe, w, x, m, g))))

# The roads
# ---------

def some.of(-A: Data, -G: Type, m: Maybe<&2, A>, h: Yes(Maybe.is_some(&2, A, m)), k: @+s: A -> @+e: {m == Some{s} : Maybe<&2, A>} -> G) -> G:
  match m:
    case None{}:
      K.ff(G, h)
    case Some{+s}:
      k(s)({==})

def Then(+c: Sh.Code, +n: U32, +xs: Vs(), +u: Mm.Buffers) -> T.Touches():
  T.Both(Sq.Of(c, n, n, xs, u), T.After(Me.Code.run(c, 0, n, n, xs, u), ws => w => Sq.Of(Tz.Tail(), 0, 0, ws, w)))

def both(+c: Sh.Code, +n: U32, +p: Kn.Env, +sd: Kn.Side, +zs: Km.Zones(), +xs: Vs(), +u: Mm.Buffers, +us: Vs(), +w: Mm.Buffers, +s: Me.St, +ss: Vs(), +ps: Kp.Envs(), +qs: Kp.Envs(), +g1: {Kr.Code.roads(c, n, n, [p], Fk.Fars(), sd, Tz.Keeps(), 0, zs) == Some{ps} : Kp.Ends()}, +g2: {Kr.Code.roads(Tz.Tail(), 0, 0, ps, Fk.Fars(), sd, Tz.Keeps(), 0, zs) == Some{qs} : Kp.Ends()},
  +r1: {Me.Code.run(c, 0, n, n, xs, u) == Some{Me.St{us, w}} : End()}, +r2: {Me.Code.run(Tz.Tail(), 0, 0, 0, us, w) == Some{s} : End()}, +h: Kn.Env.holds(p, xs, u, ss), +o: Kn.Fars.hold(Fk.Fars(), ss), +z: Kn.Side.holds(sd, u, ss)) -> Kr.Done(Then(c, n, xs, u), qs, u, s, zs, ss):
  Kr.seq(Sq.Of(c, n, n, xs, u), Me.Code.run(c, 0, n, n, xs, u), ws => v => Sq.Of(Tz.Tail(), 0, 0, ws, v), ps, qs, u, us, w, s, sd, zs, ss, r1, z, Kr.code(c, n, n, [p], Fk.Fars(), sd, Tz.Keeps(), 0, zs, xs, u, ss, Me.St{us, w}, ps, r1, g1, Inl{h}, o, z),
    +a => +y => Kr.code(Tz.Tail(), 0, 0, ps, Fk.Fars(), sd, Tz.Keeps(), 0, zs, us, w, ss, s, qs, r2, g2, a, o, y))

def done.at(+c: Sh.Code, +n: U32, +p: Kn.Env, +sd: Kn.Side, +zs: Km.Zones(), +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +ss: Vs(), +ok: Yes(Maybe.is_some(&2, Kp.Envs(), Tz.Roads(c, n, p, sd, zs))),
  +r: {Me.St.then(Me.Code.run(c, 0, n, n, xs, u), ws => w => Me.Code.run(Tz.Tail(), 0, 0, 0, ws, w)) == Some{s} : End()}, +h: Kn.Env.holds(p, xs, u, ss), +o: Kn.Fars.hold(Fk.Fars(), ss), +z: Kn.Side.holds(sd, u, ss)) -> Kc.All(Then(c, n, xs, u), zs, ss):
  some.of(Kp.Envs(), Kc.All(Then(c, n, xs, u), zs, ss), Tz.Roads(c, n, p, sd, zs), ok,
    +qs => +g => X.given(Kp.Envs(), Kp.Envs(), Kc.All(Then(c, n, xs, u), zs, ss), Kr.Code.roads(c, n, n, [p], Fk.Fars(), sd, Tz.Keeps(), 0, zs), +ps => Kr.Code.roads(Tz.Tail(), 0, 0, ps, Fk.Fars(), sd, Tz.Keeps(), 0, zs), qs, g,
      +ps => +g1 => +g2 => C.ran(Kc.All(Then(c, n, xs, u), zs, ss), Me.Code.run(c, 0, n, n, xs, u), ws => w => Me.Code.run(Tz.Tail(), 0, 0, 0, ws, w), s, r,
        +us => +w => +r1 => +r2 => K.p2.fst(Kc.All(Then(c, n, xs, u), zs, ss), Kp.After(qs, u, s, ss), both(c, n, p, sd, zs, xs, u, us, w, s, ss, ps, qs, g1, g2, r1, r2, h, o, z)))))

def done(+c: Sh.Code, +n: U32, +b: Bool, +code: U32, +f: Kn.Fact, +sd: Kn.Side, +zs: Km.Zones(), +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +ss: Vs(), +ok: Tz.Fairs(c, n, b, code, f, sd, zs),
  +r: {Me.St.then(Me.Code.run(c, 0, n, n, xs, u), ws => w => Me.Code.run(Tz.Tail(), 0, 0, 0, ws, w)) == Some{s} : End()}, h: Kp.Any(Tz.Envs(b, code, f), xs, u, ss), +o: Kn.Fars.hold(Fk.Fars(), ss), +z: Kn.Side.holds(sd, u, ss)) -> Kc.All(Then(c, n, xs, u), zs, ss):
  match ok h:
    case Tuple{+ok, _} Inl{+h}:
      done.at(c, n, Tz.Env(b, code, f), sd, zs, xs, u, s, ss, ok, r, h, o, z)
    case Tuple{_, +ok} Inr{Inl{+h}}:
      done.at(c, n, Tz.Env.more(b, code, f), sd, zs, xs, u, s, ss, ok, r, h, o, z)
    case _ Inr{Inr{no}}:
      Empty.absurd(Kc.All(Then(c, n, xs, u), zs, ss), no)

# The code of an operation
# ------------------------

def Mo() -> Data:
  Maybe<&2, Ma.Op>

def Of.op(+os: List<&2, Ma.Op>, +k: U32, +i: U32, +o: Ma.Op, +xs: Vs(), +u: Mm.Buffers) -> Data:
  K.P2({Sq.Of(G.Group.cases(os), k, i, xs, u) == Sq.Of(G.Group.op(o), k, k, xs, u) : T.Touches()}, {Me.Code.run(G.Group.cases(os), 0, k, i, xs, u) == Me.Code.run(G.Group.op(o), 0, k, k, xs, u) : End()})

def at.if(b: Bool, +a: Ma.Op, +rest: List<&2, Ma.Op>, +k: U32, +i: U32, +o: Ma.Op, +xs: Vs(), +u: Mm.Buffers, +e: {U32.is_eq(i, k) == b : Bool}, h: {Bool.pick(Mo(), b, Some{a}, To.Found(rest, U32.inc(i), k)) == Some{o} : Mo()}, f: @+g: {To.Found(rest, U32.inc(i), k) == Some{o} : Mo()} -> Of.op(rest, k, U32.inc(i), o, xs, u)) ->
  K.P2({Bool.pick(T.Touches(), b, Sq.Of(G.Group.op(a), k, i, xs, u), Sq.Of(G.Group.cases(rest), k, U32.inc(i), xs, u)) == Sq.Of(G.Group.op(o), k, k, xs, u) : T.Touches()}, {Bool.pick(End(), b, Me.Code.run(G.Group.op(a), 0, k, i, xs, u), Me.Code.run(G.Group.cases(rest), 0, k, U32.inc(i), xs, u)) == Me.Code.run(G.Group.op(o), 0, k, k, xs, u) : End()}):
  match b:
    case True{}:
      %K.some.inj(Ma.Op, a, o, h) : K.P2({Sq.Of(G.Group.op(a), k, i, xs, u) == Sq.Of(G.Group.op(_), k, k, xs, u) : T.Touches()}, {Me.Code.run(G.Group.op(a), 0, k, i, xs, u) == Me.Code.run(G.Group.op(_), 0, k, k, xs, u) : End()})
      %Q.eq.of(i, k, e) : K.P2({Sq.Of(G.Group.op(a), k, i, xs, u) == Sq.Of(G.Group.op(a), k, _, xs, u) : T.Touches()}, {Me.Code.run(G.Group.op(a), 0, k, i, xs, u) == Me.Code.run(G.Group.op(a), 0, k, _, xs, u) : End()})
      ({==}, {==})
    case False{}:
      f(h)

def at(os: List<&2, Ma.Op>, +k: U32, +i: U32, +o: Ma.Op, +xs: Vs(), +u: Mm.Buffers, h: {To.Found(os, i, k) == Some{o} : Mo()}) -> Of.op(os, k, i, o, xs, u):
  match os:
    case Nil{}:
      K.none.some(Ma.Op, Of.op(Nil{}, k, i, o, xs, u), o, h)
    case Con{+a, +rest}:
      at.if(U32.is_eq(i, k), a, rest, k, i, o, xs, u, {==}, h, +g => at(rest, k, U32.inc(i), o, xs, u, g))

def Cases() -> Sh.Code:
  G.Group.cases(Ma.Ops.all())

def Same.t(+n: U32, +o: Ma.Op, +xs: Vs(), +u: Mm.Buffers) -> Data:
  {Sq.Of(Cases(), n, 0, xs, u) == Sq.Of(G.Group.op(o), n, n, xs, u) : T.Touches()}

def Same.r(+n: U32, +o: Ma.Op, +xs: Vs(), +u: Mm.Buffers) -> Data:
  {Me.Code.run(Cases(), 0, n, 0, xs, u) == Me.Code.run(G.Group.op(o), 0, n, n, xs, u) : End()}

def turn.of(+xs: Vs(), +u: Mm.Buffers, +n: U32, +o: Ma.Op, h: K.P2(Same.t(n, o, xs, u), Same.r(n, o, xs, u))) -> {T.Both(Sq.Of(Cases(), n, 0, xs, u), T.After(Me.Code.run(Cases(), 0, n, 0, xs, u), ws => w => Sq.Of(Tz.Tail(), 0, 0, ws, w))) == Then(G.Group.op(o), n, xs, u) : T.Touches()}:
  match h:
    case Tuple{+a, +b}:
      %Equal.sym(T.Touches(), Sq.Of(Cases(), n, 0, xs, u), Sq.Of(G.Group.op(o), n, n, xs, u), a) : {T.Both(_, T.After(Me.Code.run(Cases(), 0, n, 0, xs, u), ws => w => Sq.Of(Tz.Tail(), 0, 0, ws, w))) == Then(G.Group.op(o), n, xs, u) : T.Touches()}
      %Equal.sym(End(), Me.Code.run(Cases(), 0, n, 0, xs, u), Me.Code.run(G.Group.op(o), 0, n, n, xs, u), b) : {T.Both(Sq.Of(G.Group.op(o), n, n, xs, u), T.After(_, ws => w => Sq.Of(Tz.Tail(), 0, 0, ws, w))) == Then(G.Group.op(o), n, xs, u) : T.Touches()}
      {==}

# the turn behind the head is its operation and the tail
def turn(+xs: Vs(), +u: Mm.Buffers, +n: U32, +o: Ma.Op, +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{n} : Maybe<&2, U32>}, +q: {To.Found(Ma.Ops.all(), 0, n) == Some{o} : Mo()}) -> {Sq.Of(Tz.Rest(), 0, 0, xs, u) == Then(G.Group.op(o), n, xs, u) : T.Touches()}:
  Equal.trans(T.Touches(), Sq.Of(Tz.Rest(), 0, 0, xs, u), T.Both(Sq.Of(Cases(), n, 0, xs, u), T.After(Me.Code.run(Cases(), 0, n, 0, xs, u), ws => w => Sq.Of(Tz.Tail(), 0, 0, ws, w))), Then(G.Group.op(o), n, xs, u), To.choice(Cases(), Tz.Tail(), xs, u, n, e),
    turn.of(xs, u, n, o, at(Ma.Ops.all(), n, 0, o, xs, u, q)))

def ran(+xs: Vs(), +u: Mm.Buffers, +n: U32, +o: Ma.Op, +s: Me.St, +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{n} : Maybe<&2, U32>}, +q: {To.Found(Ma.Ops.all(), 0, n) == Some{o} : Mo()}, +r: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}) ->
  {Me.St.then(Me.Code.run(G.Group.op(o), 0, n, n, xs, u), ws => w => Me.Code.run(Tz.Tail(), 0, 0, 0, ws, w)) == Some{s} : End()}:
  %K.p2.snd({Sq.Of(Cases(), n, 0, xs, u) == Sq.Of(G.Group.op(o), n, n, xs, u) : T.Touches()}, {Me.Code.run(Cases(), 0, n, 0, xs, u) == Me.Code.run(G.Group.op(o), 0, n, n, xs, u) : End()}, at(Ma.Ops.all(), n, 0, o, xs, u, q)) : {Me.St.then(_, ws => w => Me.Code.run(Tz.Tail(), 0, 0, 0, ws, w)) == Some{s} : End()}
  %e : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Me.Code.run(Cases(), 0, x, 0, xs, u), ws => w => Me.Code.run(Tz.Tail(), 0, 0, 0, ws, w))) == Some{s} : End()}
  r

# LEMMA
def special(+n: U32, +o: Ma.Op, +b: Bool, +code: U32, +f: Kn.Fact, +sd: Kn.Side, +zs: Km.Zones(), +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +ss: Vs(), +ok: Tz.Fairs(G.Group.op(o), Ma.Op.number(o), b, code, f, sd, zs), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{n} : Maybe<&2, U32>}, +q: {To.Found(Ma.Ops.all(), 0, n) == Some{o} : Mo()},
  +r: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +h: Kp.Any(Tz.Envs(b, code, f), xs, u, ss), +o2: Kn.Fars.hold(Fk.Fars(), ss), +z: Kn.Side.holds(sd, u, ss)) -> Kc.All(Sq.Of(Tz.Rest(), 0, 0, xs, u), zs, ss):
  %Equal.sym(T.Touches(), Sq.Of(Tz.Rest(), 0, 0, xs, u), Then(G.Group.op(o), n, xs, u), turn(xs, u, n, o, e, q)) : Kc.All(_, zs, ss)
  done(G.Group.op(o), n, b, code, f, sd, zs, xs, u, s, ss, (%To.number(n, o, q) : Tz.Fairs(G.Group.op(o), _, b, code, f, sd, zs); ok), ran(xs, u, n, o, s, e, q, r), h, o2, z)
