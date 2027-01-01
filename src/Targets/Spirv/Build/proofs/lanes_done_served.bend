import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/fresh.bend as Fe
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_host.bend as Bh
import ./lanes_sees.bend as Se
import ./lanes_done_like.bend as Dl
import ./lanes_done_near.bend as Ne
import ./lanes_done_put.bend as Pt
import ./lanes_done_give.bend as Gi
import ./lanes_done_grow.bend as Gp
import ./lanes_done_turn.bend as Du
import ./lanes_done_state.bend as Ds

# The host writes the same in both
# ================================
#
# For Done.law. m: the buffers of the way, u: the real ones, g and h: the same with another memory. The host writes the words ps of control in both. LEMMA next: Bond of ./lanes_done_near.bend holds again. LEMMA ground.do: so does Ground. LEMMA served: behind a question the host writes the status 0

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# the buffer k is the same
def As(+g: Mm.Buffers, +m: Mm.Buffers, +k: U32) -> Data:
  {Mm.Buffers.at(g, k) == Mm.Buffers.at(m, k) : MB()}

def Size(+g: Mm.Buffers, +m: Mm.Buffers, +k: U32) -> Data:
  {W.Size(g, k) == W.Size(m, k) : Mu()}

# only the words of the memory are others
def Moves(+m: Mm.Buffers, +g: Mm.Buffers) -> Data:
  K.P2(K.P2(As(g, m, 0), As(g, m, 2)), K.P2(As(g, m, 3), Size(g, m, 1)))

def still(+m: Mm.Buffers) -> Moves(m, m):
  (({==}, {==}), ({==}, {==}))

# One side
# --------

def do.as(+ps: Pt.Puts(), +m: Mm.Buffers, +g: Mm.Buffers, +k: U32, +n: {U32.is_eq(k, 0) == False{} : Bool}, +e: As(g, m, k)) -> As(Pt.Do(ps, g), m, k):
  Equal.trans(MB(), Mm.Buffers.at(Pt.Do(ps, g), k), Mm.Buffers.at(g, k), Mm.Buffers.at(m, k), Pt.do.at(ps, g, k, n), e)

def do.one(+ps: Pt.Puts(), +m: Mm.Buffers, +g: Mm.Buffers, +s: Size(g, m, 1)) -> Size(Pt.Do(ps, g), m, 1):
  Equal.trans(Mu(), W.Size(Pt.Do(ps, g), 1), W.Size(g, 1), W.Size(m, 1), Gi.size.cong(Pt.Do(ps, g), g, 1, Pt.do.at(ps, g, 1, {==})), s)

def do.zero(ps: Pt.Puts(), +g: Mm.Buffers) -> Size(Pt.Do(ps, g), g, 0):
  match ps:
    case Nil{}:
      {==}
    case Con{Pt.Put{+i, +x}, +rest}:
      Equal.trans(Mu(), W.Size(Sv.Spirv.with_control(Pt.Do(rest, g), i, x), 0), W.Size(Pt.Do(rest, g), 0), W.Size(g, 0), Fe.size(Pt.Do(rest, g), i, x), do.zero(rest, g))

def sizes(+ps: Pt.Puts(), +m: Mm.Buffers, +g: Mm.Buffers, mv: Moves(m, g)) -> Du.Sizes(m, Pt.Do(ps, g)):
  ((+a0, +a2), (_, +s1)) = mv
  (Equal.trans(Mu(), W.Size(Pt.Do(ps, g), 0), W.Size(g, 0), W.Size(m, 0), do.zero(ps, g), Gi.size.cong(g, m, 0, a0)), (do.one(ps, m, g, s1), Gi.size.cong(Pt.Do(ps, g), m, 2, do.as(ps, m, g, 2, {==}, a2))))

def ground.sizes(+m: Mm.Buffers, +x: Mm.Buffers, sz: Du.Sizes(m, x), +w: {Me.Read(x, 1, 128) == Me.Read(m, 1, 128) : Mu()}, h: Ds.Ground(m)) -> Ds.Ground(x):
  (+s0, (+s1, +s2)) = sz
  ((+n, (+en, +ln)), ((+p1, (+l1, +e1)), ((+p2, (+l2, +e2)), (+a, +z)))) = h
  ((n, (Equal.trans(Mu(), W.Size(x, 0), W.Size(m, 0), Some{n}, s0, en), ln)), ((p1, (l1, Equal.trans(Mu(), W.Size(x, 1), W.Size(m, 1), Some{U32.mul(p1, 16384)}, s1, e1))), ((p2, (l2, Equal.trans(Mu(), W.Size(x, 2), W.Size(m, 2), Some{U32.mul(p2, 16384)}, s2, e2))),
    (Du.in.move(x, m, 2, 0, Equal.sym(Mu(), W.Size(x, 2), W.Size(m, 2), s2), a), Equal.trans(Mu(), Me.Read(x, 1, 128), Me.Read(m, 1, 128), Some{0}, w, z)))))

def read.as(+x: Mm.Buffers, +g: Mm.Buffers, +k: U32, +i: U32, +e: As(x, g, k)) -> {Me.Read(x, k, i) == Me.Read(g, k, i) : Mu()}:
  %e : {Me.Read(x, k, i) == W.Read.at(_, i) : Mu()}
  {==}

# a word of the memory
def do.read(+ps: Pt.Puts(), +g: Mm.Buffers, +i: U32) -> {Me.Read(Pt.Do(ps, g), 1, i) == Me.Read(g, 1, i) : Mu()}:
  read.as(Pt.Do(ps, g), g, 1, i, Pt.do.at(ps, g, 1, {==}))

# LEMMA
def ground.do(+ps: Pt.Puts(), +m: Mm.Buffers, +g: Mm.Buffers, mv: Moves(m, g), +w: {Me.Read(g, 1, 128) == Me.Read(m, 1, 128) : Mu()}, h: Ds.Ground(m)) -> Ds.Ground(Pt.Do(ps, g)):
  ground.sizes(m, Pt.Do(ps, g), sizes(ps, m, g, mv), Equal.trans(Mu(), Me.Read(Pt.Do(ps, g), 1, 128), Me.Read(g, 1, 128), Me.Read(m, 1, 128), do.read(ps, g, 128), w), h)

# Both sides
# ----------

def as.two(+x: Mm.Buffers, +y: Mm.Buffers, +m: Mm.Buffers, +u: Mm.Buffers, +k: U32, +a: As(x, m, k), +b: As(y, u, k), +e: Dl.Whole(m, u, k)) -> Dl.Whole(x, y, k):
  Equal.trans(MB(), Mm.Buffers.at(x, k), Mm.Buffers.at(m, k), Mm.Buffers.at(y, k), a, Equal.trans(MB(), Mm.Buffers.at(m, k), Mm.Buffers.at(u, k), Mm.Buffers.at(y, k), e, Equal.sym(MB(), Mm.Buffers.at(y, k), Mm.Buffers.at(u, k), b)))

def size.two(+x: Mm.Buffers, +y: Mm.Buffers, +m: Mm.Buffers, +u: Mm.Buffers, +a: Size(x, m, 1), +b: Size(y, u, 1), +e: B.Same.size(m, u, 1)) -> B.Same.size(x, y, 1):
  Equal.trans(Mu(), W.Size(y, 1), W.Size(u, 1), W.Size(x, 1), b, Equal.trans(Mu(), W.Size(u, 1), W.Size(m, 1), W.Size(x, 1), e, Equal.sym(Mu(), W.Size(x, 1), W.Size(m, 1), a)))

def alls.with(last: Bool, +two: Nat, +x: Mm.Buffers, +y: Mm.Buffers, +z: Ne.Eqs(x, y, 0), ex: Ne.Alls(Dl.When(last, 4n, 2n, Nil{}), x, y), al: Ne.Alls(Pt.Tail(two), x, y)) -> Ne.Alls(Ne.Kept(two, last), x, y):
  match last ex:
    case True{} Tuple{w, _}:
      (w, ((z, Unit{}), al))
    case False{} _:
      ((z, Unit{}), al)

def capped(+two: Nat, +u: Mm.Buffers, +y: Mm.Buffers, +e: {S.Link(u, two, G.At.mode()) == S.Link(y, two, G.At.mode()) : Mu()}, +r: {Me.Read(y, 1, Ne.Spare(Ds.Base())) == Me.Read(u, 1, Ne.Spare(Ds.Base())) : Mu()}, h: Ne.Capped(two, Ds.Base(), u)) -> Ne.Capped(two, Ds.Base(), y):
  (+o, (+a, +c)) = h
  (o, ((%e : {_ == Some{o} : Mu()}; a), Equal.trans(Mu(), Me.Read(y, 1, Ne.Spare(Ds.Base())), Me.Read(u, 1, Ne.Spare(Ds.Base())), Some{U32.from_nat(Se.Cap.of(o))}, r, c)))

def own(+two: Nat, +keep: Bool, +last: Bool, +ps: Pt.Puts(), +u: Mm.Buffers, +h: Mm.Buffers, +f: Pt.Fits(two), +e: As(h, u, 0), +cl: Yes(Pt.Clear(ps)), +r: {Me.Read(h, 1, Ne.Spare(Ds.Base())) == Me.Read(u, 1, Ne.Spare(Ds.Base())) : Mu()}, hv: Ne.Halves(last, keep, Pt.Do(ps, h)), ow: Ne.Own(two, Ds.Base(), True{}, False{}, u)) -> Ne.Own(two, Ds.Base(), keep, last, Pt.Do(ps, h)):
  (+eb, (t, (c, _))) = ow
  +o = Sl.Slice.links(two)
  +s = Pt.Do(ps, h)
  ((%Ne.span.at(50n, Nat.sub(o, 50n), u, s, G.Reg.base(), {==}, Pt.stay(Nat.sub(o, 50n), 50n, ps, h, u, e, Pt.clear.four(two, ps, f, cl))) : {_ == Some{Ds.Base()} : Mu()}; eb),
    (Ne.top(two, u, s, Pt.stay(Nat.sub(o, 50n), 50n, ps, h, u, e, Pt.clear.four(two, ps, f, cl)), t),
      (capped(two, u, s, Bh.mode.same(two, u, s, Pt.stay(1n, Nat.add(o, 49n), ps, h, u, e, Pt.clear.link(two, 1n, 49n, ps, f, {==}, cl))), Equal.trans(Mu(), Me.Read(s, 1, Ne.Spare(Ds.Base())), Me.Read(h, 1, Ne.Spare(Ds.Base())), Me.Read(u, 1, Ne.Spare(Ds.Base())), do.read(ps, h, Ne.Spare(Ds.Base())), r), c), hv)))

# LEMMA
def next(+two: Nat, +keep: Bool, +last: Bool, +ps: Pt.Puts(), +m: Mm.Buffers, +u: Mm.Buffers, +g: Mm.Buffers, +h: Mm.Buffers, +f: Pt.Fits(two), mg: Moves(m, g), uh: Moves(u, h), +lo: N.Longer(g, h, 1), +r: {Me.Read(h, 1, Ne.Spare(Ds.Base())) == Me.Read(u, 1, Ne.Spare(Ds.Base())) : Mu()}, +cl: Yes(Pt.Clear(ps)), +o34: Yes(Pt.Out(ps, 34)), +o38: Yes(Pt.Out(ps, 38)),
  +z: Ne.Eqs(Pt.Do(ps, g), Pt.Do(ps, h), 0), ex: Ne.Alls(Dl.When(last, 4n, 2n, Nil{}), Pt.Do(ps, g), Pt.Do(ps, h)), ak: Ne.Asked(keep, Pt.Do(ps, g), Pt.Do(ps, h)), hv: Ne.Halves(last, keep, Pt.Do(ps, h)), bd: Ne.Bond(two, Ds.Base(), True{}, False{}, m, u)) -> Ne.Bond(two, Ds.Base(), keep, last, Pt.Do(ps, g), Pt.Do(ps, h)):
  ((+g0, +g2), (+g3, +gs)) = mg
  ((+h0, +h2), (+h3, +hs)) = uh
  ((+al, (sd, near)), (((_, (+w2, +w3)), +sz), (_, ow))) = bd
  +x = Pt.Do(ps, g)
  +y = Pt.Do(ps, h)
  +sm = {do.one(ps, m, g, gs) : Size(x, m, 1)}
  +su = {do.one(ps, u, h, hs) : Size(y, u, 1)}
  +y2 = {do.as(ps, u, h, 2, {==}, h2) : As(y, u, 2)}
  ((alls.with(last, two, x, y, z, ex, Pt.tail(two, ps, ps, g, h, m, u, f, g0, h0, cl, cl, Gi.tail.of(two, m, u, False{}, al))),
    (Gi.said.same(m, u, x, y, sm, su, Gi.still(ps, g, m, 34, g0, o34), Gi.still(ps, h, u, 34, h0, o34), sd), Gi.near.two(ps, ps, g, h, m, u, 38, 2, g0, h0, o38, o38, Gi.size.cong(y, u, 2, y2), near))),
    (((Gi.longer.same(g, h, x, y, Pt.do.at(ps, g, 1, {==}), Pt.do.at(ps, h, 1, {==}), lo), (as.two(x, y, m, u, 2, do.as(ps, m, g, 2, {==}, g2), y2, w2), as.two(x, y, m, u, 3, do.as(ps, m, g, 3, {==}, g3), do.as(ps, u, h, 3, {==}, h3), w3))), size.two(x, y, m, u, sm, su, sz)),
      (ak, own(two, keep, last, ps, u, h, f, h0, cl, r, hv, ow))))

# Behind a question with nothing to answer
# ----------------------------------------

def Zero() -> Pt.Puts():
  [Pt.Put{0, 0}]

def bond.big(+two: Nat, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, h: Ne.Bond(two, Ds.Base(), keep, last, m, u)) -> Lo.Big(u):
  (_, (_, (_, ow))) = h
  Gp.big.top(two, u, Ne.own.top(two, Ds.Base(), keep, last, u, ow))

def bond.longer(+two: Nat, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, h: Ne.Bond(two, Ds.Base(), keep, last, m, u)) -> N.Longer(m, u, 1):
  (_, (((lo, _), _), _)) = h
  lo

def bond.size(+two: Nat, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, h: Ne.Bond(two, Ds.Base(), keep, last, m, u)) -> B.Same.size(m, u, 1):
  (_, ((_, s), _)) = h
  s

def moves.size(+m: Mm.Buffers, +g: Mm.Buffers, h: Moves(m, g)) -> Size(g, m, 1):
  (_, (_, s)) = h
  s

# LEMMA
def served(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +f: Ac.Fits(two), +b: Lo.Big(m), +bd: Ne.Bond(two, Ds.Base(), True{}, False{}, m, u)) -> Ne.Bond(two, Ds.Base(), False{}, False{}, B.Served(m), B.Served(u)):
  +bu = {bond.big(two, True{}, False{}, m, u, bd) : Lo.Big(u)}
  next(two, False{}, False{}, Zero(), m, u, m, u, Ac.link.fits(100n, two, f, {==}), still(m), still(u), bond.longer(two, True{}, False{}, m, u, bd), {==}, {==}, {==}, {==},
    Gi.eq.of(B.Served(m), B.Served(u), 0, 0, Gi.word(Zero(), m, 0, 0, b, {==}, {==}), Gi.word(Zero(), u, 0, 0, bu, {==}, {==})), Unit{}, Inl{{==}}, Inl{{==}}, bd)
