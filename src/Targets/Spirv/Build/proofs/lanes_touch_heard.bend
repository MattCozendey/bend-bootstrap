# What a lane touches when it hears the results
# =============================================
#
# The loop Heard of ../../Machine/group.bend, one entry after the other: a lane reads the record of an entry that another lane took, in the word of the value. LEMMA heard: the loop touches only what the zones give, when they give this word for each such entry (Wants).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/decide.bend as Dc
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/flow.bend as Fl
import ../../Machine/proofs/flow_facts.bend as Fa
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/board_zoned.bend as Bz
import ../../Machine/proofs/touch_steps.bend as St
import ../../Machine/proofs/width_touched.bend as Wi
import ./lanes_touch_first.bend as Fi
import ./lanes_touch_say.bend as Ts

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

def Sl(c: Sh.Code) -> Sh.Code:
  G.Group.slice(c)

# a word of the slice: the link q
def Spot(+s: U32, +r: U32, +q: U32) -> U32:
  U32.add(s, U32.add(r, q))

# what the zones give, for the entry i. fc: the entries before it are taken; k: the record in words of 32 bits
def Want(+zs: Zo.Zones(), +bs: Mm.Buffers, +s: U32, +r: U32, +b: Bool, +fc: U32, +i: U32, +q0: U32, +q1: U32) -> Type:
  @+x: U32 -> @+p: U32 -> @+k: U32 -> @+lt: Yes(U32.is_lt(i, fc)) -> @+a: {Me.Read(bs, 0, Spot(s, r, q0)) == Some{x} : Mu()} -> @+c: {Me.Read(bs, 0, Spot(s, r, q1)) == Some{p} : Mu()} -> @+nx: Yes(U32.is_ne(x, 0)) -> @+np: Yes(U32.is_ne(p, 3)) ->
    @+e: {Me.Bin.eval(Sh.Bin.shr{}, x, 2) == Some{k} : Mu()} -> Yes(Zo.Zones.have(zs, T.Touch{False{}, 1, U32.add(k, U32.add(2, Me.Bit(b)))}))

# The text
# --------

def Own(+i: U32, +w: U32) -> Sh.Exp:
  Sh.Exp.at{0, Ma.Add(G.V(G.Base()), Ma.Add(G.V(G.Rel()), Ma.Add(G.K(U32.add(64, w)), Ma.Shl(G.K(i), 1))))}

def Test(+i: U32) -> Sh.Exp:
  Ma.And(Ma.Lt(G.K(i), G.V(G.Fc())), Ma.And(Ma.Ne(Own(i, 0), G.K(0)), Ma.Ne(Own(i, 1), G.K(3))))

def Where(+i: U32) -> Sh.Exp:
  Ma.Add(Ma.Shr(Own(i, 0), 2), Ma.Add(G.K(2), G.V(G.Bank())))

def There(+i: U32) -> Sh.Exp:
  Ma.Eq(Sh.Exp.at{1, Where(i)}, G.K(2))

def Put(+i: U32) -> Sh.Code:
  Ma.Let(G.Ready(), Ma.Join(G.V(G.Ready()), G.K(U32.shln(1, U32.to_nat(i)))), Ma.End())

def text(+i: U32) -> {Sl(G.Heard(i)) == G.When(Test(i), G.When(There(i), Put(i))) : Sh.Code}:
  {==}

# What the tests say
# ------------------

def TestV(mf: Mu(), mx: Mu(), mp: Mu(), +i: U32) -> Mu():
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, mf, +f => Some{Me.Bit(U32.is_lt(i, f))}), +a => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, mx, +x => Some{Me.Bit(U32.is_ne(x, 0))}), +c => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, mp, +p => Some{Me.Bit(U32.is_ne(p, 3))}), +d => Some{U32.and(c, d)})), +e => Some{U32.and(a, e)}))

def AtV(ms: Mu(), mr: Mu(), mq: Mu()) -> Mu():
  Maybe.bind(&2, U32, U32, ms, +s => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, mr, +r => Maybe.bind(&2, U32, U32, mq, q => Some{U32.add(r, q)})), t => Some{U32.add(s, t)}))

def Off(+i: U32, +w: U32) -> Sh.Exp:
  Ma.Add(G.K(U32.add(64, w)), Ma.Shl(G.K(i), 1))

def own.is(+i: U32, +w: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> {Me.Exp.eval(Own(i, w), n, vs, bs) == Maybe.bind(&2, U32, U32, AtV(Me.At(U32, vs, G.Base(), 0), Me.At(U32, vs, G.Rel(), 0), Me.Exp.eval(Off(i, w), n, vs, bs)), j => Me.Read(bs, 0, j)) : Mu()}:
  {==}

def test.is(+i: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> {Me.Exp.eval(Test(i), n, vs, bs) == TestV(Me.At(U32, vs, G.Fc(), 0), Me.Exp.eval(Own(i, 0), n, vs, bs), Me.Exp.eval(Own(i, 1), n, vs, bs), i) : Mu()}:
  {==}

# a link that the lane reads
def own(+i: U32, +w: U32, +q: U32, +s: U32, +r: U32, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +hs: {Me.At(U32, vs, G.Base(), 0) == Some{s} : Mu()}, +hr: {Me.At(U32, vs, G.Rel(), 0) == Some{r} : Mu()}, +hq: {Me.Exp.eval(Off(i, w), n, vs, bs) == Some{q} : Mu()}) -> {Me.Exp.eval(Own(i, w), n, vs, bs) == Me.Read(bs, 0, Spot(s, r, q)) : Mu()}:
  Equal.trans(Mu(), Me.Exp.eval(Own(i, w), n, vs, bs), Maybe.bind(&2, U32, U32, AtV(Me.At(U32, vs, G.Base(), 0), Me.At(U32, vs, G.Rel(), 0), Me.Exp.eval(Off(i, w), n, vs, bs)), j => Me.Read(bs, 0, j)), Me.Read(bs, 0, Spot(s, r, q)), own.is(i, w, n, vs, bs),
    (%Equal.sym(Mu(), Me.At(U32, vs, G.Base(), 0), Some{s}, hs) : {Maybe.bind(&2, U32, U32, AtV(_, Me.At(U32, vs, G.Rel(), 0), Me.Exp.eval(Off(i, w), n, vs, bs)), j => Me.Read(bs, 0, j)) == Me.Read(bs, 0, Spot(s, r, q)) : Mu()};
     %Equal.sym(Mu(), Me.At(U32, vs, G.Rel(), 0), Some{r}, hr) : {Maybe.bind(&2, U32, U32, AtV(Some{s}, _, Me.Exp.eval(Off(i, w), n, vs, bs)), j => Me.Read(bs, 0, j)) == Me.Read(bs, 0, Spot(s, r, q)) : Mu()};
     %Equal.sym(Mu(), Me.Exp.eval(Off(i, w), n, vs, bs), Some{q}, hq) : {Maybe.bind(&2, U32, U32, AtV(Some{s}, Some{r}, _), j => Me.Read(bs, 0, j)) == Me.Read(bs, 0, Spot(s, r, q)) : Mu()};
     {==}))

def Said(mf: Mu(), mx: Mu(), mp: Mu(), +i: U32) -> Data:
  Hp.Ex(U32, f => Hp.Ex(U32, x => Hp.Ex(U32, p => Gc.And(Gc.And({mf == Some{f} : Mu()}, Gc.And({mx == Some{x} : Mu()}, {mp == Some{p} : Mu()})), Gc.And(Yes(U32.is_lt(i, f)), Gc.And(Yes(U32.is_ne(x, 0)), Yes(U32.is_ne(p, 3))))))))

def said(mf: Mu(), mx: Mu(), mp: Mu(), +i: U32, +v: U32, h: {TestV(mf, mx, mp, i) == Some{v} : Mu()}, +e: Yes(U32.is_ne(v, 0))) -> Said(mf, mx, mp, i):
  match mf mx mp h:
    case None{} +mx +mp h:
      K.none.some(U32, Said(None{}, mx, mp, i), v, h)
    case Some{+f} None{} +mp h:
      K.none.some(U32, Said(Some{f}, None{}, mp, i), v, h)
    case Some{+f} Some{+x} None{} h:
      K.none.some(U32, Said(Some{f}, Some{x}, None{}, i), v, h)
    case Some{+f} Some{+x} Some{+p} h:
      +a = U32.is_lt(i, f)
      +b = U32.is_ne(x, 0)
      +c = U32.is_ne(p, 3)
      +g = {(%Dc.three(a, b, c) : {_ == True{} : Bool}; (%Equal.sym(U32, U32.and(Me.Bit(a), U32.and(Me.Bit(b), Me.Bit(c))), v, K.some.inj(U32, U32.and(Me.Bit(a), U32.and(Me.Bit(b), Me.Bit(c))), v, h)) : {U32.is_ne(_, 0) == True{} : Bool}; e)) : Yes(a && (b && c))}
      (f, (x, (p, (({==}, ({==}, {==})), (K.and.l(a, b && c, g), (K.and.l(b, c, K.and.r(a, b && c, g)), K.and.r(b, c, K.and.r(a, b && c, g))))))))
