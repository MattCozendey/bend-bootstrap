# What a lane knows when it is to show soon
# =========================================
#
# soon: all its entries are seen, and it makes no pieces.

import Base
import ./lanes_shows_asked.bend as Ak
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/known_control.bend as Kc
import ./lanes_lane_quiet.bend as Lq
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/impl.bend as Ma
import ../../Shader/proofs/meaning.bend as Me
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/numop.bend as Q
import ../../Shader/impl.bend as Shd
import ./lanes_shows_many.bend as Sma
import ./lanes_steps.bend as T
import ../../Machine/proofs/top_twice.bend as Tw

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ev(+e: Shd.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers) -> Mu():
  Lv.Eval(Tw.X(e), n, vs, bs)

def bit(b: Bool, +x: U32, +e: {Me.Bit(b) == x : U32}, +o: {U32.is_ne(x, 0) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, (%Equal.sym(U32, 0, x, e) : {U32.is_ne(_, 0) == True{} : Bool}; o))

def equal(+a: U32, +b: U32, +x: U32, +e: {Some{Me.Bit(U32.is_eq(a, b))} == Some{x} : Mu()}, +o: {U32.is_ne(x, 0) == True{} : Bool}) -> {a == b : U32}:
  Q.eq.of(a, b, bit(U32.is_eq(a, b), x, K.some.inj(U32, Me.Bit(U32.is_eq(a, b)), x, e), o))

def same(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rv: Lt.Room(vs), +x: U32, +e: {Ev(Ma.Eq(G.V(G.Fc()), G.V(G.Ripe())), n, vs, bs) == Some{x} : Mu()}, +o: {U32.is_ne(x, 0) == True{} : Bool}) -> {T.D(vs, G.Fc()) == T.D(vs, G.Ripe()) : U32}:
  equal(T.D(vs, G.Fc()), T.D(vs, G.Ripe()), x,
    (%T.held(vs, G.Ripe(), rv, {==}) : {Maybe.bind(&2, U32, U32, _, +b => Me.Bin.eval(Shd.Bin.eq{}, T.D(vs, G.Fc()), b)) == Some{x} : Mu()};
      (%T.held(vs, G.Fc(), rv, {==}) : {Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, Me.At(U32, vs, G.Ripe(), 0), +b => Me.Bin.eval(Shd.Bin.eq{}, a, b))) == Some{x} : Mu()}; e)), o)

def zero(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rv: Lt.Room(vs), +x: U32, +e: {Ev(Ma.Eq(G.V(G.Spec()), G.K(0)), n, vs, bs) == Some{x} : Mu()}, +o: {U32.is_ne(x, 0) == True{} : Bool}) -> {T.D(vs, G.Spec()) == 0 : U32}:
  equal(T.D(vs, G.Spec()), 0, x, (%T.held(vs, G.Spec(), rv, {==}) : {Maybe.bind(&2, U32, U32, _, +a => Me.Bin.eval(Shd.Bin.eq{}, a, 0)) == Some{x} : Mu()}; e), o)

def flat(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rv: Lt.Room(vs), +x: U32, +e: {Ev(Ma.Eq(G.V(G.Flat()), G.K(0)), n, vs, bs) == Some{x} : Mu()}, +o: {U32.is_ne(x, 0) == True{} : Bool}) -> {T.D(vs, G.Flat()) == 0 : U32}:
  equal(T.D(vs, G.Flat()), 0, x, (%T.held(vs, G.Flat(), rv, {==}) : {Maybe.bind(&2, U32, U32, _, +a => Me.Bin.eval(Shd.Bin.eq{}, a, 0)) == Some{x} : Mu()}; e), o)

def Said(+vs: Vs()) -> Data:
  Gc.And({T.D(vs, G.Fc()) == T.D(vs, G.Ripe()) : U32}, Gc.And({T.D(vs, G.Spec()) == 0 : U32}, {T.D(vs, G.Flat()) == 0 : U32}))

def said(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rv: Lt.Room(vs), +z: {Ev(G.Bare(), n, vs, bs) == Some{0} : Mu()}, h: Lq.Answer(G.Soon(), n, vs, bs, True{})) -> Said(vs):
  match h:
    case Tuple{+u, Tuple{+e, +o}}:
      Kc.ands(Ev(Sma.Fc.ready(), n, vs, bs), Ev(Ma.And(Ma.Join(Sma.May(), G.Bare()), Sma.Rests()), n, vs, bs), u, Said(vs), e, o, +x1 => +y => +e1 => +o1 => +e2 => +o2 =>
        Kc.ands(Ev(Ma.Eq(G.V(G.Fc()), G.V(G.Ripe())), n, vs, bs), Ev(Ma.Lt(G.V(G.Fc()), G.V(G.Aged())), n, vs, bs), x1, Said(vs), e1, o1, +x2 => _ => +e3 => +o3 => _ => _ =>
          Kc.ands(Ev(Ma.Join(Sma.May(), G.Bare()), n, vs, bs), Ev(Sma.Rests(), n, vs, bs), y, Said(vs), e2, o2, +a => +r => +e4 => +o4 => +e5 => +o5 =>
            Kc.ands(Ev(Ma.Eq(G.V(G.Flat()), G.K(0)), n, vs, bs), Ev(Ma.Lt(G.V(Ma.Left()), G.K(G.Soon.turns())), n, vs, bs), r, Said(vs), e5, o5, +x3 => _ => +e6 => +o6 => _ => _ =>
              Sma.left(Ev(Sma.May(), n, vs, bs), Ev(G.Bare(), n, vs, bs), a, Said(vs), z, e4, o4, +c => +e7 => +o7 =>
                Kc.ands(Ev(Ma.Ne(G.V(G.Allowed()), G.K(0)), n, vs, bs), Ev(Ma.Eq(G.V(G.Spec()), G.K(0)), n, vs, bs), c, Said(vs), e7, o7, _ => +x4 => _ => _ => +e8 => +o8 =>
                  (same(n, vs, bs, rv, x2, e3, o3), (zero(n, vs, bs, rv, x4, e8, o8), flat(n, vs, bs, rv, x3, e6, o6)))))))))

# LEMMA
def soon(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +rv: Lt.Room(vs), h: Ak.Asks(n, vs, bs)) -> Said(vs):
  match h:
    case Tuple{_, Tuple{_, Tuple{so, ba}}}:
      said(n, vs, bs, rv, Sma.bare(n, vs, bs, ba), so)
