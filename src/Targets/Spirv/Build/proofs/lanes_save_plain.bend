# lanes: a lane whose work did not fail saves its words
# =====================================================
#
# L.Save.code of ./lanes_lane.bend, from any known values: the machine goes to the words 6 to 10, and what the lane keeps over a dispatch goes to six links. Before that the word 44 may go on over an entry without a record
# (k). lanes_saves.bend is the same for a lane whose work failed.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_clean_code.bend as Cc
import ./lanes_steps_known.bend as Kn
import ./lanes_lane.bend as L
import ./lanes_show_code.bend as Sc

# what the lane has in its variables
type Has is Data:
  Has{pc: U32, fp: U32, alt: U32, sp: U32, acc: U32, me: U32, aside: U32, rel: U32, ripe: U32, ent: U32, join: U32, spec: U32, fc: U32, ready: U32}

def Knows(+c: Kn.At, h: Has) -> Data:
  match h:
    case Has{pc, fp, alt, sp, acc, me, aside, rel, ripe, ent, join, spec, fc, ready}:
      K.P2(K.P2(Kn.Ev(c, G.V(Ma.Pc()), pc), K.P2(Kn.Ev(c, G.V(Ma.Fp()), fp), K.P2(Kn.Ev(c, G.V(Ma.Alt()), alt), K.P2(Kn.Ev(c, G.V(Ma.Sp()), sp), Kn.Ev(c, G.V(Ma.Acc()), acc))))),
        K.P2(K.P2(Kn.Ev(c, G.V(G.Me()), me), K.P2(Kn.Ev(c, G.V(G.Aside()), aside), K.P2(Kn.Ev(c, G.V(G.Fail()), 0), Kn.Ev(c, G.V(G.Rel()), rel)))),
          K.P2(K.P2(Kn.Ev(c, G.V(G.Ripe()), ripe), K.P2(Kn.Ev(c, G.V(G.Ent()), ent), Kn.Ev(c, G.V(G.Join()), join))), K.P2(Kn.Ev(c, G.V(G.Spec()), spec), K.P2(Kn.Ev(c, G.V(G.Fc()), fc), Kn.Ev(c, G.V(G.Ready()), ready))))))

# Nothing failed
# --------------

def no.wrong(+a: Bool, b: Bool, e: {b == False{} : Bool}) -> {U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0) == False{} : Bool}:
  Equal.trans(Bool, U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0), Bool.and(a, b), False{}, Kn.both(a, b), (%Equal.sym(Bool, b, False{}, e) : {Bool.and(a, _) == False{} : Bool}; K.and.f(a)))

def no.fail(a: Bool) -> {U32.is_ne(U32.and(0, Me.Bit(a)), 0) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def lent(+c: Kn.At, +me: U32, +as: U32, h: Kn.Ev(c, G.V(G.Me()), me), g: Kn.Ev(c, G.V(G.Aside()), as)) -> Kn.Ev(c, Ma.Ne(G.Lent(), G.K(0)), Me.Bit(U32.is_ne(U32.or(me, as), 0))):
  Kn.op(c, Sh.Bin.ne{}, G.Lent(), G.K(0), U32.or(me, as), 0, Me.Bit(U32.is_ne(U32.or(me, as), 0)), Kn.op(c, Sh.Bin.or{}, G.V(G.Me()), G.V(G.Aside()), me, as, U32.or(me, as), h, g, {==}), Sc.const(c, 0), {==})

def wrong(+c: Kn.At, +me: U32, +as: U32, +s: U32, +f: Kn.Fine(c), h: Kn.Ev(c, G.V(G.Me()), me), g: Kn.Ev(c, G.V(G.Aside()), as), +h0: Kn.Reads(c, 0, 0, s), +e: {U32.is_eq(s, 6) == False{} : Bool}) -> Kn.Does(G.Wrong(), c, c):
  +a = U32.is_ne(U32.or(me, as), 0)
  +b = U32.is_eq(s, 6)
  +x = U32.and(Me.Bit(a), Me.Bit(b))
  Kn.ask(False{}, Ma.And(Ma.Ne(G.Lent(), G.K(0)), Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6))), Ma.Put(0, G.K(0), G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End())), Ma.End(), c, x, c, f,
    Kn.op(c, Sh.Bin.and{}, Ma.Ne(G.Lent(), G.K(0)), Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)), Me.Bit(a), Me.Bit(b), x, lent(c, me, as, h, g), Kn.op(c, Sh.Bin.eq{}, Sh.Exp.at{0, G.K(0)}, G.K(6), s, 6, Me.Bit(b), Kn.at(c, 0, G.K(0), 0, s, Sc.const(c, 0), h0), Sc.const(c, 6), {==}), {==}),
    no.wrong(a, b, e), Kn.end(c))

def Drop.code() -> Sh.Code:
  G.Seq(G.Drops(G.K(0)), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Say(G.K(3), Ma.End()))))))

def fail(+c: Kn.At, +me: U32, +as: U32, +f: Kn.Fine(c), h: Kn.Ev(c, G.V(G.Me()), me), g: Kn.Ev(c, G.V(G.Aside()), as), z: Kn.Ev(c, G.V(G.Fail()), 0)) -> Kn.Does(L.Fail.code(), c, c):
  +a = U32.is_ne(U32.or(me, as), 0)
  +x = U32.and(0, Me.Bit(a))
  Kn.ask(False{}, Ma.And(G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0))), Drop.code(), Ma.End(), c, x, c, f, Kn.op(c, Sh.Bin.and{}, G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0)), 0, Me.Bit(a), x, z, lent(c, me, as, h, g), {==}), no.fail(a), Kn.end(c))

# The machine
# -----------

def Low(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32) -> St.Stores():
  [St.Store{0, 10, acc}, St.Store{0, 9, sp}, St.Store{0, 8, alt}, St.Store{0, 7, fp}, St.Store{0, 6, pc}]

def Low.in(+bs: Mm.Buffers) -> Data:
  K.P2(W.In(bs, 0, 6), K.P2(W.In(bs, 0, 7), K.P2(W.In(bs, 0, 8), K.P2(W.In(bs, 0, 9), W.In(bs, 0, 10)))))

def low(+n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), i: Low.in(bs), +h1: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(Ma.Pc()), pc), +h2: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(Ma.Fp()), fp),
  +h3: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(Ma.Alt()), alt), +h4: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(Ma.Sp()), sp), +h5: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(Ma.Acc()), acc)) -> Kn.Does(Ma.Machine.save(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Low(pc, fp, alt, sp, acc), cs), bs}):
  (+i6, (+i7, (+i8, (+i9, +i10)))) = i
  +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  +z = {Kn.At{n, us, vs, Kn.Over(Low(pc, fp, alt, sp, acc), cs), bs} : Kn.At}
  +c1 = Kn.Written(c, 0, 6, pc)
  +c2 = Kn.Written(c1, 0, 7, fp)
  +c3 = Kn.Written(c2, 0, 8, alt)
  +c4 = Kn.Written(c3, 0, 9, sp)
  +f1 = Kn.fine.put(c, 0, 6, pc, f, i6)
  +f2 = Kn.fine.put(c1, 0, 7, fp, f1, i7)
  +f3 = Kn.fine.put(c2, 0, 8, alt, f2, i8)
  +f4 = Kn.fine.put(c3, 0, 9, sp, f3, i9)
  +d4 = Ma.Put(0, Ma.K(10), Ma.V(Ma.Acc()), Ma.End())
  +d3 = Ma.Put(0, Ma.K(9), Ma.V(Ma.Sp()), d4)
  +d2 = Ma.Put(0, Ma.K(8), Ma.V(Ma.Alt()), d3)
  +d1 = Ma.Put(0, Ma.K(7), Ma.V(Ma.Fp()), d2)
  Kn.put(c, 0, Ma.K(6), Ma.V(Ma.Pc()), d1, 6, pc, z, f, Sc.const(c, 6), h1, i6, Kn.put(c1, 0, Ma.K(7), Ma.V(Ma.Fp()), d2, 7, fp, z, f1, Sc.const(c1, 7), h2, i7, Kn.put(c2, 0, Ma.K(8), Ma.V(Ma.Alt()), d3, 8, alt, z, f2, Sc.const(c2, 8), h3, i8,
    Kn.put(c3, 0, Ma.K(9), Ma.V(Ma.Sp()), d4, 9, sp, z, f3, Sc.const(c3, 9), h4, i9, Kn.put(c4, 0, Ma.K(10), Ma.V(Ma.Acc()), Ma.End(), 10, acc, z, f4, Sc.const(c4, 10), h5, i10, Kn.end(z))))))

# Skip
# ----

def Fc.vars(k: Bool, +fc: U32, us: Le.Sets()) -> Le.Sets():
  match k:
    case True{}:
      Con{Le.Known{G.Fc(), U32.add(fc, 1)}, us}
    case False{}:
      us

def Fc.now(k: Bool, +fc: U32) -> U32:
  match k:
    case True{}:
      U32.add(fc, 1)
    case False{}:
      fc

# whether there is an entry that may be offered, and then whether it has no record. r: the word of its record
def Skips(t: Bool, k: Bool, +c: Kn.At, +rel: U32, +fc: U32, +r: U32) -> Data:
  match t:
    case True{}:
      K.P2(Kn.Reads(c, 0, U32.add(rel, U32.add(64, O.Left(fc, 1n))), r), {U32.is_eq(r, 0) == k : Bool})
    case False{}:
      {k == False{} : Bool}

def Next.code() -> Sh.Code:
  Ma.Let(G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Ma.End())

def next(k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +fc: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Fc()), fc)) ->
  Kn.Does(Bool.pick(Sh.Code, k, Next.code(), Ma.End()), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Fc.vars(k, fc, us), vs, cs, bs}):
  match k:
    case True{}:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      +z = Kn.Setted(c, G.Fc(), U32.add(fc, 1))
      Kn.set(c, G.Fc(), Ma.Add(G.V(G.Fc()), G.K(1)), Ma.End(), U32.add(fc, 1), z, f, Kn.op(c, Sh.Bin.add{}, G.V(G.Fc()), G.K(1), fc, 1, U32.add(fc, 1), h, Sc.const(c, 1), {==}), Kn.end(z))
    case False{}:
      Kn.end(Kn.At{n, us, vs, cs, bs})

def seen(t: Bool, +k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +fc: U32, +r: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +hr: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel), +h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Fc()), fc), sk: Skips(t, k, Kn.At{n, us, vs, cs, bs}, rel, fc, r)) ->
  Kn.Does(Bool.pick(Sh.Code, t, G.When(Ma.Eq(G.Entry.rec(G.V(G.Fc())), G.K(0)), Next.code()), Ma.End()), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Fc.vars(k, fc, us), vs, cs, bs}):
  match t sk:
    case True{} Tuple{+hw, +e}:
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      +j = U32.add(64, O.Left(fc, 1n))
      Kn.ask(k, Ma.Eq(G.Entry.rec(G.V(G.Fc())), G.K(0)), Next.code(), Ma.End(), c, Me.Bit(U32.is_eq(r, 0)), Kn.At{n, Fc.vars(k, fc, us), vs, cs, bs}, f,
        Kn.op(c, Sh.Bin.eq{}, G.Entry.rec(G.V(G.Fc())), G.K(0), r, 0, Me.Bit(U32.is_eq(r, 0)), Kn.at(c, 0, Ma.Add(G.V(G.Rel()), Ma.Add(G.K(64), Ma.Shl(G.V(G.Fc()), 1))), U32.add(rel, j), r,
          Kn.op(c, Sh.Bin.add{}, G.V(G.Rel()), Ma.Add(G.K(64), Ma.Shl(G.V(G.Fc()), 1)), rel, j, U32.add(rel, j), hr, Kn.op(c, Sh.Bin.add{}, G.K(64), Ma.Shl(G.V(G.Fc()), 1), 64, O.Left(fc, 1n), j, Sc.const(c, 64),
            Kn.op(c, Sh.Bin.shl{}, G.V(G.Fc()), G.K(1), fc, 1, O.Left(fc, 1n), h, Sc.const(c, 1), {==}), {==}), {==}), hw), Sc.const(c, 0), {==}), Sc.bit.is(U32.is_eq(r, 0), k, e), next(k, n, us, vs, cs, bs, fc, f, h))
    case False{} +e:
      %Equal.sym(Bool, k, False{}, e) : Kn.Does(Ma.End(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Fc.vars(_, fc, us), vs, cs, bs})
      Kn.end(Kn.At{n, us, vs, cs, bs})

def skip(+t: Bool, +k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +fc: U32, +ripe: U32, +r: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +hr: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel), +h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Fc()), fc), +hp: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ripe()), ripe),
  +et: {Bool.and(U32.is_lt(fc, ripe), U32.is_lt(fc, 8)) == t : Bool}, sk: Skips(t, k, Kn.At{n, us, vs, cs, bs}, rel, fc, r)) -> Kn.Does(G.Skip(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Fc.vars(k, fc, us), vs, cs, bs}):
  +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  +a = U32.is_lt(fc, ripe)
  +b = U32.is_lt(fc, 8)
  +x = U32.and(Me.Bit(a), Me.Bit(b))
  Kn.ask(t, Ma.And(Ma.Lt(G.V(G.Fc()), G.V(G.Ripe())), Ma.Lt(G.V(G.Fc()), G.K(8))), G.When(Ma.Eq(G.Entry.rec(G.V(G.Fc())), G.K(0)), Next.code()), Ma.End(), c, x, Kn.At{n, Fc.vars(k, fc, us), vs, cs, bs}, f,
    Kn.op(c, Sh.Bin.and{}, Ma.Lt(G.V(G.Fc()), G.V(G.Ripe())), Ma.Lt(G.V(G.Fc()), G.K(8)), Me.Bit(a), Me.Bit(b), x, Kn.op(c, Sh.Bin.lt{}, G.V(G.Fc()), G.V(G.Ripe()), fc, ripe, Me.Bit(a), h, hp, {==}), Kn.op(c, Sh.Bin.lt{}, G.V(G.Fc()), G.K(8), fc, 8, Me.Bit(b), h, Sc.const(c, 8), {==}), {==}),
    Equal.trans(Bool, U32.is_ne(x, 0), Bool.and(a, b), t, Kn.both(a, b), et), seen(t, k, n, us, vs, cs, bs, rel, fc, r, f, hr, h, sk))

def low.there(+bs: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, i: Low.in(bs)) -> St.There(Low(pc, fp, alt, sp, acc), bs):
  (a, (b, (c, (d, e)))) = i
  (e, (d, (c, (b, (a, Unit{})))))

# the word of the record is no register
def skips.low(t: Bool, +k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +rel: U32, +fc: U32, +r: U32, +fa: {U32.is_le(64, U32.add(rel, U32.add(64, O.Left(fc, 1n)))) == True{} : Bool}, h: Skips(t, k, Kn.At{n, us, vs, cs, bs}, rel, fc, r)) ->
  Skips(t, k, Kn.At{n, us, vs, Kn.Over(Low(pc, fp, alt, sp, acc), cs), bs}, rel, fc, r):
  match t h:
    case True{} Tuple{a, b}:
      +j = U32.add(rel, U32.add(64, O.Left(fc, 1n)))
      (Equal.trans(Maybe<&2, U32>, St.Get(Kn.Over(Low(pc, fp, alt, sp, acc), cs), bs, 0, j), St.Get(cs, bs, 0, j), Some{r}, Kn.far(Low(pc, fp, alt, sp, acc), cs, bs, 0, j, fa, {==}), a), b)
    case False{} e:
      e

# The links
# ---------

def Up(+rel: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32) -> St.Stores():
  [St.Store{0, U32.add(rel, G.At.ready()), ready}, St.Store{0, U32.add(rel, 44), fc}, St.Store{0, U32.add(rel, 22), spec}, St.Store{0, U32.add(rel, 21), join}, St.Store{0, U32.add(rel, 20), ent}, St.Store{0, U32.add(rel, 45), ripe}]

def Up.in(+bs: Mm.Buffers, +rel: U32) -> Data:
  K.P2(W.In(bs, 0, U32.add(rel, 45)), K.P2(W.In(bs, 0, U32.add(rel, 20)), K.P2(W.In(bs, 0, U32.add(rel, 21)), K.P2(W.In(bs, 0, U32.add(rel, 22)), K.P2(W.In(bs, 0, U32.add(rel, 44)), W.In(bs, 0, U32.add(rel, G.At.ready())))))))

def hold(+c: Kn.At, +rel: U32, +i: U32, +e: Sh.Exp, +d: Sh.Code, +x: U32, +z: Kn.At, +f: Kn.Fine(c), er: Kn.Ev(c, G.V(G.Rel()), rel), he: Kn.Ev(c, e, x), hi: Kn.In(c, 0, U32.add(rel, i)), next: Kn.Does(d, Kn.Written(c, 0, U32.add(rel, i), x), z)) -> Kn.Does(G.Hold(G.K(i), e, d), c, z):
  Kn.put(c, 0, Ma.Add(G.V(G.Rel()), G.K(i)), e, d, U32.add(rel, i), x, z, f, Kn.op(c, Sh.Bin.add{}, G.V(G.Rel()), G.K(i), rel, i, U32.add(rel, i), er, Sc.const(c, i), {==}), he, hi, next)

def up(+n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +rel: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), i: Up.in(bs, rel), +hr: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Rel()), rel),
  +h1: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ripe()), ripe), +h2: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ent()), ent), +h3: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Join()), join), +h4: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Spec()), spec), +h5: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Fc()), fc),
  +h6: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Ready()), ready)) -> Kn.Does(L.Kept.code(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, us, vs, Kn.Over(Up(rel, ripe, ent, join, spec, fc, ready), cs), bs}):
  (+i1, (+i2, (+i3, (+i4, (+i5, +i6))))) = i
  +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
  +z = {Kn.At{n, us, vs, Kn.Over(Up(rel, ripe, ent, join, spec, fc, ready), cs), bs} : Kn.At}
  +c1 = Kn.Written(c, 0, U32.add(rel, 45), ripe)
  +c2 = Kn.Written(c1, 0, U32.add(rel, 20), ent)
  +c3 = Kn.Written(c2, 0, U32.add(rel, 21), join)
  +c4 = Kn.Written(c3, 0, U32.add(rel, 22), spec)
  +c5 = Kn.Written(c4, 0, U32.add(rel, 44), fc)
  +f1 = Kn.fine.put(c, 0, U32.add(rel, 45), ripe, f, i1)
  +f2 = Kn.fine.put(c1, 0, U32.add(rel, 20), ent, f1, i2)
  +f3 = Kn.fine.put(c2, 0, U32.add(rel, 21), join, f2, i3)
  +f4 = Kn.fine.put(c3, 0, U32.add(rel, 22), spec, f3, i4)
  +f5 = Kn.fine.put(c4, 0, U32.add(rel, 44), fc, f4, i5)
  +d5 = G.Hold(G.K(G.At.ready()), G.V(G.Ready()), Ma.End())
  +d4 = G.Hold(G.K(44), G.V(G.Fc()), d5)
  +d3 = G.Hold(G.K(22), G.V(G.Spec()), d4)
  +d2 = G.Hold(G.K(21), G.V(G.Join()), d3)
  +d1 = G.Hold(G.K(20), G.V(G.Ent()), d2)
  hold(c, rel, 45, G.V(G.Ripe()), d1, ripe, z, f, hr, h1, i1, hold(c1, rel, 20, G.V(G.Ent()), d2, ent, z, f1, hr, h2, i2, hold(c2, rel, 21, G.V(G.Join()), d3, join, z, f2, hr, h3, i3,
    hold(c3, rel, 22, G.V(G.Spec()), d4, spec, z, f3, hr, h4, i4, hold(c4, rel, 44, G.V(G.Fc()), d5, fc, z, f4, hr, h5, i5, hold(c5, rel, G.At.ready(), G.V(G.Ready()), Ma.End(), ready, z, f5, hr, h6, i6, Kn.end(z)))))))

# All of it
# ---------

# a variable but Fc
def var(k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +ds: St.Stores(), +bs: Mm.Buffers, +fc: U32, +i: U32, +x: U32, +ne: {U32.is_eq(G.Fc(), i) == False{} : Bool}, h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(i), x)) -> Kn.Ev(Kn.At{n, Fc.vars(k, fc, us), vs, ds, bs}, G.V(i), x):
  match k:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(G.Fc(), i), False{}, ne) : {Bool.pick(Maybe<&2, U32>, _, Some{U32.add(fc, 1)}, Ro.Ev(G.V(i), n, us, vs, ds, bs)) == Some{x} : Maybe<&2, U32>}
      h
    case False{}:
      h

def var.fc(k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +ds: St.Stores(), +bs: Mm.Buffers, +fc: U32, h: Kn.Ev(Kn.At{n, us, vs, cs, bs}, G.V(G.Fc()), fc)) -> Kn.Ev(Kn.At{n, Fc.vars(k, fc, us), vs, ds, bs}, G.V(G.Fc()), Fc.now(k, fc)):
  match k:
    case True{}:
      {==}
    case False{}:
      h

def vars.ok(k: Bool, +fc: U32, +us: Le.Sets(), h: Le.Yes(Le.Sets.ok(us))) -> Le.Yes(Le.Sets.ok(Fc.vars(k, fc, us))):
  match k:
    case True{}:
      h
    case False{}:
      h

# what the save writes
def Saved(h: Has, +k: Bool, +cs: St.Stores()) -> St.Stores():
  match h:
    case Has{+pc, +fp, +alt, +sp, +acc, _, _, +rel, +ripe, +ent, +join, +spec, +fc, +ready}:
      Kn.Over(Up(rel, ripe, ent, join, spec, Fc.now(k, fc), ready), Kn.Over(Low(pc, fp, alt, sp, acc), cs))

def Has.fc(h: Has) -> U32:
  match h:
    case Has{_, _, _, _, _, _, _, _, _, _, _, _, fc, _}:
      fc

def Has.rel(h: Has) -> U32:
  match h:
    case Has{_, _, _, _, _, _, _, rel, _, _, _, _, _, _}:
      rel

def Has.ripe(h: Has) -> U32:
  match h:
    case Has{_, _, _, _, _, _, _, _, ripe, _, _, _, _, _}:
      ripe

# LAW. s: the word 0 of the lane, no 6; t, k: the answers of Skip
def save(h: Has, +t: Bool, +k: Bool, +n: U32, +us: Le.Sets(), +vs: List<&2, U32>, +cs: St.Stores(), +bs: Mm.Buffers, +s: U32, +r: U32, +f: Kn.Fine(Kn.At{n, us, vs, cs, bs}), +lo: Low.in(bs), +hi: Up.in(bs, Has.rel(h)), +fa: {U32.is_le(64, U32.add(Has.rel(h), U32.add(64, O.Left(Has.fc(h), 1n)))) == True{} : Bool},
  +h0: Kn.Reads(Kn.At{n, us, vs, cs, bs}, 0, 0, s), +e0: {U32.is_eq(s, 6) == False{} : Bool}, +et: {Bool.and(U32.is_lt(Has.fc(h), Has.ripe(h)), U32.is_lt(Has.fc(h), 8)) == t : Bool}, +sk: Skips(t, k, Kn.At{n, us, vs, cs, bs}, Has.rel(h), Has.fc(h), r), kn: Knows(Kn.At{n, us, vs, cs, bs}, h)) ->
  Kn.Does(L.Save.code(), Kn.At{n, us, vs, cs, bs}, Kn.At{n, Fc.vars(k, Has.fc(h), us), vs, Saved(h, k, cs), bs}):
  match h f kn:
    case Has{+pc, +fp, +alt, +sp, +acc, +me, +as, +rel, +ripe, +ent, +join, +spec, +fc, +ready} Tuple{+rm, Tuple{+ok, +th}} Tuple{Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, +h5}}}}, Tuple{Tuple{+hm, Tuple{+ha, Tuple{+hf, +hr}}}, Tuple{Tuple{+hp, Tuple{+he, +hj}}, Tuple{+hs, Tuple{+hc, +hy}}}}}:
      +f = {(rm, (ok, th)) : Kn.Fine(Kn.At{n, us, vs, cs, bs})}
      +c = {Kn.At{n, us, vs, cs, bs} : Kn.At}
      +cs1 = Kn.Over(Low(pc, fp, alt, sp, acc), cs)
      +us1 = Fc.vars(k, fc, us)
      +z = {Kn.At{n, us1, vs, Kn.Over(Up(rel, ripe, ent, join, spec, Fc.now(k, fc), ready), cs1), bs} : Kn.At}
      +th1 = Sc.there.over(Low(pc, fp, alt, sp, acc), cs, bs, low.there(bs, pc, fp, alt, sp, acc, lo), th)
      +d3 = G.Seq(G.Skip(), L.Kept.code())
      +d2 = G.Seq(Ma.Machine.save(), d3)
      Kn.seq(G.Wrong(), G.Seq(L.Fail.code(), d2), n, vs, bs, us, cs, us, cs, z, wrong(c, me, as, s, f, hm, ha, h0, e0), Kn.seq(L.Fail.code(), d2, n, vs, bs, us, cs, us, cs, z, fail(c, me, as, f, hm, ha, hf),
        Kn.seq(Ma.Machine.save(), d3, n, vs, bs, us, cs, us, cs1, z, low(n, us, vs, cs, bs, pc, fp, alt, sp, acc, f, lo, h1, h2, h3, h4, h5), Kn.seq(G.Skip(), L.Kept.code(), n, vs, bs, us, cs1, us1, cs1, z,
          skip(t, k, n, us, vs, cs1, bs, rel, fc, ripe, r, (rm, (ok, th1)), hr, hc, hp, et, skips.low(t, k, n, us, vs, cs, bs, pc, fp, alt, sp, acc, rel, fc, r, fa, sk)),
          up(n, us1, vs, cs1, bs, rel, ripe, ent, join, spec, Fc.now(k, fc), ready, (rm, (vars.ok(k, fc, us, ok), th1)), hi, var(k, n, us, vs, cs, cs1, bs, fc, G.Rel(), rel, {==}, hr), var(k, n, us, vs, cs, cs1, bs, fc, G.Ripe(), ripe, {==}, hp), var(k, n, us, vs, cs, cs1, bs, fc, G.Ent(), ent, {==}, he),
            var(k, n, us, vs, cs, cs1, bs, fc, G.Join(), join, {==}, hj), var(k, n, us, vs, cs, cs1, bs, fc, G.Spec(), spec, {==}, hs), var.fc(k, n, us, vs, cs, cs1, bs, fc, hc), var(k, n, us, vs, cs, cs1, bs, fc, G.Ready(), ready, {==}, hy))))))
