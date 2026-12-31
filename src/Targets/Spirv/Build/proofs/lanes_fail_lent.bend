# A lane that has nothing lent never fails
# =========================================
#
# The same walk through the text as in ./lanes_fail_writes.bend, for a lane whose number is 0 and that has not parked its place: the last entry of such a lane is not its own work (phase), and then the turn ends with Fail 0 on each way. So where Fail is not 0, the lane works for an offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ./lanes_state.bend as S
import ./lanes_rest_half.bend as H
import ../../Machine/proofs/floats/common.bend as Cf
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_fail_writes.bend as Fw

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def End() -> Data:
  Maybe<&2, Me.St>

def Ops() -> Data:
  List<&2, Ma.Op>

def Zeros(xs: Fw.Sts()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Fw.St{_, _, +fs}, rest}:
      Fw.Zero(Fw.Look(fs, G.Fail())) && Zeros(rest)

def Whole(+o: Ma.Op, +xs: Fw.Sts()) -> Bool:
  Zeros(Fw.Flow(Fw.Tail(), Fw.Merge(Fw.Flow(Fw.Op(o), xs))))

def Each(os: Ops(), +xs: Fw.Sts()) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{+o, rest}:
      Whole(o, xs) && Each(rest, xs)

def Fine(+s: Me.St) -> Data:
  S.Vars.has(C.St.vs(s), G.Fail(), 0)

def zero(xs: Fw.Sts(), +a: Fw.Amb, +s: Me.St, g: Yes(Zeros(xs)), h: Fw.Now(a, xs, C.St.vs(s), C.St.bs(s))) -> Fine(s):
  match xs g h:
    case Nil{} _ e:
      Empty.absurd(Fine(s), e)
    case Con{Fw.St{+cl, +gs, +fs}, +rest} +g Inl{Tuple{f, _}}:
      Fw.look.at(fs, G.Fail(), 0, C.St.vs(s), Fw.zero.may(Fw.Look(fs, G.Fail()), K.and.l(Fw.Zero(Fw.Look(fs, G.Fail())), Zeros(rest), g)), f)
    case Con{Fw.St{+cl, _, +fs}, +rest} +g Inr{r}:
      zero(rest, a, s, K.and.r(Fw.Zero(Fw.Look(fs, G.Fail())), Zeros(rest), g), r)

def whole(+o: Ma.Op, +xs: Fw.Sts(), +a: Fw.Amb, +n: U32, +k: U32, +i: U32, +us: Fw.Xs(), +u: Mm.Buffers, +m: Me.St, +s: Me.St, +ar: Fw.Amb.right(a), +h: Fw.Now(a, xs, us, u), g: Yes(Whole(o, xs)), r: {Me.Code.run(Fw.Op(o), n, k, i, us, u) == Some{m} : End()}, t: {Me.Code.run(Fw.Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(s):
  +ys = Fw.Merge(Fw.Flow(Fw.Op(o), xs))
  zero(Fw.Flow(Fw.Tail(), ys), a, s, g, Fw.sound(Fw.Tail(), ys, a, n, 0, 0, C.St.vs(m), C.St.bs(m), s, ar, Fw.merge(Fw.Flow(Fw.Op(o), xs), a, C.St.vs(m), C.St.bs(m), Fw.sound(Fw.Op(o), xs, a, n, k, i, us, u, m, ar, h, r)), t))

def each(os: Ops(), +xs: Fw.Sts(), +a: Fw.Amb, +n: U32, +k: U32, +i: U32, +us: Fw.Xs(), +u: Mm.Buffers, +m: Me.St, +s: Me.St, +ar: Fw.Amb.right(a), +h: Fw.Now(a, xs, us, u), +g: Yes(Each(os, xs)), +g0: Yes(Zeros(Fw.Flow(Fw.Tail(), xs))), r: {Me.Code.run(Fw.Cases(os), n, k, i, us, u) == Some{m} : End()}, +t: {Me.Code.run(Fw.Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(s):
  match os r:
    case Nil{} r:
      zero(Fw.Flow(Fw.Tail(), xs), a, s, g0, Fw.sound(Fw.Tail(), xs, a, n, 0, 0, us, u, s, ar, h, (%Equal.sym(Me.St, Me.St{us, u}, m, K.some.inj(Me.St, Me.St{us, u}, m, r)) : {Me.Code.run(Fw.Tail(), n, 0, 0, C.St.vs(_), C.St.bs(_)) == Some{s} : End()}; t)))
    case Con{+o, +rest} r:
      Fw.one.if(U32.is_eq(i, k), Me.Code.run(Fw.Op(o), n, k, i, us, u), Me.Code.run(Fw.Cases(rest), n, k, U32.inc(i), us, u), m, Fine(s), r,
        f => whole(o, xs, a, n, k, i, us, u, m, s, ar, h, K.and.l(Whole(o, xs), Each(rest, xs), g), f, t), f => each(rest, xs, a, n, k, U32.inc(i), us, u, m, s, ar, h, K.and.r(Whole(o, xs), Each(rest, xs), g), g0, f, t))

def joined(n: Nat, os: Ops(), +xs: Fw.Sts(), a: Yes(Each(Fw.Take(n, os), xs)), b: Yes(Each(Fw.Drop(n, os), xs))) -> Yes(Each(os, xs)):
  match n os a b:
    case 0n _ _ b:
      b
    case 1n++_ Nil{} _ _:
      {==}
    case 1n++p Con{+o, +rest} +a b:
      K.and.i(Whole(o, xs), Each(rest, xs), K.and.l(Whole(o, xs), Each(Fw.Take(p, rest), xs), a), joined(p, rest, xs, K.and.r(Whole(o, xs), Each(Fw.Take(p, rest), xs), a), b))

def jumps.c0() -> Yes(Each(Fw.Take(63n, Fw.Drop(0n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def jumps.c1() -> Yes(Each(Fw.Take(1n, Fw.Drop(63n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def jumps.c2() -> Yes(Each(Fw.Take(1n, Fw.Drop(64n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def jumps.c3() -> Yes(Each(Fw.Take(1n, Fw.Drop(65n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def jumps.c4() -> Yes(Each(Fw.Take(1n, Fw.Drop(66n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def jumps.c5() -> Yes(Each(Fw.Take(4n, Fw.Drop(67n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def each.jumps() -> Yes(Each(Ma.Ops.all(), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}))):
  joined(63n, Fw.Drop(0n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}), jumps.c0(), joined(1n, Fw.Drop(63n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}), jumps.c1(), joined(1n, Fw.Drop(64n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}), jumps.c2(), joined(1n, Fw.Drop(65n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}), jumps.c3(), joined(1n, Fw.Drop(66n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}), jumps.c4(), joined(4n, Fw.Drop(67n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0}), jumps.c5(), {==}))))))

def none.jumps() -> Yes(Zeros(Fw.Flow(Fw.Tail(), Fw.Start([Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}], None{}, Some{0})))):
  {==}

def phase.c0() -> Yes(Each(Fw.Take(63n, Fw.Drop(0n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def phase.c1() -> Yes(Each(Fw.Take(1n, Fw.Drop(63n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def phase.c2() -> Yes(Each(Fw.Take(1n, Fw.Drop(64n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def phase.c3() -> Yes(Each(Fw.Take(1n, Fw.Drop(65n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def phase.c4() -> Yes(Each(Fw.Take(1n, Fw.Drop(66n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def phase.c5() -> Yes(Each(Fw.Take(4n, Fw.Drop(67n, Ma.Ops.all())), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}))):
  {==}

def each.phase() -> Yes(Each(Ma.Ops.all(), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}))):
  joined(63n, Fw.Drop(0n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}), phase.c0(), joined(1n, Fw.Drop(63n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}), phase.c1(), joined(1n, Fw.Drop(64n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}), phase.c2(), joined(1n, Fw.Drop(65n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}), phase.c3(), joined(1n, Fw.Drop(66n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}), phase.c4(), joined(4n, Fw.Drop(67n, Ma.Ops.all()), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0}), phase.c5(), {==}))))))

def none.phase() -> Yes(Zeros(Fw.Flow(Fw.Tail(), Fw.Start([Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}], None{}, Some{0})))):
  {==}

def none.big() -> Yes(Zeros(Fw.Flow(Fw.Tail(), Fw.Start(Nil{}, None{}, Some{0})))):
  {==}

# A lane with nothing lent, and with a last entry that is not its own work
def Free(+xs: Fw.Xs()) -> Data:
  Gc.And(Fw.Grd.now(Fw.Grd.phase{}, xs), Gc.And(S.Vars.has(xs, G.Me(), 0), S.Vars.has(xs, G.Aside(), 0)))

def floats(+xs: Fw.Xs(), +v: Mm.Buffers, +b0: U32, +rl: U32, +n: U32, +z: U32, +m: Me.St, +s: Me.St, +hr: Gc.And(S.Vars.has(xs, G.Rel(), rl), S.Vars.has(xs, G.Base(), b0)), +b: Fw.Between(xs), k: Free(xs), +g: No(U32.is_lt(z, 71)), r: {Me.Code.run(Fw.Cases(Ma.Ops.all()), n, z, 0, xs, v) == Some{m} : End()}, t: {Me.Code.run(Fw.Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(s):
  match b k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+tj, _}}}}}} Tuple{_, ma}:
      zero(Fw.Flow(Fw.Tail(), Fw.Start(Nil{}, None{}, Some{0})), Fw.Amb{xs, v, b0, rl}, s, none.big(), Fw.sound(Fw.Tail(), Fw.Start(Nil{}, None{}, Some{0}), Fw.Amb{xs, v, b0, rl}, n, 0, 0, xs, v, s, hr, Fw.starts(Nil{}, None{}, Some{0}, xs, v, b0, rl, b, Unit{}, tj, ma),
        (%Equal.sym(Me.St, Me.St{xs, v}, m, Fw.past(Ma.Ops.all(), n, z, 0, xs, v, m, Fw.below(), g, r)) : {Me.Code.run(Fw.Tail(), n, 0, 0, C.St.vs(_), C.St.bs(_)) == Some{s} : End()}; t)))

def ops(+xs: Fw.Xs(), +v: Mm.Buffers, +b0: U32, +rl: U32, +n: U32, +z: U32, +m: Me.St, +s: Me.St, +hr: Gc.And(S.Vars.has(xs, G.Rel(), rl), S.Vars.has(xs, G.Base(), b0)), +b: Fw.Between(xs), +sm: Fw.Grd.now(Fw.Grd.small{}, xs), f: Gc.Alt(Fw.Grd.now(Fw.Grd.jumps{}, xs), Fw.Grd.now(Fw.Grd.first{}, xs)), k: Free(xs), +r: {Me.Code.run(Fw.Cases(Ma.Ops.all()), n, z, 0, xs, v) == Some{m} : End()}, +t: {Me.Code.run(Fw.Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(s):
  match b f k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+tj, _}}}}}} Inl{g} Tuple{p, ma}:
      +gs = {[Fw.Grd.small{}, Fw.Grd.jumps{}, Fw.Grd.phase{}] : Fw.Grds()}
      each(Ma.Ops.all(), Fw.Start(gs, None{}, Some{0}), Fw.Amb{xs, v, b0, rl}, n, z, 0, xs, v, m, s, hr, Fw.starts(gs, None{}, Some{0}, xs, v, b0, rl, b, (sm, (g, (p, Unit{}))), tj, ma), each.jumps(), none.jumps(), r, t)
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+tj, _}}}}}} Inr{g} Tuple{p, ma}:
      +gs = {[Fw.Grd.small{}, Fw.Grd.first{}, Fw.Grd.phase{}] : Fw.Grds()}
      each(Ma.Ops.all(), Fw.Start(gs, None{}, Some{0}), Fw.Amb{xs, v, b0, rl}, n, z, 0, xs, v, m, s, hr, Fw.starts(gs, None{}, Some{0}, xs, v, b0, rl, b, (sm, (g, (p, Unit{}))), tj, ma), each.phase(), none.phase(), r, t)

def by.number(q: Bool, +xs: Fw.Xs(), +v: Mm.Buffers, +b0: U32, +rl: U32, +n: U32, +c: U32, +m: Me.St, +s: Me.St, +e: {U32.is_lt(U32.and(c, 127), 71) == q : Bool}, +hc: S.Vars.has(xs, Ma.Code(), c), +hr: Gc.And(S.Vars.has(xs, G.Rel(), rl), S.Vars.has(xs, G.Base(), b0)), +b: Fw.Between(xs), f: Gc.Alt(Fw.Grd.now(Fw.Grd.jumps{}, xs), Fw.Grd.now(Fw.Grd.first{}, xs)), k: Free(xs), r: {Me.Code.run(Fw.Cases(Ma.Ops.all()), n, U32.and(c, 127), 0, xs, v) == Some{m} : End()}, t: {Me.Code.run(Fw.Tail(), n, 0, 0, C.St.vs(m), C.St.bs(m)) == Some{s} : End()}) -> Fine(s):
  match q:
    case True{}:
      ops(xs, v, b0, rl, n, U32.and(c, 127), m, s, hr, b, (c, (hc, e)), f, k, r, t)
    case False{}:
      floats(xs, v, b0, rl, n, U32.and(c, 127), m, s, hr, b, k, e, r, t)

def one.of(+xs: Fw.Xs(), k: Fw.Calm(xs)) -> Gc.Alt(Fw.Grd.now(Fw.Grd.jumps{}, xs), Fw.Grd.now(Fw.Grd.first{}, xs)):
  match k:
    case Inl{g}:
      Inl{g}
    case Inr{Tuple{f, _}}:
      Inr{f}

# LEMMA. xs, v: behind the head of the turn; s: at the end of the turn
def none(+xs: Fw.Xs(), +v: Mm.Buffers, +b0: U32, +rl: U32, +n: U32, +c: U32, +s: Me.St, +hc: S.Vars.has(xs, Ma.Code(), c), +hr: Gc.And(S.Vars.has(xs, G.Rel(), rl), S.Vars.has(xs, G.Base(), b0)), +b: Fw.Between(xs), +k: Fw.Calm(xs), +f: Free(xs), r: {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, xs, v) == Some{s} : End()}) -> Fine(s):
  C.ran(Fine(s), Me.Code.run(Fw.Cases(Ma.Ops.all()), n, U32.and(c, 127), 0, xs, v), ws => ds => Me.Code.run(Fw.Tail(), n, 0, 0, ws, ds), s,
    (%hc : {Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, _, a => Some{U32.and(a, 127)}), z => Me.St.then(Me.Code.run(Fw.Cases(Ma.Ops.all()), n, z, 0, xs, v), ws => ds => Me.Code.run(Fw.Tail(), n, 0, 0, ws, ds))) == Some{s} : End()}; r),
    +ws => +ds => p => q => by.number(U32.is_lt(U32.and(c, 127), 71), xs, v, b0, rl, n, c, Me.St{ws, ds}, s, {==}, hc, hr, b, one.of(xs, k), f, p, q))

def headed.at(+vs: Fw.Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +n: U32, +xs: Fw.Xs(), +u: Mm.Buffers, +s: Me.St, +h1: S.Vars.has(vs, G.Rel(), rl), +h2: S.Vars.has(vs, G.Base(), b), +k: Fw.Calm(xs), +f: Free(xs), r: {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, xs, u) == Some{s} : End()}, +w: Fw.Between(xs), co: Hp.Ex(U32, c => S.Vars.has(xs, Ma.Code(), c)), cl: Fw.Clean(Fw.Amb{vs, v, b, rl}, xs, u)) -> Fine(s):
  match co cl:
    case Tuple{+c, +hc} Tuple{+p, _}:
      none(xs, u, b, rl, n, c, s, hc, (Fw.rel(vs, xs, rl, h1, p), Fw.base(vs, xs, b, h2, p)), w, k, f, r)

# LEMMA. vs, v: before the head, xs, u: behind it, as sound of the head gives them
def headed(+vs: Fw.Xs(), +v: Mm.Buffers, +b: U32, +rl: U32, +n: U32, +xs: Fw.Xs(), +u: Mm.Buffers, +s: Me.St, +hr: Gc.And(S.Vars.has(vs, G.Rel(), rl), S.Vars.has(vs, G.Base(), b)), +k: Fw.Calm(xs), +f: Free(xs), r: {Me.Code.run(G.Group.slice(Gt.Group.sw()), n, 0, 0, xs, u) == Some{s} : End()}, h: Fw.Now(Fw.Amb{vs, v, b, rl}, [Fw.St{True{}, Nil{}, Fw.Ins(Some{0})}], xs, u)) -> Fine(s):
  match hr h:
    case _ Inr{e}:
      Empty.absurd(Fine(s), e)
    case _ Inl{Tuple{_, Tuple{Inl{e}, _}}}:
      K.ft(Fine(s), e)
    case Tuple{+h1, +h2} Inl{Tuple{Tuple{+f1, Tuple{+f2, Tuple{+f3, Tuple{+f4, Tuple{+f5, Tuple{+f6, Tuple{+f7, Tuple{+f8, Tuple{f9, _}}}}}}}}}, Tuple{Inr{+c}, _}}}:
      headed.at(vs, v, b, rl, n, xs, u, s, h1, h2, k, f, r, (f1, (f2, (f3, (f4, (f5, (f6, (f7, f8))))))), Fw.value(Me.At(U32, xs, Ma.Code(), 0), f9), c)
