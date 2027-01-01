# Halt.law, from the next turn of the collection
# ==============================================
#
# In a stop the first lane collects. Next.law says what the next turn of the collection is: a turn of the machine, a turn with a mark, a question, or the return. The kind of the lane says which of them its pass makes (Kinds). LEMMA halt: so Halt.law of ./lanes_inside_step.bend.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_rest.bend as Re
import ./lanes_saves_on.bend as So
import ./lanes_bulk.bend as Bk
import ./lanes_inside_law.bend as I
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_step.bend as St
import ./lanes_stay_kind.bend as Sk
import ./lanes_halt_ahead.bend as Ha
import ./lanes_track.bend as Tr
import ./lanes_inside_stays.bend as Sy
import ./lanes_says.bend as Ys
import ./lanes_halt_step.bend as Hs2
import ./lanes_halt_turn.bend as Ht

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What is told
# ------------

def Args(+q0: L.Deed, +h: L.Here, +y: Me.St, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +j: Nat, +last: Bool, +ps: Re.Spots()) -> Data:
  Gc.And(Gc.And({L.Here.l(h) == 0n : Nat}, Ht.Before(q0, h, y, us, N.Alone(c, ck), N.Far.on{False{}, j, last})), Gc.And(Ah.Cut(C.St.vs(y), Bk.Of.machine(C.St.vs(y)), Bk.Of.lane(C.St.vs(y))), Gc.And(Ha.Links(L.Here.two(h), So.Out(L.Here.two(h), C.St.vs(y), Ah.V(h, y))), Ha.On(St.Prog(I.Tn(h)), St.Fix(I.Tn(h)), c, ck, x, z, u, t, j, last, ps, Bk.Of.machine(C.St.vs(y)), Ah.V(h, y)))))

# The next turn of the collection
# -------------------------------

# a turn of the machine that asks for nothing and is no end
def Runs(+two: Nat, +last: Bool, +z: S.Cpu, +t: Mm.Buffers) -> Type:
  Sigma<&2, &1, Vs(), vs => Sigma<&2, &1, S.Cpu, z1 => Sigma<&2, &1, Vs(), ws => Sigma<&2, &1, Mm.Buffers, u1 => Sy.Ends(0n, t, u1) & Gc.And(Hs2.Made(two, last, z, vs, t, z1, ws, u1), Gc.And(N.Unmarked(vs, t), Gc.And(N.Gathering(ws, u1), {N.Turn.half(ws, u1) == Nil{} : N.Halfs()})))>>>>

# a turn that asks the host
def Asks(+two: Nat, +z: S.Cpu, +t: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), vs => Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u1 => Gc.And(Gc.And(Tr.From(two, vs, z), N.Turned(two, vs, t, ws, u1)), Hp.Ex(U32, n => Gc.And(S.Control.is(u1, 0, n), {U32.is_eq(n, 0) == False{} : Bool}))))))

def Sp.is(z: S.Cpu, +i: U32) -> Data:
  match z:
    case S.Cpu{_, _, _, +sp, _}:
      {sp == i : U32}

# the return of the collection
def Backs(+two: Nat, +z: S.Cpu, +t: Mm.Buffers) -> Data:
  Gc.And(Tr.Backs(True{}, two, z, t), Sp.is(z, 1))

# a turn with a mark
def Bulks(+two: Nat, +z: S.Cpu, +t: Mm.Buffers) -> Type:
  Sigma<&2, &1, Vs(), vs => Sigma<&2, &1, S.Cpu, z1 => Sigma<&2, &1, Vs(), ws => Sigma<&2, &1, Mm.Buffers, u1 => Sy.Ends(0n, t, u1) & Gc.And(Gc.And(Tr.From(two, vs, z), Ys.Step.cells(two, z, t)), Gc.And(Gc.And(N.Bulk(two, vs, t, ws, u1), N.Bulk.stays(vs, t, ws)), Gc.And(S.Vars.cpu(ws, z1), Gc.And(S.Placed(z1), S.Control.is(u1, 0, 0)))))>>>>

def Ahead(+two: Nat, +last: Bool, +z: S.Cpu, +t: Mm.Buffers) -> Type:
  L.OneOf(Runs(two, last, z, t), L.OneOf(Bulks(two, z, t), L.OneOf(Gc.And(Unit, Asks(two, z, t)), Gc.And(Unit, Backs(two, z, t)))))

# PREMISE, for each kind: a collection goes on, and its walks come to an end. From Ways.hops.law and the run of the collector (./lanes_halt_ruled.bend)
def Next.law(+q0: L.Deed) -> Type:
  @+h: L.Here -> @+y: Me.St -> @+us: Me.St -> @+c: Ss.Call -> @+ck: Maybe<&2, Ss.Call> -> @+x: S.Cpu -> @+z: S.Cpu -> @+u: Mm.Buffers -> @+t: Mm.Buffers -> @+j: Nat -> @+last: Bool -> @+ps: Re.Spots() ->
    M.Right(I.Tn(h)) -> N.Means(I.Tn(h), N.Alone(c, ck)) -> Args(q0, h, y, us, c, ck, x, z, u, t, j, last, ps) -> N.Means(I.Tn(h), N.Alone(c, ck)) & (Ah.Stops(L.Here.two(h), x, u) & Ahead(L.Here.two(h), last, z, t))

# What each kind does of it
# -------------------------

def Behind(+h: L.Here, +y: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +u: Mm.Buffers, +ps: Re.Spots(), +j: Nat) -> Type:
  Ah.Stops(L.Here.two(h), x, u) -> Ht.Went(h, St.Fix(I.Tn(h)), c, ck, x, u, ps, j, y)

type Way is Data:
  Way.runs{}
  Way.bulks{}
  Way.asks{}
  Way.backs{}

def Way.at(w: Way, +two: Nat, +last: Bool, +z: S.Cpu, +t: Mm.Buffers) -> Type:
  match w:
    case Way.runs{}:
      Runs(two, last, z, t)
    case Way.bulks{}:
      Bulks(two, z, t)
    case Way.asks{}:
      Gc.And(Unit, Asks(two, z, t))
    case Way.backs{}:
      Gc.And(Unit, Backs(two, z, t))

# PREMISE, for each kind and each way. runs: the pass makes the turn; for the kind bulk there is no such turn. bulks: the pass makes the turn with a mark; for the other kinds there is no such turn. asks: none of the kinds asks the host. backs: the return of a collection has the kind collected
def Kind.law(+q0: L.Deed, +w: Way) -> Type:
  @+h: L.Here -> @+y: Me.St -> @+us: Me.St -> @+c: Ss.Call -> @+ck: Maybe<&2, Ss.Call> -> @+x: S.Cpu -> @+z: S.Cpu -> @+u: Mm.Buffers -> @+t: Mm.Buffers -> @+j: Nat -> @+last: Bool -> @+ps: Re.Spots() ->
    Args(q0, h, y, us, c, ck, x, z, u, t, j, last, ps) -> Way.at(w, L.Here.two(h), last, z, t) -> Behind(h, y, c, ck, x, u, ps, j)

def Kinds(+q0: L.Deed) -> Type:
  Kind.law(q0, Way.runs{}) & (Kind.law(q0, Way.bulks{}) & (Kind.law(q0, Way.asks{}) & Kind.law(q0, Way.backs{})))

# The law
# -------

def went(+q0: L.Deed, +h: L.Here, +y: Me.St, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +j: Nat, +last: Bool, +ps: Re.Spots(), ks: Kinds(q0), +a: Args(q0, h, y, us, c, ck, x, z, u, t, j, last, ps), e: Ahead(L.Here.two(h), last, z, t)) -> Behind(h, y, c, ck, x, u, ps, j):
  match ks e:
    case Tuple{f, _} Inl{w}:
      f(h)(y)(us)(c)(ck)(x)(z)(u)(t)(j)(last)(ps)(a)(w)
    case Tuple{_, Tuple{f, _}} Inr{Inl{w}}:
      f(h)(y)(us)(c)(ck)(x)(z)(u)(t)(j)(last)(ps)(a)(w)
    case Tuple{_, Tuple{_, Tuple{f, _}}} Inr{Inr{Inl{w}}}:
      f(h)(y)(us)(c)(ck)(x)(z)(u)(t)(j)(last)(ps)(a)(w)
    case Tuple{_, Tuple{_, Tuple{_, f}}} Inr{Inr{Inr{w}}}:
      f(h)(y)(us)(c)(ck)(x)(z)(u)(t)(j)(last)(ps)(a)(w)

def joined(+q0: L.Deed, +h: L.Here, +y: Me.St, +us: Me.St, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +t: Mm.Buffers, +j: Nat, +last: Bool, +ps: Re.Spots(), ks: Kinds(q0), +a: Args(q0, h, y, us, c, ck, x, z, u, t, j, last, ps), e: N.Means(I.Tn(h), N.Alone(c, ck)) & (Ah.Stops(L.Here.two(h), x, u) & Ahead(L.Here.two(h), last, z, t))) ->
  L.OneOf(N.Means(I.Tn(h), N.Alone(c, ck)) & Ht.Went(h, St.Fix(I.Tn(h)), c, ck, x, u, ps, j, y), Sk.Goes(h, y, us, N.Alone(c, ck), None{})):
  (me, e) = e
  (f, e) = e
  Inl{(me, went(q0, h, y, us, c, ck, x, z, u, t, j, last, ps, ks, a, e)(f))}

# LEMMA
def turn(+q0: L.Deed, next: Next.law(q0), ks: Kinds(q0)) -> Ht.Turn.law(q0):
  +h => +y => +us => +c => +ck => +x => +z => +u => +t => +j => +last => +ps => +el => right => me => +bf => +cu => +li => +on =>
    joined(q0, h, y, us, c, ck, x, z, u, t, j, last, ps, ks, ((el, bf), (cu, (li, on))), next(h)(y)(us)(c)(ck)(x)(z)(u)(t)(j)(last)(ps)(right)(me)(((el, bf), (cu, (li, on)))))

# LEMMA. Halt.law of ./lanes_inside_step.bend, for each kind
def halt(+q0: L.Deed, next: Next.law(q0), ks: Kinds(q0)) -> St.Halt.law(q0):
  Ht.halt(q0, turn(q0, next, ks))
