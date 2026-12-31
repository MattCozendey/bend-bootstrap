# A lane on its way: behind the goal, or one step before
# ======================================================
#
# The link says of a machine: for each schedule there is a way to the goal G that goes along this schedule (Comes; Ways.law of ./lanes_ways.bend). It does not say that this is the first time that the machine is at G. Another schedule,
# longer or not, may give another way, and it may end before the place where the lane is by now. So nothing says of a lane, at the place where it is, whether it is at G or not. LEMMA lies says what there is: the lane was at G some
# steps ago (it may be none), or the next step of its way exists, with what lanes_says.bend says of it. For the first call of a turn (lanes_boots.bend) G is the call. LEMMA asks: with no question open the next step is a turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy

def Goal() -> Type:
  S.Cpu -> Mm.Buffers -> Type

def Joined(+as: Tr.Acts(), +bs: Tr.Acts()) -> Tr.Acts():
  List.append(&2, Tr.Act, as, bs)

# along the schedule as, or a longer one, the machine comes from d and v to z and u
def Way(+as: Tr.Acts(), +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(N.Halfs(), hs => Gc.And(Sy.Along(as, bs), Gc.And(Tr.Track(bs, two, d, v, z, u, hs), Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, Nil{}, two, d, v)))))

def Comes(-G: Goal(), +as: Tr.Acts(), +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Type:
  Sigma<S.Cpu, z => Sigma<Mm.Buffers, u => Way(as, q, two, d, v, z, u) & G(z)(u)>>

# the machine at d and v was at z and u, r ago: r is the end of as
def Since(+as: Tr.Acts(), +two: Nat, +z: S.Cpu, +u: Mm.Buffers, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(Tr.Acts(), r => Hp.Ex(N.Halfs(), hs => Gc.And({as == Joined(bs, r) : Tr.Acts()}, Tr.Track(r, two, z, u, d, v, hs)))))

def Past(-G: Goal(), +as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Type:
  Sigma<S.Cpu, z => Sigma<Mm.Buffers, u => Since(as, two, z, u, d, v) & G(z)(u)>>

# or it makes one more step a. mark: whether the step before had a mark
def Next(+q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Act, a => Hp.Ex(Bool, mark => Hp.Ex(Bool, more => Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, v1 => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, d, v, d1, v1, gs), Sy.Step.says(a, False{}, mark, more, q, two, d, v, d1, v1))))))))

# A way in two parts
# ------------------

def Parts(+bs: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Hp.Ex(N.Halfs(), ks => Gc.And(Tr.Track(bs, two, d, v, z, u, gs), Tr.Track(r, two, z, u, d2, w, ks))))))

def parts.con(+a: Tr.Act, +bs: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +s: Tr.Step(a, two, d, v, d1, v1, gs), h: Parts(bs, r, two, d1, v1, d2, w)) -> Parts(Con{a, bs}, r, two, d, v, d2, w):
  (+z, (+u, (+hs, (+ks, (t, q))))) = h
  (z, (u, (Tr.Cat(gs, hs), (ks, ((d1, (v1, (gs, (hs, (s, ({==}, t)))))), q)))))

# LEMMA
def parts(bs: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Tr.Track(Joined(bs, r), two, d, v, d2, w, hs)) -> Parts(bs, r, two, d, v, d2, w):
  match bs h:
    case Nil{} t:
      (d, (v, (Nil{}, (hs, (({==}, ({==}, {==})), t)))))
    case Con{+a, +rest} Tuple{+d1, Tuple{+v1, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}}:
      parts.con(a, rest, r, two, d, v, d1, v1, gs, d2, w, s, parts(rest, r, two, d1, v1, d2, w, ks, t))

# What is said of the step behind as
# ----------------------------------

def Said(+as: Tr.Acts(), +a: Tr.Act, +r: Tr.Acts(), +old: Nat, +mark: Bool, +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Sy.Says(Joined(as, Con{a, r}), old, mark, q, Nil{}, two, d, v)

def said.move(-as: Tr.Acts(), -a: Tr.Act, -r: Tr.Acts(), -old: Nat, -mark: Bool, -q: Ck.Rule, -two: Nat, -d: S.Cpu, -v: Mm.Buffers, -gs: N.Halfs(), -d1: S.Cpu, -v1: Mm.Buffers, -ks: N.Halfs(), o: Tr.One(d, v, gs, d1, v1, ks), h: Said(as, a, r, old, mark, q, two, d, v)) -> Said(as, a, r, old, mark, q, two, d1, v1):
  match o:
    case Tuple{e, Tuple{f, _}}:
      %f : Said(as, a, r, old, mark, q, two, d1, _)
      %e : Said(as, a, r, old, mark, q, two, _, v)
      h

def next.move(-q: Ck.Rule, -two: Nat, -d: S.Cpu, -v: Mm.Buffers, -d1: S.Cpu, -v1: Mm.Buffers, e: {d1 == d : S.Cpu}, f: {v1 == v : Mm.Buffers}, h: Next(q, two, d, v)) -> Next(q, two, d1, v1):
  %Equal.sym(Mm.Buffers, v1, v, f) : Next(q, two, d1, _)
  %Equal.sym(S.Cpu, d1, d, e) : Next(q, two, _, v)
  h

def next(as: Tr.Acts(), +a: Tr.Act, +r: Tr.Acts(), +mark: Bool, +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers, +hs: N.Halfs(), t: Tr.Track(as, two, d, v, d1, v1, hs), h: Said(as, a, r, List.length(&2, Tr.Act, as), mark, q, two, d, v)) -> Next(q, two, d1, v1):
  match as t h:
    case Nil{} Tuple{e, Tuple{f, _}} Tuple{+d2, Tuple{+v2, Tuple{+gs, Tuple{s, Tuple{y, _}}}}}:
      next.move(q, two, d, v, d1, v1, e, f, (a, (mark, (Sy.Is.more(r), (d2, (v2, (gs, (s, y))))))))
    case Con{+b, +rest} Tuple{+e1, Tuple{+u1, Tuple{+g1, Tuple{+l1, Tuple{s1, Tuple{_, t1}}}}}} Tuple{+e2, Tuple{+u2, Tuple{+g2, Tuple{s2, Tuple{_, Tuple{_, h1}}}}}}:
      next(rest, a, r, Sy.Is.mark(b), q, two, e1, u1, d1, v1, l1, t1, said.move(rest, a, r, List.length(&2, Tr.Act, rest), Sy.Is.mark(b), q, two, e2, u2, g2, e1, u1, g1, Tr.step.one(b, two, d, v, e2, u2, g2, e1, u1, g1, s2, s1), (%K.sub.zero(List.length(&2, Tr.Act, rest)) : Said(rest, a, r, _, Sy.Is.mark(b), q, two, e2, u2); h1)))

# Where the lane is
# -----------------

# a way from one place is one from the same place
def move(-r: Tr.Acts(), -two: Nat, -d: S.Cpu, -v: Mm.Buffers, -d1: S.Cpu, -v1: Mm.Buffers, -z: S.Cpu, -u: Mm.Buffers, -hs: N.Halfs(), e: {d == d1 : S.Cpu}, q: {v == v1 : Mm.Buffers}, t: Tr.Track(r, two, d, v, z, u, hs)) -> Tr.Track(r, two, d1, v1, z, u, hs):
  %q : Tr.Track(r, two, d1, _, z, u, hs)
  %e : Tr.Track(r, two, _, v, z, u, hs)
  t

def since.at(+as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +e0: {as == Joined(bs, r) : Tr.Acts()}, +two: Nat, +z: S.Cpu, +u: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +hs: N.Halfs(), +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), q: Tr.Track(r, two, z1, u1, d2, w, ks), o: Tr.One(z1, u1, gs, z, u, hs)) -> Since(as, two, z, u, d2, w):
  match o:
    case Tuple{e, Tuple{f, _}}:
      (bs, (r, (ks, (e0, move(r, two, z1, u1, z, u, d2, w, ks, e, f, q)))))

def since.of(+as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +e0: {as == Joined(bs, r) : Tr.Acts()}, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +t: Tr.Track(bs, two, d, v, z, u, hs), +d2: S.Cpu, +w: Mm.Buffers, h: Parts(bs, r, two, d, v, d2, w)) -> Since(as, two, z, u, d2, w):
  match h:
    case Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+ks, Tuple{t1, q}}}}}:
      since.at(as, bs, r, e0, two, z, u, z1, u1, hs, gs, d2, w, ks, q, Tr.same(bs, two, d, v, z1, u1, gs, z, u, hs, t1, t))

def app.nil(as: Tr.Acts()) -> {Joined(as, Nil{}) == as : Tr.Acts()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(Tr.Acts(), Tr.Acts(), x => Con{a, x}, Joined(rest, Nil{}), rest, app.nil(rest))

# both schedules are one
def since.now(+as: Tr.Acts(), +two: Nat, +d1: S.Cpu, +v1: Mm.Buffers, +hs: N.Halfs(), +z: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), o: Tr.One(d1, v1, hs, z, u, ks)) -> Since(as, two, z, u, d1, v1):
  match o:
    case Tuple{+e, Tuple{+f, _}}:
      (as, (Nil{}, (Nil{}, (Equal.sym(Tr.Acts(), Joined(as, Nil{}), as, app.nil(as)), (e, (f, {==}))))))

def Lies(+as: Tr.Acts(), +q: Ck.Rule, +two: Nat, +z: S.Cpu, +u: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers) -> Data:
  Gc.Alt(Since(as, two, z, u, d1, v1), Next(q, two, d1, v1))

def ahead(+as: Tr.Acts(), +bs: Tr.Acts(), r: Tr.Acts(), +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), +d1: S.Cpu, +v1: Mm.Buffers, +hs: N.Halfs(), +k: Tr.Track(as, two, d, v, d1, v1, hs), +t: Tr.Track(bs, two, d, v, z, u, ks), +y: Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, Nil{}, two, d, v),
  e: {bs == Joined(as, r) : Tr.Acts()}) -> Lies(as, q, two, z, u, d1, v1):
  match r e:
    case Nil{} +e0:
      Inl{since.now(as, two, d1, v1, hs, z, u, ks, Tr.same(as, two, d, v, d1, v1, hs, z, u, ks, k, (%Equal.trans(Tr.Acts(), bs, Joined(as, Nil{}), as, e0, app.nil(as)) : Tr.Track(_, two, d, v, z, u, ks); t)))}
    case Con{+a, +rest} +e0:
      Inr{next(as, a, rest, False{}, q, two, d, v, d1, v1, hs, k, (%e0 : Sy.Says(_, List.length(&2, Tr.Act, as), False{}, q, Nil{}, two, d, v); y))}

def lies.of(+as: Tr.Acts(), +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers, +hs: N.Halfs(), +k: Tr.Track(as, two, d, v, d1, v1, hs), h: Way(as, q, two, d, v, z, u)) -> Lies(as, q, two, z, u, d1, v1):
  match h:
    case Tuple{+bs, Tuple{+ks, Tuple{Tuple{+r, Inl{+e}}, Tuple{+t, _}}}}:
      Inl{since.of(as, bs, r, e, two, d, v, z, u, ks, t, d1, v1, parts(bs, r, two, d, v, d1, v1, hs, (%e : Tr.Track(_, two, d, v, d1, v1, hs); k)))}
    case Tuple{+bs, Tuple{+ks, Tuple{Tuple{+r, Inr{+e}}, Tuple{+t, +y}}}}:
      ahead(as, bs, r, q, two, d, v, z, u, ks, d1, v1, hs, k, t, y, e)

def lies.at(-G: Goal(), +as: Tr.Acts(), +q: Ck.Rule, +two: Nat, +z: S.Cpu, +u: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers, g: G(z)(u), h: Lies(as, q, two, z, u, d1, v1)) -> Either<Past(G, as, two, d1, v1), Next(q, two, d1, v1)>:
  match h:
    case Inl{s}:
      Inl{(z, u, s, g)}
    case Inr{n}:
      Inr{n}

# LEMMA lies
def lies(-G: Goal(), +as: Tr.Acts(), +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers, +hs: N.Halfs(), +k: Tr.Track(as, two, d, v, d1, v1, hs), h: Comes(G, as, q, two, d, v)) -> Either<Past(G, as, two, d1, v1), Next(q, two, d1, v1)>:
  (+z, +u, +w, g) = h
  lies.at(G, as, q, two, z, u, d1, v1, g, lies.of(as, q, two, d, v, z, u, d1, v1, hs, k, w))

# With no question open
# ---------------------

def one.word(+v: Mm.Buffers, +x: U32, +y: U32, a: S.Control.is(v, 0, x), b: S.Control.is(v, 0, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(v, 0, 0), Some{y}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 0), Some{x}, a), b))

def asks.not(-X: Type, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: Sy.Asks(v)) -> X:
  (+x, (+c, +n)) = h
  K.ft(X, (%one.word(v, x, 0, c, z) : {U32.is_eq(_, 0) == False{} : Bool}; n))

# LEMMA asks: the step behind one without a mark
def asks(a: Tr.Act, +more: Bool, +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: Sy.Step.says(a, False{}, False{}, more, q, two, d, v, d1, v1)) -> {a == Tr.Act.turn{} : Tr.Act}:
  match a h:
    case Tr.Act.turn{} _:
      {==}
    case Tr.Act.bulk{+e, +u} no:
      Empty.absurd({Tr.Act.bulk{e, u} == Tr.Act.turn{} : Tr.Act}, no)
    case Tr.Act.host{+u} y:
      asks.not({Tr.Act.host{u} == Tr.Act.turn{} : Tr.Act}, v, z, y)
