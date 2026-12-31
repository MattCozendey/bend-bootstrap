# A lane on its way: behind the goal, or one step before
# ======================================================
#
# The link says of a machine: for each schedule there is a way to the goal G that goes along this schedule (Comes). It does not say that this is the first time that the machine is at G. Another schedule, longer or not, may give another
# way, and it may end before the place where the lane is by now. So nothing says of a lane, at the place where it is, whether it is at G or not. LEMMA lies says what there is: the lane was at G some steps ago (it may be none),
# or the next step of its way exists, and it goes on to G. For the first call of a turn (lanes_boots.bend) G is the call.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_turns_way.bend as Tu

def Goal() -> Type:
  S.Cpu -> Mm.Buffers -> Data

# along the schedule as, or a longer one, the machine comes from d and v to G
def Comes(-G: Goal(), +as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Tu.Along(as, bs), Gc.And(Tr.Track(bs, two, d, v, z, u, hs), G(z)(u)))))))

# the machine at d and v was at G, r ago
def Past(-G: Goal(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), r => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(G(z)(u), Tr.Track(r, two, z, u, d, v, hs))))))

# or its next step is a, and it comes to G behind it
def Next(-G: Goal(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Act, a => Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, v1 => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, d, v, d1, v1, gs), Hp.Ex(Tr.Acts(), r => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Tr.Track(r, two, d1, v1, z, u, hs), G(z)(u)))))))))))

# A way in two parts
# ------------------

def Parts(+bs: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Hp.Ex(N.Halfs(), ks => Gc.And(Tr.Track(bs, two, d, v, z, u, gs), Tr.Track(r, two, z, u, d2, w, ks))))))

def parts.con(+a: Tr.Act, +bs: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +s: Tr.Step(a, two, d, v, d1, v1, gs), h: Parts(bs, r, two, d1, v1, d2, w)) -> Parts(Con{a, bs}, r, two, d, v, d2, w):
  (+z, (+u, (+hs, (+ks, (t, q))))) = h
  (z, (u, (Tr.Cat(gs, hs), (ks, ((d1, (v1, (gs, (hs, (s, ({==}, t)))))), q)))))

# LEMMA
def parts(bs: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Tr.Track(List.append(&2, Tr.Act, bs, r), two, d, v, d2, w, hs)) -> Parts(bs, r, two, d, v, d2, w):
  match bs h:
    case Nil{} t:
      (d, (v, (Nil{}, (hs, (({==}, ({==}, {==})), t)))))
    case Con{+a, +rest} Tuple{+d1, Tuple{+v1, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}}:
      parts.con(a, rest, r, two, d, v, d1, v1, gs, d2, w, s, parts(rest, r, two, d1, v1, d2, w, ks, t))

# Where the lane is
# -----------------

# a way from one place is one from the same place
def move(-r: Tr.Acts(), -two: Nat, -d: S.Cpu, -v: Mm.Buffers, -d1: S.Cpu, -v1: Mm.Buffers, -z: S.Cpu, -u: Mm.Buffers, -hs: N.Halfs(), e: {d == d1 : S.Cpu}, q: {v == v1 : Mm.Buffers}, t: Tr.Track(r, two, d, v, z, u, hs)) -> Tr.Track(r, two, d1, v1, z, u, hs):
  %q : Tr.Track(r, two, d1, _, z, u, hs)
  %e : Tr.Track(r, two, _, v, z, u, hs)
  t

def past.at(-G: Goal(), +r: Tr.Acts(), +two: Nat, +z: S.Cpu, +u: Mm.Buffers, +g: G(z)(u), +z1: S.Cpu, +u1: Mm.Buffers, +hs: N.Halfs(), +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), q: Tr.Track(r, two, z1, u1, d2, w, ks), o: Tr.One(z1, u1, gs, z, u, hs)) -> Past(G, two, d2, w):
  match o:
    case Tuple{e, Tuple{f, _}}:
      (r, (z, (u, (ks, (g, move(r, two, z1, u1, z, u, d2, w, ks, e, f, q))))))

def past.of(-G: Goal(), +bs: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +t: Tr.Track(bs, two, d, v, z, u, hs), +g: G(z)(u), +d2: S.Cpu, +w: Mm.Buffers, h: Parts(bs, r, two, d, v, d2, w)) -> Past(G, two, d2, w):
  match h:
    case Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+ks, Tuple{t1, q}}}}}:
      past.at(G, r, two, z, u, g, z1, u1, hs, gs, d2, w, ks, q, Tr.same(bs, two, d, v, z1, u1, gs, z, u, hs, t1, t))

# the lane is at d1 and v1 after the steps as; the way goes on with r from there
def goes.of(-G: Goal(), r: Tr.Acts(), +two: Nat, +d1: S.Cpu, +v1: Mm.Buffers, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), t: Tr.Track(r, two, d1, v1, z, u, hs), +g: G(z)(u)) -> Gc.Alt(Past(G, two, d1, v1), Next(G, two, d1, v1)):
  match r t:
    case Nil{} Tuple{+e, Tuple{+q, _}}:
      Inl{(Nil{}, (z, (u, (Nil{}, (g, (Equal.sym(S.Cpu, z, d1, e), (Equal.sym(Mm.Buffers, u, v1, q), {==})))))))}
    case Con{+a, +rest} Tuple{+d2, Tuple{+v2, Tuple{+gs, Tuple{+ks, Tuple{s, Tuple{_, k}}}}}}:
      Inr{(a, (d2, (v2, (gs, (s, (rest, (z, (u, (ks, (k, g))))))))))}

def ahead.at(-G: Goal(), +r: Tr.Acts(), +two: Nat, +d1: S.Cpu, +v1: Mm.Buffers, +hs: N.Halfs(), +z1: S.Cpu, +u1: Mm.Buffers, +gs: N.Halfs(), +z: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), +g: G(z)(u), q: Tr.Track(r, two, z1, u1, z, u, ks), o: Tr.One(z1, u1, gs, d1, v1, hs)) -> Gc.Alt(Past(G, two, d1, v1), Next(G, two, d1, v1)):
  match o:
    case Tuple{e, Tuple{f, _}}:
      goes.of(G, r, two, d1, v1, z, u, ks, move(r, two, z1, u1, d1, v1, z, u, ks, e, f, q), g)

def ahead(-G: Goal(), +as: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers, +hs: N.Halfs(), +k: Tr.Track(as, two, d, v, d1, v1, hs), +z: S.Cpu, +u: Mm.Buffers, +g: G(z)(u), h: Parts(as, r, two, d, v, z, u)) -> Gc.Alt(Past(G, two, d1, v1), Next(G, two, d1, v1)):
  match h:
    case Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+ks, Tuple{t1, q}}}}}:
      ahead.at(G, r, two, d1, v1, hs, z1, u1, gs, z, u, ks, g, q, Tr.same(as, two, d, v, z1, u1, gs, d1, v1, hs, t1, k))

def lies.of(-G: Goal(), +as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers, +hs: N.Halfs(), +k: Tr.Track(as, two, d, v, d1, v1, hs), +z: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), +t: Tr.Track(bs, two, d, v, z, u, ks), +g: G(z)(u),
  o: Gc.Alt({as == List.append(&2, Tr.Act, bs, r) : Tr.Acts()}, {bs == List.append(&2, Tr.Act, as, r) : Tr.Acts()})) -> Gc.Alt(Past(G, two, d1, v1), Next(G, two, d1, v1)):
  match o:
    case Inl{e}:
      Inl{past.of(G, bs, r, two, d, v, z, u, ks, t, g, d1, v1, parts(bs, r, two, d, v, d1, v1, hs, (%e : Tr.Track(_, two, d, v, d1, v1, hs); k)))}
    case Inr{e}:
      ahead(G, as, r, two, d, v, d1, v1, hs, k, z, u, g, parts(as, r, two, d, v, z, u, ks, (%e : Tr.Track(_, two, d, v, z, u, ks); t)))

# LEMMA lies
def lies(-G: Goal(), +as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +v1: Mm.Buffers, +hs: N.Halfs(), +k: Tr.Track(as, two, d, v, d1, v1, hs), h: Comes(G, as, two, d, v)) -> Gc.Alt(Past(G, two, d1, v1), Next(G, two, d1, v1)):
  (+bs, (+z, (+u, (+ks, ((+r, o), (+t, +g)))))) = h
  lies.of(G, as, bs, r, two, d, v, d1, v1, hs, k, z, u, ks, t, g, o)
