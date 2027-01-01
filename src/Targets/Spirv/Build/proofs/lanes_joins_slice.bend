import Base
import ../../Machine/proofs/together.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_slots.bend as Sx
import ./lanes_joins_keeps.bend as Jk

import ./lanes_own_zones.bend as Oz
import ./lanes_known_on.bend as Ko
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_rest_first.bend as Fi

# The slice of the lane over a turn that writes one value
# =======================================================
#
# v, x: what the lane sees in u and in w, the buffers of Stays (./lanes_joins_count.bend). Of the machine only the words from 6 to 10 change, and of the links those of Wo.Rel.

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def At0(+j: U32) -> T.Touch:
  T.Touch{True{}, 0, j}

# the zones of ./lanes_joins_keeps.bend, and the places ps of the lane in the memory
def Zones(+a: Nat, +two: Nat, +ps: Re.Spots()) -> Zo.Zones():
  List.append(&2, Zo.Zone, Jk.Thin(a, two), Sa.Spots(ps))

def zones.no(+a: Nat, +two: Nat, +ps: Re.Spots(), +j: U32, +n: No(Zo.Zones.have(Jk.Thin(a, two), At0(j)))) -> No(Zo.Zones.have(Zones(a, two, ps), At0(j))):
  Wo.app(Jk.Thin(a, two), Sa.Spots(ps), At0(j), n, Wo.spots.no(ps, j))

def Keeps(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Sa.Keeps(Zones(Jk.Start(l, two), two, ps), u, w)

# where the word is
# -----------------

# the words of the zones behind the first one
def Tail(+a: Nat, +two: Nat) -> Zo.Zones():
  Con{Zo.Zone{True{}, 0, Nat.add(a, 66n), Nat.sub(Sl.Slice.links(two), 66n)}, Wo.Moved(Wo.Rel(), Nat.add(a, Sl.Slice.links(two)))}

def top(+a: Nat, +two: Nat) -> Gc.Le(Nat.add(Nat.add(a, 66n), Nat.sub(Sl.Slice.links(two), 66n)), Nat.add(a, Sl.Slice.links(two))):
  Li.le([a, Nat.mul(32n, two)], Nil{}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{66n}}, Li.E.a{Li.E.k{62n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Unit{}, {==})

def past(+a: Nat, +two: Nat, +n: Nat) -> Gc.Le(Nat.add(a, 66n), Nat.add(Nat.add(a, Sl.Slice.links(two)), n)):
  Li.le([a, Nat.mul(32n, two), n], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.k{66n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Li.E.v{2n}}, Unit{}, {==})

def over(+a: Nat, +n: Nat) -> Gc.Le(a, Nat.add(a, n)):
  K.le.add(a, n)

def Top(+a: Nat, +two: Nat) -> Nat:
  Nat.add(Nat.add(a, Sl.Slice.links(two)), 104n)

def in.top(+a: Nat, +two: Nat, +n: Nat, +k: Nat, +h: Gc.Le(Nat.add(n, k), 104n)) -> Gc.Le(Nat.add(Nat.add(Nat.add(a, Sl.Slice.links(two)), n), k), Top(a, two)):
  +c = Nat.add(a, Sl.Slice.links(two))
  %Equal.sym(Nat, Nat.add(Nat.add(c, n), k), Nat.add(c, Nat.add(n, k)), K.add.assoc(c, n, k)) : Gc.Le(_, Nat.add(c, 104n))
  K.le.mono(c, Nat.add(n, k), 104n, h)

def tail.low(+a: Nat, +two: Nat) -> V.Low(Tail(a, two), Nat.add(a, 66n), Top(a, two)):
  +c = Nat.add(a, Sl.Slice.links(two))
  (Inr{(K.le.refl(Nat.add(a, 66n)), K.le.trans(Nat.add(Nat.add(a, 66n), Nat.sub(Sl.Slice.links(two), 66n)), c, Top(a, two), top(a, two), K.le.add(c, 104n)))},
    (Inr{(past(a, two, 20n), in.top(a, two, 20n, 1n, {==}))}, (Inr{(past(a, two, 21n), in.top(a, two, 21n, 1n, {==}))}, (Inr{(past(a, two, 22n), in.top(a, two, 22n, 1n, {==}))}, (Inr{(past(a, two, 44n), in.top(a, two, 44n, 1n, {==}))}, (Inr{(past(a, two, 45n), in.top(a, two, 45n, 1n, {==}))}, (Inr{(past(a, two, 103n), in.top(a, two, 103n, 1n, {==}))},
      (Inr{(past(a, two, 96n), in.top(a, two, 96n, 4n, {==}))}, Unit{}))))))))

def Low(+p: Nat) -> Data:
  Gc.And(Gc.Alt(Gc.Le(1n+p, 6n), Gc.Le(11n, p)), Gc.Le(1n+p, 66n))

def low.first(+a: Nat, +p: Nat, h: Gc.Alt(Gc.Le(1n+p, 6n), Gc.Le(11n, p))) -> Gc.Alt(Gc.Le(1n+Nat.add(a, p), Nat.add(a, 6n)), Gc.Le(Nat.add(Nat.add(a, 6n), 5n), Nat.add(a, p))):
  match h:
    case Inl{h}:
      Inl{(%K.add.succ(a, p) : Gc.Le(_, Nat.add(a, 6n)); K.le.mono(a, 1n+p, 6n, h))}
    case Inr{h}:
      Inr{(%Equal.sym(Nat, Nat.add(Nat.add(a, 6n), 5n), Nat.add(a, 11n), K.add.assoc(a, 6n, 5n)) : Gc.Le(_, Nat.add(a, p)); K.le.mono(a, 11n, p, h))}

def low.no(+a: Nat, +two: Nat, +p: Nat, +j: U32, +e: {U32.to_nat(j) == Nat.add(a, p) : Nat}, h: Low(p)) -> No(Zo.Zones.have(Jk.Thin(a, two), At0(j))):
  (f, +b) = h
  Wo.app([Zo.Zone{True{}, 0, Nat.add(a, 6n), 5n}], Tail(a, two), At0(j),
    V.out([Zo.Zone{True{}, 0, Nat.add(a, 6n), 5n}], j, Nat.add(a, 6n), Nat.add(Nat.add(a, 6n), 5n), (Inr{(K.le.refl(Nat.add(a, 6n)), K.le.refl(Nat.add(Nat.add(a, 6n), 5n)))}, Unit{}),
      (%Equal.sym(Nat, U32.to_nat(j), Nat.add(a, p), e) : Gc.Alt(Gc.Le(1n+_, Nat.add(a, 6n)), Gc.Le(Nat.add(Nat.add(a, 6n), 5n), _)); low.first(a, p, f))),
    V.out(Tail(a, two), j, Nat.add(a, 66n), Top(a, two), tail.low(a, two), Inl{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(a, p), e) : Gc.Le(1n+_, Nat.add(a, 66n)); (%K.add.succ(a, p) : Gc.Le(_, Nat.add(a, 66n)); K.le.mono(a, 1n+p, 66n, b)))}))

def high.no(+a: Nat, +two: Nat, +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)) : Nat}, +h: No(Zo.Zones.have(Wo.Rel(), At0(i)))) -> No(Zo.Zones.have(Jk.Thin(a, two), At0(j))):
  +c = Nat.add(a, Sl.Slice.links(two))
  +z = {[Zo.Zone{True{}, 0, Nat.add(a, 6n), 5n}, Zo.Zone{True{}, 0, Nat.add(a, 66n), Nat.sub(Sl.Slice.links(two), 66n)}] : Zo.Zones()}
  Wo.app(z, Wo.Moved(Wo.Rel(), c), At0(j), V.out(z, j, 0n, c, (Inr{(K.le.of_zero(Nat.add(a, 6n)), K.le.trans(Nat.add(Nat.add(a, 6n), 5n), Nat.add(a, 66n), c, (%Equal.sym(Nat, Nat.add(Nat.add(a, 6n), 5n), Nat.add(a, 11n), K.add.assoc(a, 6n, 5n)) : Gc.Le(_, Nat.add(a, 66n)); K.le.mono(a, 11n, 66n, {==})), (%K.add.zero(c) : Gc.Le(Nat.add(a, 66n), _); past(a, two, 0n))))}, (Inr{(K.le.of_zero(Nat.add(a, 66n)), top(a, two))}, Unit{})),
    Inr{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(c, U32.to_nat(i)), e) : Gc.Le(c, _); K.le.add(c, U32.to_nat(i)))}), Wo.moved(Wo.Rel(), c, i, j, e, h))

# The words that stay
# -------------------

def Views(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(two)), Gc.And(Keeps(l, two, ps, u, w), Gc.And(S.View.of(u, l, two, v), S.View.of(w, l, two, x))))

def view.at(+l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), h: S.View.of(u, l, two, v)) -> {Me.Read(v, 0, Gr.U(p)) == Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))) : Mu()}:
  (a, _) = h
  Sc.words.at(Sl.Slice.size(two), v, u, Ko.Start(l, two), p, K.le.lt(p, Sl.Slice.size(two), hp), a)

def word(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +n: No(Zo.Zones.have(Jk.Thin(Jk.Start(l, two), two), At0(U32.add(Ko.Start(l, two), Gr.U(p))))), h: Views(l, two, ps, u, w, v, x)) -> {Me.Read(x, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  (_, (k, (a, b))) = h
  +j = {U32.add(Ko.Start(l, two), Gr.U(p)) : U32}
  K.trans3(Mu(), Me.Read(x, 0, Gr.U(p)), Me.Read(w, 0, j), Me.Read(u, 0, j), Me.Read(v, 0, Gr.U(p)), view.at(l, two, w, x, p, hp, b), V.same.read(u, w, 0, j, Pl.keeps(Zones(Jk.Start(l, two), two, ps), u, w, 0, j, zones.no(Jk.Start(l, two), two, ps, j, n), k, {==})), Equal.sym(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, j), view.at(l, two, u, v, p, hp, a)))

def room(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, h: Views(l, two, ps, u, w, v, x)) -> Gc.And(Gc.Le(1n+l, 64n), Re.Room(two)):
  (a, _) = h
  a

def small(+two: Nat, +p: Nat, +h: Low(p)) -> Gc.Le(1n+p, Sl.Slice.size(two)):
  (_, b) = h
  K.le.trans(1n+p, 128n, Sl.Slice.size(two), K.le.trans(1n+p, 66n, 128n, b, {==}), K.le.trans(128n, Sl.Slice.links(two), Sl.Slice.size(two), K.le.add(128n, Nat.mul(32n, two)), K.le.right(128n, Sl.Slice.links(two))))

# LEMMA: a word of the machine
def low(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +hp: Low(p), +h: Views(l, two, ps, u, w, v, x)) -> {Me.Read(x, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  +r = {room(l, two, ps, u, w, v, x, h) : Gc.And(Gc.Le(1n+l, 64n), Re.Room(two))}
  word(l, two, ps, u, w, v, x, p, small(two, p, hp), low.no(Jk.Start(l, two), two, p, U32.add(Ko.Start(l, two), Gr.U(p)), Oz.place(l, two, p, K.p2.fst(Gc.Le(1n+l, 64n), Re.Room(two), r), small(two, p, hp), K.p2.snd(Gc.Le(1n+l, 64n), Re.Room(two), r)), hp), h)

# LEMMA: a link
def link(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: No(Zo.Zones.have(Wo.Rel(), At0(i))), +h: Views(l, two, ps, u, w, v, x)) -> {S.Link(x, two, i) == S.Link(v, two, i) : Mu()}:
  +r = {room(l, two, ps, u, w, v, x, h) : Gc.And(Gc.Le(1n+l, 64n), Re.Room(two))}
  +p = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
  +hp = {Sx.in.slice(two, U32.to_nat(i), hi) : Gc.Le(1n+p, Sl.Slice.size(two))}
  +a = Jk.Start(l, two)
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), i), Gr.U(p), Wo.link.nat(two, i)) : {Me.Read(x, 0, _) == Me.Read(v, 0, _) : Mu()}
  word(l, two, ps, u, w, v, x, p, hp, high.no(a, two, i, U32.add(Ko.Start(l, two), Gr.U(p)), Equal.trans(Nat, U32.to_nat(U32.add(Ko.Start(l, two), Gr.U(p))), Nat.add(a, p), Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), Oz.place(l, two, p, K.p2.fst(Gc.Le(1n+l, 64n), Re.Room(two), r), hp, K.p2.snd(Gc.Le(1n+l, 64n), Re.Room(two), r)),
    Equal.sym(Nat, Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), Nat.add(a, p), K.add.assoc(a, Sl.Slice.links(two), U32.to_nat(i)))), n), h)

def links(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +y: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: No(Zo.Zones.have(Wo.Rel(), At0(i))), +h: Views(l, two, ps, u, w, v, x), +e: S.Link.is(v, two, i, y)) -> S.Link.is(x, two, i, y):
  Equal.trans(Mu(), S.Link(x, two, i), S.Link(v, two, i), Some{y}, link(l, two, ps, u, w, v, x, i, hi, n, h), e)

def zero(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +hp: Low(p), +y: U32, +h: Views(l, two, ps, u, w, v, x), +e: Cc.Read(v, Gr.U(p), y)) -> Cc.Read(x, Gr.U(p), y):
  Equal.trans(Mu(), Me.Read(x, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Some{y}, low(l, two, ps, u, w, v, x, p, hp, h), e)

# What the state says of each lane
# --------------------------------

def status(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +h: Views(l, two, ps, u, w, v, x), s: N.Status.right(v)) -> N.Status.right(x):
  zero(l, two, ps, u, w, v, x, 0n, (Inl{{==}}, {==}), 0, h, s)

def full(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +h: Views(l, two, ps, u, w, v, x), s: N.Full.right(two, v)) -> N.Full.right(two, x):
  match s:
    case Inl{a}:
      Inl{links(l, two, ps, u, w, v, x, G.At.full(), 0, {==}, {==}, h, a)}
    case Inr{a}:
      Inr{links(l, two, ps, u, w, v, x, G.At.full(), 1, {==}, {==}, h, a)}

def blank(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +n: Lr.Nums, +t: Nt.Wd, +h: Views(l, two, ps, u, w, v, x), s: Fc.Blank(n, v, t)) -> Fc.Blank(n, x, t):
  (a, (b, ((c1, (c2, (c3, (c4, (c5, c6))))), (d1, (d2, (d3, (d4, d5))))))) = s
  (Cc.has.kept(n, t, v, x, 15n, low(l, two, ps, u, w, v, x, 30n, (Inr{{==}}, {==}), h), low(l, two, ps, u, w, v, x, 31n, (Inr{{==}}, {==}), h), a), (Cc.has.kept(n, Nt.Wd.num{0n}, v, x, 22n, low(l, two, ps, u, w, v, x, 44n, (Inr{{==}}, {==}), h), low(l, two, ps, u, w, v, x, 45n, (Inr{{==}}, {==}), h), b),
    ((zero(l, two, ps, u, w, v, x, 17n, (Inr{{==}}, {==}), 0, h, c1), (zero(l, two, ps, u, w, v, x, 19n, (Inr{{==}}, {==}), 0, h, c2), (zero(l, two, ps, u, w, v, x, 21n, (Inr{{==}}, {==}), 0, h, c3), (zero(l, two, ps, u, w, v, x, 23n, (Inr{{==}}, {==}), 0, h, c4), (zero(l, two, ps, u, w, v, x, 25n, (Inr{{==}}, {==}), 0, h, c5), zero(l, two, ps, u, w, v, x, 27n, (Inr{{==}}, {==}), 0, h, c6)))))),
      (zero(l, two, ps, u, w, v, x, 29n, (Inr{{==}}, {==}), 0, h, d1), (zero(l, two, ps, u, w, v, x, 41n, (Inr{{==}}, {==}), 0, h, d2), (zero(l, two, ps, u, w, v, x, 43n, (Inr{{==}}, {==}), 0, h, d3), (zero(l, two, ps, u, w, v, x, 51n, (Inr{{==}}, {==}), 0, h, d4), zero(l, two, ps, u, w, v, x, 55n, (Inr{{==}}, {==}), 0, h, d5))))))))

def helper(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +n: Lr.Nums, +h: Views(l, two, ps, u, w, v, x), s: Fc.Helper(n, v)) -> Fc.Helper(n, x):
  (b, (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10))))))))))) = s
  (blank(l, two, ps, u, w, v, x, n, Nt.Wd.raw{Nil{}}, h, b), (zero(l, two, ps, u, w, v, x, 57n, (Inr{{==}}, {==}), 0, h, k0), (zero(l, two, ps, u, w, v, x, 64n, (Inr{{==}}, {==}), 0, h, k1), (zero(l, two, ps, u, w, v, x, 65n, (Inr{{==}}, {==}), 0, h, k2), (zero(l, two, ps, u, w, v, x, 32n, (Inr{{==}}, {==}), 0, h, k3), (zero(l, two, ps, u, w, v, x, 33n, (Inr{{==}}, {==}), 0, h, k4), (zero(l, two, ps, u, w, v, x, 34n, (Inr{{==}}, {==}), 0, h, k5), (zero(l, two, ps, u, w, v, x, 35n, (Inr{{==}}, {==}), 0, h, k6), (zero(l, two, ps, u, w, v, x, 36n, (Inr{{==}}, {==}), 0, h, k7), (zero(l, two, ps, u, w, v, x, 37n, (Inr{{==}}, {==}), 0, h, k8), (zero(l, two, ps, u, w, v, x, 38n, (Inr{{==}}, {==}), 0, h, k9), zero(l, two, ps, u, w, v, x, 39n, (Inr{{==}}, {==}), 0, h, k10))))))))))))

def made(+l: Nat, +two: Nat, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +k: U32, +h: Views(l, two, ps, u, w, v, x), s: N.Made.before(v, two, k)) -> N.Made.before(x, two, k):
  (+y, (a, b)) = s
  (y, (links(l, two, ps, u, w, v, x, G.At.made(), y, {==}, {==}, h, a), b))
