# One word that the state names stays
# ===================================
#
# For the laws of ./lanes_rest_root.bend and ./lanes_rest_boards.bend. ./lanes_rest_view.bend has the words of the other lanes. Here the lane l itself may be the lane k too: LEMMA read says that the word i behind the machine of the
# lane k is the same after a step of the lane l, when i is one of Re.Told.links(). LEMMA lane.link says it as the state does, LEMMA first for the first lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saved_memory.bend as Sm
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Links() -> Data:
  List<&2, U32>

# a word of control
def At0(+j: U32) -> T.Touch:
  T.Touch{True{}, 0, j}

# Lists of zones
# --------------

def or.l(a: Bool, b: Bool, h: No(a || b)) -> No(a):
  match a:
    case False{}:
      {==}
    case True{}:
      h

def or.r(a: Bool, b: Bool, h: No(a || b)) -> No(b):
  match a:
    case False{}:
      h
    case True{}:
      K.ft(No(b), h)

def app(xs: Zo.Zones(), +ys: Zo.Zones(), +t: T.Touch, +h: No(Zo.Zones.have(xs, t)), +g: No(Zo.Zones.have(ys, t))) -> No(Zo.Zones.have(List.append(&2, Zo.Zone, xs, ys), t)):
  match xs:
    case Nil{}:
      g
    case Con{+z, +rest}:
      Sm.or.no(Zo.Zone.has(z, t), Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), t), or.l(Zo.Zone.has(z, t), Zo.Zones.have(rest, t), h), app(rest, ys, t, or.r(Zo.Zone.has(z, t), Zo.Zones.have(rest, t), h), g))

# Zones that move with their start
# --------------------------------

def Moved(zs: Zo.Zones(), +c: Nat) -> Zo.Zones():
  match zs:
    case Nil{}:
      Nil{}
    case Con{Zo.Zone{w, b, a, n}, rest}:
      Con{Zo.Zone{w, b, Nat.add(c, a), n}, Moved(rest, c)}

def le.move(c: Nat, +x: Nat, +n: Nat) -> {Nat.is_le(Nat.add(c, x), Nat.add(c, n)) == Nat.is_le(x, n) : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      le.move(p, x, n)

def lt.move(c: Nat, +n: Nat, +x: Nat, +q: Nat) -> {Nat.is_lt(Nat.add(c, n), Nat.add(Nat.add(c, x), q)) == Nat.is_lt(n, Nat.add(x, q)) : Bool}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      lt.move(p, n, x, q)

def has.move(+w: Bool, +b: U32, +a: Nat, +n: Nat, +c: Nat, +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(c, U32.to_nat(i)) : Nat}, h: No(Zo.Zone.has(Zo.Zone{w, b, a, n}, At0(i)))) -> No(Zo.Zone.has(Zo.Zone{w, b, Nat.add(c, a), n}, At0(j))):
  +k = U32.to_nat(i)
  %Equal.sym(Nat, U32.to_nat(j), Nat.add(c, k), e) : No(U32.is_eq(0, b) && ((Bool.not(True{}) || w) && (Nat.is_le(Nat.add(c, a), _) && Nat.is_lt(_, Nat.add(Nat.add(c, a), n)))))
  %Equal.sym(Bool, Nat.is_le(Nat.add(c, a), Nat.add(c, k)), Nat.is_le(a, k), le.move(c, a, k)) : No(U32.is_eq(0, b) && ((Bool.not(True{}) || w) && (_ && Nat.is_lt(Nat.add(c, k), Nat.add(Nat.add(c, a), n)))))
  %Equal.sym(Bool, Nat.is_lt(Nat.add(c, k), Nat.add(Nat.add(c, a), n)), Nat.is_lt(k, Nat.add(a, n)), lt.move(c, k, a, n)) : No(U32.is_eq(0, b) && ((Bool.not(True{}) || w) && (Nat.is_le(a, k) && _)))
  h

def moved(zs: Zo.Zones(), +c: Nat, +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(c, U32.to_nat(i)) : Nat}, +h: No(Zo.Zones.have(zs, At0(i)))) -> No(Zo.Zones.have(Moved(zs, c), At0(j))):
  match zs:
    case Nil{}:
      {==}
    case Con{Zo.Zone{+w, +b, +a, +n}, +rest}:
      Sm.or.no(Zo.Zone.has(Zo.Zone{w, b, Nat.add(c, a), n}, At0(j)), Zo.Zones.have(Moved(rest, c), At0(j)), has.move(w, b, a, n, c, i, j, e, or.l(Zo.Zone.has(Zo.Zone{w, b, a, n}, At0(i)), Zo.Zones.have(rest, At0(i)), h)),
        moved(rest, c, i, j, e, or.r(Zo.Zone.has(Zo.Zone{w, b, a, n}, At0(i)), Zo.Zones.have(rest, At0(i)), h)))

# The numbers that the state names
# --------------------------------

# the words behind the machine that the lane itself writes: Sa.Control without the machine
def Rel() -> Zo.Zones():
  [Sa.One.word(20n), Sa.One.word(21n), Sa.One.word(22n), Sa.One.word(44n), Sa.One.word(45n), Sa.One.word(103n), Zo.Zone{True{}, 0, 96n, 4n}]

# what counts of a number i: it is in no zone of zs, and one of the 128 words
def Good(+zs: Zo.Zones(), +i: U32) -> Bool:
  Bool.not(Zo.Zones.have(zs, At0(i))) && Nat.is_le(1n+U32.to_nat(i), 128n)

def All.good(xs: Links(), +zs: Zo.Zones()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Good(zs, x) && All.good(rest, zs)

def good.of(xs: Links(), +zs: Zo.Zones(), +i: U32, +g: Yes(All.good(xs, zs)), h: Yes(Re.Told.has(xs, i))) -> Yes(Good(zs, i)):
  match xs:
    case Nil{}:
      K.ff(Yes(Good(zs, i)), h)
    case Con{+x, +rest}:
      Tt.or.case(U32.is_eq(x, i), Re.Told.has(rest, i), Yes(Good(zs, i)), h, a => (%Q.eq.of(x, i, a) : Yes(Good(zs, _)); K.and.l(Good(zs, x), All.good(rest, zs), g)), a => good.of(rest, zs, i, K.and.r(Good(zs, x), All.good(rest, zs), g), a))

def told.good(+i: U32, h: Yes(Re.Told.has(Re.Told.links(), i))) -> Yes(Good(Rel(), i)):
  good.of(Re.Told.links(), Rel(), i, {==}, h)

def not.yes(b: Bool, h: Yes(Bool.not(b))) -> No(b):
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff(No(True{}), h)

def good.rel(+i: U32, h: Yes(Good(Rel(), i))) -> No(Zo.Zones.have(Rel(), At0(i))):
  not.yes(Zo.Zones.have(Rel(), At0(i)), K.and.l(Bool.not(Zo.Zones.have(Rel(), At0(i))), Nat.is_le(1n+U32.to_nat(i), 128n), h))

def good.low(+i: U32, h: Yes(Good(Rel(), i))) -> Gc.Le(1n+U32.to_nat(i), 128n):
  K.and.r(Bool.not(Zo.Zones.have(Rel(), At0(i))), Nat.is_le(1n+U32.to_nat(i), 128n), h)

def told.rel(+i: U32, h: Yes(Re.Told.has(Re.Told.links(), i))) -> No(Zo.Zones.have(Rel(), At0(i))):
  good.rel(i, told.good(i, h))

def told.low(+i: U32, h: Yes(Re.Told.has(Re.Told.links(), i))) -> Gc.Le(1n+U32.to_nat(i), 128n):
  good.low(i, told.good(i, h))

# The zones of the lane l
# -----------------------

# the machine ends where the links start
def low.end(+a: Nat, +two: Nat) -> Gc.Le(Nat.add(Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)), Nat.add(a, Sl.Slice.links(two))):
  Li.le([a, Nat.mul(32n, two)], Nil{}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.a{Li.E.k{122n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Unit{}, {==})

# two numbers that are not the same
def one.no(x: Nat, n: Nat, ne: {x == n : Nat} -> Empty) -> No(Nat.is_le(x, n) && Nat.is_lt(n, Nat.add(x, 1n))):
  match x n:
    case 0n 0n:
      Empty.absurd(No(Nat.is_le(0n, 0n) && Nat.is_lt(0n, Nat.add(0n, 1n))), ne({==}))
    case 0n 1n+m:
      K.lt.none(m)
    case 1n+_ 0n:
      {==}
    case 1n++a 1n++b:
      one.no(a, b, e => ne(Equal.cong(Nat, Nat, k => 1n+k, a, b, e)))

def num.eq(+i: U32, +j: U32, e: {U32.to_nat(i) == U32.to_nat(j) : Nat}) -> {i == j : U32}:
  Equal.trans(U32, i, Gr.U(U32.to_nat(i)), j, Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Pc.u.to(i)), Equal.trans(U32, Gr.U(U32.to_nat(i)), Gr.U(U32.to_nat(j)), j, Equal.cong(Nat, U32, k => Gr.U(k), U32.to_nat(i), U32.to_nat(j), e), Pc.u.to(j)))

def differ(+i: U32, +j: U32, +t: Links(), +h: Yes(Re.Told.has(t, j)), +g: No(Re.Told.has(t, i)), e: {U32.to_nat(i) == U32.to_nat(j) : Nat}) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Re.Told.has(t, j), False{}, Equal.sym(Bool, Re.Told.has(t, j), True{}, h), (%num.eq(i, j, e) : No(Re.Told.has(t, _)); g)))

# a zone of ls is none of the word j, which the state names as the number i of the same slice
def links.same(ls: Links(), +a: Nat, +two: Nat, +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)) : Nat}, +h: Yes(Re.Told.has(Re.Told.links(), i)), m: Re.Links.miss(ls)) -> No(Zo.Zones.have(Re.Link.zones(ls, a, two), At0(j))):
  match ls m:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Tuple{+g, r}:
      +c = Nat.add(a, Sl.Slice.links(two))
      Sm.or.no(Zo.Zone.has(Sa.One.word(Nat.add(c, U32.to_nat(x))), At0(j)), Zo.Zones.have(Re.Link.zones(rest, a, two), At0(j)), has.move(True{}, 0, U32.to_nat(x), 1n, c, i, j, e, one.no(U32.to_nat(x), U32.to_nat(i), q => differ(x, i, Re.Told.links(), h, g, q))), links.same(rest, a, two, i, j, e, h, r))

def control.same(+a: Nat, +two: Nat, +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)) : Nat}, +h: Yes(Re.Told.has(Re.Told.links(), i))) -> No(Zo.Zones.have(Sa.Control(a, two), At0(j))):
  +c = Nat.add(a, Sl.Slice.links(two))
  +z = {[Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)}] : Zo.Zones()}
  app(z, Moved(Rel(), c), At0(j), V.out(z, j, 0n, c, (Inr{(K.le.of_zero(Nat.add(a, 6n)), low.end(a, two))}, Unit{}), Inr{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(c, U32.to_nat(i)), e) : Gc.Le(c, _); K.le.add(c, U32.to_nat(i)))}), moved(Rel(), c, i, j, e, told.rel(i, h)))

# the zones in the memory and the arrays hold no word of control
def spots.no(ps: Re.Spots(), +j: U32) -> No(Zo.Zones.have(Sa.Spots(ps), At0(j))):
  match ps:
    case Nil{}:
      {==}
    case Con{Gc.Spot{_, _}, +rest}:
      spots.no(rest, j)

def recs.no(rs: Re.Recs(), +j: U32) -> No(Zo.Zones.have(Re.Rec.zones(rs), At0(j))):
  match rs:
    case Nil{}:
      {==}
    case Con{Re.Rec{_, _, _}, +rest}:
      recs.no(rest, j)

def arrays.no(l: Nat, +j: U32) -> No(Zo.Zones.have(Sa.Arrays(l), At0(j))):
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

# LEMMA: a word that the state names, of the slice of l, is in no zone
def same(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: Links(), +gone: Re.Spots(), +i: U32, +j: U32, +t: Yes(Re.Told.has(Re.Told.links(), i)), +m: Re.Links.miss(ls), +e: {U32.to_nat(j) == Nat.add(Nat.add(Nat.mul(l, Sl.Slice.size(N.Prog.two(g))), Sl.Slice.links(N.Prog.two(g))), U32.to_nat(i)) : Nat}) -> No(Tt.Writes(Re.Zones(g, l, cs, rs, ls, gone), 0, j)):
  +two = N.Prog.two(g)
  +a = Nat.mul(l, Sl.Slice.size(two))
  +last = Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))
  +z5 = List.append(&2, Zo.Zone, Sa.Spots(gone), last)
  +z4 = List.append(&2, Zo.Zone, Sa.Arrays(l), z5)
  +z3 = List.append(&2, Zo.Zone, Re.Rec.zones(rs), z4)
  app(Sa.Control(a, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, a, two), z3), At0(j), control.same(a, two, i, j, e, t), app(Re.Link.zones(ls, a, two), z3, At0(j), links.same(ls, a, two, i, j, e, t, m), app(Re.Rec.zones(rs), z4, At0(j), recs.no(rs, j),
    app(Sa.Arrays(l), z5, At0(j), arrays.no(l, j), app(Sa.Spots(gone), last, At0(j), spots.no(gone, j), spots.no(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), j))))))

# A word of any lane
# ------------------

# the word i behind the machine of the lane k
def Raw(+k: Nat, +two: Nat, +i: U32) -> U32:
  U32.add(Gr.U(Nat.mul(k, Sl.Slice.size(two))), Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i))))

def read.if(q: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: Links(), +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Nat, +i: U32, +e: {Nat.is_eq(k, l) == q : Bool}, +t: Yes(Re.Told.has(Re.Told.links(), i)), +miss: Re.Links.miss(ls), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hk: Gc.Le(1n+k, 64n),
  h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> Sp.Same(u, w, 0, Raw(k, N.Prog.two(g), i)):
  match q:
    case False{}:
      +two = N.Prog.two(g)
      +p = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
      +hp = Sl.link.word(two, U32.to_nat(i), told.low(i, t))
      V.word(g, l, rs, ls, gone, cs, u, w, k, p, fine, room, hk, e, hp, h)
    case True{}:
      +two = N.Prog.two(g)
      +p = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
      +hp = Sl.link.word(two, U32.to_nat(i), told.low(i, t))
      +kl = K.eq.nat(k, l, e)
      +a = Nat.mul(k, Sl.Slice.size(two))
      +j = Raw(k, two, i)
      Pl.keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w, 0, j, same(g, l, cs, rs, ls, gone, i, j, t, miss, (%kl : {U32.to_nat(j) == Nat.add(Nat.add(Nat.mul(_, Sl.Slice.size(two)), Sl.Slice.links(two)), U32.to_nat(i)) : Nat};
        Equal.trans(Nat, U32.to_nat(j), Nat.add(a, p), Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), V.here(k, two, p, V.places.fit(k, two, p, hk, hp, V.fits(two, room))), Equal.sym(Nat, Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), Nat.add(a, p), K.add.assoc(a, Sl.Slice.links(two), U32.to_nat(i)))))), h, {==})

# LEMMA. The word itself, and the size of control
def read(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: Links(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +miss: Re.Links.miss(ls), +k: Nat, +i: U32, +hk: Gc.Le(1n+k, 64n), +t: Yes(Re.Told.has(Re.Told.links(), i))) -> Sp.Same(u, w, 0, Raw(k, N.Prog.two(g), i)):
  match st:
    case Tuple{Tuple{_, room}, Tuple{keep, Tuple{_, Tuple{_, Tuple{fine, _}}}}}:
      read.if(Nat.is_eq(k, l), g, l, rs, ls, gone, cs, u, w, k, i, {==}, t, miss, fine, room, hk, keep)

def link.nat(+two: Nat, +i: U32) -> {U32.add(Gr.U(Sl.Slice.links(two)), i) == Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i))) : U32}:
  %Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i))), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(U32.to_nat(i))), Gr.nat(Sl.Slice.links(two), U32.to_nat(i))) : {U32.add(Gr.U(Sl.Slice.links(two)), i) == _ : U32}
  Equal.cong(U32, U32, c => U32.add(Gr.U(Sl.Slice.links(two)), c), i, Gr.U(U32.to_nat(i)), Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Pc.u.to(i)))

# LEMMA, for the first lane, whose slice starts at 0
def first(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: Links(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +miss: Re.Links.miss(ls), +i: U32, +x: U32, +t: Yes(Re.Told.has(Re.Told.links(), i)), h: S.Link.is(u, N.Prog.two(g), i, x)) -> S.Link.is(w, N.Prog.two(g), i, x):
  +two = N.Prog.two(g)
  +j = U32.add(Gr.U(Sl.Slice.links(two)), i)
  +e = {Equal.trans(U32, Raw(0n, two, i), Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i))), j, Gr.zero.l(Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i)))), Equal.sym(U32, j, Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i))), link.nat(two, i))) : {Raw(0n, two, i) == j : U32}}
  Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, j), Me.Read(u, 0, j), Some{x}, V.same.read(u, w, 0, j, (%e : Sp.Same(u, w, 0, _); read(g, l, rs, ls, gone, cs, cs2, u, w, st, miss, 0n, i, {==}, t))), h)

def small(+two: Nat, +r: Re.Room(two)) -> Sw.Small(two):
  +z = Sl.Slice.size(two)
  +l = K.le.add(z, Nat.mul(63n, z))
  (Nm.fits.le(Nu.n32(), z, Nat.mul(64n, z), l, V.fits(two, r)), Nm.fits.le(Nu.n30(), z, Nat.mul(64n, z), l, r))

def size(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, h: Sp.Same(u, w, 0, j)) -> {W.Size(w, 0) == W.Size(u, 0) : Maybe<&2, U32>}:
  match h:
    case Tuple{_, e}:
      e

# the word i behind the machine, as the lane k sees it
def seen(+k: Nat, +two: Nat, +i: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +hi: Gc.Le(1n+U32.to_nat(i), 128n), a: Sc.Words.same(Sl.Slice.size(two), v, bs, Gr.U(Nat.mul(k, Sl.Slice.size(two))))) -> {S.Link(v, two, i) == Me.Read(bs, 0, Raw(k, two, i)) : Maybe<&2, U32>}:
  +p = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), i), Gr.U(p), link.nat(two, i)) : {Me.Read(v, 0, _) == Me.Read(bs, 0, Raw(k, two, i)) : Maybe<&2, U32>}
  Sc.words.at(Sl.Slice.size(two), v, bs, Gr.U(Nat.mul(k, Sl.Slice.size(two))), p, K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, U32.to_nat(i), hi)), a)

def link.of(+k: Nat, +two: Nat, +i: U32, +x: U32, +u: Mm.Buffers, +w: Mm.Buffers, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +s: Sp.Same(u, w, 0, Raw(k, two, i)), +v: Mm.Buffers, +a: Sc.Words.same(Sl.Slice.size(two), v, u, Gr.U(Nat.mul(k, Sl.Slice.size(two)))), +b: S.Link.is(v, two, i, x), q: Sigma<&2, &2, Mm.Buffers, y => Sw.View.of(w, k, two, y)>) -> N.Lane.link(w, two, k, i, x):
  match q:
    case Tuple{+y, Tuple{+c, d}}:
      +j = Raw(k, two, i)
      (y, ((c, d), K.trans3(Maybe<&2, U32>, S.Link(y, two, i), Me.Read(w, 0, j), Me.Read(u, 0, j), Some{x}, seen(k, two, i, y, w, hi, c), V.same.read(u, w, 0, j, s), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, j), S.Link(v, two, i), Some{x}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, i), Me.Read(u, 0, j), seen(k, two, i, v, u, hi, a)), b))))

def lane.view(+k: Nat, +two: Nat, +i: U32, +x: U32, +u: Mm.Buffers, +w: Mm.Buffers, +sm: Sw.Small(two), +hi: Gc.Le(1n+U32.to_nat(i), 128n), +s: Sp.Same(u, w, 0, Raw(k, two, i)), h: N.Lane.link(u, two, k, i, x)) -> N.Lane.link(w, two, k, i, x):
  match h:
    case Tuple{+v, Tuple{Tuple{+a, +d}, b}}:
      link.of(k, two, i, x, u, w, hi, s, v, a, b, Sw.view.move(k, two, v, u, w, sm, (a, d), size(u, w, Raw(k, two, i), s)))

def room.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: Links(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> Re.Room(N.Prog.two(g)):
  match st:
    case Tuple{Tuple{_, r}, _}:
      r

# LEMMA, for any lane k, l itself too
def lane.link(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: Links(), +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +miss: Re.Links.miss(ls), +k: Nat, +i: U32, +x: U32, +hk: Gc.Le(1n+k, 64n), +t: Yes(Re.Told.has(Re.Told.links(), i)), h: N.Lane.link(u, N.Prog.two(g), k, i, x)) -> N.Lane.link(w, N.Prog.two(g), k, i, x):
  lane.view(k, N.Prog.two(g), i, x, u, w, small(N.Prog.two(g), room.of(g, l, rs, ls, gone, cs, cs2, u, w, st)), told.low(i, t), read(g, l, rs, ls, gone, cs, cs2, u, w, st, miss, k, i, hk, t), h)
