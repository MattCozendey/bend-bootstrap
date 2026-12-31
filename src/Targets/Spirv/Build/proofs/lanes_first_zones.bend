# The words that the first lane writes when it decides are in zones of its own
# ============================================================================
#
# Rest of ./lanes_owner_steps.bend lists the places. Here each is in a zone of ./lanes_rest.bend, for the lane 0: with the words behind the machine that it writes beside those of Save.code (Links). The watched frames are in its memory:
# that these two words are in a zone is a premise.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_writes.bend as Kw
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/operand.bend as Op
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_now.bend as N
import ./lanes_own_view.bend as O
import ./lanes_owner_steps.bend as Os
import ./lanes_owner_writes.bend as Lw
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the words behind the machine
def Links() -> Us():
  [49, 55, 57, 80, 81, 84, 87, 89, 100, 101, 106, 123, 65, 67, 69, 71, 73, 75, 77, 79]

# Lists of zones
# --------------

def or.l(a: Bool, +b: Bool, h: Yes(a)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(False{} || b), h)

def or.r(a: Bool, +b: Bool, h: Yes(b)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def left.if(q: Bool, +rest: Zo.Zones(), +ys: Zo.Zones(), +t: T.Touch, h: Yes(q || Zo.Zones.have(rest, t)), f: Yes(Zo.Zones.have(rest, t)) -> Yes(Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), t))) -> Yes(q || Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), t)):
  match q:
    case True{}:
      {==}
    case False{}:
      f(h)

def have.left(xs: Zo.Zones(), +ys: Zo.Zones(), +t: T.Touch, h: Yes(Zo.Zones.have(xs, t))) -> Yes(Zo.Zones.have(List.append(&2, Zo.Zone, xs, ys), t)):
  match xs:
    case Nil{}:
      K.ff(Yes(Zo.Zones.have(ys, t)), h)
    case Con{+x, +rest}:
      left.if(Zo.Zone.has(x, t), rest, ys, t, h, z => have.left(rest, ys, t, z))

def have.right(xs: Zo.Zones(), +ys: Zo.Zones(), +t: T.Touch, h: Yes(Zo.Zones.have(ys, t))) -> Yes(Zo.Zones.have(List.append(&2, Zo.Zone, xs, ys), t)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      or.r(Zo.Zone.has(x, t), Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), t), have.right(rest, ys, t, h))

# A link of the first lane
# ------------------------

def at(+two: Nat, +d: U32) -> {Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(d))) == U32.add(U32.add(Lw.Rel(two), 0), d) : U32}:
  %Equal.sym(U32, U32.add(Lw.Rel(two), 0), Lw.Rel(two), Gr.zero(Lw.Rel(two))) : {Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(d))) == U32.add(_, d) : U32}
  (%Ar.as.nat(d) : {Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(d))) == U32.add(Lw.Rel(two), _) : U32}; Gr.nat(Sl.Slice.links(two), U32.to_nat(d)))

def small(+two: Nat, +n: Nat, +h: Li.Le(1n+n, 128n), sm: Sw.Small(two)) -> {Nu.fits(Nm.n32(), Nat.add(Sl.Slice.links(two), n)) == True{} : Bool}:
  match sm:
    case (+f, _):
      +a = Nat.add(Sl.Slice.links(two), n)
      Nu.fits.le(Nm.n32(), a, Sl.Slice.size(two), K.le.trans(a, 1n+a, Sl.Slice.size(two), K.le.right(1n, a), Sl.link.word(two, n, h)), f)

# one word, by its number
def one(+n: Nat, +i: U32, +e: {U32.to_nat(i) == n : Nat}) -> Yes(Zo.Zone.has(Sa.One.word(n), T.Touch{True{}, 0, i})):
  %Equal.sym(Nat, U32.to_nat(i), n, e) : {Nat.is_le(n, _) && Nat.is_lt(_, Nat.add(n, 1n)) == True{} : Bool}
  K.and.i(Nat.is_le(n, n), Nat.is_lt(n, Nat.add(n, 1n)), K.le.refl(n), K.le.lt(n, Nat.add(n, 1n), (%Equal.sym(Nat, Nat.add(n, 1n), 1n+n, Li.lineq([n], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, {==})) : Gc.Le(1n+n, _); K.le.refl(1n+n))))

def link(+two: Nat, +d: U32, +i: U32, +sm: Sw.Small(two), +hd: Li.Le(1n+U32.to_nat(d), 128n), +e: {i == U32.add(U32.add(Lw.Rel(two), 0), d) : U32}) -> Yes(Zo.Zone.has(Sa.One.word(Nat.add(Nat.add(0n, Sl.Slice.links(two)), U32.to_nat(d))), T.Touch{True{}, 0, i})):
  +n = Nat.add(Sl.Slice.links(two), U32.to_nat(d))
  one(n, i, (%Equal.sym(U32, i, Gr.U(n), Equal.trans(U32, i, U32.add(U32.add(Lw.Rel(two), 0), d), Gr.U(n), e, Equal.sym(U32, Gr.U(n), U32.add(U32.add(Lw.Rel(two), 0), d), at(two, d)))) : {U32.to_nat(_) == n : Nat}; Nu.fits.eq(Nm.n32(), n, small(two, U32.to_nat(d), hd, sm))))

def Shorts(ds: Us()) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      Gc.And(Li.Le(1n+U32.to_nat(d), 128n), Shorts(rest))

# LEMMA. A word of ds is in the zones of ds
def links(ds: Us(), +two: Nat, +i: U32, +sm: Sw.Small(two), s: Shorts(ds), h: Kn.Has(ds, i, U32.add(Lw.Rel(two), 0))) -> Yes(Zo.Zones.have(Re.Link.zones(ds, 0n, two), T.Touch{True{}, 0, i})):
  match ds s h:
    case Nil{} _ n:
      Empty.absurd(Yes(Zo.Zones.have(Re.Link.zones(Nil{}, 0n, two), T.Touch{True{}, 0, i})), n)
    case Con{+d, +rest} Tuple{+a, _} Inl{+e}:
      or.l(Zo.Zone.has(Sa.One.word(Nat.add(Nat.add(0n, Sl.Slice.links(two)), U32.to_nat(d))), T.Touch{True{}, 0, i}), Zo.Zones.have(Re.Link.zones(rest, 0n, two), T.Touch{True{}, 0, i}), link(two, d, i, sm, a, e))
    case Con{+d, +rest} Tuple{_, more} Inr{r}:
      or.r(Zo.Zone.has(Sa.One.word(Nat.add(Nat.add(0n, Sl.Slice.links(two)), U32.to_nat(d))), T.Touch{True{}, 0, i}), Zo.Zones.have(Re.Link.zones(rest, 0n, two), T.Touch{True{}, 0, i}), links(rest, two, i, sm, more, r))

# The words of control before the links
# -------------------------------------

def Low.first(+two: Nat) -> Zo.Zone:
  Zo.Zone{True{}, 0, 6n, Nat.sub(Sl.Slice.links(two), 6n)}

def low.start(+two: Nat, +i: U32, h: Kn.Has([30, 34, 38], i, 0)) -> Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, i})):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 30, e) : Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, _}))
      {==}
    case Inr{Inl{+e}}:
      %Equal.sym(U32, i, 34, e) : Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, _}))
      {==}
    case Inr{Inr{Inl{+e}}}:
      %Equal.sym(U32, i, 38, e) : Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, _}))
      {==}
    case Inr{Inr{Inr{n}}}:
      Empty.absurd(Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, i})), n)

def low.save(+two: Nat, +i: U32, h: Kn.Has([6, 7, 8, 9, 10], i, 0)) -> Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, i})):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, i, 6, e) : Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, _}))
      {==}
    case Inr{Inl{+e}}:
      %Equal.sym(U32, i, 7, e) : Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, _}))
      {==}
    case Inr{Inr{Inl{+e}}}:
      %Equal.sym(U32, i, 8, e) : Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, _}))
      {==}
    case Inr{Inr{Inr{Inl{+e}}}}:
      %Equal.sym(U32, i, 9, e) : Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, _}))
      {==}
    case Inr{Inr{Inr{Inr{Inl{+e}}}}}:
      %Equal.sym(U32, i, 10, e) : Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, _}))
      {==}
    case Inr{Inr{Inr{Inr{Inr{n}}}}}:
      Empty.absurd(Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, i})), n)

# Every place
# -----------

# control, the links, and the zones of the memory
def Zones(+two: Nat, +more: Zo.Zones()) -> Zo.Zones():
  List.append(&2, Zo.Zone, Sa.Control(0n, two), List.append(&2, Zo.Zone, Re.Link.zones(Links(), 0n, two), more))

def In(+zs: Zo.Zones(), +b: U32, +i: U32) -> Data:
  Yes(Tt.Writes(zs, b, i))

# the two words of the watched frames that Top writes. a: where they end
def Frames(+a: U32, +more: Zo.Zones()) -> Data:
  Gc.And(In(more, 1, U32.add(U32.add(Op.Right(a, 2n), 0), U32.sub(0, 1920))), In(more, 1, U32.add(U32.add(Op.Right(a, 2n), 0), U32.sub(0, 2))))

def frames(+a: U32, +more: Zo.Zones(), +i: U32, f: Frames(a, more), h: Kn.Has([U32.sub(0, 1920), U32.sub(0, 2)], i, U32.add(Op.Right(a, 2n), 0))) -> In(more, 1, i):
  match f h:
    case Tuple{f0, _} Inl{+e}:
      %Equal.sym(U32, i, U32.add(U32.add(Op.Right(a, 2n), 0), U32.sub(0, 1920)), e) : In(more, 1, _)
      f0
    case Tuple{_, f1} Inr{Inl{+e}}:
      %Equal.sym(U32, i, U32.add(U32.add(Op.Right(a, 2n), 0), U32.sub(0, 2)), e) : In(more, 1, _)
      f1
    case Tuple{_, _} Inr{Inr{n}}:
      Empty.absurd(In(more, 1, i), n)

def Starts() -> Us():
  [49, 55, 57, 80, 81, 84, 87, 89, 100, 101, 106, 123]

def Phases() -> Us():
  [65, 67, 69, 71, 73, 75, 77, 79]

def Saves() -> Us():
  [20, 21, 22, 44, 45, 103]

def Last.zone(+two: Nat) -> Zo.Zones():
  [Zo.Zone{True{}, 0, Nat.add(Nat.add(0n, Sl.Slice.links(two)), 96n), 4n}]

# the links in both
def of.links(+two: Nat, +more: Zo.Zones(), +i: U32, h: Yes(Zo.Zones.have(Re.Link.zones(Links(), 0n, two), T.Touch{True{}, 0, i}))) -> In(Zones(two, more), 0, i):
  +t = {T.Touch{True{}, 0, i} : T.Touch}
  have.right(Sa.Control(0n, two), List.append(&2, Zo.Zone, Re.Link.zones(Links(), 0n, two), more), t, have.left(Re.Link.zones(Links(), 0n, two), more, t, h))

def of.low(+two: Nat, +more: Zo.Zones(), +i: U32, h: Yes(Zo.Zone.has(Low.first(two), T.Touch{True{}, 0, i}))) -> In(Zones(two, more), 0, i):
  +t = {T.Touch{True{}, 0, i} : T.Touch}
  +rest = {List.append(&2, Zo.Zone, Re.Link.zones(Saves(), 0n, two), Last.zone(two)) : Zo.Zones()}
  have.left(Con{Low.first(two), rest}, List.append(&2, Zo.Zone, Re.Link.zones(Links(), 0n, two), more), t, or.l(Zo.Zone.has(Low.first(two), t), Zo.Zones.have(rest, t), h))

def of.save(+two: Nat, +more: Zo.Zones(), +i: U32, h: Yes(Zo.Zones.have(Re.Link.zones(Saves(), 0n, two), T.Touch{True{}, 0, i}))) -> In(Zones(two, more), 0, i):
  +t = {T.Touch{True{}, 0, i} : T.Touch}
  +rest = {List.append(&2, Zo.Zone, Re.Link.zones(Saves(), 0n, two), Last.zone(two)) : Zo.Zones()}
  have.left(Con{Low.first(two), rest}, List.append(&2, Zo.Zone, Re.Link.zones(Links(), 0n, two), more), t, or.r(Zo.Zone.has(Low.first(two), t), Zo.Zones.have(rest, t), have.left(Re.Link.zones(Saves(), 0n, two), Last.zone(two), t, h)))

def of.more(+two: Nat, +more: Zo.Zones(), +b: U32, +i: U32, h: In(more, b, i)) -> In(Zones(two, more), b, i):
  +t = {T.Touch{True{}, b, i} : T.Touch}
  have.right(Sa.Control(0n, two), List.append(&2, Zo.Zone, Re.Link.zones(Links(), 0n, two), more), t, have.right(Re.Link.zones(Links(), 0n, two), more, t, h))

def shorts() -> K.P2(Shorts(Starts()), K.P2(Shorts(Phases()), Shorts(Saves()))):
  (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def starts(+two: Nat, +i: U32, h: Yes(Zo.Zones.have(Re.Link.zones(Starts(), 0n, two), T.Touch{True{}, 0, i}))) -> Yes(Zo.Zones.have(Re.Link.zones(Links(), 0n, two), T.Touch{True{}, 0, i})):
  have.left(Re.Link.zones(Starts(), 0n, two), Re.Link.zones(Phases(), 0n, two), T.Touch{True{}, 0, i}, h)

def phases(+two: Nat, +i: U32, h: Yes(Zo.Zones.have(Re.Link.zones(Phases(), 0n, two), T.Touch{True{}, 0, i}))) -> Yes(Zo.Zones.have(Re.Link.zones(Links(), 0n, two), T.Touch{True{}, 0, i})):
  have.right(Re.Link.zones(Starts(), 0n, two), Re.Link.zones(Phases(), 0n, two), T.Touch{True{}, 0, i}, h)

def s1() -> Shorts(Starts()):
  K.p2.fst(Shorts(Starts()), K.P2(Shorts(Phases()), Shorts(Saves())), shorts())

def s2() -> Shorts(Phases()):
  K.p2.fst(Shorts(Phases()), Shorts(Saves()), K.p2.snd(Shorts(Starts()), K.P2(Shorts(Phases()), Shorts(Saves())), shorts()))

def s3() -> Shorts(Saves()):
  K.p2.snd(Shorts(Phases()), Shorts(Saves()), K.p2.snd(Shorts(Starts()), K.P2(Shorts(Phases()), Shorts(Saves())), shorts()))

# LEMMA. a: where the watched frames end
def place(+two: Nat, +a: U32, +more: Zo.Zones(), +b: U32, +i: U32, +sm: Sw.Small(two), +f: Frames(a, more), h: Kw.At(Os.Rest(), b, i, Lw.Symbols(Lw.Rel(two), a))) -> In(Zones(two, more), b, i):
  match h:
    case Inl{(+e, g)}:
      %Equal.sym(U32, b, 0, e) : In(Zones(two, more), _, i)
      of.low(two, more, i, low.start(two, i, g))
    case Inr{Inl{(+e, g)}}:
      %Equal.sym(U32, b, 0, e) : In(Zones(two, more), _, i)
      of.links(two, more, i, starts(two, i, links(Starts(), two, i, sm, s1(), g)))
    case Inr{Inr{Inl{(+e, g)}}}:
      %Equal.sym(U32, b, 0, e) : In(Zones(two, more), _, i)
      of.links(two, more, i, phases(two, i, links(Phases(), two, i, sm, s2(), g)))
    case Inr{Inr{Inr{Inl{(+e, g)}}}}:
      %Equal.sym(U32, b, 1, e) : In(Zones(two, more), _, i)
      of.more(two, more, 1, i, frames(a, more, i, f, g))
    case Inr{Inr{Inr{Inr{Inl{(+e, g)}}}}}:
      %Equal.sym(U32, b, 0, e) : In(Zones(two, more), _, i)
      of.low(two, more, i, low.save(two, i, g))
    case Inr{Inr{Inr{Inr{Inr{Inl{(+e, g)}}}}}}:
      %Equal.sym(U32, b, 0, e) : In(Zones(two, more), _, i)
      of.save(two, more, i, links(Saves(), two, i, sm, s3(), g))
    case Inr{Inr{Inr{Inr{Inr{Inr{n}}}}}}:
      Empty.absurd(In(Zones(two, more), b, i), n)

# The whole list
# --------------

def Notes(ps: List<&2, Kw.Put>) -> O.Ps():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Kw.Put{b, i, x}, rest}:
      Con{Nc.Note{b, i, x}, Notes(rest)}

def puts.of(n: Maybe<&2, Mm.Buffers>, +rest: List<&2, Kw.Put>, +u: Mm.Buffers, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => Kw.Puts(rest, z)) == Some{u} : O.Ms()}, f: @+z: Mm.Buffers -> {Kw.Puts(rest, z) == Some{u} : O.Ms()} -> {O.Puts(Notes(rest), z) == Some{u} : O.Ms()}) -> {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => O.Puts(Notes(rest), z)) == Some{u} : O.Ms()}:
  match n:
    case None{}:
      h
    case Some{+z}:
      f(z)(h)

def puts(ps: List<&2, Kw.Put>, +m: Mm.Buffers, +u: Mm.Buffers, h: {Kw.Puts(ps, m) == Some{u} : O.Ms()}) -> {O.Puts(Notes(ps), m) == Some{u} : O.Ms()}:
  match ps:
    case Nil{}:
      h
    case Con{Kw.Put{+b, +i, +x}, +rest}:
      puts.of(Me.Write(m, b, i, x), rest, u, h, +z => e => puts(rest, z, u, e))

def places(ps: List<&2, Kw.Put>, +two: Nat, +a: U32, +more: Zo.Zones(), +sm: Sw.Small(two), +f: Frames(a, more), h: Kw.Puts.in(ps, Os.Rest(), Lw.Symbols(Lw.Rel(two), a))) -> Sa.Puts.in(Notes(ps), Zones(two, more)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Kw.Put{+b, +i, +x}, +rest} Tuple{p, r}:
      (place(two, a, more, b, i, sm, f, p), places(rest, two, a, more, sm, f, r))

# LAW. The words of the pass and of Save.code, but those for the host
def from(+ps: List<&2, Kw.Put>, +two: Nat, +a: U32, +more: Zo.Zones(), +m: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +f: Frames(a, more), h: {Kw.Puts(ps, m) == Some{u} : O.Ms()}, i: Kw.Puts.in(ps, Os.Rest(), Lw.Symbols(Lw.Rel(two), a))) -> Sa.From(Zones(two, more), m, u):
  (Notes(ps), (puts(ps, m, u, h), places(ps, two, a, more, sm, f, i)))

# What ./lanes_rest.bend asks of these links: they are none of the boards and the banks, and the lane keeps what it still has to say
def fine() -> Re.Links.fine(Links()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))

def boards() -> Re.Links.boards(Links()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))
