# What the first lane writes when it decides, in two steps
# ========================================================
#
# When the first lane asks the host for its pieces again, it writes the words 0, 3 and 4 of control in the middle of the pass. By ../../Machine/proofs/writes_split.bend these can come last: first all other words of
# ./lanes_owner_writes.bend, then the words for the host. For any list of written words at the places of the pass and of Save.code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spots_far.bend as Sf
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_writes.bend as Kw
import ../../Machine/proofs/writes_split.bend as Ws
import ./lanes_owner_writes.bend as Lw

def Us() -> Data:
  List<&2, U32>

# the places without the words for the host
def Rest() -> Kw.Places():
  Con{Kw.Place{0, Nil{}, [30, 34, 38]}, List.append(&2, Kw.Place, [Kw.Place{0, [0], [49, 55, 57, 80, 81, 84, 87, 89, 100, 101, 106, 123]}], List.append(&2, Kw.Place, Lw.Marks.places(), List.append(&2, Kw.Place, Lw.Last.places(), Lw.Save.places())))}

# Words from the number 64 on are none of 0, 3 and 4
# --------------------------------------------------

def ne.if(q: Bool, +k: U32, +i: U32, +e: {U32.is_eq(k, i) == q : Bool}, +l: {U32.is_le(64, k) == False{} : Bool}, h: {U32.is_le(64, i) == True{} : Bool}) -> {Bool.not(q) == True{} : Bool}:
  match q:
    case True{}:
      K.ff(({Bool.not(True{}) == True{} : Bool}), Equal.trans(Bool, False{}, U32.is_le(64, k), True{}, Equal.sym(Bool, U32.is_le(64, k), False{}, l), (%Equal.sym(U32, k, i, Q.eq.of(k, i, e)) : {U32.is_le(64, _) == True{} : Bool}; h)))
    case False{}:
      {==}

def far.one(+k: U32, +i: U32, +l: {U32.is_le(64, k) == False{} : Bool}, h: {U32.is_le(64, i) == True{} : Bool}) -> Ws.Far(0, k, 0, i):
  %Equal.sym(Bool, Bool.not(U32.is_eq(k, i)), True{}, ne.if(U32.is_eq(k, i), k, i, {==}, l, h)) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.or(_, Bool.and(Bool.not(True{}), Bool.not(True{})))) == True{} : Bool}
  {==}

def off.high(+i: U32, +h: {U32.is_le(64, i) == True{} : Bool}) -> Ws.Off(0, i):
  (far.one(0, i, {==}, h), (far.one(3, i, {==}, h), far.one(4, i, {==}, h)))

# a link
def high(+two: Nat, +n: Nat, +hn: Li.Le(1n+n, 128n), sm: Sw.Small(two)) -> {U32.is_le(64, U32.add(U32.add(Lw.Rel(two), 0), Gr.U(n))) == True{} : Bool}:
  match sm:
    case (+g, _):
      +a = Nat.add(Sl.Slice.links(two), n)
      +l = {Sl.link.word(two, n, hn) : Li.Le(1n+a, Sl.Slice.size(two))}
      %Equal.sym(U32, U32.add(Lw.Rel(two), 0), Lw.Rel(two), Gr.zero(Lw.Rel(two))) : {U32.is_le(64, U32.add(_, Gr.U(n))) == True{} : Bool}
      %Gr.nat(Sl.Slice.links(two), n) : {U32.is_le(64, _) == True{} : Bool}
      Sf.le(64n, a, {==}, Nu.fits.le(Nm.n32(), a, Sl.Slice.size(two), K.lt.weak(a, Sl.Slice.size(two), K.le.lt(a, Sl.Slice.size(two), l)), g), K.le.trans(64n, Sl.Slice.links(two), a, {==}, K.le.add(Sl.Slice.links(two), n)))

# all these links
def Highs(ds: Us(), +s: U32) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      Gc.And({U32.is_le(64, U32.add(s, d)) == True{} : Bool}, Highs(rest, s))

def has.off(ds: Us(), +i: U32, +s: U32, +b: U32, +e: {b == 0 : U32}, hs: Highs(ds, s), h: Kn.Has(ds, i, s)) -> Ws.Off(b, i):
  match ds hs h:
    case Nil{} _ n:
      Empty.absurd(Ws.Off(b, i), n)
    case Con{+d, +rest} Tuple{+a, _} Inl{+f}:
      %Equal.sym(U32, b, 0, e) : Ws.Off(_, i)
      off.high(i, (%Equal.sym(U32, i, U32.add(s, d), f) : {U32.is_le(64, _) == True{} : Bool}; a))
    case Con{+d, +rest} Tuple{_, r} Inr{g}:
      has.off(rest, i, s, b, e, r, g)

def one.high(+two: Nat, +n: Nat, +d: U32, +e: {Gr.U(n) == d : U32}, +hn: Li.Le(1n+n, 128n), +sm: Sw.Small(two)) -> {U32.is_le(64, U32.add(U32.add(Lw.Rel(two), 0), d)) == True{} : Bool}:
  %e : {U32.is_le(64, U32.add(U32.add(Lw.Rel(two), 0), _)) == True{} : Bool}
  high(two, n, hn, sm)

def start.high(+two: Nat, +sm: Sw.Small(two)) -> Highs([49, 55, 57, 80, 81, 84, 87, 89, 100, 101, 106, 123], U32.add(Lw.Rel(two), 0)):
  (one.high(two, 49n, 49, {==}, {==}, sm), (one.high(two, 55n, 55, {==}, {==}, sm), (one.high(two, 57n, 57, {==}, {==}, sm), (one.high(two, 80n, 80, {==}, {==}, sm), (one.high(two, 81n, 81, {==}, {==}, sm), (one.high(two, 84n, 84, {==}, {==}, sm), (one.high(two, 87n, 87, {==}, {==}, sm), (one.high(two, 89n, 89, {==}, {==}, sm), (one.high(two, 100n, 100, {==}, {==}, sm), (one.high(two, 101n, 101, {==}, {==}, sm), (one.high(two, 106n, 106, {==}, {==}, sm), (one.high(two, 123n, 123, {==}, {==}, sm), Unit{}))))))))))))

def marks.high(+two: Nat, +sm: Sw.Small(two)) -> Highs([65, 67, 69, 71, 73, 75, 77, 79], U32.add(Lw.Rel(two), 0)):
  (one.high(two, 65n, 65, {==}, {==}, sm), (one.high(two, 67n, 67, {==}, {==}, sm), (one.high(two, 69n, 69, {==}, {==}, sm), (one.high(two, 71n, 71, {==}, {==}, sm), (one.high(two, 73n, 73, {==}, {==}, sm), (one.high(two, 75n, 75, {==}, {==}, sm), (one.high(two, 77n, 77, {==}, {==}, sm), (one.high(two, 79n, 79, {==}, {==}, sm), Unit{}))))))))

def save.high(+two: Nat, +sm: Sw.Small(two)) -> Highs([20, 21, 22, 44, 45, 103], U32.add(Lw.Rel(two), 0)):
  (one.high(two, 20n, 20, {==}, {==}, sm), (one.high(two, 21n, 21, {==}, {==}, sm), (one.high(two, 22n, 22, {==}, {==}, sm), (one.high(two, 44n, 44, {==}, {==}, sm), (one.high(two, 45n, 45, {==}, {==}, sm), (one.high(two, 103n, 103, {==}, {==}, sm), Unit{}))))))

def low.off(+b: U32, +i: U32, +d: U32, +e: {b == 0 : U32}, +f: {i == d : U32}, h: Ws.Off(0, d)) -> Ws.Off(b, i):
  %Equal.sym(U32, b, 0, e) : Ws.Off(_, i)
  %Equal.sym(U32, i, d, f) : Ws.Off(0, _)
  h

# the words of control in Owner.start
def start.word(+b: U32, +i: U32, +e: {b == 0 : U32}, h: Kn.Has([0, 3, 4, 30, 34, 38], i, 0)) -> Gc.Alt(Ws.Host(b, i), Gc.And(Ws.Off(b, i), Kn.Has([30, 34, 38], i, 0))):
  match h:
    case Inl{+f}:
      Inl{(e, Inl{f})}
    case Inr{Inl{+f}}:
      Inl{(e, Inr{Inl{f}})}
    case Inr{Inr{Inl{+f}}}:
      Inl{(e, Inr{Inr{f}})}
    case Inr{Inr{Inr{Inl{+f}}}}:
      Inr{(low.off(b, i, 30, e, f, ({==}, ({==}, {==}))), Inl{f})}
    case Inr{Inr{Inr{Inr{Inl{+f}}}}}:
      Inr{(low.off(b, i, 34, e, f, ({==}, ({==}, {==}))), Inr{Inl{f}})}
    case Inr{Inr{Inr{Inr{Inr{Inl{+f}}}}}}:
      Inr{(low.off(b, i, 38, e, f, ({==}, ({==}, {==}))), Inr{Inr{Inl{f}}})}
    case Inr{Inr{Inr{Inr{Inr{Inr{n}}}}}}:
      Empty.absurd(Gc.Alt(Ws.Host(b, i), Gc.And(Ws.Off(b, i), Kn.Has([30, 34, 38], i, 0))), n)

def save.word(+b: U32, +i: U32, +e: {b == 0 : U32}, h: Kn.Has([6, 7, 8, 9, 10], i, 0)) -> Ws.Off(b, i):
  match h:
    case Inl{+f}:
      low.off(b, i, 6, e, f, ({==}, ({==}, {==})))
    case Inr{Inl{+f}}:
      low.off(b, i, 7, e, f, ({==}, ({==}, {==})))
    case Inr{Inr{Inl{+f}}}:
      low.off(b, i, 8, e, f, ({==}, ({==}, {==})))
    case Inr{Inr{Inr{Inl{+f}}}}:
      low.off(b, i, 9, e, f, ({==}, ({==}, {==})))
    case Inr{Inr{Inr{Inr{Inl{+f}}}}}:
      low.off(b, i, 10, e, f, ({==}, ({==}, {==})))
    case Inr{Inr{Inr{Inr{Inr{n}}}}}:
      Empty.absurd(Ws.Off(b, i), n)

# in the memory
def cell.off(+b: U32, +i: U32, +e: {b == 1 : U32}) -> Ws.Off(b, i):
  %Equal.sym(U32, b, 1, e) : Ws.Off(_, i)
  ({==}, ({==}, {==}))

# One word, and all
# -----------------

def Sorts(+two: Nat, +a: U32, +b: U32, +i: U32) -> Data:
  Either<&2, &2, Ws.Host(b, i), K.P2(Ws.Off(b, i), Kw.At(Rest(), b, i, Lw.Symbols(Lw.Rel(two), a)))>

def first.sorts(+two: Nat, +a: U32, +b: U32, +i: U32, +e: {b == 0 : U32}, h: Gc.Alt(Ws.Host(b, i), Gc.And(Ws.Off(b, i), Kn.Has([30, 34, 38], i, 0)))) -> Sorts(two, a, b, i):
  match h:
    case Inl{o}:
      Inl{o}
    case Inr{(o, g)}:
      Inr{(o, Inl{(e, g)})}

# LEMMA
def sorts(+two: Nat, +a: U32, +b: U32, +i: U32, +sm: Sw.Small(two), h: Kw.At(Lw.Places(), b, i, Lw.Symbols(Lw.Rel(two), a))) -> Sorts(two, a, b, i):
  match h:
    case Inl{(+e, g)}:
      first.sorts(two, a, b, i, e, start.word(b, i, e, g))
    case Inr{Inl{(+e, +g)}}:
      Inr{(has.off([49, 55, 57, 80, 81, 84, 87, 89, 100, 101, 106, 123], i, U32.add(Lw.Rel(two), 0), b, e, start.high(two, sm), g), Inr{Inl{(e, g)}})}
    case Inr{Inr{Inl{(+e, +g)}}}:
      Inr{(has.off([65, 67, 69, 71, 73, 75, 77, 79], i, U32.add(Lw.Rel(two), 0), b, e, marks.high(two, sm), g), Inr{Inr{Inl{(e, g)}}})}
    case Inr{Inr{Inr{Inl{(+e, +g)}}}}:
      Inr{(cell.off(b, i, e), Inr{Inr{Inr{Inl{(e, g)}}}})}
    case Inr{Inr{Inr{Inr{Inl{(+e, +g)}}}}}:
      Inr{(save.word(b, i, e, g), Inr{Inr{Inr{Inr{Inl{(e, g)}}}}})}
    case Inr{Inr{Inr{Inr{Inr{Inl{(+e, +g)}}}}}}:
      Inr{(has.off([20, 21, 22, 44, 45, 103], i, U32.add(Lw.Rel(two), 0), b, e, save.high(two, sm), g), Inr{Inr{Inr{Inr{Inr{Inl{(e, g)}}}}}})}
    case Inr{Inr{Inr{Inr{Inr{Inr{n}}}}}}:
      Empty.absurd(Sorts(two, a, b, i), n)

def sorted(ps: List<&2, Kw.Put>, +two: Nat, +a: U32, +sm: Sw.Small(two), h: Kw.Puts.in(ps, Lw.Places(), Lw.Symbols(Lw.Rel(two), a))) -> Ws.Sorted(ps, Rest(), Lw.Symbols(Lw.Rel(two), a)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Kw.Put{+b, +i, +x}, +rest} Tuple{p, r}:
      (sorts(two, a, b, i, sm, p), sorted(rest, two, a, sm, r))

# LAW
def steps(+two: Nat, +a: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), h: Kw.Wrote(Lw.Places(), Lw.Symbols(Lw.Rel(two), a), bs, cs)) -> Ws.Split(Rest(), Lw.Symbols(Lw.Rel(two), a), bs, cs):
  match h:
    case (+ps, (e, i)):
      Ws.split(ps, Rest(), Lw.Symbols(Lw.Rel(two), a), bs, cs, e, sorted(ps, two, a, sm, i))

# The status stays from the marks on
# ----------------------------------

def far.apart(p: Bool, q: Bool, h: {Bool.or(Bool.or(p, q), Bool.and(Bool.not(True{}), Bool.not(True{}))) == True{} : Bool}) -> {Bool.or(p, q) == True{} : Bool}:
  match p q:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      h

def three.off(+two: Nat, +a: U32, +b: U32, +i: U32, +sm: Sw.Small(two), h: Kw.At(Lw.Three(), b, i, Lw.Symbols(Lw.Rel(two), a))) -> Ws.Off(b, i):
  match h:
    case Inl{(+e, +g)}:
      has.off([65, 67, 69, 71, 73, 75, 77, 79], i, U32.add(Lw.Rel(two), 0), b, e, marks.high(two, sm), g)
    case Inr{Inl{(+e, +g)}}:
      cell.off(b, i, e)
    case Inr{Inr{Inl{(+e, +g)}}}:
      save.word(b, i, e, g)
    case Inr{Inr{Inr{Inl{(+e, +g)}}}}:
      has.off([20, 21, 22, 44, 45, 103], i, U32.add(Lw.Rel(two), 0), b, e, save.high(two, sm), g)
    case Inr{Inr{Inr{Inr{n}}}}:
      Empty.absurd(Ws.Off(b, i), n)

def off.offs(ps: List<&2, Kw.Put>, +two: Nat, +a: U32, +sm: Sw.Small(two), h: Kw.Puts.in(ps, Lw.Three(), Lw.Symbols(Lw.Rel(two), a))) -> Ws.All.off(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Kw.Put{+b, +i, +x}, +rest} Tuple{p, r}:
      (three.off(two, a, b, i, sm, p), off.offs(rest, two, a, sm, r))

def status.of(n: Maybe<&2, Mm.Buffers>, +b: U32, +i: U32, +x: U32, +rest: List<&2, Kw.Put>, +m: Mm.Buffers, +u: Mm.Buffers, +w: {Me.Write(m, b, i, x) == n : Maybe<&2, Mm.Buffers>}, +o: Ws.Far(0, 0, b, i), h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => Kw.Puts(rest, z)) == Some{u} : Maybe<&2, Mm.Buffers>},
    next: @+z: Mm.Buffers -> {Kw.Puts(rest, z) == Some{u} : Maybe<&2, Mm.Buffers>} -> {Me.Read(u, 0, 0) == Me.Read(z, 0, 0) : Maybe<&2, U32>}) -> {Me.Read(u, 0, 0) == Me.Read(m, 0, 0) : Maybe<&2, U32>}:
  match n:
    case None{}:
      K.none.some(Mm.Buffers, ({Me.Read(u, 0, 0) == Me.Read(m, 0, 0) : Maybe<&2, U32>}), u, h)
    case Some{+z}:
      Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(z, 0, 0), Me.Read(m, 0, 0), next(z)(h), W.other(m, b, i, x, z, 0, 0, w, far.apart(Bool.not(U32.is_eq(0, b)), Bool.not(U32.is_eq(0, i)), o)))

def status(ps: List<&2, Kw.Put>, +m: Mm.Buffers, +u: Mm.Buffers, h: {Kw.Puts(ps, m) == Some{u} : Maybe<&2, Mm.Buffers>}, o: Ws.All.off(ps)) -> {Me.Read(u, 0, 0) == Me.Read(m, 0, 0) : Maybe<&2, U32>}:
  match ps o:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, m, u, h) : {Me.Read(_, 0, 0) == Me.Read(m, 0, 0) : Maybe<&2, U32>}
      {==}
    case Con{Kw.Put{+b, +i, +x}, +rest} Tuple{Tuple{o0, _}, +r}:
      status.of(Me.Write(m, b, i, x), b, i, x, rest, m, u, {==}, o0, h, +z => e => status(rest, z, u, e, r))

# LEMMA. No part after Owner.start writes the status
def status.stays(+two: Nat, +a: U32, +m: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), h: Kw.Wrote(Lw.Three(), Lw.Symbols(Lw.Rel(two), a), m, u)) -> {Me.Read(u, 0, 0) == Me.Read(m, 0, 0) : Maybe<&2, U32>}:
  match h:
    case (+ps, (e, i)):
      status(ps, m, u, e, off.offs(ps, two, a, sm, i))
