# What another lane sees after the turn
# =====================================
#
# For ./lanes_rest.bend. LEMMA view: the turn of the lane l writes no word of the slice of the lane m. So m sees its own control as before, and the rest of the buffers as it is now. LEMMA whole: a buffer without a zone is the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lanes.bend as La
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_own_view.bend as O
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# A buffer without a zone
# -----------------------

def Free(zs: Zo.Zones(), +b: U32) -> Data:
  match zs:
    case Nil{}:
      Unit
    case Con{Zo.Zone{_, c, _, _}, rest}:
      Gc.And(No(U32.is_eq(b, c)), Free(rest, b))

def free.app(xs: Zo.Zones(), +ys: Zo.Zones(), +b: U32, h: Free(xs, b), g: Free(ys, b)) -> Free(List.append(&2, Zo.Zone, xs, ys), b):
  match xs h:
    case Nil{} _:
      g
    case Con{Zo.Zone{_, _, _, _}, +rest} Tuple{a, r}:
      (a, free.app(rest, ys, b, r, g))

def free.none(zs: Zo.Zones(), +b: U32, +i: U32, h: Free(zs, b)) -> No(Zo.Zones.have(zs, T.Touch{True{}, b, i})):
  match zs h:
    case Nil{} _:
      {==}
    case Con{Zo.Zone{+w, +c, +a, +n}, +rest} Tuple{x, r}:
      Me2.or.no(Zo.Zone.has(Zo.Zone{w, c, a, n}, T.Touch{True{}, b, i}), Zo.Zones.have(rest, T.Touch{True{}, b, i}),
        Me2.and.l(U32.is_eq(b, c), (Bool.not(True{}) || w) && (Nat.is_le(a, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(a, n))), x), free.none(rest, b, i, r))

def not.this(q: Bool, +zs: Zo.Zones(), +b: U32, +c: U32, +i: U32, +e: {U32.is_eq(b, c) == q : Bool}, +f: Free(zs, b), +h: {Tt.Writes(zs, c, i) == True{} : Bool}) -> No(q):
  match q:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Tt.Writes(zs, c, i), False{}, Equal.sym(Bool, Tt.Writes(zs, c, i), True{}, h), (%Q.eq.of(b, c, e) : No(Tt.Writes(zs, _, i)); free.none(zs, b, i, f)))

def mid(m: O.Ms(), +rest: O.Ps(), +z: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, +e: {Me.Write(z, b, i, x) == m : O.Ms()}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, k => O.Puts(rest, k)) == Some{u} : O.Ms()}, +o: No(U32.is_eq(c, b)),
  next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : O.Ms()} -> Sc.Buffer.same(u, k, c)) -> Sc.Buffer.same(u, z, c):
  match m:
    case None{}:
      K.none.some(Mm.Buffers, Sc.Buffer.same(u, z, c), u, h)
    case Some{+k}:
      Equal.trans(Mb(), Mm.Buffers.at(u, c), Mm.Buffers.at(k, c), Mm.Buffers.at(z, c), next(k)(h), Sc.buffer.keep(z, b, i, x, k, c, o, e))

def puts(ps: O.Ps(), +zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers, +c: U32, +f: Free(zs, c), h: {O.Puts(ps, z) == Some{u} : O.Ms()}, g: Sa.Puts.in(ps, zs)) -> Sc.Buffer.same(u, z, c):
  match ps g:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, z, u, h) : Sc.Buffer.same(_, z, c)
      {==}
    case Con{Nc.Note{+b, +i, +x}, +rest} Tuple{a, r}:
      mid(Me.Write(z, b, i, x), rest, z, u, b, i, x, c, {==}, h, not.this(U32.is_eq(c, b), zs, c, b, i, {==}, f, a), +k => q => puts(rest, zs, k, u, c, f, q, r))

def free.on(zs: Zo.Zones(), +b: U32, h: Free(zs, b)) -> No(Sa.Zones.on(zs, b)):
  match zs h:
    case Nil{} _:
      {==}
    case Con{Zo.Zone{_, +c, _, _}, +rest} Tuple{x, r}:
      Me2.or.no(U32.is_eq(b, c), Sa.Zones.on(rest, b), x, free.on(rest, b, r))

def alike(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +c: U32, +f: Free(zs, c), h: Sa.Like.at(zs, z, y, c)) -> Sc.Buffer.same(z, y, c):
  match h:
    case Inl{e}:
      e
    case Inr{Tuple{o, _}}:
      K.ff(Sc.Buffer.same(z, y, c), Equal.trans(Bool, False{}, Sa.Zones.on(zs, c), True{}, Equal.sym(Bool, Sa.Zones.on(zs, c), False{}, free.on(zs, c, f)), o))

# LEMMA. k: the contract has the buffer
def whole(+zs: Zo.Zones(), +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, +f: Free(zs, c), h: Sa.Keeps(zs, u, w), +k: {Sc.Buffer.is_known(c) == True{} : Bool}) -> Sc.Buffer.same(w, u, c):
  match h:
    case Tuple{+z, Tuple{+y, Tuple{l, Tuple{Tuple{+ps, Tuple{a, b}}, Tuple{+qs, Tuple{d, e}}}}}}:
      Equal.trans(Mb(), Mm.Buffers.at(w, c), Mm.Buffers.at(y, c), Mm.Buffers.at(u, c), puts(qs, zs, y, w, c, f, d, e), Equal.trans(Mb(), Mm.Buffers.at(y, c), Mm.Buffers.at(z, c), Mm.Buffers.at(u, c),
        Equal.sym(Mb(), Mm.Buffers.at(z, c), Mm.Buffers.at(y, c), alike(zs, z, y, c, f, Pl.like.pick(zs, z, y, c, k, l))), Equal.sym(Mb(), Mm.Buffers.at(u, c), Mm.Buffers.at(z, c), puts(ps, zs, z, u, c, f, a, b))))

# Control
# -------

# what the zones have of control is from the word lo to hi
def Low(zs: Zo.Zones(), +lo: Nat, +hi: Nat) -> Data:
  match zs:
    case Nil{}:
      Unit
    case Con{Zo.Zone{_, b, +a, +n}, rest}:
      Gc.And(Gc.Alt(No(U32.is_eq(0, b)), Gc.And(Gc.Le(lo, a), Gc.Le(Nat.add(a, n), hi))), Low(rest, lo, hi))

def low.app(xs: Zo.Zones(), +ys: Zo.Zones(), +lo: Nat, +hi: Nat, h: Low(xs, lo, hi), g: Low(ys, lo, hi)) -> Low(List.append(&2, Zo.Zone, xs, ys), lo, hi):
  match xs h:
    case Nil{} _:
      g
    case Con{Zo.Zone{_, _, _, _}, +rest} Tuple{a, r}:
      (a, low.app(rest, ys, lo, hi, r, g))

def out.one(+w: Bool, +b: U32, +a: Nat, +n: Nat, +j: Nat, +lo: Nat, +hi: Nat, h: Gc.Alt(No(U32.is_eq(0, b)), Gc.And(Gc.Le(lo, a), Gc.Le(Nat.add(a, n), hi))), g: Gc.Alt(Gc.Le(1n+j, lo), Gc.Le(hi, j))) ->
  No(U32.is_eq(0, b) && ((Bool.not(True{}) || w) && (Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))))):
  match h g:
    case Inl{e} _:
      Me2.and.l(U32.is_eq(0, b), (Bool.not(True{}) || w) && (Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))), e)
    case Inr{Tuple{x, y}} Inl{l}:
      Me2.and.r(U32.is_eq(0, b), (Bool.not(True{}) || w) && (Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))), Me2.and.r(Bool.not(True{}) || w, Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n)), Me2.and.l(Nat.is_le(a, j), Nat.is_lt(j, Nat.add(a, n)), Me2.no.le(a, j, K.le.trans(1n+j, lo, a, l, x)))))
    case Inr{Tuple{x, y}} Inr{l}:
      Me2.and.r(U32.is_eq(0, b), (Bool.not(True{}) || w) && (Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))), Me2.and.r(Bool.not(True{}) || w, Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n)), Me2.and.r(Nat.is_le(a, j), Nat.is_lt(j, Nat.add(a, n)), Me2.no.lt(j, Nat.add(a, n), K.le.trans(Nat.add(a, n), hi, j, y, l)))))

def out(zs: Zo.Zones(), +j: U32, +lo: Nat, +hi: Nat, h: Low(zs, lo, hi), +g: Gc.Alt(Gc.Le(1n+U32.to_nat(j), lo), Gc.Le(hi, U32.to_nat(j)))) -> No(Zo.Zones.have(zs, T.Touch{True{}, 0, j})):
  match zs h:
    case Nil{} _:
      {==}
    case Con{Zo.Zone{+w, +b, +a, +n}, +rest} Tuple{x, r}:
      Me2.or.no(Zo.Zone.has(Zo.Zone{w, b, a, n}, T.Touch{True{}, 0, j}), Zo.Zones.have(rest, T.Touch{True{}, 0, j}), out.one(w, b, a, n, U32.to_nat(j), lo, hi, x, g), out(rest, j, lo, hi, r, g))

# The zones of a turn
# -------------------

def low.spots(ps: Re.Spots(), +lo: Nat, +hi: Nat) -> Low(Sa.Spots(ps), lo, hi):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{_, _}, rest}:
      (Inl{{==}}, low.spots(rest, lo, hi))

def free.spots(ps: Re.Spots(), +b: U32, +e: No(U32.is_eq(b, 1))) -> Free(Sa.Spots(ps), b):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{_, _}, rest}:
      (e, free.spots(rest, b, e))

def low.recs(rs: Re.Recs(), +lo: Nat, +hi: Nat) -> Low(Re.Rec.zones(rs), lo, hi):
  match rs:
    case Nil{}:
      Unit{}
    case Con{Re.Rec{_, _, _}, rest}:
      (Inl{{==}}, low.recs(rest, lo, hi))

def free.recs(rs: Re.Recs(), +b: U32, +e: No(U32.is_eq(b, 1))) -> Free(Re.Rec.zones(rs), b):
  match rs:
    case Nil{}:
      Unit{}
    case Con{Re.Rec{_, _, _}, rest}:
      (e, free.recs(rest, b, e))

def low.arrays(l: Nat, +lo: Nat, +hi: Nat) -> Low(Sa.Arrays(l), lo, hi):
  match l:
    case 0n:
      (Inl{{==}}, Unit{})
    case 1n+_:
      Unit{}

def Hi(+a: Nat, +two: Nat) -> Nat:
  Nat.add(a, Sl.Slice.size(two))

def link.lo(+a: Nat, +two: Nat, +i: Nat) -> Gc.Le(a, Nat.add(Nat.add(a, Sl.Slice.links(two)), i)):
  Li.le([a, Sl.Slice.links(two), i], Nil{}, Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Unit{}, {==})

def link.hi(+a: Nat, +two: Nat, +i: Nat, +n: Nat, +h: Gc.Le(Nat.add(i, n), 128n)) -> Gc.Le(Nat.add(Nat.add(Nat.add(a, Sl.Slice.links(two)), i), n), Hi(a, two)):
  Li.le([a, Sl.Slice.links(two), i, n], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Li.E.k{128n}}], Li.E.a{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{3n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, (h, Unit{}), {==})

def link(+a: Nat, +two: Nat, +i: Nat, +n: Nat, +h: Gc.Le(Nat.add(i, n), 128n)) ->
  Gc.Alt(No(U32.is_eq(0, 0)), Gc.And(Gc.Le(a, Nat.add(Nat.add(a, Sl.Slice.links(two)), i)), Gc.Le(Nat.add(Nat.add(Nat.add(a, Sl.Slice.links(two)), i), n), Hi(a, two)))):
  Inr{(link.lo(a, two, i), link.hi(a, two, i, n, h))}

def low.control(+a: Nat, +two: Nat) -> Low(Sa.Control(a, two), a, Hi(a, two)):
  +m = Nat.mul(32n, two)
  (Inr{(Li.le([a], Nil{}, Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Unit{}, {==}), Li.le([a, m], Nil{}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.a{Li.E.k{122n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{256n}, Li.E.v{1n}}}, Unit{}, {==}))},
    (link(a, two, 20n, 1n, {==}), (link(a, two, 21n, 1n, {==}), (link(a, two, 22n, 1n, {==}), (link(a, two, 44n, 1n, {==}), (link(a, two, 45n, 1n, {==}), (link(a, two, 103n, 1n, {==}), (link(a, two, 96n, 4n, {==}), Unit{}))))))))

def low.links(ls: List<&2, U32>, +a: Nat, +two: Nat, h: Re.Links.fine(ls)) -> Low(Re.Link.zones(ls, a, two), a, Hi(a, two)):
  match ls h:
    case Nil{} _:
      Unit{}
    case Con{+i, +rest} Tuple{Tuple{k, _}, r}:
      (link(a, two, U32.to_nat(i), 1n, (%K.add.comm(1n, U32.to_nat(i)) : Gc.Le(_, 128n); k)), low.links(rest, a, two, r))

def free.links(ls: List<&2, U32>, +a: Nat, +two: Nat, +b: U32, +e: No(U32.is_eq(b, 0))) -> Free(Re.Link.zones(ls, a, two), b):
  match ls:
    case Nil{}:
      Unit{}
    case Con{+i, rest}:
      (e, free.links(rest, a, two, b, e))

def low.zones(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), h: Re.Links.fine(ls)) -> Low(Re.Zones(g, l, cs, rs, ls, gone), Nat.mul(l, Sl.Slice.size(N.Prog.two(g))), Hi(Nat.mul(l, Sl.Slice.size(N.Prog.two(g))), N.Prog.two(g))):
  +two = N.Prog.two(g)
  +a = Nat.mul(l, Sl.Slice.size(two))
  +hi = Hi(a, two)
  +own = Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))
  +z1 = List.append(&2, Zo.Zone, Sa.Spots(gone), own)
  +z2 = List.append(&2, Zo.Zone, Sa.Arrays(l), z1)
  +z3 = List.append(&2, Zo.Zone, Re.Rec.zones(rs), z2)
  low.app(Sa.Control(a, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, a, two), z3), a, hi, low.control(a, two), low.app(Re.Link.zones(ls, a, two), z3, a, hi, low.links(ls, a, two, h), low.app(Re.Rec.zones(rs), z2, a, hi, low.recs(rs, a, hi),
    low.app(Sa.Arrays(l), z1, a, hi, low.arrays(l, a, hi), low.app(Sa.Spots(gone), own, a, hi, low.spots(gone, a, hi), low.spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), a, hi))))))

def free.zones(+g: N.Prog, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +b: U32, +e0: No(U32.is_eq(b, 0)), +e1: No(U32.is_eq(b, 1)), f: Free(Sa.Arrays(l), b)) -> Free(Re.Zones(g, l, cs, rs, ls, gone), b):
  +two = N.Prog.two(g)
  +a = Nat.mul(l, Sl.Slice.size(two))
  +own = Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))
  +z1 = List.append(&2, Zo.Zone, Sa.Spots(gone), own)
  +z2 = List.append(&2, Zo.Zone, Sa.Arrays(l), z1)
  +z3 = List.append(&2, Zo.Zone, Re.Rec.zones(rs), z2)
  free.app(Sa.Control(a, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, a, two), z3), b, (e0, (e0, (e0, (e0, (e0, (e0, (e0, (e0, Unit{})))))))), free.app(Re.Link.zones(ls, a, two), z3, b, free.links(ls, a, two, b, e0), free.app(Re.Rec.zones(rs), z2, b, free.recs(rs, b, e1),
    free.app(Sa.Arrays(l), z1, b, f, free.app(Sa.Spots(gone), own, b, free.spots(gone, b, e1), free.spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), b, e1))))))

def free.arrays(l: Nat) -> Free(Sa.Arrays(l), 3):
  match l:
    case 0n:
      ({==}, Unit{})
    case 1n+_:
      Unit{}

def first.arrays(l: Nat, h: No(Nat.is_eq(l, 0n))) -> Free(Sa.Arrays(l), 2):
  match l:
    case 0n:
      K.ft(Free(Sa.Arrays(0n), 2), h)
    case 1n+_:
      Unit{}

# LEMMA. The program stays, and the arrays do when it is not the first lane
def program(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> Sc.Buffer.same(w, u, 3):
  whole(Re.Zones(g, l, cs, rs, ls, gone), u, w, 3, free.zones(g, l, cs, rs, ls, gone, 3, {==}, {==}, free.arrays(l)), h, {==})

def arrays(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +o: No(Nat.is_eq(l, 0n)), h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> Sc.Buffer.same(w, u, 2):
  whole(Re.Zones(g, l, cs, rs, ls, gone), u, w, 2, free.zones(g, l, cs, rs, ls, gone, 2, {==}, {==}, first.arrays(l, o)), h, {==})

# Another slice
# -------------

def order(m: Nat, l: Nat, h: No(Nat.is_eq(m, l))) -> Gc.Alt(Gc.Le(1n+m, l), Gc.Le(1n+l, m)):
  match m l h:
    case 0n 0n h:
      K.ft(Gc.Alt(Gc.Le(1n, 0n), Gc.Le(1n, 0n)), h)
    case 0n 1n+b _:
      Inl{K.le.of_zero(b)}
    case 1n+a 0n _:
      Inr{K.le.of_zero(a)}
    case 1n+a 1n+b h:
      order(a, b, h)

def mul.le(a: Nat, b: Nat, +size: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, size), Nat.mul(b, size)):
  match a b h:
    case 0n +b _:
      K.le.of_zero(Nat.mul(b, size))
    case 1n++a 0n h:
      K.ff(Gc.Le(Nat.mul(1n+a, size), 0n), h)
    case 1n++p 1n++q h:
      K.le.mono(size, Nat.mul(p, size), Nat.mul(q, size), mul.le(p, q, size, h))

def side(+m: Nat, +l: Nat, +size: Nat, +p: Nat, +hp: Gc.Le(1n+p, size), h: Gc.Alt(Gc.Le(1n+m, l), Gc.Le(1n+l, m))) -> Gc.Alt(Gc.Le(1n+Nat.add(Nat.mul(m, size), p), Nat.mul(l, size)), Gc.Le(Nat.add(Nat.mul(l, size), size), Nat.add(Nat.mul(m, size), p))):
  match h:
    case Inl{a}:
      Inl{La.slice.before(m, l, size, p, a, hp)}
    case Inr{a}:
      Inr{K.le.trans(Nat.add(Nat.mul(l, size), size), Nat.mul(m, size), Nat.add(Nat.mul(m, size), p), (%K.add.comm(size, Nat.mul(l, size)) : Gc.Le(_, Nat.mul(m, size)); mul.le(1n+l, m, size, a)), K.le.add(Nat.mul(m, size), p))}

def fits(+two: Nat, h: Re.Room(two)) -> Pc.Fits(Nat.mul(64n, Sl.Slice.size(two))):
  Nm.fits.more(Nu.n30(), 2n, Nat.mul(64n, Sl.Slice.size(two)), h)

def same.read(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +j: U32, h: Sp.Same(u, w, b, j)) -> {Me.Read(w, b, j) == Me.Read(u, b, j) : Maybe<&2, U32>}:
  match h:
    case Tuple{a, _}:
      a

def places.fit(+m: Nat, +two: Nat, +p: Nat, +hm: Gc.Le(1n+m, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), f: Pc.Fits(Nat.mul(64n, Sl.Slice.size(two)))) -> Pc.Fits(Nat.add(Nat.mul(m, Sl.Slice.size(two)), p)):
  +i = Nat.add(Nat.mul(m, Sl.Slice.size(two)), p)
  Nm.fits.le(Nu.n32(), i, Nat.mul(64n, Sl.Slice.size(two)), K.le.trans(i, 1n+i, Nat.mul(64n, Sl.Slice.size(two)), K.le.succ(i, i, K.le.refl(i)), La.slice.before(m, 64n, Sl.Slice.size(two), p, hm, hp)), f)

# where the word p of the slice of m is
def here(+m: Nat, +two: Nat, +p: Nat, f: Pc.Fits(Nat.add(Nat.mul(m, Sl.Slice.size(two)), p))) -> {U32.to_nat(U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(two))), Gr.U(p))) == Nat.add(Nat.mul(m, Sl.Slice.size(two)), p) : Nat}:
  +i = Nat.mul(m, Sl.Slice.size(two))
  %Gr.nat(i, p) : {U32.to_nat(_) == Nat.add(i, p) : Nat}
  Pc.to.u(Nat.add(i, p), f)

# LEMMA. A word of the slice of m is as before
def word(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +p: Nat, +miss: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(1n+m, 64n), +ne: No(Nat.is_eq(m, l)), +hp: Gc.Le(1n+p, Sl.Slice.size(N.Prog.two(g))),
  h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> Sp.Same(u, w, 0, U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(N.Prog.two(g)))), Gr.U(p))):
  +two = N.Prog.two(g)
  +size = Sl.Slice.size(two)
  +j = U32.add(Gr.U(Nat.mul(m, size)), Gr.U(p))
  +lo = Nat.mul(l, size)
  Pl.keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w, 0, j, out(Re.Zones(g, l, cs, rs, ls, gone), j, lo, Hi(lo, two), low.zones(g, l, cs, rs, ls, gone, miss),
    (%Equal.sym(Nat, U32.to_nat(j), Nat.add(Nat.mul(m, size), p), here(m, two, p, places.fit(m, two, p, hm, hp, fits(two, room)))) : Gc.Alt(Gc.Le(1n+_, lo), Gc.Le(Hi(lo, two), _)); side(m, l, size, p, hp, order(m, l, ne)))), h, {==})

# The view
# --------

def at.read(+v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +i: U32, e: Sc.Buffer.same(x, v, b)) -> {Me.Read(x, b, i) == Me.Read(v, b, i) : Maybe<&2, U32>}:
  Equal.cong(Mb(), Maybe<&2, U32>, d => W.Read.at(d, i), Mm.Buffers.at(x, b), Mm.Buffers.at(v, b), e)

def words(n: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +miss: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(1n+m, 64n), +ne: No(Nat.is_eq(m, l)),
  +hn: Gc.Le(n, Sl.Slice.size(N.Prog.two(g))), +e: Sc.Buffer.same(x, v, 0), +h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), y: Sc.Words.same(n, v, u, Gr.U(Nat.mul(m, Sl.Slice.size(N.Prog.two(g)))))) -> Sc.Words.same(n, x, w, Gr.U(Nat.mul(m, Sl.Slice.size(N.Prog.two(g))))):
  match n y:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+a, r}:
      +j = U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(N.Prog.two(g)))), Gr.U(p))
      (K.trans3(Maybe<&2, U32>, Me.Read(x, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, j), Me.Read(w, 0, j), at.read(v, x, 0, Gr.U(p), e), a, Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, j), Me.Read(u, 0, j), same.read(u, w, 0, j, word(g, l, rs, ls, gone, cs, u, w, m, p, miss, room, hm, ne, hn, h)))),
        words(p, g, l, rs, ls, gone, cs, u, w, m, v, x, miss, room, hm, ne, K.le.trans(p, 1n+p, Sl.Slice.size(N.Prog.two(g)), K.le.succ(p, p, K.le.refl(p)), hn), e, h, r))

# x is the control of v with the rest of w
def New(+v: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Gc.And(Sc.Buffer.same(x, v, 0), Sc.Shared.same(x, w))

def new.of(d: Mb(), +v: Mm.Buffers, +w: Mm.Buffers, +n: U32, +e: {Mm.Buffers.at(v, 0) == d : Mb()}, h: {W.Size.of(d) == Some{n} : Maybe<&2, U32>}) -> Hp.Ex(Mm.Buffers, x => New(v, w, x)):
  match d:
    case None{}:
      K.none.some(U32, Hp.Ex(Mm.Buffers, x => New(v, w, x)), n, h)
    case Some{+d}:
      (Mm.Buffers.with(w, 0, d), (Equal.trans(Mb(), Mm.Buffers.at(Mm.Buffers.with(w, 0, d), 0), Some{d}, Mm.Buffers.at(v, 0), W.with.same(w, 0, d), Equal.sym(Mb(), Mm.Buffers.at(v, 0), Some{d}, e)), (W.with.other(w, 0, d, 1, {==}), (W.with.other(w, 0, d, 2, {==}), W.with.other(w, 0, d, 3, {==})))))

def view.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +v: Mm.Buffers, +miss: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(1n+m, 64n), +ne: No(Nat.is_eq(m, l)), +h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  +a: Sc.Words.same(Sl.Slice.size(N.Prog.two(g)), v, u, Gr.U(Nat.mul(m, Sl.Slice.size(N.Prog.two(g))))), +b: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}, q: Hp.Ex(Mm.Buffers, x => New(v, w, x))) -> Hp.Ex(Mm.Buffers, x => Gc.And(New(v, w, x), S.View.of(w, m, N.Prog.two(g), x))):
  match q:
    case Tuple{+x, Tuple{+e, +sh}}:
      (x, ((e, sh), (words(Sl.Slice.size(N.Prog.two(g)), g, l, rs, ls, gone, cs, u, w, m, v, x, miss, room, hm, ne, K.le.refl(Sl.Slice.size(N.Prog.two(g))), e, h, a),
        ((%Equal.sym(Mb(), Mm.Buffers.at(x, 0), Mm.Buffers.at(v, 0), e) : {W.Size.of(_) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Maybe<&2, U32>}; b), sh))))

# LAW. The lane m, which is not l, saw v. Now it sees x: its control is as before
def view(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +v: Mm.Buffers, +miss: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(1n+m, 64n), +ne: No(Nat.is_eq(m, l)), +h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  y: S.View.of(u, m, N.Prog.two(g), v)) -> Hp.Ex(Mm.Buffers, x => Gc.And(New(v, w, x), S.View.of(w, m, N.Prog.two(g), x))):
  match y:
    case Tuple{+a, Tuple{+b, _}}:
      view.of(g, l, rs, ls, gone, cs, u, w, m, v, miss, room, hm, ne, h, a, b, new.of(Mm.Buffers.at(v, 0), v, w, Gr.U(Sl.Slice.size(N.Prog.two(g))), {==}, b))
