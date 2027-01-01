# Places that a turn leaves alone
# ===============================
#
# For ./lanes_rest.bend. A place is Clear when it is apart from the spans of the lane, from what it takes, and from the records that it writes into. LEMMA mem: its words of the memory of the state stay. LEMMA both: its words of
# the buffer stay. What is shown, the bottom frame, the spans of each other lane, and each note that is no such record are Clear.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_view.bend as Vi

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# two places are apart
def Far(+a: Nat, +n: Nat, +b: Nat, +k: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(k, b), a))

def Recs.clear(rs: Re.Recs(), +a: Nat, +n: Nat) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{+id, _, _}, rest}:
      Gc.And(Far(a, n, id, 6n), Recs.clear(rest, a, n))

def Clear(+y: Rt.Layout, +l: Nat, +ss: List<&2, S.Lane>, +rs: Re.Recs(), +gone: Re.Spots(), +a: Nat, +n: Nat) -> Data:
  Gc.And(Hp.Spots.apart(Re.Own.all(ss, l, y), a, n), Gc.And(Hp.Spots.apart(gone, a, n), Recs.clear(rs, a, n)))

# Halves
# ------

def twice.half(n: Nat) -> Gc.Le(Nat.double(Q.half(n)), n):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+m:
      twice.half(m)

def half.le(+x: U32) -> Gc.Le(Nat.double(U32.to_nat(U32.shrn(x, 1n))), U32.to_nat(x)):
  +n = U32.to_nat(x)
  +f = Na.to.fits(x)
  %Na.from.to(x) : Gc.Le(Nat.double(U32.to_nat(U32.shrn(_, 1n))), n)
  %Equal.sym(U32, U32.shrn(U32.from_nat(n), 1n), U32.from_nat(Q.half(n)), Uu.shr.half(n, f)) : Gc.Le(Nat.double(U32.to_nat(_)), n)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Q.half(n))), Q.half(n), Uu.to.from(Q.half(n), Q.half.fits(n, Nu.n31(), f))) : Gc.Le(Nat.double(_), n)
  twice.half(n)

def less.six(h: Nat, e: Gc.Le(1n+Nat.double(h), 12n)) -> Gc.Le(1n+h, 6n):
  match h e:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n++k e:
      K.ff(Gc.Le(7n+k, 6n), e)

def half.six(+i: U32, +h: Gc.Le(1n+U32.to_nat(i), 12n)) -> Gc.Le(1n+U32.to_nat(U32.shrn(i, 1n)), 6n):
  less.six(U32.to_nat(U32.shrn(i, 1n)), K.le.trans(1n+Nat.double(U32.to_nat(U32.shrn(i, 1n))), 1n+U32.to_nat(i), 12n, half.le(i), h))

# The memory of the state
# -----------------------

# the place (id, 6) has the place (c + id, 1)
def one.of(+a: Nat, +n: Nat, +id: Nat, +c: Nat, +hc: Gc.Le(1n+c, 6n), h: Far(a, n, id, 6n)) -> Far(a, n, Nat.add(c, id), 1n):
  match h:
    case Inl{+e}:
      Inl{K.le.trans(Nat.add(n, a), id, Nat.add(c, id), e, K.le.right(c, id))}
    case Inr{+e}:
      Inr{Li.le([a, id, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{6n}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}, Li.E.v{0n}, (hc, (e, Unit{})), {==})}

def recs.apart(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, r: Re.Recs.now(rs, cs, u, w), h: Recs.clear(rs, a, n)) -> Hp.Spots.apart(Re.Rec.spots(rs), a, n):
  match rs r h:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+id, +i, _}, +rest} Tuple{Tuple{_, +k}, Tuple{_, r1}} Tuple{x, h1}:
      (one.of(a, n, id, U32.to_nat(U32.shrn(i, 1n)), half.six(i, k), x), recs.apart(rest, cs, u, w, a, n, r1, h1))

def Wrote.at(+y: Rt.Layout, +l: Nat, +ss: List<&2, S.Lane>, +rs: Re.Recs(), +gone: Re.Spots()) -> Re.Spots():
  List.append(&2, Gc.Spot, Re.Own.spans(ss, l, y), List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)))

def wrote.words(+m: H.Mem(), +k: H.Mem(), +ls: Re.Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ls, a, n), w: S.Wrote(m, k, ls)) -> {Hp.Mem.words(n, k, a) == Hp.Mem.words(n, m, a) : H.Mem()}:
  match w:
    case Tuple{+vs, Tuple{+e, g}}:
      %Equal.sym(H.Mem(), k, S.Puts.on(vs, m), e) : {Hp.Mem.words(n, _, a) == Hp.Mem.words(n, m, a) : H.Mem()}
      Ap.puts.same(vs, m, ls, a, n, h, g)

# LEMMA
def wrote.mem(+y: Rt.Layout, +l: Nat, +ss: List<&2, S.Lane>, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), +a: Nat, +n: Nat, r: Re.Recs.now(rs, cs, u, w), x: Hp.Spots.apart(Re.Own.spans(ss, l, y), a, n), z: Hp.Spots.apart(gone, a, n), c: Recs.clear(rs, a, n), wr: S.Wrote(m, k, Wrote.at(y, l, ss, rs, gone))) ->
  {Hp.Mem.words(n, k, a) == Hp.Mem.words(n, m, a) : H.Mem()}:
  wrote.words(m, k, Wrote.at(y, l, ss, rs, gone), a, n, P.apart.join(Re.Own.spans(ss, l, y), List.append(&2, Gc.Spot, gone, Re.Rec.spots(rs)), a, n, x, P.apart.join(gone, Re.Rec.spots(rs), a, n, z, recs.apart(rs, cs, u, w, a, n, r, c))), wr)

# LEMMA
def mem(+y: Rt.Layout, +l: Nat, +ss: List<&2, S.Lane>, +rs: Re.Recs(), +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), +a: Nat, +n: Nat, r: Re.Recs.now(rs, cs, u, w), h: Clear(y, l, ss, rs, gone, a, n), wr: S.Wrote(m, k, Wrote.at(y, l, ss, rs, gone))) ->
  {Hp.Mem.words(n, k, a) == Hp.Mem.words(n, m, a) : H.Mem()}:
  match h:
    case Tuple{x, Tuple{z, c}}:
      wrote.mem(y, l, ss, rs, gone, cs, u, w, m, k, a, n, r, Wh.spans(ss, l, y, a, n, x), z, c, wr)

# The buffer
# ----------

# no record has its new half at the word j
def Skip(rs: Re.Recs(), +j: Nat) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{+id, +i, _}, rest}:
      Gc.And(Gc.Alt(Gc.Le(1n+j, Nat.add(Nat.double(id), U32.to_nat(i))), Gc.Le(1n+Nat.add(Nat.double(id), U32.to_nat(i)), j)), Skip(rest, j))

# the records have numbers of 32 bits
def Recs.fit(rs: Re.Recs()) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{+id, +i, _}, rest}:
      Gc.And(Pc.Fits(Nat.add(Nat.double(id), U32.to_nat(i))), Recs.fit(rest))

def skip.one(+a: Nat, +n: Nat, +p: Nat, +id: Nat, +i: Nat, +hp: Gc.Le(1n+p, Nat.double(n)), +hi: Gc.Le(1n+i, 12n), h: Far(a, n, id, 6n)) -> Gc.Alt(Gc.Le(1n+Nat.add(Nat.double(a), p), Nat.add(Nat.double(id), i)), Gc.Le(1n+Nat.add(Nat.double(id), i), Nat.add(Nat.double(a), p))):
  match h:
    case Inl{+e}:
      Inl{Li.le([a, n, p, id, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.d{Li.E.v{1n}}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{2n}}}, Li.E.a{Li.E.d{Li.E.v{3n}}, Li.E.v{4n}}, (hp, (e, (e, Unit{}))), {==})}
    case Inr{+e}:
      Inr{Li.le([a, n, p, id, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{4n}}, Li.E.k{12n}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{3n}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{3n}}, Li.E.v{0n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{3n}}, Li.E.v{4n}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{2n}}, (hi, (e, (e, Unit{}))), {==})}

def skip.of(rs: Re.Recs(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +p: Nat, +hp: Gc.Le(1n+p, Nat.double(n)), r: Re.Recs.now(rs, cs, u, w), h: Recs.clear(rs, a, n)) -> Skip(rs, Nat.add(Nat.double(a), p)):
  match rs r h:
    case Nil{} _ _:
      Unit{}
    case Con{Re.Rec{+id, +i, _}, +rest} Tuple{Tuple{_, +k}, Tuple{_, r1}} Tuple{x, h1}:
      (skip.one(a, n, p, id, U32.to_nat(i), hp, k, x), skip.of(rest, cs, u, w, a, n, p, hp, r1, h1))

def app.if(a: Bool, +b: Bool, +c: Bool, h: No(a || b), g: No(b) -> No(c)) -> No(a || c):
  match a:
    case True{}:
      K.ft(No(True{}), h)
    case False{}:
      g(h)

def have.app(xs: Zo.Zones(), +ys: Zo.Zones(), +t: T.Touch, h: No(Zo.Zones.have(xs, t)), +g: No(Zo.Zones.have(ys, t))) -> No(Zo.Zones.have(List.append(&2, Zo.Zone, xs, ys), t)):
  match xs:
    case Nil{}:
      g
    case Con{+z, +rest}:
      app.if(Zo.Zone.has(z, t), Zo.Zones.have(rest, t), Zo.Zones.have(List.append(&2, Zo.Zone, rest, ys), t), h, e => have.app(rest, ys, t, e, g))

# a half has its number
def half.at(+id: Nat, +i: U32, f: Pc.Fits(Nat.add(Nat.double(id), U32.to_nat(i)))) -> {U32.to_nat(U32.add(Ls.At(id), i)) == Nat.add(Nat.double(id), U32.to_nat(i)) : Nat}:
  %Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {U32.to_nat(U32.add(_, i)) == Nat.add(Nat.double(id), U32.to_nat(i)) : Nat}
  %Pc.u.to(i) : {U32.to_nat(U32.add(Gr.U(Nat.double(id)), _)) == Nat.add(Nat.double(id), U32.to_nat(i)) : Nat}
  %Gr.nat(Nat.double(id), U32.to_nat(i)) : {U32.to_nat(_) == Nat.add(Nat.double(id), U32.to_nat(i)) : Nat}
  Pc.to.u(Nat.add(Nat.double(id), U32.to_nat(i)), f)

def miss.one(+x: Nat, +j: Nat, h: Gc.Alt(Gc.Le(1n+j, x), Gc.Le(1n+x, j))) -> No(Nat.is_le(x, j) && Nat.is_lt(j, Nat.add(x, 1n))):
  match h:
    case Inl{e}:
      Me2.and.l(Nat.is_le(x, j), Nat.is_lt(j, Nat.add(x, 1n)), Me2.no.le(x, j, e))
    case Inr{e}:
      Me2.and.r(Nat.is_le(x, j), Nat.is_lt(j, Nat.add(x, 1n)), Me2.no.lt(j, Nat.add(x, 1n), (%K.add.comm(1n, x) : Gc.Le(_, j); e)))

def recs.miss(rs: Re.Recs(), +j: U32, f: Recs.fit(rs), h: Skip(rs, U32.to_nat(j))) -> No(Zo.Zones.have(Re.Rec.zones(rs), T.Touch{True{}, 1, j})):
  match rs f h:
    case Nil{} _ _:
      {==}
    case Con{Re.Rec{+id, +i, _}, +rest} Tuple{+f0, f1} Tuple{x, h1}:
      Me2.or.no(Zo.Zone.has(Zo.Zone{True{}, 1, U32.to_nat(U32.add(Ls.At(id), i)), 1n}, T.Touch{True{}, 1, j}), Zo.Zones.have(Re.Rec.zones(rest), T.Touch{True{}, 1, j}),
        (%Equal.sym(Nat, U32.to_nat(U32.add(Ls.At(id), i)), Nat.add(Nat.double(id), U32.to_nat(i)), half.at(id, i, f0)) : No(Nat.is_le(_, U32.to_nat(j)) && Nat.is_lt(U32.to_nat(j), Nat.add(_, 1n))); miss.one(Nat.add(Nat.double(id), U32.to_nat(i)), U32.to_nat(j), x)),
        recs.miss(rest, j, f1, h1))

# LEMMA. The half p of a place that is apart from the spans and from what the lane takes, when no record has its new half there
def word(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +p: Nat, +f: Pc.Fits(Nat.add(Nat.double(a), p)), +k: Gc.Le(1n+p, Nat.double(n)), +rf: Recs.fit(rs),
  own: Hp.Spots.apart(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), a, n), tk: Hp.Spots.apart(gone, a, n), sk: Skip(rs, Nat.add(Nat.double(a), p)), h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> Sp.Same(u, w, 1, Gr.U(Nat.add(Nat.double(a), p))):
  +j = Gr.U(Nat.add(Nat.double(a), p))
  +e = Pc.to.u(Nat.add(Nat.double(a), p), f)
  +t = {T.Touch{True{}, 1, j} : T.Touch}
  +two = N.Prog.two(g)
  +s = Nat.mul(l, Sl.Slice.size(two))
  +os = Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))
  +z1 = List.append(&2, Zo.Zone, Sa.Spots(gone), Sa.Spots(os))
  +z2 = List.append(&2, Zo.Zone, Sa.Arrays(l), z1)
  +z3 = List.append(&2, Zo.Zone, Re.Rec.zones(rs), z2)
  Pl.keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w, 1, j, have.app(Sa.Control(s, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, s, two), z3), t, {==},
    have.app(Re.Link.zones(ls, s, two), z3, t, Vi.free.none(Re.Link.zones(ls, s, two), 1, j, Vi.free.links(ls, s, two, 1, {==})),
      have.app(Re.Rec.zones(rs), z2, t, recs.miss(rs, j, rf, (%Equal.sym(Nat, U32.to_nat(j), Nat.add(Nat.double(a), p), e) : Skip(rs, _); sk)),
        Me2.free.arrays(l, z1, j, have.app(Sa.Spots(gone), Sa.Spots(os), t, Me2.free.spots(gone, a, n, p, j, e, k, tk), Me2.free.spots(os, a, n, p, j, e, k, own)))))), h, {==})

def words(q: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +f: Pc.Fits(Nat.add(Nat.double(a), Nat.double(n))), +k: Gc.Le(q, Nat.double(n)), +rf: Recs.fit(rs), +r: Re.Recs.now(rs, cs, u, w),
  +own: Hp.Spots.apart(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), a, n), +tk: Hp.Spots.apart(gone, a, n), +c: Recs.clear(rs, a, n), +h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> S.Words.both(q, u, 1, Nat.double(a), w, 1, Nat.double(a)):
  match q:
    case 0n:
      Unit{}
    case 1n++p:
      +lp = K.le.trans(p, 1n+p, Nat.double(n), Tt.le.next(p), k)
      (Me2.flip(u, w, Gr.U(Nat.add(Nat.double(a), p)), word(g, l, rs, ls, gone, cs, u, w, a, n, p, Nm.fits.le(Nu.n32(), Nat.add(Nat.double(a), p), Nat.add(Nat.double(a), Nat.double(n)), K.le.mono(Nat.double(a), p, Nat.double(n), lp), f), k, rf, own, tk, skip.of(rs, cs, u, w, a, n, p, k, r, c), h)),
        words(p, g, l, rs, ls, gone, cs, u, w, a, n, f, lp, rf, r, own, tk, c, h))

# LEMMA
def both(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, +n: Nat, +f: Pc.Fits(Nat.add(Nat.double(a), Nat.double(n))), +rf: Recs.fit(rs), +r: Re.Recs.now(rs, cs, u, w), h: Clear(N.Prog.layout(g), l, N.Cells.lanes(cs), rs, gone, a, n),
  +kp: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) -> S.Words.both(Nat.double(n), u, 1, Nat.double(a), w, 1, Nat.double(a)):
  match h:
    case Tuple{+x, Tuple{+z, +c}}:
      words(Nat.double(n), g, l, rs, ls, gone, cs, u, w, a, n, f, Li.le([Nat.double(n)], Nil{}, Li.E.v{0n}, Li.E.v{0n}, Unit{}, {==}), rf, r, x, z, c, kp)
