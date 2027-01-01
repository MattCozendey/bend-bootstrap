# The echoes that wait, after a turn
# ==================================
#
# A lane that has yet to say a half again keeps what it waits with (Echo.waits of ./lanes_now.bend): its epoch, the place of the half and the word. For another lane its whole slice stays. The lane l itself keeps them too:
# the turn writes over the two words of an echo only when none waits (Echo.over of ./lanes_rest.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/frames.bend as Fr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_first.bend as Lf
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saved_memory.bend as Me2
import ./lanes_boots_act.bend as Ba
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_slots.bend as Ss
import ./lanes_rest_half.bend as H

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# where the word p behind the machine of the lane m is in control
def Place(+m: Nat, +two: Nat, +p: Nat) -> U32:
  U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(two))), Gr.U(Nat.add(Sl.Slice.links(two), p)))

# The own words of the lane l
# ---------------------------

# the word p is none of those that each turn may write
def Off(+p: Nat, +i: Nat, +n: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+p, i), Gc.Le(Nat.add(i, n), p))

def Offs(+p: Nat) -> Data:
  Gc.And(Off(p, 20n, 1n), Gc.And(Off(p, 21n, 1n), Gc.And(Off(p, 22n, 1n), Gc.And(Off(p, 44n, 1n), Gc.And(Off(p, 45n, 1n), Gc.And(Off(p, 103n, 1n), Off(p, 96n, 4n)))))))

def off.side(+k: Nat, +p: Nat, +i: Nat, +n: Nat, h: Off(p, i, n)) -> Gc.Alt(Gc.Le(1n+Nat.add(k, p), Nat.add(k, i)), Gc.Le(Nat.add(Nat.add(k, i), n), Nat.add(k, p))):
  match h:
    case Inl{+l}:
      Inl{Li.le([k, p, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (l, Unit{}), {==})}
    case Inr{+l}:
      Inr{Li.le([k, p, i, n], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Li.E.v{1n}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{3n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (l, Unit{}), {==})}

def off(+k: Nat, +p: Nat, +i: Nat, +n: Nat, +j: U32, +e: {U32.to_nat(j) == Nat.add(k, p) : Nat}, h: Off(p, i, n)) -> No(Zo.Zone.has(Zo.Zone{True{}, 0, Nat.add(k, i), n}, T.Touch{True{}, 0, j})):
  +x = Nat.add(k, i)
  V.out.one(True{}, 0, x, n, U32.to_nat(j), x, Nat.add(x, n), Inr{(K.le.refl(x), K.le.refl(Nat.add(x, n)))},
    (%Equal.sym(Nat, U32.to_nat(j), Nat.add(k, p), e) : Gc.Alt(Gc.Le(1n+_, x), Gc.Le(Nat.add(x, n), _)); off.side(k, p, i, n, h)))

# the machine, the registers and the frames are before the words behind the machine
def front(+a: Nat, +two: Nat, +p: Nat, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), p) : Nat}) -> No(Zo.Zone.has(Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)}, T.Touch{True{}, 0, j})):
  +m = Nat.mul(32n, two)
  +k = Nat.add(a, Sl.Slice.links(two))
  V.out.one(True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n), U32.to_nat(j), a, k,
    Inr{(Li.le([a], Nil{}, Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Unit{}, {==}), Li.le([a, m], Nil{}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.a{Li.E.k{122n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{128n}, Li.E.v{1n}}}, Unit{}, {==}))},
    Inr{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(k, p), e) : Gc.Le(k, _); K.le.add(k, p))})

def Seven(+k: Nat) -> Zo.Zones():
  [Zo.Zone{True{}, 0, Nat.add(k, 20n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 21n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 22n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 44n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 45n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 103n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 96n), 4n}]

def more(+z: Zo.Zone, +zs: Zo.Zones(), +t: T.Touch, h: No(Zo.Zone.has(z, t)), g: No(Zo.Zones.have(zs, t))) -> No(Zo.Zones.have(Con{z, zs}, t)):
  Me2.or.no(Zo.Zone.has(z, t), Zo.Zones.have(zs, t), h, g)

def seven(+k: Nat, +p: Nat, +j: U32, +e: {U32.to_nat(j) == Nat.add(k, p) : Nat}, a1: Off(p, 20n, 1n), a2: Off(p, 21n, 1n), a3: Off(p, 22n, 1n), a4: Off(p, 44n, 1n), a5: Off(p, 45n, 1n), a6: Off(p, 103n, 1n), a7: Off(p, 96n, 4n)) -> No(Zo.Zones.have(Seven(k), T.Touch{True{}, 0, j})):
  +t = {T.Touch{True{}, 0, j} : T.Touch}
  more(Zo.Zone{True{}, 0, Nat.add(k, 20n), 1n}, [Zo.Zone{True{}, 0, Nat.add(k, 21n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 22n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 44n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 45n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 103n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 96n), 4n}], t, off(k, p, 20n, 1n, j, e, a1), more(Zo.Zone{True{}, 0, Nat.add(k, 21n), 1n}, [Zo.Zone{True{}, 0, Nat.add(k, 22n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 44n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 45n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 103n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 96n), 4n}], t, off(k, p, 21n, 1n, j, e, a2), more(Zo.Zone{True{}, 0, Nat.add(k, 22n), 1n}, [Zo.Zone{True{}, 0, Nat.add(k, 44n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 45n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 103n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 96n), 4n}], t, off(k, p, 22n, 1n, j, e, a3), more(Zo.Zone{True{}, 0, Nat.add(k, 44n), 1n}, [Zo.Zone{True{}, 0, Nat.add(k, 45n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 103n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 96n), 4n}], t, off(k, p, 44n, 1n, j, e, a4), more(Zo.Zone{True{}, 0, Nat.add(k, 45n), 1n}, [Zo.Zone{True{}, 0, Nat.add(k, 103n), 1n}, Zo.Zone{True{}, 0, Nat.add(k, 96n), 4n}], t, off(k, p, 45n, 1n, j, e, a5), more(Zo.Zone{True{}, 0, Nat.add(k, 103n), 1n}, [Zo.Zone{True{}, 0, Nat.add(k, 96n), 4n}], t, off(k, p, 103n, 1n, j, e, a6), more(Zo.Zone{True{}, 0, Nat.add(k, 96n), 4n}, Nil{}, t, off(k, p, 96n, 4n, j, e, a7), {==})))))))

def control(+a: Nat, +two: Nat, +p: Nat, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), p) : Nat}, o: Offs(p)) -> No(Zo.Zones.have(Sa.Control(a, two), T.Touch{True{}, 0, j})):
  match o:
    case Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, a7}}}}}}:
      +k = Nat.add(a, Sl.Slice.links(two))
      +t = {T.Touch{True{}, 0, j} : T.Touch}
      Me2.or.no(Zo.Zone.has(Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)}, t), Zo.Zones.have(Seven(k), t), front(a, two, p, j, e),
        seven(k, p, j, e, a1, a2, a3, a4, a5, a6, a7))

def or.l(a: Bool, +b: Bool, h: No(a || b)) -> No(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.r(a: Bool, +b: Bool, h: No(a || b)) -> No(b):
  match a:
    case True{}:
      K.ft(No(b), h)
    case False{}:
      h

def next(+p: Nat, +x: Nat, h: Gc.Alt(Gc.Le(1n+p, x), Gc.Le(1n+x, p))) -> Off(p, x, 1n):
  match h:
    case Inl{l}:
      Inl{l}
    case Inr{l}:
      Inr{(%K.add.comm(1n, x) : Gc.Le(_, p); l)}

# the turn writes no link p
def other(q: Bool, +i: U32, +p: Nat, e: {Nat.is_eq(p, U32.to_nat(i)) == q : Bool}, n: No(U32.is_eq(i, Gr.U(p)))) -> No(q):
  match q:
    case False{}:
      {==}
    case True{}:
      Empty.absurd(No(True{}), H.u32.self(i, Gr.U(p), (%Equal.sym(Nat, p, U32.to_nat(i), K.eq.nat(p, U32.to_nat(i), e)) : {i == Gr.U(_) : U32}; Dv.U32.nat(i)), n))

def links(ls: List<&2, U32>, +a: Nat, +two: Nat, +j: U32, +p: Nat, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), p) : Nat}, h: No(Re.Told.has(ls, Gr.U(p)))) -> No(Zo.Zones.have(Re.Link.zones(ls, a, two), T.Touch{True{}, 0, j})):
  match ls:
    case Nil{}:
      {==}
    case Con{+i, +rest}:
      +k = Nat.add(a, Sl.Slice.links(two))
      +n = {h : No(U32.is_eq(i, Gr.U(p)) || Re.Told.has(rest, Gr.U(p)))}
      Me2.or.no(Zo.Zone.has(Zo.Zone{True{}, 0, Nat.add(k, U32.to_nat(i)), 1n}, T.Touch{True{}, 0, j}), Zo.Zones.have(Re.Link.zones(rest, a, two), T.Touch{True{}, 0, j}),
        off(k, p, U32.to_nat(i), 1n, j, e, next(p, U32.to_nat(i), V.order(p, U32.to_nat(i), other(Nat.is_eq(p, U32.to_nat(i)), i, p, {==}, or.l(U32.is_eq(i, Gr.U(p)), Re.Told.has(rest, Gr.U(p)), n))))),
        links(rest, a, two, j, p, e, or.r(U32.is_eq(i, Gr.U(p)), Re.Told.has(rest, Gr.U(p)), n)))

# what the turn leaves alone of the lane m: all, when it is not l, else each link that it did not write
def Left(q: Bool, +ls: List<&2, U32>, +p: Nat) -> Data:
  Gc.Alt(No(q), Gc.And(Offs(p), No(Re.Told.has(ls, Gr.U(p)))))

def own(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +room: Re.Room(N.Prog.two(g)), +hl: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, 128n), o: Offs(p), n: No(Re.Told.has(ls, Gr.U(p))), h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) ->
  Sp.Same(u, w, 0, Place(l, N.Prog.two(g), p)):
  +two = N.Prog.two(g)
  +a = Nat.mul(l, Sl.Slice.size(two))
  +k = Nat.add(a, Sl.Slice.links(two))
  +q = Nat.add(Sl.Slice.links(two), p)
  +j = U32.add(Gr.U(a), Gr.U(q))
  +hq = {Ss.in.slice(two, p, hp) : Gc.Le(1n+q, Sl.Slice.size(two))}
  +e = {Equal.trans(Nat, U32.to_nat(j), Nat.add(a, q), Nat.add(k, p), V.here(l, two, q, V.places.fit(l, two, q, hl, hq, V.fits(two, room))), Equal.sym(Nat, Nat.add(k, p), Nat.add(a, q), K.add.assoc(a, Sl.Slice.links(two), p))) : {U32.to_nat(j) == Nat.add(k, p) : Nat}}
  +r = List.append(&2, Zo.Zone, Re.Rec.zones(rs), List.append(&2, Zo.Zone, Sa.Arrays(l), List.append(&2, Zo.Zone, Sa.Spots(gone), Sa.Spots(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))))))
  +c = {T.Touch{True{}, 0, j} : T.Touch}
  Pl.keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w, 0, j,
    Ss.have.app(Sa.Control(a, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, a, two), r), c, control(a, two, p, j, e, o),
      Ss.have.app(Re.Link.zones(ls, a, two), r, c, links(ls, a, two, j, p, e, n), V.out(r, j, 0n, 0n, Ss.rest.low(g, l, cs, rs, gone), Inr{K.le.add(0n, U32.to_nat(j))}))), h, {==})

def same(q: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +p: Nat, +e: {Nat.is_eq(m, l) == q : Bool}, +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(1n+m, 64n), +hp: Gc.Le(1n+p, 128n), b: Left(q, ls, p), h: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w)) ->
  Sp.Same(u, w, 0, Place(m, N.Prog.two(g), p)):
  match q b:
    case False{} _:
      V.word(g, l, rs, ls, gone, cs, u, w, m, Nat.add(Sl.Slice.links(N.Prog.two(g)), p), fine, room, hm, e, Ss.in.slice(N.Prog.two(g), p, hp), h)
    case True{} Inl{n}:
      K.ft(Sp.Same(u, w, 0, Place(m, N.Prog.two(g), p)), n)
    case True{} Inr{Tuple{o, n}}:
      +f = {K.eq.nat(m, l, e) : {m == l : Nat}}
      %Equal.sym(Nat, m, l, f) : Sp.Same(u, w, 0, Place(_, N.Prog.two(g), p))
      own(g, l, rs, ls, gone, cs, u, w, p, room, (%f : Gc.Le(1n+_, 64n); hm), hp, o, n, h)

# Views
# -----

# a word that is there stays there: no buffer grows or shrinks
def moved.of(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +ew: {W.Size(u, 0) == W.Size(w, 0) : Mu()}, h: Sigma<&2, &2, U32, n => K.P2({W.Size(u, 0) == Some{n} : Mu()}, {Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, n)) == True{} : Bool})>) -> Sigma<&2, &2, U32, x => {Me.Read(w, 0, j) == Some{x} : Mu()}>:
  match h:
    case Tuple{+n, Tuple{+s, +l}}:
      Ba.some.in(Mm.Buffers.at(w, 0), j, (n, ((%ew : {_ == Some{n} : Mu()}; s), l)))

def moved(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +ew: {W.Size(u, 0) == W.Size(w, 0) : Mu()}, h: Sigma<&2, &2, U32, x => {Me.Read(u, 0, j) == Some{x} : Mu()}>) -> Sigma<&2, &2, U32, x => {Me.Read(w, 0, j) == Some{x} : Mu()}>:
  match h:
    case Tuple{+x, +e}:
      moved.of(u, w, j, ew, Ba.in.some(Mm.Buffers.at(u, 0), j, x, e))

# each word of a view is there after the turn
def there(n: Nat, +size: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +start: U32, +small: {Nm.fits(Nu.n30(), size) == True{} : Bool}, +hs: {W.Size(v, 0) == Some{Gr.U(size)} : Mu()}, +ew: {W.Size(u, 0) == W.Size(w, 0) : Mu()}, +le: Gc.Le(n, size), h: Sc.Words.same(n, v, u, start)) -> Sv.Words.there(n, w, start):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+a, r}:
      +fz = Nm.fits.more(Nu.n30(), 2n, size, small)
      +lt = {K.le.lt(p, size, le) : {Nat.is_lt(p, size) == True{} : Bool}}
      +fp = Nm.fits.le(Nu.n30(), p, size, K.lt.weak(p, size, lt), small)
      (moved(u, w, U32.add(start, Gr.U(p)), ew, (%a : Sigma<&2, &2, U32, x => {_ == Some{x} : Mu()}>;
        Lf.read.of(Mm.Buffers.at(v, 0), Gr.U(size), p, hs, Sv.u.lt(p, size, Nm.fits.more(Nu.n30(), 2n, p, fp), fz, lt), Fr.lt.pow30(p, fp)))),
        there(p, size, v, u, w, start, small, hs, ew, K.lt.weak(p, size, lt), r))

def view(+two: Nat, +m: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +room: Re.Room(two), +ew: {W.Size(u, 0) == W.Size(w, 0) : Mu()}, h: S.View.of(u, m, two, v)) -> Hp.Ex(Mm.Buffers, x => S.View.of(w, m, two, x)):
  match h:
    case Tuple{+a, Tuple{+b, _}}:
      +size = Sl.Slice.size(two)
      +small = Lf.size.fits(Nu.n30(), two, room)
      +start = Gr.U(Nat.mul(m, size))
      (Sv.Of(w, start, size), Sv.view(w, start, size, Nm.fits.more(Nu.n30(), 2n, size, small), small, there(size, size, v, u, w, start, small, b, ew, K.le.refl(size), a)))

# a link of a lane is a word of control
def read(+two: Nat, +m: Nat, +p: Nat, +x: U32, +u: Mm.Buffers, +v: Mm.Buffers, +hp: Gc.Le(1n+p, 128n), a: Sc.Words.same(Sl.Slice.size(two), v, u, Gr.U(Nat.mul(m, Sl.Slice.size(two))))) -> {S.Link(v, two, Gr.U(p)) == Me.Read(u, 0, Place(m, two, p)) : Mu()}:
  +q = Nat.add(Sl.Slice.links(two), p)
  %Gr.nat(Sl.Slice.links(two), p) : {Me.Read(v, 0, _) == Me.Read(u, 0, Place(m, two, p)) : Mu()}
  Sc.words.at(Sl.Slice.size(two), v, u, Gr.U(Nat.mul(m, Sl.Slice.size(two))), q, K.le.lt(q, Sl.Slice.size(two), Ss.in.slice(two, p, hp)), a)

def link.read(+two: Nat, +m: Nat, +p: Nat, +x: U32, +u: Mm.Buffers, +hp: Gc.Le(1n+p, 128n), h: N.Lane.link(u, two, m, Gr.U(p), x)) -> {Me.Read(u, 0, Place(m, two, p)) == Some{x} : Mu()}:
  match h:
    case Tuple{+v, Tuple{Tuple{a, _}, e}}:
      %read(two, m, p, x, u, v, hp, a) : {_ == Some{x} : Mu()}
      e

def link.new(+two: Nat, +m: Nat, +p: Nat, +x: U32, +u: Mm.Buffers, +w: Mm.Buffers, +hp: Gc.Le(1n+p, 128n), s: Sp.Same(u, w, 0, Place(m, two, p)), +e: {Me.Read(u, 0, Place(m, two, p)) == Some{x} : Mu()}, y: Hp.Ex(Mm.Buffers, z => S.View.of(w, m, two, z))) -> N.Lane.link(w, two, m, Gr.U(p), x):
  match y:
    case Tuple{+z, Tuple{+a, r}}:
      (z, ((a, r), K.trans3(Mu(), S.Link(z, two, Gr.U(p)), Me.Read(w, 0, Place(m, two, p)), Me.Read(u, 0, Place(m, two, p)), Some{x}, read(two, m, p, x, w, z, hp, a), V.same.read(u, w, 0, Place(m, two, p), s), e)))

def link.kept(+two: Nat, +m: Nat, +p: Nat, +x: U32, +u: Mm.Buffers, +w: Mm.Buffers, +hp: Gc.Le(1n+p, 128n), +room: Re.Room(two), +ew: {W.Size(u, 0) == W.Size(w, 0) : Mu()}, s: Sp.Same(u, w, 0, Place(m, two, p)), h: N.Lane.link(u, two, m, Gr.U(p), x)) -> N.Lane.link(w, two, m, Gr.U(p), x):
  match h:
    case Tuple{+v, Tuple{+y, e}}:
      link.new(two, m, p, x, u, w, hp, s, link.read(two, m, p, x, u, hp, (v, (y, e))), view(two, m, v, u, w, room, ew, y))

# An echo that waits
# ------------------

# the bytes of a half of a record, c + 1 behind it, are not 0: they fit in 32 bits
def Far(+id: Nat) -> Data:
  {Nm.fits(Nu.n32(), Nat.double(Nat.double(Nat.double(Nat.add(2n, id))))) == True{} : Bool}

# the shift of the half i, in bytes
def Shift(+i: U32) -> Data:
  Hp.Ex(Nat, c => Gc.And({U32.shln(i, 2n) == Gr.U(1n+c) : U32}, Gc.Le(1n+c, 16n)))

def eight(+id: Nat, +c: Nat, +h: Gc.Le(1n+c, 16n)) -> Gc.Le(Nat.add(Nat.mul(8n, id), 1n+c), Nat.double(Nat.double(Nat.double(Nat.add(2n, id))))):
  %Li.ev.ex(Li.E.d{Li.E.d{Li.E.d{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}}}, [id, c]) : Gc.Le(Nat.add(Nat.mul(8n, id), 1n+c), _)
  Li.lin([id, c], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{16n}}], Li.Ex.add{Li.Ex.mul{8n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.E.ex(Li.E.d{Li.E.d{Li.E.d{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}}}), {==}, (h, {==}))

def not.zero(+id: Nat, +i: U32, +f: Far(id), s: Shift(i), e: {U32.add(S.Bytes(id), U32.shln(i, 2n)) == 0 : U32}) -> Empty:
  match s:
    case Tuple{+c, Tuple{+x, +l}}:
      +n = Nat.add(Nat.mul(8n, id), 1n+c)
      +fn = {Nm.fits.le(Nu.n32(), n, Nat.double(Nat.double(Nat.double(Nat.add(2n, id)))), eight(id, c, l), f) : {Nm.fits(Nu.n32(), n) == True{} : Bool}}
      +e2 = {(%Equal.sym(U32, Gr.U(n), U32.add(Gr.U(Nat.mul(8n, id)), Gr.U(1n+c)), Gr.nat(Nat.mul(8n, id), 1n+c)) : {_ == 0 : U32}; %x : {U32.add(Gr.U(Nat.mul(8n, id)), _) == 0 : U32}; e) : {Gr.U(n) == 0 : U32}}
      +e3 = {Equal.trans(Nat, n, U32.to_nat(Gr.U(n)), 0n, Equal.sym(Nat, U32.to_nat(Gr.U(n)), n, Nm.fits.eq(Nu.n32(), n, fn)), Equal.cong(U32, Nat, y => U32.to_nat(y), Gr.U(n), 0, e2)) : {n == 0n : Nat}}
      H.eq.self(1n+Nat.add(Nat.mul(8n, id), c), 0n, Equal.trans(Nat, 1n+Nat.add(Nat.mul(8n, id), c), n, 0n, Equal.sym(Nat, n, 1n+Nat.add(Nat.mul(8n, id), c), K.add.succ(Nat.mul(8n, id), c)), e3), {==})

# the three words stay
def waits.on(+two: Nat, +m: Nat, +e: U32, +y: U32, +x: U32, +u: Mm.Buffers, +w: Mm.Buffers, +room: Re.Room(two), +ew: {W.Size(u, 0) == W.Size(w, 0) : Mu()},
  s1: Sp.Same(u, w, 0, Place(m, two, 47n)), s2: Sp.Same(u, w, 0, Place(m, two, 104n)), s3: Sp.Same(u, w, 0, Place(m, two, 105n)), h: Gc.And(N.Lane.link(u, two, m, G.At.epoch(), e), Gc.And(N.Lane.link(u, two, m, G.At.echo(), y), N.Lane.link(u, two, m, U32.inc(G.At.echo()), x)))) ->
  Gc.And(N.Lane.link(w, two, m, G.At.epoch(), e), Gc.And(N.Lane.link(w, two, m, G.At.echo(), y), N.Lane.link(w, two, m, U32.inc(G.At.echo()), x))):
  match h:
    case Tuple{a, Tuple{b, c}}:
      (link.kept(two, m, 47n, e, u, w, {==}, room, ew, s1, a), (link.kept(two, m, 104n, y, u, w, {==}, room, ew, s2, b), link.kept(two, m, 105n, x, u, w, {==}, room, ew, s3, c)))

# the turn writes none of the three words
def Alone(+ls: List<&2, U32>) -> Data:
  Gc.And(No(Re.Told.has(ls, Gr.U(104n))), Gc.And(No(Re.Told.has(ls, Gr.U(105n))), No(Re.Told.has(ls, Gr.U(47n)))))

# a lane that waits has not written over its echo
def not.over(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +f: Far(id), +sh: Shift(i), o: Re.Echo.over(g, l, rs, ls, u, w), b: N.Lane.link(u, N.Prog.two(g), l, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n)))) ->
  Alone(ls):
  match o:
    case Inl{Tuple{a, Tuple{c, d}}}:
      (a, (c, d))
    case Inr{Tuple{z, _}}:
      +two = N.Prog.two(g)
      +y = U32.add(S.Bytes(id), U32.shln(i, 2n))
      Empty.absurd(Alone(ls), not.zero(id, i, f, sh,
        K.some.inj(U32, y, 0, Equal.trans(Mu(), Some{y}, Me.Read(u, 0, Place(l, two, 104n)), Some{0}, Equal.sym(Mu(), Me.Read(u, 0, Place(l, two, 104n)), Some{y}, link.read(two, l, 104n, y, u, {==}, b)), link.read(two, l, 104n, 0, u, {==}, z)))))

def Three(q: Bool, +ls: List<&2, U32>) -> Data:
  Gc.And(Left(q, ls, 47n), Gc.And(Left(q, ls, 104n), Left(q, ls, 105n)))

def three.of(+ls: List<&2, U32>, h: Alone(ls)) -> Three(True{}, ls):
  match h:
    case Tuple{a, Tuple{b, c}}:
      (Inr{((Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inl{{==}}, Inl{{==}})))))), c)},
        (Inr{((Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Inr{{==}})))))), a)}, Inr{((Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, (Inr{{==}}, Inr{{==}})))))), b)}))

def three(q: Bool, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +id: Nat, +i: U32, +e: {Nat.is_eq(m, l) == q : Bool}, +f: Far(id), +sh: Shift(i), o: Re.Echo.over(g, l, rs, ls, u, w), b: N.Lane.link(u, N.Prog.two(g), m, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n)))) -> Three(q, ls):
  match q:
    case False{}:
      (Inl{{==}}, (Inl{{==}}, Inl{{==}}))
    case True{}:
      three.of(ls, not.over(g, l, rs, ls, u, w, id, i, f, sh, o, (%K.eq.nat(m, l, e) : N.Lane.link(u, N.Prog.two(g), _, G.At.echo(), U32.add(S.Bytes(id), U32.shln(i, 2n))); b)))

def waits.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: Nat, +e: U32, +y: U32, +x: U32, +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +hm: Gc.Le(1n+m, 64n), +ew: {W.Size(u, 0) == W.Size(w, 0) : Mu()},
  +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), t: Three(Nat.is_eq(m, l), ls), h: Gc.And(N.Lane.link(u, N.Prog.two(g), m, G.At.epoch(), e), Gc.And(N.Lane.link(u, N.Prog.two(g), m, G.At.echo(), y), N.Lane.link(u, N.Prog.two(g), m, U32.inc(G.At.echo()), x)))) ->
  Gc.And(N.Lane.link(w, N.Prog.two(g), m, G.At.epoch(), e), Gc.And(N.Lane.link(w, N.Prog.two(g), m, G.At.echo(), y), N.Lane.link(w, N.Prog.two(g), m, U32.inc(G.At.echo()), x))):
  match t:
    case Tuple{a, Tuple{b, c}}:
      waits.on(N.Prog.two(g), m, e, y, x, u, w, room, ew, same(Nat.is_eq(m, l), g, l, rs, ls, gone, cs, u, w, m, 47n, {==}, fine, room, hm, {==}, a, k), same(Nat.is_eq(m, l), g, l, rs, ls, gone, cs, u, w, m, 104n, {==}, fine, room, hm, {==}, b, k),
        same(Nat.is_eq(m, l), g, l, rs, ls, gone, cs, u, w, m, 105n, {==}, fine, room, hm, {==}, c, k), h)

# LEMMA
def waits(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, +o: Nat, +id: Nat, +i: U32, +x: U32, +f: Far(id), +sh: Shift(i), +fine: Re.Links.fine(ls), +room: Re.Room(N.Prog.two(g)), +ew: {W.Size(u, 0) == W.Size(w, 0) : Mu()}, +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  over: Re.Echo.over(g, l, rs, ls, u, w), h: N.Echo.waits(u, N.Prog.two(g), e, o, id, i, x)) -> N.Echo.waits(w, N.Prog.two(g), e, o, id, i, x):
  match h:
    case Tuple{+m, Tuple{+a, Tuple{+hm, Tuple{+b, Tuple{+c, +d}}}}}:
      (m, (a, (hm, waits.of(g, l, rs, ls, gone, cs, u, w, m, e, U32.add(S.Bytes(id), U32.shln(i, 2n)), x, fine, room, hm, ew, k, three(Nat.is_eq(m, l), g, l, rs, ls, u, w, m, id, i, {==}, f, sh, over, c), (b, (c, d))))))

# One bit
# -------

def bit.of(n: Nat, +r: U32, e: {U32.to_nat(r) == n : Nat}, l: {Nat.is_lt(n, 2n) == True{} : Bool}) -> Gc.Alt({r == 0 : U32}, {r == 1 : U32}):
  match n e l:
    case 0n e _:
      Inl{H.u32.same(r, 0, e)}
    case 1n e _:
      Inr{H.u32.same(r, 1, e)}
    case 2n++m _ l:
      K.lt.zero(Gc.Alt({r == 0 : U32}, {r == 1 : U32}), m, l)

def bit(+r: U32, h: S.Yes(U32.is_lt(r, 2))) -> Gc.Alt({r == 0 : U32}, {r == 1 : U32}):
  bit.of(U32.to_nat(r), r, {==}, Q.lt.nat(r, 2, h))

def bank.other(+r: U32, h: Gc.Alt({r == 0 : U32}, {r == 1 : U32})) -> Gc.Alt({N.Other(r) == 0 : U32}, {N.Other(r) == 1 : U32}):
  match h:
    case Inl{+e}:
      Inr{(%Equal.sym(U32, r, 0, e) : {N.Other(_) == 1 : U32}; {==})}
    case Inr{+e}:
      Inl{(%Equal.sym(U32, r, 1, e) : {N.Other(_) == 0 : U32}; {==})}
