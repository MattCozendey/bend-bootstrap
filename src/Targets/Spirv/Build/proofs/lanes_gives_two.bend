# The two writes of a lane that gives its work up
# ===============================================
#
# As ./lanes_gives_pass.bend has them: in the record id, for the next bank, that nobody asks (the memory ds), and then in the slice that the lane does not wait (the memory c2). LEMMA views: what the lane sees after each of them.
# LEMMA told: the first one is a step of Like with the zones of any lane that writes the record. LEMMA freed: the second one with those of this lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ../../Link/proofs/state.bend as Ls
import ./lanes_alike.bend as Ak
import ./lanes_gives_pass.bend as Gp
import ./lanes_known_on.bend as Ko
import ./lanes_left_waits.bend as Lw
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_own_zones.bend as Oz
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_state.bend as S
import ./lanes_turn_keeps.bend as Tk

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

# the word of the link 17 in its slice
def Lk17(+two: Nat) -> U32:
  U32.add(Gr.U(Sl.Slice.links(two)), 17)

def First(+id: Nat, +b: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  {Me.Write(bs, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{ds} : Ms()}

def Then(+two: Nat, +l: Nat, +ds: Mm.Buffers, +c2: Mm.Buffers) -> Data:
  {Me.Write(ds, 0, U32.add(Ko.Start(l, two), Lk17(two)), 0) == Some{c2} : Ms()}

def Mid(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +c2: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, ds => Gc.And(First(id, b, bs, ds), Then(two, l, ds, c2)))

# LEMMA
def mid(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +c2: Mm.Buffers, h: Gp.Two(Y.Halves(two), id, Lw.At(l, two), b, bs, c2)) -> Mid(two, l, id, b, bs, c2):
  match h:
    case Tuple{+ds, Tuple{+a, +c}}:
      (ds, ((%Equal.sym(U32, Ls.At(id), Gr.U(Nat.double(id)), Ls.at.u(id)) : {Me.Write(bs, 1, U32.add(_, Gp.Later(b)), 1) == Some{ds} : Ms()}; a),
        (%Ln.halves(two) : {Me.Write(ds, 0, U32.add(Ko.Start(l, two), U32.add(Gr.U(_), 17)), 0) == Some{c2} : Ms()}; c)))

# What the lane sees
# ------------------

def Views(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v1: Mm.Buffers, +v2: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.View.of(ds, l, two, v1), {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Ms()}), Gc.And(S.View.of(c2, l, two, v2), {Me.Write(v1, 0, Lk17(two), 0) == Some{v2} : Ms()}))

def can(+v: Mm.Buffers, +b: U32, +i: U32, +x: U32, +y: U32, h: {Me.Read(v, b, i) == Some{y} : Mu()}) -> W.Can(v, b, i, x):
  W.can.of(v, b, i, x, Sc.read.has(Mm.Buffers.at(v, b), i, y, h))

def same.write(+bs: Mm.Buffers, +b: U32, +i: U32, +x: U32, +ds: Mm.Buffers, +cs: Mm.Buffers, +h: {Me.Write(bs, b, i, x) == Some{ds} : Ms()}, +g: {Me.Write(bs, b, i, x) == Some{cs} : Ms()}) -> {cs == ds : Mm.Buffers}:
  K.some.inj(Mm.Buffers, cs, ds, Equal.trans(Ms(), Some{cs}, Me.Write(bs, b, i, x), Some{ds}, Equal.sym(Ms(), Me.Write(bs, b, i, x), Some{cs}, g), h))

def one.of(+two: Nat, +l: Nat, +b: U32, +j: U32, +x: U32, +v1: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +h: {Me.Write(bs, b, Sc.Slot(b, Ko.Start(l, two), j), x) == Some{ds} : Ms()}, w: Sc.Wrote(b, v1, bs, Ko.Start(l, two), Sl.Slice.size(two), j, x, 0)) -> S.View.of(ds, l, two, v1):
  match w:
    case Tuple{+cs, Tuple{+g, Tuple{+vi, _}}}:
      %same.write(bs, b, Sc.Slot(b, Ko.Start(l, two), j), x, ds, cs, h, g) : S.View.of(_, l, two, v1)
      vi

# one write in the view
def one(+two: Nat, +l: Nat, +b: U32, +j: U32, +x: U32, +v: Mm.Buffers, +v1: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +f: {Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, +k: {Sc.Buffer.is_known(b) == True{} : Bool}, +vw: S.View.of(bs, l, two, v), +w: {Me.Write(v, b, j, x) == Some{v1} : Ms()}, +h: {Me.Write(bs, b, Sc.Slot(b, Ko.Start(l, two), j), x) == Some{ds} : Ms()}) -> S.View.of(ds, l, two, v1):
  one.of(two, l, b, j, x, v1, bs, ds, h, Sc.write(b, v, bs, Ko.Start(l, two), Sl.Slice.size(two), j, x, v1, 0, f, vw, k, w))

def views.two(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v1: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +f: {Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, +vd: S.View.of(ds, l, two, v1), +w: {Me.Write(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1) == Some{v1} : Ms()}, +h: Then(two, l, ds, c2), c: W.Can(v1, 0, Lk17(two), 0)) -> Hp.Ex(Mm.Buffers, v1 => Hp.Ex(Mm.Buffers, v2 => Views(two, l, id, b, v, v1, v2, ds, c2))):
  match c:
    case Tuple{+v2, +g}:
      (v1, (v2, ((vd, w), (one(two, l, 0, Lk17(two), 0, v1, v2, ds, c2, f, {==}, vd, g, h), g))))

def views.one(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +k: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +f: {Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, +vw: S.View.of(bs, l, two, v), +a: First(id, b, bs, ds), +h: Then(two, l, ds, c2), +lk: S.Link.is(v, two, 17, k), c: W.Can(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1)) -> Hp.Ex(Mm.Buffers, v1 => Hp.Ex(Mm.Buffers, v2 => Views(two, l, id, b, v, v1, v2, ds, c2))):
  match c:
    case Tuple{+v1, +g}:
      +j = U32.add(Ls.At(id), Gp.Later(b))
      views.two(two, l, id, b, v, v1, bs, ds, c2, f, one(two, l, 1, j, 1, v, v1, bs, ds, f, {==}, vw, g, a), g, h, can(v1, 0, Lk17(two), 0, k, Equal.trans(Mu(), Me.Read(v1, 0, Lk17(two)), Me.Read(v, 0, Lk17(two)), Some{k}, W.other(v, 1, j, 1, v1, 0, Lk17(two), g, {==}), lk)))

# LEMMA. k, t: what the two words say before. cs: the memory of the state
def views(+two: Nat, +l: Nat, +id: Nat, +b: Bool, +k: U32, +t: U32, +v: Mm.Buffers, +cs: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +f: {Nm.fits(Nu.n32(), Sl.Slice.size(two)) == True{} : Bool}, +tw: Sv.Twin(cs, bs), +vw: S.View.of(cs, l, two, v), +a: First(id, b, bs, ds), +h: Then(two, l, ds, c2), +lk: S.Link.is(v, two, 17, k), +nt: S.Note.is(v, id, Gp.Later(b), t)) -> Hp.Ex(Mm.Buffers, v1 => Hp.Ex(Mm.Buffers, v2 => Views(two, l, id, b, v, v1, v2, ds, c2))):
  views.one(two, l, id, b, k, v, bs, ds, c2, f, Sv.view(l, two, cs, bs, v, tw, vw), a, h, lk, can(v, 1, U32.add(Ls.At(id), Gp.Later(b)), 1, t, nt))

# Where it writes
# ---------------

# a write to the shared memory
def put(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +i: U32, +x: U32, +o: {Tt.Writes(zs, 1, i) == True{} : Bool}, +w: {Me.Write(z, 1, i, x) == Some{y} : Ms()}) -> Sa.Like(zs, z, y):
  (Inl{Equal.sym(Mb(), Mm.Buffers.at(y, 0), Mm.Buffers.at(z, 0), Sc.buffer.keep(z, 1, i, x, y, 0, {==}, w))},
    (Inr{(Tk.on(zs, 1, i, o), (Equal.sym(Mu(), W.Size(y, 1), W.Size(z, 1), W.size(z, 1, i, x, y, 1, w)), Ak.put.words(Sa.Long(z, 1), zs, z, y, 1, i, x, o, w)))},
      (Inl{Equal.sym(Mb(), Mm.Buffers.at(y, 2), Mm.Buffers.at(z, 2), Sc.buffer.keep(z, 1, i, x, y, 2, {==}, w))}, Inl{Equal.sym(Mb(), Mm.Buffers.at(y, 3), Mm.Buffers.at(z, 3), Sc.buffer.keep(z, 1, i, x, y, 3, {==}, w))})))

def Rc(+id: Nat, +b: Bool) -> Re.Recs():
  [Re.Rec{id, Gp.Later(b), 1}]

# LEMMA. l: any lane
def told(+g: N.Prog, +l: Nat, +cl: S.Cells, +ls: List<&2, U32>, +id: Nat, +b: Bool, +cs: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +tw: Sv.Twin(cs, bs), +a: First(id, b, bs, ds)) -> Sa.Like(Re.Zones(g, l, cl, Rc(id, b), ls, Nil{}), cs, ds):
  +zs = Re.Zones(g, l, cl, Rc(id, b), ls, Nil{})
  Ak.then(zs, cs, bs, ds, Sv.like(zs, cs, bs, {==}, tw), put(zs, bs, ds, U32.add(Ls.At(id), Gp.Later(b)), 1, Oz.rec(g, l, cl, Rc(id, b), ls, Nil{}, id, Gp.Later(b), Inl{({==}, {==})}), a))

# LEMMA
def told.keeps(+g: N.Prog, +l: Nat, +cl: S.Cells, +id: Nat, +b: Bool, +cs: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +tw: Sv.Twin(cs, bs), +a: First(id, b, bs, ds)) -> Sa.Keeps(Re.Zones(g, l, cl, Rc(id, b), Nil{}, Nil{}), cs, ds):
  Ak.keeps(Re.Zones(g, l, cl, Rc(id, b), Nil{}, Nil{}), cs, ds, told(g, l, cl, Nil{}, id, b, cs, bs, ds, tw, a))

# LEMMA
def freed(+g: N.Prog, +l: Nat, +cl: S.Cells, +id: Nat, +b: Bool, +cs: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +c2: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +tw: Sv.Twin(cs, bs), +a: First(id, b, bs, ds), +h: Then(N.Prog.two(g), l, ds, c2)) -> Sa.Like(Re.Zones(g, l, cl, Rc(id, b), [17], Nil{}), cs, c2):
  +zs = Re.Zones(g, l, cl, Rc(id, b), [17], Nil{})
  Ak.then(zs, cs, ds, c2, told(g, l, cl, [17], id, b, cs, bs, ds, tw, a), Ak.put(zs, ds, c2, U32.add(Ko.Start(l, N.Prog.two(g)), Lk17(N.Prog.two(g))), 0, Oz.link.of(g, l, cl, Rc(id, b), [17], Nil{}, 17, 17n, {==}, {==}, {==}, hl, ro, Inl{{==}}), h))
