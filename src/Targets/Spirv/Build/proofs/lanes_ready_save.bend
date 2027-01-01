# The save of a lane that rests
# =============================
#
# The lane l has the variables zs, which say what stands in its slice (Vals), and no call to pass over. u is the memory of the state, bs the one that the lane reads (the same words). LEMMA moved: the save then changes the word of its
# results only (Moved of ./lanes_ready_moved.bend). LEMMA keeps: and it writes only where the lane may.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/code_kept.bend as Ck
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_kept_back.bend as Kb
import ./lanes_kept_same.bend as Ks
import ./lanes_joins_keeps.bend as Jk
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_on_view.bend as V
import ./lanes_ready_moved.bend as Mv
import ./lanes_ready_sim.bend as Rs
import ./lanes_ready_slice.bend as R
import ./lanes_rest.bend as Re
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_steps.bend as T

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# The memory of the state and the one that the lane reads
# -------------------------------------------------------

# the same words, and the shared buffers are the same
def Twin(+u: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  Gc.And(Ks.Same(u, bs), Sc.Shared.same(u, bs))

# Kept.code writes only control
def shared(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +y: Me.St, +run: {La.Does(La.Kept.code(), n, Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Sc.Shared.same(C.St.bs(y), bs):
  match y run:
    case Me.St{+ws, +u} +r:
      (Ck.code(G.Group.slice(La.Kept.code()), n, 0, 0, vs, bs, 1, Me.St{ws, u}, {==}, r), (Ck.code(G.Group.slice(La.Kept.code()), n, 0, 0, vs, bs, 2, Me.St{ws, u}, {==}, r), Ck.code(G.Group.slice(La.Kept.code()), n, 0, 0, vs, bs, 3, Me.St{ws, u}, {==}, r)))

def read(+u: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +i: U32, k: Ks.Same(u, bs)) -> {Me.Read(u, b, i) == Me.Read(bs, b, i) : Mu()}:
  match k:
    case Inl{+a}:
      Equal.sym(Mu(), Me.Read(bs, b, i), Me.Read(u, b, i), Ks.read.one(u, bs, b, i, a))
    case Inr{+a}:
      Ks.read.one(bs, u, b, i, a)

def words(n: Nat, +l: Nat, +two: Nat, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +hn: Gc.Le(n, Sl.Slice.size(two)), +ks: Ks.Same(u, bs), +vw: S.View.of(u, l, two, v)) -> Sc.Words.same(n, v, bs, Ko.Start(l, two)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Me.Read(bs, 0, U32.add(Ko.Start(l, two), Gr.U(p))), Kb.in.view(v, u, l, two, p, K.le.lt(p, Sl.Slice.size(two), hn), vw), read(u, bs, 0, U32.add(Ko.Start(l, two), Gr.U(p)), ks)),
        words(p, l, two, u, bs, v, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), ks, vw))

def shared.then(+v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, a: Sc.Shared.same(v, u), b: Sc.Shared.same(u, bs)) -> Sc.Shared.same(v, bs):
  match a b:
    case Tuple{+a1, Tuple{+a2, +a3}} Tuple{+b1, Tuple{+b2, +b3}}:
      (Equal.trans(Mb(), Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), Mm.Buffers.at(bs, 1), a1, b1), (Equal.trans(Mb(), Mm.Buffers.at(v, 2), Mm.Buffers.at(u, 2), Mm.Buffers.at(bs, 2), a2, b2), Equal.trans(Mb(), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), Mm.Buffers.at(bs, 3), a3, b3)))

# LEMMA. What the lane sees in the one it sees in the other
def view(+l: Nat, +two: Nat, +u: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, tw: Twin(u, bs), +vw: S.View.of(u, l, two, v)) -> S.View.of(bs, l, two, v):
  match tw vw:
    case Tuple{+ks, +sh} Tuple{+w, Tuple{+z, +o}}:
      (words(Sl.Slice.size(two), l, two, u, bs, v, K.le.refl(Sl.Slice.size(two)), ks, (w, (z, o))), (z, shared.then(v, u, bs, o, sh)))

# LEMMA. No word between them moved
def buts(n: Nat, +zs: Zo.Zones(), +u: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +ks: Ks.Same(u, bs)) -> Sa.Words.but(n, zs, u, bs, b):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{read(u, bs, b, Gr.U(p), ks)}, buts(p, zs, u, bs, b, ks))

def like(+zs: Zo.Zones(), +u: Mm.Buffers, +bs: Mm.Buffers, +on: {Sa.Zones.on(zs, 0) == True{} : Bool}, tw: Twin(u, bs)) -> Sa.Like(zs, u, bs):
  match tw:
    case Tuple{+ks, Tuple{+a1, Tuple{+a2, +a3}}}:
      (Inr{(on, (Equal.sym(Mu(), W.Size(bs, 0), W.Size(u, 0), Ks.size(u, bs, 0, ks)), buts(Sa.Long(u, 0), zs, u, bs, 0, ks)))}, (Inl{a1}, (Inl{a2}, Inl{a3})))

# The save
# --------

# WHAT THE VARIABLES SAY of the slice. The links in the order of the save
def Vals(+two: Nat, +zs: Xs(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, two, 44, T.D(zs, G.Fc())), Gc.And(S.Link.is(v, two, 22, T.D(zs, G.Spec())), Gc.And(S.Link.is(v, two, 21, T.D(zs, G.Join())), Gc.And(S.Link.is(v, two, 20, T.D(zs, G.Ent())), S.Link.is(v, two, 45, T.D(zs, G.Ripe())))))),
    Gc.And(S.Control.is(v, 10, T.D(zs, Ma.Acc())), Gc.And(S.Control.is(v, 9, T.D(zs, Ma.Sp())), Gc.And(S.Control.is(v, 8, T.D(zs, Ma.Alt())), Gc.And(S.Control.is(v, 7, T.D(zs, Ma.Fp())), S.Control.is(v, 6, T.D(zs, Ma.Pc())))))))

# all but the link 22
def Has(+two: Nat, +zs: Xs(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, two, 44, T.D(zs, G.Fc())), Gc.And(S.Link.is(v, two, 21, T.D(zs, G.Join())), Gc.And(S.Link.is(v, two, 20, T.D(zs, G.Ent())), S.Link.is(v, two, 45, T.D(zs, G.Ripe()))))),
    Gc.And(S.Control.is(v, 10, T.D(zs, Ma.Acc())), Gc.And(S.Control.is(v, 9, T.D(zs, Ma.Sp())), Gc.And(S.Control.is(v, 8, T.D(zs, Ma.Alt())), Gc.And(S.Control.is(v, 7, T.D(zs, Ma.Fp())), S.Control.is(v, 6, T.D(zs, Ma.Pc())))))))

def has(+two: Nat, +zs: Xs(), +v: Mm.Buffers, h: Vals(two, zs, v)) -> Has(two, zs, v):
  match h:
    case Tuple{Tuple{+a, Tuple{_, +b}}, +c}:
      ((a, b), c)

# WHAT IS KNOWN OF THE VARIABLES
def Rests(+two: Nat, +l: Nat, +zs: Xs()) -> Data:
  Gc.And(Le.Room(zs), Gc.And(Gc.And(S.Vars.has(zs, G.Fail(), 0), S.Vars.has(zs, G.Rel(), Ko.Rel(two))), Gc.And(Sc.Based(zs, Ko.Start(l, two)), {So.Asks(zs) == False{} : Bool})))

def over(+two: Nat, +vs: Xs(), +v: Mm.Buffers, e: {So.Asks(vs) == False{} : Bool}) -> {So.Over(two, vs, v) == False{} : Bool}:
  %Equal.sym(Bool, So.Asks(vs), False{}, e) : {Bool.and(_, U32.is_eq(So.Rec(two, vs, v), 0)) == False{} : Bool}
  {==}

def stands(+two: Nat, +zs: Xs(), +v: Mm.Buffers, +e: {So.Asks(zs) == False{} : Bool}, h: Has(two, zs, v)) -> Rs.Stands(two, zs, v):
  match h:
    case Tuple{Tuple{+a, +b}, +c}:
      (((%Equal.sym(U32, So.Fc.on(two, zs, v), T.D(zs, G.Fc()), Ns.over.no(two, zs, v, over(two, zs, v, e))) : S.Link.is(v, two, 44, _); a), b), c)

def sees(+two: Nat, +l: Nat, +zs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +f: {Nm.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, +ba: Sc.Based(zs, Ko.Start(l, two)), +vw: S.View.of(bs, l, two, v)) -> V.Sees(zs, v, bs, Ko.Start(l, two), Ko.Size(two)):
  (So.fits(two, v, (f, K.p2.fst({W.Size(v, 0) == Some{Gr.U(Ko.Size(two))} : Mu()}, Sc.Shared.same(v, bs), K.p2.snd(Sc.Words.same(Ko.Size(two), v, bs, Ko.Start(l, two)), K.P2({W.Size(v, 0) == Some{Gr.U(Ko.Size(two))} : Mu()}, Sc.Shared.same(v, bs)), vw)))), (ba, vw))

def moved.on(+two: Nat, +l: Nat, +zs: Xs(), +u: Mm.Buffers, +bs: Mm.Buffers, +y: Me.St, +v: Mm.Buffers, +vu: S.View.of(u, l, two, v), +se: V.Sees(zs, v, bs, Ko.Start(l, two), Ko.Size(two)), +sz: So.Sized(two, v), +s0: S.Control.is(v, 0, 0), +hv: Vals(two, zs, v), h: Rests(two, l, zs),
  +e: {La.Does(La.Save.code(), Gr.U(l), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Mv.Moved(two, l, T.D(zs, G.Ready()), u, C.St.bs(y)):
  match h:
    case Tuple{+r, Tuple{+fr, Tuple{+ba, +no}}}:
      (v, (So.Out(two, zs, v), ((vu, So.found(two, Gr.U(l), zs, v, bs, Ko.Start(l, two), 0, y, ((r, sz), (fr, (s0, {==}))), se, e)), (Rs.sim(two, zs, v, sz, stands(two, zs, v, no, has(two, zs, v, hv))), Ns.six.ready(two, zs, v, Ns.written(two, zs, v, sz))))))

def sized(+two: Nat, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +f: {Nm.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, vw: S.View.of(bs, l, two, v)) -> So.Sized(two, v):
  match vw:
    case Tuple{_, Tuple{+z, _}}:
      (f, z)

def based(+two: Nat, +l: Nat, +zs: Xs(), h: Rests(two, l, zs)) -> Sc.Based(zs, Ko.Start(l, two)):
  (_, (_, (a, _))) = h
  a

# LEMMA
def moved(+two: Nat, +l: Nat, +zs: Xs(), +u: Mm.Buffers, +bs: Mm.Buffers, +y: Me.St, +v: Mm.Buffers, +f: {Nm.fits(Nu.n30(), Ko.Size(two)) == True{} : Bool}, +tw: Twin(u, bs), +vu: S.View.of(u, l, two, v), +s0: S.Control.is(v, 0, 0), +hv: Vals(two, zs, v), +h: Rests(two, l, zs),
  +e: {La.Does(La.Save.code(), Gr.U(l), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Mv.Moved(two, l, T.D(zs, G.Ready()), u, C.St.bs(y)):
  moved.on(two, l, zs, u, bs, y, v, vu, sees(two, l, zs, bs, v, f, based(two, l, zs, h), view(l, two, u, bs, v, tw, vu)), sized(two, l, u, v, f, vu), s0, hv, h, e)

def from(+two: Nat, +l: Nat, +zn: Zo.Zones(), +zs: Xs(), +bs: Mm.Buffers, +y: Me.St, +v: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), lo: Jk.Low(l, two, zn), +se: V.Sees(zs, v, bs, Ko.Start(l, two), Ko.Size(two)), +s0: S.Control.is(v, 0, 0), h: Rests(two, l, zs),
  +e: {La.Does(La.Save.code(), Gr.U(l), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Sa.From(zn, bs, C.St.bs(y)):
  match h:
    case Tuple{+r, Tuple{Tuple{+f0, +rl}, _}}:
      Jk.one(l, two, zn, zs, bs, y, v, Jk.saved(l, two, zn, hl, ro, lo), r, se, rl, e, (f0, s0))

# LEMMA
def keeps(+g: N.Prog, +l: Nat, +cs: S.Cells, +zs: Xs(), +u: Mm.Buffers, +bs: Mm.Buffers, +y: Me.St, +v: Mm.Buffers, +f: {Nm.fits(Nu.n30(), Ko.Size(N.Prog.two(g))) == True{} : Bool}, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +tw: Twin(u, bs), +vu: S.View.of(u, l, N.Prog.two(g), v), +s0: S.Control.is(v, 0, 0), +h: Rests(N.Prog.two(g), l, zs),
  +e: {La.Does(La.Save.code(), Gr.U(l), Me.St{zs, bs}) == Some{y} : Maybe<&2, Me.St>}) -> Sa.Keeps(Re.Zones(g, l, cs, Nil{}, Nil{}, Nil{}), u, C.St.bs(y)):
  +zn = Re.Zones(g, l, cs, Nil{}, Nil{}, Nil{})
  (u, (bs, (like(zn, u, bs, {==}, tw), (Pl.from.none(zn, u), from(N.Prog.two(g), l, zn, zs, bs, y, v, hl, ro, Jk.step(g, l, cs, Nil{}, Nil{}, Nil{}), sees(N.Prog.two(g), l, zs, bs, v, f, based(N.Prog.two(g), l, zs, h), view(l, N.Prog.two(g), u, bs, v, tw, vu)), s0, h, e)))))
