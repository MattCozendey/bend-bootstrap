import Base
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
import ./lanes_went_still.bend as Ws
import ./lanes_joins_keeps.bend as Jk
import ./lanes_went.bend as We
import ./lanes_lane.bend as L
import ./lanes_went_next.bend as Wn
import ./lanes_next_call.bend as Nx
import ../../../../Compiler/Flow/impl.bend as Fl

# What counts for the progress stays in a turn that writes one value
# ==================================================================
#
# From the keeps of ./lanes_joins_keeps.bend to Same of ./lanes_went_still.bend, which Went asks for the next call.

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# u, w: the buffers when the lane saves before the turn, and after it
def Stays(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Sa.Keeps(Jk.Thin(Jk.Start(l, N.Prog.two(g)), N.Prog.two(g)), u, w), Sa.Keeps(Re.Zones(g, l, cs, Nil{}, Nil{}, Nil{}), u, w))

# the words of the first lane that others read
# --------------------------------------------

def place(+two: Nat, +i: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +ro: Re.Room(two)) -> {U32.to_nat(U32.add(Gr.U(Sl.Slice.links(two)), i)) == Nat.add(Sl.Slice.links(two), U32.to_nat(i)) : Nat}:
  +q = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
  +hq = {Sx.in.slice(two, U32.to_nat(i), hi) : Gc.Le(1n+q, Sl.Slice.size(two))}
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), i), Gr.U(q), Wo.link.nat(two, i)) : {U32.to_nat(_) == q : Nat}
  (%Gr.zero.l(Gr.U(q)) : {U32.to_nat(_) == q : Nat}; V.here(0n, two, q, V.places.fit(0n, two, q, {==}, hq, V.fits(two, ro))))

def two.end(+two: Nat) -> Gc.Le(Nat.add(64n, Nat.sub(Sl.Slice.links(two), 64n)), Sl.Slice.links(two)):
  Li.le([Nat.mul(32n, two)], Nil{}, Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==})

def thin.no(+two: Nat, +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(Sl.Slice.links(two), U32.to_nat(i)) : Nat}, +h: S.Yes(Re.Told.has(Re.Told.links(), i))) -> No(Tt.Writes(Jk.Thin(0n, two), 0, j)):
  +c = Sl.Slice.links(two)
  +z = {[Zo.Zone{True{}, 0, 6n, 5n}, Zo.Zone{True{}, 0, 64n, Nat.sub(Sl.Slice.links(two), 64n)}] : Zo.Zones()}
  Wo.app(z, Wo.Moved(Wo.Rel(), c), Wo.At0(j), V.out(z, j, 0n, c, (Inr{({==}, K.le.trans(11n, 128n, c, {==}, K.le.add(128n, Nat.mul(32n, two))))}, (Inr{({==}, two.end(two))}, Unit{})), Inr{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(c, U32.to_nat(i)), e) : Gc.Le(c, _); K.le.add(c, U32.to_nat(i)))}), Wo.moved(Wo.Rel(), c, i, j, e, Wo.told.rel(i, h)))

# LEMMA
def link(l: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +h: S.Yes(Re.Told.has(Re.Told.links(), i)), k: Stays(g, l, cs, u, w)) -> Ws.Keeps(N.Prog.two(g), u, w, i):
  match l k:
    case 0n Tuple{a, _}:
      +two = N.Prog.two(g)
      +j = {U32.add(Gr.U(Sl.Slice.links(two)), i) : U32}
      Equal.sym(Mu(), Me.Read(w, 0, j), Me.Read(u, 0, j), V.same.read(u, w, 0, j, Pl.keeps(Jk.Thin(0n, two), u, w, 0, j, thin.no(two, i, j, place(two, i, Wo.told.low(i, h), ro), h), a, {==})))
    case 1n+(+m) Tuple{_, b}:
      +two = N.Prog.two(g)
      (%Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), i), Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(i))), Wo.link.nat(two, i)) : {Me.Read(u, 0, _) == Me.Read(w, 0, _) : Mu()};
        Qu.word(g, 1n+m, Nil{}, Nil{}, Nil{}, cs, u, w, Nat.add(Sl.Slice.links(two), U32.to_nat(i)), Unit{}, ro, {==}, Sx.in.slice(two, U32.to_nat(i), Wo.told.low(i, h)), b))

def pages(l: Nat, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), k: Stays(g, l, cs, u, w)) -> {Me.Read(u, 0, G.Pages.all()) == Me.Read(w, 0, G.Pages.all()) : Mu()}:
  match l k:
    case 0n Tuple{a, _}:
      Equal.sym(Mu(), Me.Read(w, 0, G.Pages.all()), Me.Read(u, 0, G.Pages.all()), V.same.read(u, w, 0, G.Pages.all(), Pl.keeps(Jk.Thin(0n, N.Prog.two(g)), u, w, 0, G.Pages.all(), {==}, a, {==})))
    case 1n+(+m) Tuple{_, b}:
      Qu.word(g, 1n+m, Nil{}, Nil{}, Nil{}, cs, u, w, 34n, Unit{}, ro, {==}, {==}, b)

# LEMMA: the memory and the arrays are the same
def whole(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, +f: V.Free(Jk.Thin(Jk.Start(l, N.Prog.two(g)), N.Prog.two(g)), c), +n: {Sc.Buffer.is_known(c) == True{} : Bool}, k: Stays(g, l, cs, u, w)) -> Sc.Buffer.same(u, w, c):
  (a, _) = k
  Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, c), Mm.Buffers.at(u, c), V.whole(Jk.Thin(Jk.Start(l, N.Prog.two(g)), N.Prog.two(g)), u, w, c, f, a, n))

# LEMMA
def same(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +k: Stays(g, l, cs, u, w)) -> Ws.Same(N.Prog.two(g), u, w):
  ((whole(g, l, cs, u, w, 1, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))), {==}, k), (whole(g, l, cs, u, w, 2, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))), {==}, k), pages(l, g, cs, u, w, ro, k))),
    ((link(l, g, cs, u, w, G.At.mode(), hl, ro, {==}, k), (link(l, g, cs, u, w, G.At.class(), hl, ro, {==}, k), link(l, g, cs, u, w, G.At.less(), hl, ro, {==}, k))),
      (link(l, g, cs, u, w, G.At.last(), hl, ro, {==}, k), (link(l, g, cs, u, w, G.At.idle(), hl, ro, {==}, k), link(l, g, cs, u, w, G.At.ground(), hl, ro, {==}, k)))))

# The step
# --------

def With(+l: Nat, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>) -> S.All:
  Wn.All(xs, Wn.Runs(l, own, c, es), ys, ss, ck)

# another lane keeps the turns that the first one has left
def left(l: Nat, +most: Nat, +i: N.Far) -> Gc.Alt({l == 0n : Nat}, {We.Left(most, i) == We.Left(most, Nx.Far.next(l, i)) : Nat}):
  match l:
    case 0n:
      Inl{{==}}
    case 1n+_:
      Inr{{==}}

def near(l: Nat, +most: Nat, +i: N.Far, h: We.Near(most, i)) -> We.Near(most, Nx.Far.next(l, i)):
  match l h:
    case 0n _:
      K.le.mono(most, Nat.sub(most, 0n), Nat.add(most, most), K.le.trans(Nat.sub(most, 0n), most, Nat.add(most, most), K.sub.le(most, 0n), K.le.add(most, most)))
    case 1n+_ h1:
      h1

# LEMMA
def step(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +w0: Nat, +l: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +most: Nat, +i: N.Far, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)),
  +k: Stays(g, l, cs, u, w), +o: S.All.once(With(l, xs, ys, ss, ck, own, e, es)), +h: Wn.Steps(N.Prog.blocks(g), l, own, c, e, es, n), +st: Wn.Stands(N.Prog.two(g), ck, u), +nr: We.Near(most, i)) ->
  Gc.And(We.Near(most, Nx.Far.next(l, i)), We.Went(N.Turn{g, x, s, r0, e0, w0}, l, We.Seen(N.Prog.two(g), With(l, xs, ys, ss, ck, own, c, es), u), We.Left(most, i), u, We.Seen(N.Prog.two(g), With(l, xs, ys, ss, ck, own, e, es), w), We.Left(most, Nx.Far.next(l, i)), w)):
  (near(l, most, i, nr), Wn.next.seen(g, x, s, r0, e0, w0, l, n, own, c, e, es, xs, ys, ss, ck, We.Left(most, i), We.Left(most, Nx.Far.next(l, i)), u, w, o, h, left(l, most, i), same(g, l, cs, u, w, hl, ro, k), Inl{link(l, g, cs, u, w, G.At.short(), hl, ro, {==}, k)}, st))

# what the lane did before, and then this step
def went(moved: Bool, l: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, h: L.Went.now(moved, t, l, a, r, bs, b, q, u), k: We.Went(t, l, b, q, u, c, i, v)) -> We.Went(t, l, a, r, bs, c, i, v):
  match moved l h k:
    case True{} 0n h k:
      We.first.then(0n, t, a, r, bs, b, q, u, c, i, v, h, k)
    case True{} 1n+(+p) h k:
      We.other.then(p, t, a, r, bs, b, q, u, c, i, v, h, k)
    case False{} 0n Inl{h} k:
      We.first.then(0n, t, a, r, bs, b, q, u, c, i, v, h, k)
    case False{} 0n Inr{h} k:
      We.then.first(0n, t, a, r, bs, b, q, u, c, i, v, h, k)
    case False{} 1n+(+p) Inl{h} k:
      We.other.then(p, t, a, r, bs, b, q, u, c, i, v, h, k)
    case False{} 1n+(+p) Inr{h} k:
      We.other.then(p, t, a, r, bs, b, q, u, c, i, v, h, k)
