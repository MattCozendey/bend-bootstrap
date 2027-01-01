# The word short of the first lane rises
# ======================================
#
# When the first lane has no room for the next show, it writes 1 into short, which was 0 (Short of ../../Machine/group.bend). In the number of ./lanes_went.bend this is progress. The offers of the same pass come before it: an offer is
# new only in a step in which the task went on.
#
#   rises               LEMMA: short goes from 0 to 1, and nothing else counts
#   went.rise, went     LEMMAS: behind what the lane did, when it wrote short, or nothing that counts
#   grown.rise, grown   LEMMAS: the same for Grown of ./lanes_grown.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Gp
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/stores.bend as Ds
import ../../Machine/proofs/stores_both.bend as Sb
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_control.bend as Ct
import ./lanes_kept_back.bend as Kb
import ./lanes_went.bend as W
import ./lanes_went_steps.bend as St
import ./lanes_went_still.bend as Sl
import ./lanes_grown.bend as Gw
import ./lanes_inside_count.bend as Co

def Mu() -> Data:
  Maybe<&2, U32>

# The step
# --------

def falls(+m: Nat, +n: Nat, +p: Nat, +s: Nat, +t: Nat, -more: Data, e: {m == n : Nat}, a: {s == 0n : Nat}, b: {t == 1n : Nat}) -> W.Lex(Sl.Place(m, s, p), Sl.Place(n, t, p), more):
  %Equal.sym(Nat, s, 0n, a) : W.Lex(Sl.Place(m, _, p), Sl.Place(n, t, p), more)
  %Equal.sym(Nat, t, 1n, b) : W.Lex(Sl.Place(m, 0n, p), Sl.Place(n, _, p), more)
  Inr{(e, Inl{{==}})}

# short is 0 in v and 1 in u
def Rise(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Sl.Same(two, v, u), Gc.And({W.At(two, v, G.At.short()) == 0n : Nat}, {W.At(two, u, G.At.short()) == 1n : Nat}))

def rise(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +a: S.All, +r: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: S.All.once(a), m: Rise(N.Prog.two(g), v, u)) -> W.Went(N.Turn{g, x, s, r0, e, w}, 0n, a, r, v, a, r, u):
  (+h, (p, q)) = m
  +two = {N.Prog.two(g) : Nat}
  +bl = {N.Prog.blocks(g) : S.Blocks()}
  +gr = {Sl.grown(a, v, u, Sl.first(two, v, u, h)) : St.Grown(W.Had(a, W.Lost(a, v)), W.Had(a, W.Lost(a, u)))}
  +f = {falls(Sl.Mode(W.At(two, v, G.At.last()), W.At(two, v, G.At.mode())), Sl.Mode(W.At(two, u, G.At.last()), W.At(two, u, G.At.mode())), W.Root(a, p => W.Point.parked(p)), W.At(two, v, G.At.short()), W.At(two, u, G.At.short()), Sl.More(two, bl, a, r, v, u), Sl.mode(two, v, u, h), p, q) :
    W.Lex(W.Place(two, a, v), W.Place(two, a, u), Sl.More(two, bl, a, r, v, u))}
  St.forth(g, x, s, r0, e, w, 0n, a, r, v, a, r, u, St.root.stays(N.All.tasks(a), N.All.tasks(a), bl, W.Had(a, W.Lost(a, v)), W.Had(a, W.Lost(a, u)), Sl.root(N.All.tasks(a), Sl.lead(a, o)), gr), o, Sl.jobs(bl, a, v, u, gr),
    Sl.lex(W.Before(two, a, v), W.Before(two, a, u), Gc.Alt(Gc.Le(1n, 0n), W.Lex(W.Place(two, a, v), W.Place(two, a, u), Sl.More(two, bl, a, r, v, u))), Sl.before(two, a, v, u, h), Inr{f}))

def rise.same(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, m: Rise(two, v, u)) -> Sl.Same(two, v, u):
  (h, _) = m
  h

# LEMMA
def rises(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +b: S.All, +r: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: S.All.once(b), +m: Rise(N.Prog.two(g), v, u)) -> W.Went(N.Turn{g, x, s, r0, e, w}, 0n, W.Seen(N.Prog.two(g), b, v), r, v, W.Seen(N.Prog.two(g), b, u), r, u):
  +two = {N.Prog.two(g) : Nat}
  %Sl.seen(two, b, v, u, rise.same(two, v, u, m)) : W.Went(N.Turn{g, x, s, r0, e, w}, 0n, W.Seen(two, b, v), r, v, _, r, u)
  rise(g, x, s, r0, e, w, W.Seen(two, b, v), r, v, u, Co.once.pick(W.At.is(two, v, G.At.ground(), 0), b, o), m)

# LEMMA
def went.rise(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: S.All.once(b), +m: Rise(N.Prog.two(g), v, u), h: W.Went(N.Turn{g, x, s, r0, e, w}, 0n, a, r, bs, W.Seen(N.Prog.two(g), b, v), q, v)) ->
  W.Went(N.Turn{g, x, s, r0, e, w}, 0n, a, r, bs, W.Seen(N.Prog.two(g), b, u), q, u):
  W.first.then(0n, N.Turn{g, x, s, r0, e, w}, a, r, bs, W.Seen(N.Prog.two(g), b, v), q, v, W.Seen(N.Prog.two(g), b, u), q, u, h, rises(g, x, s, r0, e, w, b, q, v, u, o, m))

# LEMMA
def went(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +l: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: S.All.once(b), +m: Sl.Same(N.Prog.two(g), v, u), +sh: Sl.Keeps(N.Prog.two(g), v, u, G.At.short()), h: W.Went(N.Turn{g, x, s, r0, e, w}, l, a, r, bs, W.Seen(N.Prog.two(g), b, v), q, v)) ->
  W.Went(N.Turn{g, x, s, r0, e, w}, l, a, r, bs, W.Seen(N.Prog.two(g), b, u), q, u):
  Sl.still(g, x, s, r0, e, w, l, a, r, bs, b, q, v, u, Co.once.pick(W.At.is(N.Prog.two(g), v, G.At.ground(), 0), b, o), m, Inl{sh}, h)

# What counts, but short
# ----------------------

def Part(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And({W.Room(u, 1) == W.Room(v, 1) : Nat}, Gc.And({W.Room(u, 2) == W.Room(v, 2) : Nat}, {W.Pages(u) == W.Pages(v) : Nat})), Gc.And(Gc.And(Gw.Num(two, u, v, G.At.mode()), Gc.And(Gw.Num(two, u, v, G.At.class()), Gw.Num(two, u, v, G.At.less()))),
    Gc.And(Gw.Num(two, u, v, G.At.last()), Gc.And(Gw.Num(two, u, v, G.At.idle()), Gw.Num(two, u, v, G.At.ground())))))

def room(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, h: Sc.Buffer.same(v, u, b)) -> {W.Room(v, b) == W.Room(u, b) : Nat}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Nat, x => Sl.Rooms(x), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), h)

def part(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Sl.Same(two, v, u)) -> Part(two, v, u):
  match h:
    case Tuple{Tuple{b1, Tuple{b2, pg}}, Tuple{Tuple{md, Tuple{cl, ls}}, Tuple{la, Tuple{i, gd}}}}:
      ((room(v, u, 1, b1), (room(v, u, 2, b2), Equal.cong(Mu(), Nat, x => Sl.Num(x), Me.Read(v, 0, G.Pages.all()), Me.Read(u, 0, G.Pages.all()), pg))), ((Sl.num(two, v, u, G.At.mode(), md), (Sl.num(two, v, u, G.At.class(), cl), Sl.num(two, v, u, G.At.less(), ls))),
        (Sl.num(two, v, u, G.At.last(), la), (Sl.num(two, v, u, G.At.idle(), i), Sl.num(two, v, u, G.At.ground(), gd)))))

def counts.part(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Gw.Counts(two, v, u)) -> Part(two, v, u):
  match h:
    case Tuple{a, Tuple{b, Tuple{Tuple{la, _}, c}}}:
      (a, (b, (la, c)))

def counts.short(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Gw.Counts(two, v, u)) -> Gw.Num(two, v, u, G.At.short()):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, sh}, _}}}:
      sh

def whole(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Part(two, v, u), sh: Gw.Num(two, v, u, G.At.short())) -> Gw.Counts(two, v, u):
  match h:
    case Tuple{a, Tuple{b, Tuple{la, c}}}:
      (a, (b, ((la, sh), c)))

def num.back(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, a: Gw.Num(two, v, u, i)) -> Gw.Num(two, u, v, i):
  Equal.sym(Nat, W.At(two, v, i), W.At(two, u, i), a)

def back(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Part(two, v, u)) -> Part(two, u, v):
  match h:
    case Tuple{Tuple{a1, Tuple{a2, a3}}, Tuple{Tuple{b1, Tuple{b2, b3}}, Tuple{c1, Tuple{c2, c3}}}}:
      ((Equal.sym(Nat, W.Room(v, 1), W.Room(u, 1), a1), (Equal.sym(Nat, W.Room(v, 2), W.Room(u, 2), a2), Equal.sym(Nat, W.Pages(v), W.Pages(u), a3))),
        ((num.back(two, v, u, G.At.mode(), b1), (num.back(two, v, u, G.At.class(), b2), num.back(two, v, u, G.At.less(), b3))), (num.back(two, v, u, G.At.last(), c1), (num.back(two, v, u, G.At.idle(), c2), num.back(two, v, u, G.At.ground(), c3)))))

def num.on(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +i: U32, a: Gw.Num(two, v, u, i), b: Gw.Num(two, u, z, i)) -> Gw.Num(two, v, z, i):
  Equal.trans(Nat, W.At(two, v, i), W.At(two, u, i), W.At(two, z, i), a, b)

def then(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, h: Part(two, v, u), k: Part(two, u, z)) -> Part(two, v, z):
  match h k:
    case Tuple{Tuple{a1, Tuple{a2, a3}}, Tuple{Tuple{b1, Tuple{b2, b3}}, Tuple{c1, Tuple{c2, c3}}}} Tuple{Tuple{d1, Tuple{d2, d3}}, Tuple{Tuple{e1, Tuple{e2, e3}}, Tuple{f1, Tuple{f2, f3}}}}:
      ((Equal.trans(Nat, W.Room(v, 1), W.Room(u, 1), W.Room(z, 1), a1, d1), (Equal.trans(Nat, W.Room(v, 2), W.Room(u, 2), W.Room(z, 2), a2, d2), Equal.trans(Nat, W.Pages(v), W.Pages(u), W.Pages(z), a3, d3))),
        ((num.on(two, v, u, z, G.At.mode(), b1, e1), (num.on(two, v, u, z, G.At.class(), b2, e2), num.on(two, v, u, z, G.At.less(), b3, e3))), (num.on(two, v, u, z, G.At.last(), c1, f1), (num.on(two, v, u, z, G.At.idle(), c2, f2), num.on(two, v, u, z, G.At.ground(), c3, f3)))))

# The same words, with short 0
# ----------------------------

def Spot(+two: Nat) -> U32:
  U32.add(Gr.U(Gp.Slice.links(two)), G.At.short())

def Down(+two: Nat, +z: Mm.Buffers) -> Mm.Buffers:
  Ds.Do(z, 0, Spot(two), 0)

def has(x: Mu(), h: {Sl.Num(x) == 1n : Nat}) -> Sigma<&2, &2, U32, y => {x == Some{y} : Mu()}>:
  match x h:
    case None{} h:
      K.zero.succ(Sigma<&2, &2, U32, y => {None{} == Some{y} : Mu()}>, 0n, h)
    case Some{+y} _:
      (y, {==})

def in.spot(+two: Nat, +z: Mm.Buffers, h: {W.At(two, z, G.At.short()) == 1n : Nat}) -> Wr.In(z, 0, Spot(two)):
  Sb.in.same(z, z, 0, Spot(two), {==}, has(Me.Read(z, 0, Spot(two)), h))

def down.at(q: Bool, +two: Nat, +z: Mm.Buffers, +j: U32, e: {U32.is_eq(Spot(two), j) == q : Bool}, +h: Wr.In(z, 0, Spot(two))) -> {Me.Read(Down(two, z), 0, j) == Bool.pick(Mu(), q, Some{0}, Me.Read(z, 0, j)) : Mu()}:
  %e : {Me.Read(Down(two, z), 0, j) == Bool.pick(Mu(), _, Some{0}, Me.Read(z, 0, j)) : Mu()}
  Ds.get.do(z, 0, Spot(two), 0, 0, j, h)

def down.link(+two: Nat, +z: Mm.Buffers, +i: U32, +no: {U32.is_eq(G.At.short(), i) == False{} : Bool}, +h: Wr.In(z, 0, Spot(two))) -> Sl.Keeps(two, Down(two, z), z, i):
  down.at(False{}, two, z, U32.add(Gr.U(Gp.Slice.links(two)), i), Sc.add.ne(Gr.U(Gp.Slice.links(two)), G.At.short(), i, no), h)

def spot.is(+two: Nat) -> {Gr.U(Nat.add(Gp.Slice.links(two), 89n)) == Spot(two) : U32}:
  Gr.nat(Gp.Slice.links(two), 89n)

def spot.fits(+two: Nat, sm: Sw.Small(two)) -> Ct.Fits(Nat.add(Gp.Slice.links(two), 89n)):
  (a, _) = sm
  Nu.fits.le(Nm.n32(), Nat.add(Gp.Slice.links(two), 89n), Gp.Slice.size(two), K.le.trans(Nat.add(Gp.Slice.links(two), 89n), 1n+Nat.add(Gp.Slice.links(two), 89n), Gp.Slice.size(two), K.le.succ(Nat.add(Gp.Slice.links(two), 89n), Nat.add(Gp.Slice.links(two), 89n), K.le.refl(Nat.add(Gp.Slice.links(two), 89n))), Gp.link.word(two, 89n, {==})), a)

def page(+two: Nat, +sm: Sw.Small(two)) -> {U32.is_eq(Spot(two), G.Pages.all()) == False{} : Bool}:
  %spot.is(two) : {U32.is_eq(_, G.Pages.all()) == False{} : Bool}
  Ct.apart(Nat.add(Gp.Slice.links(two), 89n), 34n, 0n, 64n, spot.fits(two, sm), {==}, {==}, {==}, Inr{{==}})

def same(+two: Nat, +z: Mm.Buffers, +sm: Sw.Small(two), +h: Wr.In(z, 0, Spot(two))) -> Sl.Same(two, Down(two, z), z):
  ((Kb.do.same(z, 0, Spot(two), 0, 1, {==}, h), (Kb.do.same(z, 0, Spot(two), 0, 2, {==}, h), down.at(False{}, two, z, G.Pages.all(), page(two, sm), h))),
    ((down.link(two, z, G.At.mode(), {==}, h), (down.link(two, z, G.At.class(), {==}, h), down.link(two, z, G.At.less(), {==}, h))), (down.link(two, z, G.At.last(), {==}, h), (down.link(two, z, G.At.idle(), {==}, h), down.link(two, z, G.At.ground(), {==}, h)))))

def down.zero(+two: Nat, +z: Mm.Buffers, +h: Wr.In(z, 0, Spot(two))) -> {W.At(two, Down(two, z), G.At.short()) == 0n : Nat}:
  Equal.cong(Mu(), Nat, x => Sl.Num(x), Me.Read(Down(two, z), 0, Spot(two)), Some{0}, down.at(True{}, two, z, Spot(two), No.eq.same(Spot(two)), h))

# LEMMA: any words with short 1 come from the same words with short 0
def down(+two: Nat, +z: Mm.Buffers, +sm: Sw.Small(two), +h: {W.At(two, z, G.At.short()) == 1n : Nat}) -> Rise(two, Down(two, z), z):
  +i = {in.spot(two, z, h) : Wr.In(z, 0, Spot(two))}
  (same(two, z, sm, i), (down.zero(two, z, i), h))

# What the offers see
# -------------------

def lost.same(+b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, e: Sc.Buffer.same(v, u, 1), h: St.Grown(W.Lost(b, u), W.Lost(b, z))) -> St.Grown(W.Lost(b, v), W.Lost(b, z)):
  %Equal.sym(W.Nats(), W.Lost(b, v), W.Lost(b, u), Sl.lost(b, v, u, e)) : St.Grown(_, W.Lost(b, z))
  h

def lost.back(+b: S.All, +v: Mm.Buffers, +y: Mm.Buffers, +z: Mm.Buffers, e: Sc.Buffer.same(y, z, 1), h: St.Grown(W.Lost(b, v), W.Lost(b, z))) -> St.Grown(W.Lost(b, v), W.Lost(b, y)):
  %Equal.sym(W.Nats(), W.Lost(b, y), W.Lost(b, z), Sl.lost(b, y, z, e)) : St.Grown(W.Lost(b, v), _)
  h

def kept(+two: Nat, +b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +m: Sl.Same(two, v, u), sh: Sl.Keeps(two, v, u, G.At.short()), k: Gw.Kept(two, b, u, z)) -> Gw.Kept(two, b, v, z):
  match k:
    case Tuple{+c, lo}:
      (whole(two, v, z, then(two, v, u, z, part(two, v, u, m), counts.part(two, u, z, c)), num.on(two, v, u, z, G.At.short(), Sl.num(two, v, u, G.At.short(), sh), counts.short(two, u, z, c))), lost.same(b, v, u, z, Sl.first(two, v, u, m), lo))

def ones(+two: Nat, +b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, m: Rise(two, v, u), k: Gw.Kept(two, b, u, z)) -> {W.At(two, z, G.At.short()) == 1n : Nat}:
  match m k:
    case Tuple{_, Tuple{_, o}} Tuple{c, _}:
      Equal.trans(Nat, W.At(two, z, G.At.short()), W.At(two, u, G.At.short()), 1n, num.back(two, u, z, G.At.short(), counts.short(two, u, z, c)), o)

def kept.down(+two: Nat, +b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, +y: Mm.Buffers, +z: Mm.Buffers, m: Rise(two, v, u), n: Rise(two, y, z), k: Gw.Kept(two, b, u, z)) -> Gw.Kept(two, b, v, y):
  match m n k:
    case Tuple{+s1, Tuple{z1, _}} Tuple{+s2, Tuple{z2, _}} Tuple{c, lo}:
      (whole(two, v, y, then(two, v, z, y, then(two, v, u, z, part(two, v, u, s1), counts.part(two, u, z, c)), back(two, y, z, part(two, y, z, s2))), Equal.trans(Nat, W.At(two, v, G.At.short()), 0n, W.At(two, y, G.At.short()), z1, Equal.sym(Nat, W.At(two, y, G.At.short()), 0n, z2))),
        lost.back(b, v, y, z, Sl.first(two, y, z, s2), lost.same(b, v, u, z, Sl.first(two, v, u, s1), lo)))

def rise.on(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +m: Rise(N.Prog.two(g), v, u), h: Gw.Grown(N.Turn{g, x, s, r0, e, w}, 0n, a, r, bs, b, q, v), +ds: Gw.Entries(), +z: Mm.Buffers, fi: Gw.Tasks.fit(N.All.tasks(Gw.All.more(b, 0n, ds)), N.Prog.blocks(g), 0n), +o: S.All.once(Gw.All.more(b, 0n, ds)), +k: Gw.Kept(N.Prog.two(g), b, u, z)) ->
  W.Went(N.Turn{g, x, s, r0, e, w}, 0n, a, r, bs, W.Seen(N.Prog.two(g), Gw.All.more(b, 0n, ds), z), q, z):
  +two = {N.Prog.two(g) : Nat}
  +n = {down(two, z, sm, ones(two, b, v, u, z, m, k)) : Rise(two, Down(two, z), z)}
  went.rise(g, x, s, r0, e, w, a, r, bs, Gw.All.more(b, 0n, ds), q, Down(two, z), z, o, n, h(ds)(Down(two, z))(fi)(o)(kept.down(two, b, v, u, Down(two, z), z, m, n, k)))

# LEMMA
def grown.rise(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +m: Rise(N.Prog.two(g), v, u), h: Gw.Grown(N.Turn{g, x, s, r0, e, w}, 0n, a, r, bs, b, q, v)) -> Gw.Grown(N.Turn{g, x, s, r0, e, w}, 0n, a, r, bs, b, q, u):
  +ds => +z => fi => o => k => rise.on(g, x, s, r0, e, w, a, r, bs, b, q, v, u, sm, m, h, ds, z, fi, o, k)

# LEMMA
def grown(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +l: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Sl.Same(N.Prog.two(g), v, u), +sh: Sl.Keeps(N.Prog.two(g), v, u, G.At.short()), h: Gw.Grown(N.Turn{g, x, s, r0, e, w}, l, a, r, bs, b, q, v)) -> Gw.Grown(N.Turn{g, x, s, r0, e, w}, l, a, r, bs, b, q, u):
  +ds => +z => fi => o => k => h(ds)(z)(fi)(o)(kept(N.Prog.two(g), b, v, u, z, m, sh, k))
