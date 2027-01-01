# The parked program, and a task that a lane will begin
# =====================================================
#
# For ./lanes_rest_tasks.bend. LEMMA parks: l is not the first lane, so the place where this one parked is as it was. LEMMA due: the boards of the last dispatch still give the task to its lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/board_text.bend as Bt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_shown.bend as Sh
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_notes.bend as No2

import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_lane.bend as La
import ./lanes_rest_slots.bend as St
import ./lanes_rest_left.bend as Lf

import ./lanes_rest_task.bend as Ta

import ./lanes_rest_kinds.bend as Ki

import ./lanes_still_state.bend as Ss2
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_tasks.bend as Tk
import ./lanes_areas.bend as As2
import ./lanes_rest_waits.bend as Wa
import ./lanes_rest_idle.bend as Id

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The place of the program
# ------------------------

def Same(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat) -> Data:
  S.Words.both(Nat.double(Nat.add(24n, two)), v, 1, Nat.double(a), x, 1, Nat.double(a))

def same(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), h: No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +j: Gc.Spots.has(ns, a, Nat.add(24n, N.Prog.two(g)))) -> Gc.And(Gc.Spots.has(ns2, a, Nat.add(24n, N.Prog.two(g))), Same(N.Prog.two(g), v, x, a)):
  match h:
    case Tuple{Tuple{+kp, Tuple{+c1, Tuple{+c2, Tuple{+r, Tuple{+rf, Tuple{+had, +wr}}}}}}, Tuple{Tuple{Tuple{+are, +ap}, Tuple{+p1, Tuple{+p2, Tuple{Tuple{+p3, +he}, Tuple{+p4, Tuple{+fn, +p5}}}}}}, Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, +z}}}}}}:
      +n = Nat.add(24n, N.Prog.two(g))
      +kn = {(kp, (c1, (c2, (r, (rf, (had, wr)))))) : Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w)}
      (No2.note(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, a, n, z, (kn, (((are, ap), (p1, (p2, ((p3, he), (p4, (fn, p5)))))), (b1, (b2, (b3, (b4, z)))))), j),
        Sn.move(Nat.double(n), u, w, v, x, 1, Nat.double(a), ev, ex, Sn.both(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, a, n, Cl.fit.at(ns, a, n, fn, j), kn, Cl.note(N.Prog.layout(g), l, S.Cells{m, shown, ns, ss}, rs, gone, u, w, a, n, {==}, z, had, r, are, ap, he, j))))

def next.in(+d: Nat, +p: Nat, +q: Nat, +lt: Gc.Le(Nat.add(d, 1n+p), q)) -> Gc.Le(1n+Nat.add(d, p), q):
  %K.add.succ(d, p) : Gc.Le(_, q)
  lt

# the words from d on in the place, as they are in the slice of the parked machine
def tail(n: Nat, +zb: U32, +q: Nat, +z: Mm.Buffers, +i: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +d: Nat, +lt: Gc.Le(Nat.add(d, n), q), +h: S.Words.both(q, v, 1, a, x, 1, a), g0: S.Words.both(n, z, zb, i, v, 1, Nat.add(a, d))) -> S.Words.both(n, z, zb, i, x, 1, Nat.add(a, d)):
  match n lt g0:
    case 0n _ _:
      Unit{}
    case 1n++p +lt Tuple{e, r}:
      +j = Gr.U(Nat.add(Nat.add(a, d), p))
      (Equal.trans(Mu(), Me.Read(z, zb, Gr.U(Nat.add(i, p))), Me.Read(v, 1, j), Me.Read(x, 1, j), e, (%Equal.sym(Nat, Nat.add(Nat.add(a, d), p), Nat.add(a, Nat.add(d, p)), K.add.assoc(a, d, p)) : {Me.Read(v, 1, Gr.U(_)) == Me.Read(x, 1, Gr.U(_)) : Mu()}; No2.pick(q, Nat.add(d, p), v, x, a, next.in(d, p, q, lt), h))),
        tail(p, zb, q, z, i, v, x, a, d, K.le.trans(Nat.add(d, p), 1n+Nat.add(d, p), q, K.le.succ(Nat.add(d, p), Nat.add(d, p), K.le.refl(Nat.add(d, p))), next.in(d, p, q, lt)), h, r))

def twice(+a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  Li.le.eq(Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Li.le([a, b], Nil{}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, Unit{}, {==}),
    Li.le([a, b], Nil{}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}))

def fits(+two: Nat, +i: Nat, +h: Gc.Le(i, 48n)) -> Gc.Le(Nat.add(Nat.double(two), i), Nat.double(Nat.add(24n, two))):
  Li.le([two, i], [Li.Two{Li.E.v{1n}, Li.E.k{48n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, Li.E.d{Li.E.a{Li.E.k{24n}, Li.E.v{0n}}}, (h, Unit{}), {==})

# a half behind the frames that the place keeps
def behind(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +i: U32, +y: U32, +hi: Gc.Le(1n+U32.to_nat(i), 48n), +h: Same(two, v, x, a), g0: S.Note.is(v, Nat.add(a, two), i, y)) -> S.Note.is(x, Nat.add(a, two), i, y):
  +p = U32.to_nat(i)
  No2.at(v, x, Nat.add(a, two), i, y, (%Equal.sym(Nat, Nat.double(Nat.add(a, two)), Nat.add(Nat.double(a), Nat.double(two)), twice(a, two)) : {Me.Read(v, 1, Gr.U(Nat.add(_, p))) == Me.Read(x, 1, Gr.U(Nat.add(_, p))) : Mu()};
    %Equal.sym(Nat, Nat.add(Nat.add(Nat.double(a), Nat.double(two)), p), Nat.add(Nat.double(a), Nat.add(Nat.double(two), p)), K.add.assoc(Nat.double(a), Nat.double(two), p)) : {Me.Read(v, 1, Gr.U(_)) == Me.Read(x, 1, Gr.U(_)) : Mu()};
      No2.pick(Nat.double(Nat.add(24n, two)), Nat.add(Nat.double(two), p), v, x, Nat.double(a), next.in(Nat.double(two), p, Nat.double(Nat.add(24n, two)), fits(two, 1n+p, hi)), h)), g0)

def first.in(+two: Nat) -> Gc.Le(Nat.add(0n, Nat.double(two)), Nat.double(Nat.add(24n, two))):
  Li.le([two], Nil{}, Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.a{Li.E.k{24n}, Li.E.v{0n}}}, Unit{}, {==})

def Two(g: S.Prog) -> Nat:
  match g:
    case S.Prog{_, _, _, _, two}:
      two

def parked(g: S.Prog, +a: Nat, c: S.Cpu, +z: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +h: Same(Two(g), v, x, a), g0: S.Parked.at(g, a, c, z, v)) -> S.Parked.at(g, a, c, z, x):
  match g c h g0:
    case S.Prog{_, _, _, _, +two} S.Cpu{+pc, +fp, +alt, +sp, +acc} +h Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{x6, x7}}}}}}:
      +q = Nat.double(Nat.add(24n, two))
      ((%K.add.zero(Nat.double(a)) : S.Words.both(Nat.double(two), z, 0, Nat.add(128n, Nat.double(two)), x, 1, _); tail(Nat.double(two), 0, q, z, Nat.add(128n, Nat.double(two)), v, x, Nat.double(a), 0n, first.in(two), h, (%Equal.sym(Nat, Nat.add(Nat.double(a), 0n), Nat.double(a), K.add.zero(Nat.double(a))) : S.Words.both(Nat.double(two), z, 0, Nat.add(128n, Nat.double(two)), v, 1, _); x1))),
        ((%Equal.sym(Nat, Nat.double(Nat.add(a, two)), Nat.add(Nat.double(a), Nat.double(two)), twice(a, two)) : S.Words.both(16n, z, 0, Nat.add(Sl.Slice.links(two), 64n), x, 1, _); tail(16n, 0, q, z, Nat.add(Sl.Slice.links(two), 64n), v, x, Nat.double(a), Nat.double(two), fits(two, 16n, {==}), h, (%twice(a, two) : S.Words.both(16n, z, 0, Nat.add(Sl.Slice.links(two), 64n), v, 1, _); x2))),
          (behind(two, v, x, a, 36, fp, {==}, h, x3), (behind(two, v, x, a, 37, alt, {==}, h, x4), (behind(two, v, x, a, 38, acc, {==}, h, x5), (behind(two, v, x, a, 39, pc, {==}, h, x6), x7))))))

def old.two(g: N.Prog, +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, h: Same(N.Prog.two(g), v, x, a)) -> Same(Two(N.Prog.old(g)), v, x, a):
  match g h:
    case N.Prog{_, _, _, _, _, _} h:
      h

# the memory that it saw
def memory(+ks: H.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +o: H.Mem(), h: Lf.Around(m, k, shown, shown2), g0: Se.Lane.memory(ks, S.Cells{m, shown, ns, ss}, o)) -> Se.Lane.memory(ks, S.Cells{k, shown2, ns2, ss2}, o):
  match h g0:
    case Tuple{Tuple{b0, b}, more} Tuple{Tuple{+js, +e}, Tuple{a0, a}}:
      (Se.more.trans(ks, shown, shown2, (js, e), more), Se.same.on(Con{Se.Bottom(), ks}, m, k, o, (a0, a), (b0, Se.same.end(js, ks, m, k, (%e : Hp.Spots.same(_, m, k); b)))))

# the words of the watched frames that it saw
def seen.eq(+a: Nat, +two: Nat) -> {Nat.add(Nat.double(Nat.add(a, two)), 16n) == Nat.add(Nat.double(a), Nat.add(Nat.double(two), 16n)) : Nat}:
  Li.le.eq(Nat.add(Nat.double(Nat.add(a, two)), 16n), Nat.add(Nat.double(a), Nat.add(Nat.double(two), 16n)), Li.le([a, two], Nil{}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{16n}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.k{16n}}}, Unit{}, {==}),
    Li.le([a, two], Nil{}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.k{16n}}}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.k{16n}}, Unit{}, {==}))

def seen.in(+two: Nat) -> Gc.Le(Nat.add(Nat.add(Nat.double(two), 16n), 16n), Nat.double(Nat.add(24n, two))):
  Li.le([two], Nil{}, Li.E.a{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{16n}}, Li.E.k{16n}}, Li.E.d{Li.E.a{Li.E.k{24n}, Li.E.v{0n}}}, Unit{}, {==})

def seen(+two: Nat, +z: Mm.Buffers, +o: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +h: Same(two, v, x, a), g0: S.Words.both(16n, z, 1, o, v, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n))) -> S.Words.both(16n, z, 1, o, x, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n)):
  +e = seen.eq(a, two)
  %Equal.sym(Nat, Nat.add(Nat.double(Nat.add(a, two)), 16n), Nat.add(Nat.double(a), Nat.add(Nat.double(two), 16n)), e) : S.Words.both(16n, z, 1, o, x, 1, _)
  tail(16n, 1, Nat.double(Nat.add(24n, two)), z, o, v, x, Nat.double(a), Nat.add(Nat.double(two), 16n), seen.in(two), h, (%e : S.Words.both(16n, z, 1, o, v, 1, _); g0))

# its pieces are before the place
def before(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +e: La.Ctl(v, x), h: N.Pieces.before(v, two, a)) -> N.Pieces.before(x, two, a):
  match h:
    case Tuple{+p, Tuple{+q, Tuple{+c, Tuple{b1, Tuple{b2, Tuple{b3, b4}}}}}}:
      (p, (q, (c, (La.link(v, x, two, G.At.base(), p, e, b1), (La.link(v, x, two, G.At.many(), q, e, b2), (La.link(v, x, two, G.At.class(), c, e, b3), b4))))))

# the high halves of the two words that count
def Highs(+t: S.Space, +v: Mm.Buffers) -> Data:
  Gc.And({Me.Read(v, 1, U32.add(Ls.At(Nat.sub(S.Space.watch(t, 0n), 1n)), 1)) == Some{0} : Mu()}, {Me.Read(v, 1, U32.add(Ls.At(S.Space.watch(t, 958n)), 1)) == Some{0} : Mu()})

def highs(+t: S.Space, +m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +h: Id.Watched(m, k, v, x, As2.Watch(t)), g0: Highs(t, v)) -> Highs(t, x):
  match g0:
    case Tuple{a, b}:
      +o = As2.Watch(t)
      +lo = Id.Watched.low(m, k, v, x, o, h)
      (Id.as.was(v, x, 1, U32.add(Ls.At(Nat.sub(S.Space.watch(t, 0n), 1n)), 1), 0, Id.half(m, k, v, x, o, 0n, Nat.sub(S.Space.watch(t, 0n), 1n), 1, Id.first.at(t, lo), {==}, {==}, h), a),
        Id.as.was(v, x, 1, U32.add(Ls.At(S.Space.watch(t, 958n)), 1), 0, Id.half(m, k, v, x, o, 959n, S.Space.watch(t, 958n), 1, As2.watch.word(t, 958n, lo), {==}, {==}, h), b))

def parks.view(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +said: Re.Nats(), +id: Nat, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, 0n)), +ei: Ap.Of(ss, 0n, t), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), a: N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, ns, ss}, t, v)) -> N.Root.parks(g, es, r, fs, id, said, S.Cells{k, shown2, ns2, ss2}, t, x):
  match a:
    case Tuple{+q, Tuple{+c, Tuple{+z, Tuple{+o, Tuple{+ks, Tuple{+rs2, Tuple{l1, Tuple{Tuple{l2, Tuple{+ak, Tuple{al, an}}}, Tuple{Tuple{+j, Tuple{pb, ar}}, Tuple{pk, Tuple{Tuple{n1, Tuple{n2, Tuple{n3, Tuple{n4, Tuple{bw, hg}}}}}, Tuple{few, Tuple{Tuple{me, Tuple{s2, s3}}, Tuple{+en, Tuple{+nx, ju}}}}}}}}}}}}}}}:
      +two = N.Prog.two(g)
      +wo = Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)
      +kn = Hd.fst(Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), Gc.And(Sn.Parts(g, S.Cells{m, shown, ns, ss}), Gc.And(Re.All.had(ns, List.append(&2, Gc.Spot, ns2, gone)), Gc.And(Hp.Spots.more(shown, shown2), Gc.And(Cl.Sizes(gone, 6n), Gc.And(Cl.Sizes(gone, 24n), Cl.Sizes(gone, Nat.add(24n, two))))))), wo)
      +e0 = Ki.ctl(v, w, x, new)
      +sx = Hd.snd(Sc.Buffer.same(x, v, 0), Sc.Shared.same(x, w), new)
      +ab = Hd.arrays(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, ne, kn, sv, sx)
      +sm = same(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, v, x, q, Hd.one(v, u, sv), Hd.one(x, w, sx), wo, j)
      +wb = Hd.snd(Gc.Spots.has(ns2, q, Nat.add(24n, two)), Same(two, v, x, q), sm)
      (q, (c, (z, (o, (ks, (rs2, (La.link(v, x, two, G.At.park(), S.Bytes(q), e0, l1), ((La.link(v, x, two, G.At.wait(), S.Bytes(id), e0, l2), (ak, (La.link(v, x, two, G.At.asks(), ak, e0, al), an))), ((Hd.fst(Gc.Spots.has(ns2, q, Nat.add(24n, two)), Same(two, v, x, q), sm), (before(two, v, x, q, e0, pb), Id.as.was(v, x, 2, 0, 0, Equal.sym(Mu(), Me.Read(x, 2, 0), Me.Read(v, 2, 0), Vi.at.read(v, x, 2, 0, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 2), Mm.Buffers.at(x, 2), ab))), ar))), (parked(N.Prog.old(g), q, c, z, v, x, old.two(g, v, x, q, wb), pk),
        ((behind(two, v, x, q, 32, Gr.U(1n+List.length(&2, S.Entry, es)), {==}, wb, n1), (behind(two, v, x, q, 33, Gr.U(1n+List.length(&2, S.Entry, es)), {==}, wb, n2), (behind(two, v, x, q, 34, Gr.U(1n+List.length(&2, S.Entry, es)), {==}, wb, n3), (behind(two, v, x, q, 35, rs2, {==}, wb, n4), (seen(two, z, Nat.double(S.Space.watch(t, 0n)), v, x, q, wb, bw), highs(t, m, k, v, x, Id.watched(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, 0n, t, v, x, ne, ei, wo, Hd.one(v, u, sv), Hd.one(x, w, sx)), hg)))))),
          (few, ((memory(ks, m, shown, ns, ss, k, shown2, ns2, ss2, o, Wa.around(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, wo), me), (Se.buffer(z, v, x, 2, s2, ab), Se.buffer(z, v, x, 3, s3, Hd.program(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, kn, sv, sx)))), (en, (nx, La.jumps(g, 0n, None{}, es, r, fs, c, z, o, ks, ns, ss, ns2, ss2, N.Space.clean(t, en, nx), ju))))))))))))))))

def parks.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +said: Re.Nats(), +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +t: S.Space, +v: Mm.Buffers, +ne: No(Nat.is_eq(l, 0n)), +ei: Ap.Of(ss, 0n, t), pl: Gc.And(Ap.Of(ss2, 0n, t), Gc.Le(1n, 64n)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +sv: Sc.Shared.same(v, u), q: Hp.Ex(Mm.Buffers, x => Gc.And(Vi.New(v, w, x), S.View.of(w, 0n, N.Prog.two(g), x))),
  r1: S.Record.at(S.Cells{k, shown2, ns2, ss2}, id, S.Offer.frame(o), fs), r2: S.Records.at(es, S.Cells{k, shown2, ns2, ss2}), a: N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, ns, ss}, t, v)) -> N.Task.parks(g, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es}):
  match pl q:
    case Tuple{e2, _} Tuple{+x, Tuple{+new, y}}:
      (r1, (r2, (x, (y, (t, (e2, parks.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, said, id, r, fs, es, t, v, x, ne, ei, h, sv, new, a)))))))

# LEMMA
def parks(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +said: Re.Nats(), +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +ne: No(Nat.is_eq(l, 0n)), +iz: S.Yes(S.Nats.has(ids, id)), +ie: Ta.In(S.Entries.ids(es), ids), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.parks(g, said, S.Cells{m, shown, ns, ss}, u, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es})) ->
  N.Task.parks(g, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es}):
  match a:
    case Tuple{a1, Tuple{a2, Tuple{+v, Tuple{+y, Tuple{+t, Tuple{+ei, a3}}}}}}:
      parks.of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, said, id, o, r, fs, es, t, v, ne, ei, Ta.place(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, 0n, t, ne, ei, h), h, Ta.shared(u, 0n, N.Prog.two(g), v, y), Ta.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, 0n, v, ne, {==}, h, y), Ta.record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(o), fs, h, iz, a1), Ta.records(es, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, ie, a2), a3)

# A task that is due
# ------------------

def Wide(+xs: List<&2, U32>, +u: Mm.Buffers, +two: Nat, +b: U32, +wd: Nat) -> Data:
  N.Read.wide(xs, u, two, b, wd)

def width.told(+b: U32, h: Wa.Bank(b)) -> S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.width(), b))):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, b, 0, e) : S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.width(), _)))
      {==}
    case Inr{+e}:
      %Equal.sym(U32, b, 1, e) : S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.width(), _)))
      {==}

def wide(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +xs: List<&2, U32>, +b: U32, +wd: Nat, +bk: Wa.Bank(b), ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, b), h: Wide(xs, u, N.Prog.two(g), b, wd)) -> Wide(xs, w, N.Prog.two(g), b, wd):
  match ex h:
    case Tuple{+st, Tuple{+mi, _}} Tuple{a, Tuple{+x, Tuple{c, d}}}:
      (a, (x, (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st, mi, U32.add(G.At.width(), b), x, width.told(b, bk), c), d)))

def wide.few(+xs: List<&2, U32>, +u: Mm.Buffers, +two: Nat, +b: U32, +wd: Nat, h: Wide(xs, u, two, b, wd)) -> Gc.Le(List.length(&2, U32, xs), wd):
  match h:
    case Tuple{a, _}:
      a

def Among(+o: Nat, +i: Nat, +wd: Nat) -> Data:
  Gc.And(Gc.Le(o, i), Gc.Le(1n+i, wd))

def among(+o: Nat, +i: Nat, +wd: Nat, +hw: Gc.Le(wd, 64n), h: Among(o, i, wd)) -> Gc.Le(1n+i, 64n):
  match h:
    case Tuple{_, a}:
      K.le.trans(1n+i, wd, 64n, a, hw)

# the boards still say so
def boards(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +xs: List<&2, U32>, +i: Nat, +j: Nat, +n: Nat, +b: Bool, +e: U32, +y: U32, +wd: Nat, +r2: U32, +hx: Gc.Le(List.length(&2, U32, xs), 64n), +hn: Gc.Le(1n+n, 4n), h: No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), b2: Bt.Shown(xs, 0n, u, N.Prog.two(g), b, e), b3: Wide(xs, w, N.Prog.two(g), r2, wd), +b4: As.Takes(xs, i, j, n), b5: Bt.Slot.is(u, N.Prog.two(g), j, Bt.Place(b, 1n+n), y)) ->
  Gc.And(Bt.Shown(xs, 0n, w, N.Prog.two(g), b, e), Gc.And(Wide(xs, w, N.Prog.two(g), r2, wd), Gc.And(As.Takes(xs, i, j, n), Bt.Slot.is(w, N.Prog.two(g), j, Bt.Place(b, 1n+n), y)))):
  match h:
    case Tuple{Tuple{+kp, Tuple{+rm, Tuple{+fi, _}}}, _}:
      +bd = St.place(b, 1n+n, hn)
      (St.shown(xs, 0n, g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, u, w, b, e, fi, rm, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs), K.add.zero(List.length(&2, U32, xs))) : Gc.Le(_, 64n); hx), kp, b2),
        (b3, (b4, St.slot(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, u, w, j, Bt.Place(b, 1n+n), y, fi, rm, K.lt.le(j, 64n, Ss2.takes.lane(xs, i, j, n, hx, b4)), St.below(Bt.Place(b, 1n+n), bd), Inl{bd}, kp, b5))))

# LEMMA
def due(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: Es(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(N.Other(r)), +ne: No(Nat.is_eq(l, i)), +ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +iz: S.Yes(S.Nats.has(ids, id)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{m, shown, ns, ss}, u, S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{i}, p, es})) ->
  N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{k, shown2, ns2, ss2}, w, S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{i}, p, es}):
  match a:
    case Tuple{Tuple{+a1, wt}, Tuple{a2, Tuple{a3, Tuple{+xs, Tuple{+j, Tuple{+n, Tuple{+b1, Tuple{b2, Tuple{+b3, Tuple{+b4, b5}}}}}}}}}}:
      +hx = K.le.trans(List.length(&2, U32, xs), wd, 64n, wide.few(xs, u, N.Prog.two(g), N.Other(r), wd, b3), hw)
      ((a1, Id.waits(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, N.Prog.nums(g), N.Other(r), bk, e, i, among(o, i, wd, hw, a1), ne, h, ex, wt)), (a2, (Ta.record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(f), fs, h, iz, a3), (xs, (j, (n, (b1, boards(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, xs, i, j, n, U32.is_eq(N.Other(r), 1), e, S.Bytes(id), wd, N.Other(r), hx, b1, Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h), b2, wide(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, xs, N.Other(r), wd, bk, ex, b3), b4, b5))))))))
