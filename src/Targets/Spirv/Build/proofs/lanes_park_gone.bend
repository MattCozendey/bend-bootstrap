# The first lane parks its place: from the call beside to the frames on their way
# ==============================================================================
#
# `run` of ./lanes_park_turn.bend and Park of ../../Machine/proofs/park_away.bend, one behind the other. Beside writes the frame of the call at the last entry before Park begins: what Park asks holds behind that too (LEMMA leaving), so it is
# enough that it holds before. LEMMA parted: Park runs then, and the lane is between Park and the first pass.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/floats/mul.bend as Fm
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/passes_code.bend as P
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/park_turn.bend as Tu
import ../../Machine/proofs/park_twin.bend as Tw
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/park_regs.bend as Re
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/park_back.bend as Bk
import ../../Machine/proofs/park_round.bend as Ro
import ../../Machine/proofs/sure.bend as Su
import ../../Machine/proofs/park_show.bend as Sw
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_away.bend as Aw
import ./lanes_note_run.bend as Nr
import ./lanes_park_turn.bend as Pq

def Vals() -> Data:
  List<&2, U32>

# the buffers, when the frame of the call beside is written at p
def Put(+g: U32, +gh: U32, +p: U32, +v: Mm.Buffers) -> Mm.Buffers:
  St.After(Nr.Cs2(g, gh, p), v)

def There(+g: U32, +gh: U32, +p: U32, +v: Mm.Buffers) -> Data:
  St.There(Nr.Cs2(g, gh, p), v)

# the slice is not written
def slice.same(+g: U32, +gh: U32, +p: U32, +v: Mm.Buffers, +b: U32, +i: U32, +t: There(g, gh, p, v), +o: {U32.is_eq(1, b) == False{} : Bool}) -> {Me.Read(Put(g, gh, p, v), b, i) == Me.Read(v, b, i) : Maybe<&2, U32>}:
  +m = {Me.Read(v, b, i) : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(Put(g, gh, p, v), b, i), St.Get(Nr.Cs2(g, gh, p), v, b, i), m, St.get(Nr.Cs2(g, gh, p), v, b, i, t),
    (%Equal.sym(Bool, U32.is_eq(1, b), False{}, o) : {Bool.pick(Maybe<&2, U32>, Bool.and(_, U32.is_eq(U32.add(p, 1), i)), Some{gh}, Bool.pick(Maybe<&2, U32>, Bool.and(_, U32.is_eq(p, i)), Some{g}, Me.Read(v, b, i))) == m : Maybe<&2, U32>}; {==}))

def said(+g: U32, +gh: U32, +p: U32, +v: Mm.Buffers, +b: U32, +i: U32, +x: U32, +t: There(g, gh, p, v), +o: {U32.is_eq(1, b) == False{} : Bool}, h: {Me.Read(v, b, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(Put(g, gh, p, v), b, i) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(Put(g, gh, p, v), b, i), Me.Read(v, b, i), Some{x}, slice.same(g, gh, p, v, b, i, t, o), h)

def room.put(+g: U32, +gh: U32, +p: U32, +v: Mm.Buffers, +b: U32, +top: Nat, +t: There(g, gh, p, v), h: Pw.Room(v, b, top)) -> Pw.Room(Put(g, gh, p, v), b, top):
  Sw.room.move(v, Put(g, gh, p, v), b, top, St.after.size(Nr.Cs2(g, gh, p), v, b, t), h)

def before.of(+g: U32, +gh: U32, +p: U32, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +e: Nat, +w: U32, h: Le.Has.all([Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, Le.Known{G.Ent(), Gr.U(e)}], vs),
  +r1: {Me.Read(Put(g, gh, p, v), 0, Gr.U(Po.L(two, Nat.add(62n, Ps.Two(e))))) == Some{w} : Maybe<&2, U32>}, +r2: {Me.Read(Put(g, gh, p, v), 0, Gr.U(16n)) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}, +r3: {Me.Read(Put(g, gh, p, v), 0, Gr.U(54n)) == Some{Gr.U(Nat.mul(8n, b))} : Maybe<&2, U32>}) -> Po.Before(vs, Put(g, gh, p, v), two, e, w, a, b):
  (h1, (h2, (h3, _))) = h
  ((h1, (h2, h3)), (r1, (r2, r3)))

def before(+g: U32, +gh: U32, +p: U32, +j: U32, +ws: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +e: Nat, +w: U32, +rv: Le.Room(ws), +t: There(g, gh, p, v), h: Po.Before(ws, v, two, e, w, a, b)) -> Po.Before(Le.Puts(Pq.Us(p, j), ws), Put(g, gh, p, v), two, e, w, a, b):
  ((+h1, (+h2, +h3)), (+r1, (+r2, +r3))) = h
  +k = {Le.looks([Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, Le.Known{G.Ent(), Gr.U(e)}], Pq.Us(p, j), ws, rv, {==}, (h1, (h2, (h3, Unit{})))) : Le.Has.all([Le.Known{Ma.Two(), Gr.U(two)}, Le.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, Le.Known{G.Ent(), Gr.U(e)}], Le.Puts(Pq.Us(p, j), ws))}
  before.of(g, gh, p, Le.Puts(Pq.Us(p, j), ws), v, two, a, b, e, w, k, said(g, gh, p, v, 0, Gr.U(Po.L(two, Nat.add(62n, Ps.Two(e)))), w, t, {==}, r1), said(g, gh, p, v, 0, Gr.U(16n), Gr.U(Nat.mul(8n, a)), t, {==}, r2), said(g, gh, p, v, 0, Gr.U(54n), Gr.U(Nat.mul(8n, b)), t, {==}, r3))

def eight(+p: U32, +j: U32, +ws: Vals(), +rv: Le.Room(ws), +e: Nat, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, h: Le.Has.all(Pk.Eight(e, f, rp, rd, fp, al, ac, pc), ws)) -> Le.Has.all(Pk.Eight(e, f, rp, rd, fp, al, ac, pc), Le.Puts(Pq.Us(p, j), ws)):
  (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, _)))))))) = h
  Le.looks(Pk.Eight(e, f, rp, rd, fp, al, ac, pc), Pq.Us(p, j), ws, rv, {==}, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, Unit{})))))))))

# LEMMA. What Park asks holds behind the two words too
def leaving(+q: Nat, +g: U32, +gh: U32, +p: U32, +j: U32, +ws: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +e: Nat, +w: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +t: There(g, gh, p, v), h: Aw.Leaving(q, two, a, b, r, e, w, Pk.Eight(e, f, rp, rd, fp, al, ac, pc), ws, v)) ->
  Aw.Leaving(q, two, a, b, r, e, w, Pk.Eight(e, f, rp, rd, fp, al, ac, pc), Le.Puts(Pq.Us(p, j), ws), Put(g, gh, p, v)):
  ((hb, (hx, +rv)), (nu, (((s0, (s1, s2)), h4), en))) = h
  ((before(g, gh, p, j, ws, v, two, a, b, e, w, rv, t, hb), (eight(p, j, ws, rv, e, f, rp, rd, fp, al, ac, pc, hx), Le.room.puts(Pq.Us(p, j), ws, rv))),
    (nu, (((room.put(g, gh, p, v, 0, Sl.Slice.size(two), t, s0), (room.put(g, gh, p, v, 1, Nat.add(Pr.Note1(two, a), 40n), t, s1), room.put(g, gh, p, v, 1, Nat.add(r, 16n), t, s2))), said(g, gh, p, v, 3, 4, Gr.U(two), t, {==}, h4)), en)))

# what a lane has between Park and the first pass, and what of the memory is as it was
def Out(+n: U32, +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +xs: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +pc: U32) -> Type:
  Aw.Parted(n, two, a, r, e, w, xs, vs, v, ws, ds, pc) & (@+x: Nat -> Pc.Fits(x) -> Aw.Beside(two, a, x) -> {Me.Read(ds, 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : Maybe<&2, U32>})

def out.of(+n: U32, +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +xs: Le.Sets(), +vs: Vals(), +v: Mm.Buffers, +g: Re.Fill(xs, 32n, 40n), +h: Pk.Memory(two, a, r, v), +le: Li.Le(e, 8n), +hs: Sw.Slice(two, vs, Pk.Done(xs, two, a, r, e, w, v)),
  p: Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => Sigma<&2, &2, U32, pc => Aw.Parted(n, two, a, r, e, w, xs, vs, v, ws, ds, pc)>>>) -> Sigma<Vals(), ws => Sigma<Mm.Buffers, ds => Sigma<U32, pc => Out(n, two, a, r, e, w, xs, vs, v, ws, ds, pc)>>>:
  (+ws, (+ds, (+pc, ((+f1, +f2), +tl)))) = p
  +z = Pk.Done(xs, two, a, r, e, w, v)
  (ws, (ds, (pc, (((f1, f2), tl), +x => +fx => +o => Equal.trans(Maybe<&2, U32>, Me.Read(ds, 1, Gr.U(x)), Me.Read(z, 1, Gr.U(x)), Me.Read(v, 1, Gr.U(x)), Sw.mem(n, two, vs, z, ws, ds, f1, hs, Gr.U(x)), Aw.beside(xs, two, a, r, e, w, v, h, le, g, x, fx, o))))))

# LEMMA. Park runs
def parted(+q: Nat, +n: U32, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +e: Nat, +w: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vs: Vals(), +v: Mm.Buffers, h: Aw.Leaving(q, two, a, b, r, e, w, Pk.Eight(e, f, rp, rd, fp, al, ac, pc), vs, v)) ->
  Sigma<Vals(), ws => Sigma<Mm.Buffers, ds => Sigma<U32, pb => Out(n, two, a, r, e, w, Pk.Eight(e, f, rp, rd, fp, al, ac, pc), vs, v, ws, ds, pb)>>>:
  ((+hb, (+hx, +rv)), ((+nu, (+aw, +le)), ((+hm, +h4), +en))) = h
  +xs = Pk.Eight(e, f, rp, rd, fp, al, ac, pc)
  +g = {Pk.eight.fill(e, f, rp, rd, fp, al, ac, pc) : Re.Fill(xs, 32n, 40n)}
  +z = Pk.Done(xs, two, a, r, e, w, v)
  +md = {Pk.memory.done(xs, two, a, r, e, w, v, hm, le, g) : Pk.Memory(two, a, r, z)}
  +tr = {Aw.before.two(vs, v, two, e, w, a, b, hb) : K.P2(Ps.Held(vs, Ma.Two(), Gr.U(two)), Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))))}
  +ht = {K.p2.fst(Ps.Held(vs, Ma.Two(), Gr.U(two)), Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), tr) : Ps.Held(vs, Ma.Two(), Gr.U(two))}
  +hr = {K.p2.snd(Ps.Held(vs, Ma.Two(), Gr.U(two)), Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), tr) : Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))}
  +hs = {(({==}, rv), ((Unit{}, (hr, Unit{})), (Pk.slice.of(two, a, r, z, md), Equal.trans(Maybe<&2, U32>, Me.Read(z, 3, 4), Me.Read(v, 3, 4), Some{Gr.U(two)}, Aw.table(xs, two, a, r, e, w, v, hm, le, g), h4)))) : Sw.Slice(two, vs, z)}
  +ld = {Aw.links.done(xs, two, a, r, e, w, v, hm, le, g) : Aw.Links(two, a, w, z)}
  out.of(n, two, a, r, e, w, xs, vs, v, g, hm, le, hs,
    Aw.parted.of(n, two, a, r, e, w, xs, vs, v, g, hm, aw, le, hs, ht, Pk.parks(vs, n, v, two, a, b, r, e, w, f, rp, rd, fp, al, ac, pc, hb, nu, hm, le, hx),
      Sw.fin(n, two, a, vs, z, pc, Aw.pc.of(e, f, rp, rd, fp, al, ac, pc, vs, hx), ht, hs, K.p2.fst({Me.Read(z, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}, {Me.Read(z, 0, Gr.U(Po.L(two, 120n))) == Some{w} : Maybe<&2, U32>}, ld), Aw.place.end(two, a, r, z, md))))

def gone.of(+n: U32, +rest: Sh.Code, +two: Nat, +a: Nat, +r: Nat, +e: Nat, +w: U32, +xs: Le.Sets(), +ws: Vals(), +v: Mm.Buffers, +vs: Vals(), +z: Mm.Buffers, +c: {Me.Code.run(rest, n, 0, 0, ws, v) == Me.Code.run(G.Park(), n, 0, 0, vs, z) : Maybe<&2, Me.St>},
  h: Sigma<Vals(), us => Sigma<Mm.Buffers, ds => Sigma<U32, pb => Out(n, two, a, r, e, w, xs, vs, z, us, ds, pb)>>>) -> Sigma<Vals(), us => Sigma<Mm.Buffers, ds => Sigma<U32, pb => {Me.Code.run(rest, n, 0, 0, ws, v) == Some{Me.St{Sw.Ended(us, a, pb), ds}} : Maybe<&2, Me.St>} & Out(n, two, a, r, e, w, xs, vs, z, us, ds, pb)>>>:
  (+us, (+ds, (+pb, (((+f1, +f2), +tl), k)))) = h
  (us, (ds, (pb, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(rest, n, 0, 0, ws, v), Me.Code.run(G.Park(), n, 0, 0, vs, z), Some{Me.St{Sw.Ended(us, a, pb), ds}}, c, f2), (((f1, f2), tl), k)))))

# LEMMA. From the call beside to the first pass of the way out. rest: any code that comes to Park with the frame of the call written, so Be.Rest by `run` of ./lanes_park_turn.bend
def gone(+q: Nat, +n: U32, +rest: Sh.Code, +g: U32, +gh: U32, +p: U32, +j: U32, +two: Nat, +a: Nat, +b: Nat, +r: Nat, +e: Nat, +w: U32, +f: U32, +rp: U32, +rd: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +ws: Vals(), +v: Mm.Buffers, +t: There(g, gh, p, v), +h: Aw.Leaving(q, two, a, b, r, e, w, Pk.Eight(e, f, rp, rd, fp, al, ac, pc), ws, v),
  +c: {Me.Code.run(rest, n, 0, 0, ws, v) == Me.Code.run(G.Park(), n, 0, 0, Le.Puts(Pq.Us(p, j), ws), Put(g, gh, p, v)) : Maybe<&2, Me.St>}) ->
  Sigma<Vals(), us => Sigma<Mm.Buffers, ds => Sigma<U32, pb => {Me.Code.run(rest, n, 0, 0, ws, v) == Some{Me.St{Sw.Ended(us, a, pb), ds}} : Maybe<&2, Me.St>} & Out(n, two, a, r, e, w, Pk.Eight(e, f, rp, rd, fp, al, ac, pc), Le.Puts(Pq.Us(p, j), ws), Put(g, gh, p, v), us, ds, pb)>>>:
  gone.of(n, rest, two, a, r, e, w, Pk.Eight(e, f, rp, rd, fp, al, ac, pc), ws, v, Le.Puts(Pq.Us(p, j), ws), Put(g, gh, p, v), c, parted(q, n, two, a, b, r, e, w, f, rp, rd, fp, al, ac, pc, Le.Puts(Pq.Us(p, j), ws), Put(g, gh, p, v), leaving(q, g, gh, p, j, ws, v, two, a, b, r, e, w, f, rp, rd, fp, al, ac, pc, t, h)))
