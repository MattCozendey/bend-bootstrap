# The saved words after Show, for LEMMA turn of ./lanes_shows_turn.bend
# ====================================================================
#
#   vals    what stands in the variables that the second save reads
#   marks   the entries with the new ones keep their marks
#   joins   the word of the join

import Base
import ./lanes_shows_ends.bend as Ed
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_lists.bend as Ls
import ./lanes_shows_turn.bend as Lst
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/impl.bend as Ma
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_calls.bend as Mcs
import ./lanes_more_due.bend as Mdu
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_links.bend as Mli
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_passed.bend as Mpa
import ./lanes_more_record.bend as Mrc
import ./lanes_make_ready.bend as Mre
import ./lanes_more_ran.bend as Mrn
import ./lanes_more_saves.bend as Msa
import ./lanes_more_view.bend as Mvi
import ./lanes_shows_memory.bend as My
import ./lanes_now.bend as N
import ./lanes_note_law.bend as Nl
import ./lanes_note_run.bend as Nrx
import ./lanes_start_saved.bend as Ns
import ./lanes_shows_pads.bend as Pa
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ./lanes_state.bend as S
import ./lanes_saves_on.bend as So
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Machine/proofs/stores.bend as St
import ./lanes_steps.bend as T
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_tail.bend as Tax
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def cpu(+w: Bs(), +a1: U32, +a2: U32, +a3: U32, +a4: U32, +a5: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, h: S.Cpu.saved(S.Cpu{a1, a2, a3, a4, a5}, w), g: S.Cpu.saved(S.Cpu{pc, fp, alt, sp, acc}, w)) ->
  Gc.And({a1 == pc : U32}, Gc.And({a2 == fp : U32}, Gc.And({a3 == alt : U32}, Gc.And({a4 == sp : U32}, {a5 == acc : U32})))):
  (x1, (x2, (x3, (x4, x5)))) = h
  (y1, (y2, (y3, (y4, y5)))) = g
  (Mcs.some(Me.Read(w, 0, 6), a1, pc, x1, y1), (Mcs.some(Me.Read(w, 0, 7), a2, fp, x2, y2), (Mcs.some(Me.Read(w, 0, 8), a3, alt, x3, y3), (Mcs.some(Me.Read(w, 0, 9), a4, sp, x4, y4), Mcs.some(Me.Read(w, 0, 10), a5, acc, x5, y5)))))

def own(+two: Nat, +ws: Vs(), +la: Bs(), +sz: So.Sized(two, la), +rw: Lt.Room(ws)) -> S.Cpu.saved(S.Cpu{T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc())}, So.Out(two, ws, la)):
  Ns.machine(S.Cpu{T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc())}, two, ws, la, sz, (Mrn.is.at(ws, Ma.Pc(), rw, {==}), (Mrn.is.at(ws, Ma.Fp(), rw, {==}), (Mrn.is.at(ws, Ma.Alt(), rw, {==}), (Mrn.is.at(ws, Ma.Sp(), rw, {==}), Mrn.is.at(ws, Ma.Acc(), rw, {==}))))))

def ent(+two: Nat, +ws: Vs(), +la: Bs(), +c: Nat, +sz: So.Sized(two, la), +l20: S.Link.is(So.Out(two, ws, la), two, 20, Gr.U(c))) -> {T.D(ws, G.Ent()) == Gr.U(c) : U32}:
  Mcs.some(S.Link(So.Out(two, ws, la), two, 20), T.D(ws, G.Ent()), Gr.U(c), Ns.six.ent(two, ws, la, Ns.written(two, ws, la, sz)), l20)

def vals.of(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +gg: Tax.Gave, +i: Nat, +k: Nat, +c1: Gc.And({T.D(ws, Ma.Pc()) == pc : U32}, Gc.And({T.D(ws, Ma.Fp()) == fp : U32}, Gc.And({T.D(ws, Ma.Alt()) == alt : U32}, Gc.And({T.D(ws, Ma.Sp()) == sp : U32}, {T.D(ws, Ma.Acc()) == acc : U32})))), +en: {T.D(ws, G.Ent()) == Gr.U(c) : U32}, +to: Msa.Topped(es, two, vs, v, hp, bb, c, ws, us, k), sa: Msa.Sames(es, two, vs, v, hp, bb, c, ws, us)) ->
  Mvi.Vals(two, Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i), pc, fp, alt, sp, acc, Gr.U(c), Gr.U(c), T.D(ws, G.Join()), 0, So.Fc.on(two, Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i)), U32.and(T.D(vs, G.Ready()), Nrx.Mask(Gr.U(c)))):
  (+e1, (+e2, (+e3, (+e4, +e5)))) = c1
  ((_, +ri), (+s0, +rd)) = to
  ((+a1, (+a2, (+a3, (+a4, +a5)))), (+a6, +a7)) = sa
  +x = Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us)
  ((Equal.trans(U32, T.D(x, Ma.Pc()), T.D(ws, Ma.Pc()), pc, a1, e1), (Equal.trans(U32, T.D(x, Ma.Fp()), T.D(ws, Ma.Fp()), fp, a2, e2), (Equal.trans(U32, T.D(x, Ma.Alt()), T.D(ws, Ma.Alt()), alt, a3, e3), (Equal.trans(U32, T.D(x, Ma.Sp()), T.D(ws, Ma.Sp()), sp, a4, e4), Equal.trans(U32, T.D(x, Ma.Acc()), T.D(ws, Ma.Acc()), acc, a5, e5))))),
    (ri, (Equal.trans(U32, T.D(x, G.Ent()), T.D(ws, G.Ent()), Gr.U(c), a6, en), (a7, (s0, ({==}, rd))))))

# LEMMA
def vals(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +la: Bs(), +gg: Tax.Gave, +i: Nat, +k: Nat, +sz: So.Sized(two, la), +rw: Lt.Room(ws), +to: Msa.Topped(es, two, vs, v, hp, bb, c, ws, us, k), +tt: Mpa.Tops(es, two, vs, v, hp, bb, c, us), +cs: S.Cpu.saved(S.Cpu{pc, fp, alt, sp, acc}, So.Out(two, ws, la)), +l20: S.Link.is(So.Out(two, ws, la), two, 20, Gr.U(c))) ->
  Mvi.Vals(two, Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i), pc, fp, alt, sp, acc, Gr.U(c), Gr.U(c), T.D(ws, G.Join()), 0, So.Fc.on(two, Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i)), U32.and(T.D(vs, G.Ready()), Nrx.Mask(Gr.U(c)))):
  vals.of(es, two, vs, v, hp, bb, c, ws, us, pc, fp, alt, sp, acc, gg, i, k, cpu(So.Out(two, ws, la), T.D(ws, Ma.Pc()), T.D(ws, Ma.Fp()), T.D(ws, Ma.Alt()), T.D(ws, Ma.Sp()), T.D(ws, Ma.Acc()), pc, fp, alt, sp, acc, own(two, ws, la, sz, rw), cs), ent(two, ws, la, c, sz, l20), to, Msa.sames(es, two, vs, v, hp, bb, c, ws, us, rw, Msa.of(es, two, vs, v, hp, bb, c, us, tt)))

def number(+x: U32, +c: Nat, +d: Nat, +e: {c == d : Nat}, h: {x == Gr.U(c) : U32}) -> {x == Gr.U(d) : U32}:
  (%e : {x == Gr.U(_) : U32}; h)

# LEMMA
def marks(+ps2: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +gg: Tax.Gave, +i: Nat, +w: Bs(), +o: Nat, +os: Ta.Entries(), +zs: List<&2, S.Noted>, +q: Nat,
  +sz: So.Sized(two, v), +hq: Pa.Quiet(ps2), +hr: Pa.Quiet(qs), +ek: {Nat.add(o, Ta.Len(os)) == Pa.Up(ps2, 0n) : Nat}, +l8: Gc.Le(Nat.add(Nat.add(o, Ta.Len(os)), Rl.Count(Rl.Ones(xs))), 8n), +lo: Gc.Le(64n, i), +wi: Tax.Within(gg, i, Ed.Lk(two)), +th: St.There(Mdu.Hs(My.Es(ps2, xs, qs), two, vs, v, hp), v), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +lg: Nl.Long(bb, q),
  +near: Mn.Near(hp), +h4: Gc.Le(4n, hp), +ec: {c == Nat.add(Nat.add(o, Ta.Len(os)), Ta.Lens(Ta.All(xs, zs))) : Nat}, +to: Msa.Topped(My.Es(ps2, xs, qs), two, vs, v, hp, bb, c, ws, us, Nat.add(o, Ta.Len(os))), +l44: S.Link.is(w, two, 44, Gr.U(Nat.add(o, Ta.Len(os)))), +h: N.Entries.count(w, two, o, os), +fu: Ta.Full(Nat.add(Nat.add(o, Ta.Len(os)), Rl.Count(Rl.Ones(xs))), zs)) ->
  Ta.Marks(o, Ta.Es(os, xs, hp), So.Fc.on(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, c, ws, us), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, c, gg, i))):
  ((+fc, +ri), _) = to
  +es = My.Es(ps2, xs, qs)
  +x2 = Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us)
  Mli.marks(two, x2, Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i), w, o, os, xs, zs, hp, Mre.bytes.some(hp, near, K.le.trans(1n, 4n, hp, {==}, h4)), fc, number(T.D(x2, G.Ripe()), c, Nat.add(Nat.add(o, Ta.Len(os)), Ta.Lens(Ta.All(xs, zs))), ec, ri), l44, h, fu,
    Mrc.first(xs, ps2, qs, two, vs, v, hp, Mbh.Ts(es, two, vs, v, hp, bb, c), gg, i, Nat.add(o, Ta.Len(os)), sz, hq, hr, ek, l8, lo, wi, Mbh.wrote(es, two, vs, v, hp, bb, c, q, fq, pg, lg), th, {==}))

# LEMMA
def joins(+es: Rs.Ones(), +two: Nat, +vs: Vs(), +v: Bs(), +hp: Nat, +bb: Nat, +c: Nat, +ws: Vs(), +us: Lt.Sets(), +la: Bs(), +gg: Tax.Gave, +i: Nat, +k: Nat, +e: Ssp.Call, +ow: Bool, +fs: Ls.Frs(), +sz: So.Sized(two, la), +to: Msa.Topped(es, two, vs, v, hp, bb, c, ws, us, k), +l20: S.Link.is(So.Out(two, ws, la), two, 20, Gr.U(c)), +l44: S.Link.is(So.Out(two, ws, la), two, 44, Gr.U(k)), h: N.Join.now(So.Out(two, ws, la), two, e, ow, fs)) ->
  Lst.Joins(T.D(ws, G.Join()), Gr.U(c), So.Fc.on(two, Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i)), e, ow, fs):
  ((+fc, +ri), _) = to
  Mli.joins(two, Mpa.Ws(es, two, vs, v, hp, bb, c, ws, us), Mpa.Mem(es, two, vs, v, hp, bb, c, gg, i), So.Out(two, ws, la), c, k, T.D(ws, G.Join()), e, ow, fs, fc, ri, l20, Ns.six.join(two, ws, la, Ns.written(two, ws, la, sz)), l44, h)
