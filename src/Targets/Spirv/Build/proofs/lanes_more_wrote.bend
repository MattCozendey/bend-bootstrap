# The words that the pass with Show and the pass without it write
# ===============================================================
#
#   old     LEMMA: the pass without Show, as a run on the slice v
#   cells   LEMMA: the records that Show makes are in the places of the lane
#   keeps   LEMMA: from the state us behind the pass without Show to the one behind the pass with it, bs2, only words of the lane change

import Base
import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_apart.bend as Ap
import ./lanes_atop.bend as At
import ./lanes_back_place.bend as Bpl
import ./lanes_shows_count.bend as Cu
import ./lanes_shows_ends.bend as Ed
import ./lanes_lane_ends.bend as En
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_joins_keeps.bend as Jk
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_steps_known.bend as Kn
import ./lanes_known_on.bend as Ko
import ./lanes_shows_late.bend as La
import ./lanes_lane_call.bend as Lc
import ../../../../Shared/proofs/lin.bend as Li
import ../../Link/proofs/state.bend as Lsx
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_lane.bend as Lx
import ./lanes_more_due.bend as Mdu
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_more_keeps.bend as Mk
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_places.bend as Mpx
import ./lanes_more_runs.bend as Mr
import ./lanes_more_step.bend as Mst
import ./lanes_more_writes.bend as Mw
import ./lanes_more_zones.bend as Mz
import ./lanes_now.bend as N
import ./lanes_note_law.bend as Nl
import ../../../../Shared/proofs/nums.bend as Nm
import ./lanes_shows_near.bend as Nr
import ../../../../Shared/proofs/num.bend as Nu
import ./lanes_own_zones.bend as Oz
import ./lanes_pieces.bend as P
import ../../Machine/proofs/pass_end.bend as Pe
import ./lanes_shows_pair.bend as Pi
import ./lanes_quits_cells.bend as Qc
import ./lanes_shows_quiet.bend as Qu
import ./lanes_records_kept.bend as Rk
import ./lanes_records.bend as Rs
import ./lanes_rest.bend as Rst
import ./lanes_shows_runs.bend as Ru
import ./lanes_state.bend as S
import ./lanes_saved.bend as Saxx
import ./lanes_show_code.bend as Scd
import ../../Shader/impl.bend as Shx
import ../../Machine/proofs/group.bend as Sl
import ./lanes_shows_state.bend as Sm
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_tail.bend as Tax
import ./lanes_topped.bend as Td2
import ./lanes_turn_keeps.bend as Tk
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_watch.bend as Wa
import ./lanes_shows_word.bend as Wd
import ../../Machine/proofs/zones.bend as Zo

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Ms() -> Data:
  Maybe<&2, Me.St>

# The pass without Show
# ---------------------

def Code() -> Shx.Code:
  G.Seq(Lc.Quiet.code(), Lx.Save.code())

def Old(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +t: U32, +i: Nat, +p: La.Two, +g: Tax.Gave) -> Data:
  Gc.And(Gc.And(St.There(La.Puts(p, t), v), St.There(Tax.Gives(g, Gr.U(i)), v)), Gc.And(Tax.Within(g, i, Ed.Lk(two)), Tk.Turn(Code(), Gr.U(l), vs, v, bs, So.Out.vars(two, ws, Ed.Last(p, g, t, i, v)), So.Out(two, ws, Ed.Last(p, g, t, i, v)), us, Ko.Start(l, two), Ko.Size(two))))

def old.turn(+c: Shx.Code, +l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +m: Bs(), +cs: Bs(), +us: Bs(), h: Pi.Saved(c, l, two, vs, v, bs, ws, m, cs, us)) -> Tk.Turn(G.Seq(c, Lx.Save.code()), Gr.U(l), vs, v, bs, So.Out.vars(two, ws, m), So.Out(two, ws, m), us, Ko.Start(l, two), Ko.Size(two)):
  (t, _) = h
  t

def tells() -> Wd.Tells(87n):
  Inl{{==}}

def old.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +ys: Vs(), +us: Bs(), +i: Nat, +t: U32, +u: Bs(), +rw: Lt.Room(ws), +fw: Tw.Is(ws, G.Fail(), 0), +pw: Gc.And(Tw.Is(ws, G.Base(), Gr.U(En.At(l, two))), Tw.Is(ws, G.Rel(), Gr.U(Ed.Lk(two)))),
  +r: {Lx.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {Lx.Does(Lx.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{ys, us}} : Ms()}, h: Ed.Here(l, two, b, vs, bs, v, i, t), k: Ru.Runs(l, two, t, i, vs, v, u, ws, cs)) ->
  Hp.Ex(La.Two, p => Hp.Ex(Tax.Gave, g => Old(l, two, vs, v, bs, ws, us, t, i, p, g))):
  match pw h k:
    case Tuple{+hb, +hr} Tuple{Tuple{+se, Tuple{+sz, Tuple{+f32, +f30}}}, Tuple{_, Tuple{Tuple{+lo, _}, Tuple{+s0, _}}}} Tuple{+p, Tuple{+g, Tuple{+zs, Tuple{Tuple{Tuple{+tp, +tg}, _}, Tuple{+wi, Tuple{_, Tuple{+vw, Tuple{_, +rv}}}}}}}}:
      (p, (g, ((tp, Qu.values(g, two, v, i, sz, wi)), (wi, old.turn(Lc.Quiet.code(), l, two, vs, v, bs, ws, Ed.Last(p, g, t, i, v), cs, us,
        Pi.saved.is(Lc.Quiet.code(), l, two, vs, v, bs, ws, Ed.Last(p, g, t, i, v), cs, ys, us, rs, Pi.saved(Lc.Quiet.code(), l, two, vs, v, bs, ws, Ed.Last(p, g, t, i, v), cs, {==}, se, rv, r, Pi.last.quiet(two, ws, t, i, p, g, v, (f32, f30), sz, rw, fw, hr, lo, wi, s0, tp, tg), (f32, (hb, vw)))))))))

# LEMMA
def old(+l: Nat, +two: Nat, +b: Nat, +c: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +ys: Vs(), +us: Bs(), +i: Nat, +t: U32, fc: Cu.Few(ws), +e: En.Ended(l, two, b, vs, bs, ws, cs), +fa: Tw.Is(vs, G.Fail(), 0), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n),
  +r: {Lx.Does(Lc.Quiet.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, +rs: {Lx.Does(Lx.Save.code(), Gr.U(l), Me.St{ws, cs}) == Some{Me.St{ys, us}} : Ms()}, +h: Ed.Here(l, two, b, vs, bs, v, i, t)) -> Hp.Ex(La.Two, p => Hp.Ex(Tax.Gave, g => Old(l, two, vs, v, bs, ws, us, t, i, p, g))):
  match fc e h:
    case Tuple{+f, Tuple{_, Tuple{+ff, +lf}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, +rn}}}} Tuple{_, Tuple{Tuple{+rm, _}, Tuple{Tuple{_, +ai}, _}}}:
      old.of(l, two, b, vs, v, bs, ws, cs, ys, us, i, t, Wd.Told(two, 87n, 1, v), Pe.room(Pe.End(), Gr.U(l), vs, bs, ws, cs, rm, rn), En.var.after(l, two, b, vs, bs, ws, cs, G.Fail(), 0, e, {==}, fa), Ed.placed.base(l, two, b, ws, En.placed.after(l, two, b, vs, bs, ws, cs, e)), r, rs, h,
        Ru.runs(l, two, c, f, t, i, vs, v, Wd.Told(two, 87n, 1, v), bs, ws, cs, rm, ai, ff, lf, Nr.near(l, two, b, c, 87n, t, i, vs, v, bs, tells(), he, lc, h), rn))

# The words that they write
# -------------------------

def twice(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {Nat.double(1n+p) == 1n+_ : Nat}
      %twice(p) : {Nat.double(1n+p) == 2n+_ : Nat}
      {==}

def near.le(+f: Nat, +k: Nat) -> Gc.Le(Nat.add(Nat.double(f), Nat.double(k)), Nat.mul(8n, Nat.add(k, f))):
  %Equal.sym(Nat, Nat.double(f), Nat.add(f, f), twice(f)) : Gc.Le(Nat.add(_, Nat.double(k)), Nat.mul(8n, Nat.add(k, f)))
  %Equal.sym(Nat, Nat.double(k), Nat.add(k, k), twice(k)) : Gc.Le(Nat.add(Nat.add(f, f), _), Nat.mul(8n, Nat.add(k, f)))
  +s = {Li.E.a{Li.E.v{1n}, Li.E.v{0n}} : Li.E}
  Li.le([f, k], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}}, Li.E.a{s, Li.E.a{s, Li.E.a{s, Li.E.a{s, Li.E.a{s, Li.E.a{s, Li.E.a{s, Li.E.a{s, Li.E.k{0n}}}}}}}}}, Unit{}, {==})

def near(+bb: Nat, +q: Nat, +fq: Wa.Fits16(q), +lg: Nl.Long(bb, q)) -> Qc.Fits(bb):
  Nu.fits.le(Nm.n32(), Nat.add(Nat.double(bb), Nat.double(960n)), Nat.mul(8n, Nat.add(960n, bb)), near.le(bb, 960n), Bpl.bytes(q, Nat.add(960n, bb), fq, At.long(bb, q, lg)))

# LEMMA
def cells(+es: Rs.Ones(), +hp: Nat, +q: Nat, +g: N.Prog, +l: Nat, +cs: S.Cells, +s: S.Space, +fq: Wa.Fits16(q), +h48: Gc.Le(Rs.All.end(es, hp), Mn.T(13n, q)), +of: Ap.Of(N.Cells.lanes(cs), l, s), c: P.Cover(Rk.All.notes(es, hp, Nil{}), Wa.Room(N.Prog.layout(g), s))) -> Mz.All.cells(es, hp, Rst.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{})):
  +qs = Rst.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))
  Mw.lifts(es, hp, g, l, cs, Nil{}, Mz.Links(), Nil{}, Wa.fst(Mz.All.cells(es, hp, Saxx.Spots(qs)), P.Cover(Nil{}, qs), Mz.cells(es, qs, hp, Nil{}, Bpl.bytes(q, Rs.All.end(es, hp), fq, h48), Mpx.trans(Rk.All.notes(es, hp, Nil{}), Wa.Room(N.Prog.layout(g), s), qs, c, Mw.covers(N.Prog.layout(g), N.Cells.lanes(cs), l, s, of)))))

def hs(+es: Rs.Ones(), +vs: Vs(), +v: Bs(), +hp: Nat, +g: N.Prog, +l: Nat, +cs: S.Cells, +hl: Gc.Le(1n+l, 64n), +ro: Rst.Room(N.Prog.two(g)), +ln: Gc.Le(List.length(&2, Rs.One, es), 8n), c: Mz.All.cells(es, hp, Rst.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}))) -> Mk.Ins(Mdu.Hs(es, N.Prog.two(g), vs, v, hp), Rst.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}), Ko.Start(l, N.Prog.two(g))):
  +two = N.Prog.two(g)
  +p = Mdu.P(es, hp)
  Mz.shown(es, Ak.Limit(v), Mdu.Q(two, vs, v, p), Mdu.Gq(two, vs, v, p), Mdu.Tq(two, vs, v, p), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Gr.U(Sl.Slice.links(two)), hp, Mdu.Tp(v), Mdu.St0(v), Mdu.Lm(v), Mdu.Nb(two, vs, v), Nil{}, ln, Rst.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}), Ko.Start(l, two), Mz.has(g, l, cs, Nil{}, Nil{}, hl, ro), c, Unit{})

# LEMMA. p, g1: what the pass without Show writes, gv: the values that the other one gives back
def keeps(+g: N.Prog, +l: Nat, +cs: S.Cells, +t: U32, +i: Nat, +p: La.Two, +g1: Tax.Gave, +gv: Tax.Gave, +bb: Nat, +c: Nat, +x: Nat, +hs: St.Stores(), +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +ys: Vs(), +ws2: Vs(), +u: Bs(), +w: Bs(), +hl: Gc.Le(1n+l, 64n), +ro: Rst.Room(N.Prog.two(g)), +sz: So.Sized(N.Prog.two(g), v),
  o: Old(l, N.Prog.two(g), vs, v, bs, ws, u, t, i, p, g1), +t2: Tk.Turn(Mst.Code(), Gr.U(l), vs, v, bs, ys, So.Out(N.Prog.two(g), ws2, Mr.Last(gv, i, Td2.Cs(bb, c, x), hs, v)), w, Ko.Start(l, N.Prog.two(g)), Ko.Size(N.Prog.two(g))),
  +lo: Gc.Le(64n, i), +wi: Tax.Within(gv, i, Sl.Slice.links(N.Prog.two(g))), +tw: Mw.Two(t, bb), +a5: St.There(Td2.Cs(bb, c, x), v), +a6: St.There(hs, v), +ce: Tk.Cells.in([Lsx.At(bb), Lsx.At(Td2.Late(bb))], Rst.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{})), +ih: Mk.Ins(hs, Rst.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}), Ko.Start(l, N.Prog.two(g)))) ->
  Saxx.Keeps(Rst.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}), u, w):
  ((+a4, +a3), (+w1, +t1)) = o
  +two = N.Prog.two(g)
  +zs = Rst.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{})
  +ts = Td2.Cs(bb, c, x)
  +gs = Tax.Gives(g1, Gr.U(i))
  +gs2 = Tax.Gives(gv, Gr.U(i))
  +st = Ko.Start(l, two)
  +ss = So.Puts(two, ws, Ed.Last(p, g1, t, i, v))
  +ss2 = So.Puts(two, ws2, Mr.Last(gv, i, ts, hs, v))
  +rs = La.Puts(p, t)
  +r2 = Kn.Over(ts, hs)
  +lw = Jk.step(g, l, cs, Nil{}, Mz.Links(), Nil{})
  +z = {Oz.control(g, l, cs, Nil{}, Mz.Links(), Nil{}, Zo.Zone{True{}, 0, Nat.add(Oz.Start(g, l), 6n), Nat.sub(Sl.Slice.links(two), 6n)}, Inl{{==}}) : Oz.In(zs, Zo.Zone{True{}, 0, Nat.add(Oz.Start(g, l), 6n), Nat.sub(Sl.Slice.links(two), 6n)})}
  Mk.keeps(Code(), Mst.Code(), Gr.U(l), vs, v, bs, So.Out.vars(two, ws, Ed.Last(p, g1, t, i, v)), u, ys, w, st, Ko.Size(two), Mst.All(ss, gs, rs), Mst.All(ss2, gs2, r2), zs, {==},
    (%Mst.all.after(ss, gs, rs, v) : Tk.Turn(Code(), Gr.U(l), vs, v, bs, So.Out.vars(two, ws, Ed.Last(p, g1, t, i, v)), _, u, st, Ko.Size(two)); t1),
    (%Mst.all.after(ss2, gs2, r2, v) : Tk.Turn(Mst.Code(), Gr.U(l), vs, v, bs, ys, _, w, st, Ko.Size(two)); (%Equal.sym(Bs(), St.After(Kn.Over(ts, hs), v), St.After(ts, St.After(hs, v)), Sm.after.over(ts, hs, v)) : Tk.Turn(Mst.Code(), Gr.U(l), vs, v, bs, ys, St.After(ss2, St.After(gs2, _)), w, st, Ko.Size(two)); t2)),
    Scd.there.over(ss, Kn.Over(gs, rs), v, Mst.save.there(two, ws, Ed.Last(p, g1, t, i, v), v, sz), Scd.there.over(gs, rs, v, a3, a4)),
    Scd.there.over(ss2, Kn.Over(gs2, r2), v, Mst.save.there(two, ws2, Mr.Last(gv, i, ts, hs, v), v, sz), Scd.there.over(gs2, r2, v, Qu.values(gv, two, v, i, sz, wi), Scd.there.over(ts, hs, v, a5, a6))),
    Mk.over(ss, Kn.Over(gs, rs), zs, st, Mw.saves(l, two, zs, ws, Ed.Last(p, g1, t, i, v), hl, ro, lw), Mk.over(gs, rs, zs, st, Mw.gives(g1, l, two, zs, i, lo, w1, hl, ro, z), Mw.puts(p, t, bb, zs, st, tw, ce))),
    Mk.over(ss2, Kn.Over(gs2, r2), zs, st, Mw.saves(l, two, zs, ws2, Mr.Last(gv, i, ts, hs, v), hl, ro, lw), Mk.over(gs2, r2, zs, st, Mw.gives(gv, l, two, zs, i, lo, wi, hl, ro, z), Mk.over(ts, hs, zs, st, Mw.tops(bb, c, x, zs, st, ce), ih))))
