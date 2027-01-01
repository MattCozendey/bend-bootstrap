# The first lane in a dispatch in which the call does not come
# ============================================================
#
# The parts in one: the start (./lanes_boots_first.bend), the turns (./lanes_boots_loop.bend) and the end (./lanes_boots_close.bend, ./lanes_boots_halt.bend) lead to the middle of a dispatch (Mid of ./lanes_boots.bend), after the first lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/first_start.bend as Fs
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/decides.bend as Dc
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/boots_given.bend as Bg
import ../../Machine/proofs/boots_hears.bend as Bh
import ../../Machine/proofs/owner_start_text.bend as Yo
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_boots_words.bend as Bw
import ./lanes_boots_decide.bend as De
import ./lanes_boots_begin.bend as Bg2
import ./lanes_boots_pass.bend as Bp
import ./lanes_boots_start.bend as Bs
import ./lanes_boots_given.bend as Gi
import ./lanes_idle_after.bend as Af
import ./lanes_boots_opens.bend as Op
import ./lanes_boots_near.bend as Ne
import ./lanes_boots_end.bend as En
import ./lanes_boots_loop.bend as Bl
import ./lanes_boots_seen.bend as Sn
import ./lanes_idle_turned.bend as Mi2
import ./lanes_solo_turns.bend as Sot
import ../../../../Compiler/Flow/impl.bend as Fl2
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss2
import ../../Machine/proofs/host/model.bend as Md3
import ../../Model/impl.bend as Sv2
import ./lanes_boots_host.bend as Hh
import ./lanes_boots_close.bend as Cl
import ./lanes_owner.bend as Ob
import ../../Machine/proofs/banks_steps_text.bend as X2
import ./lanes_boots_road.bend as Rod
import ./lanes_idle_shows.bend as Sh2
import ./lanes_report.bend as Rp2
import ./lanes_boots_at.bend as Vt
import ./lanes_boots_mid.bend as Md2
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_boots_first.bend as Bf
import ../../Machine/proofs/cells.bend as C2
import ./lanes_still.bend as Q2
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_prelude.bend as Pe
import ./lanes_idle_lane.bend as Ll
import ../../Machine/proofs/width_text.bend as Wt
import ./lanes_idle_words.bend as Wd
import ../../Machine/proofs/first_end.bend as Fe
import ../../Machine/proofs/report_text.bend as Rt
import ./lanes_end_first.bend as Of
import ./lanes_end_words.bend as Ew
import ./lanes_end_there.bend as Et
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/banks_text.bend as Bn
import ./lanes_epoch.bend as Lep
import ./lanes_idle_law.bend as Iw
import ./lanes_idle_ready.bend as Rd
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/rooms.bend as Ro
import ../../../../Shared/proofs/lin.bend as Li
import ./lanes_boots.bend as B
import ./lanes_boards.bend as Bo
import ./lanes_idle_board.bend as Rb
import ./lanes_boots_act.bend as Act
import ../../Model/proofs/up.bend as Up
import ../../Link/proofs/boot.bend as Lb
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/order.bend as Oo
import ../../../../Shared/proofs/order_inc.bend as Oi
import ./lanes_boots_run.bend as Br
import ./lanes_idle_clock.bend as Ck
import ./lanes_first.bend as Fi
import ./lanes_first_turn.bend as Ft
import ./lanes_epoch.bend as Le
import ./lanes_idle_apart.bend as Ap
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/touched.bend as Tc
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Shader/proofs/loop.bend as Lo
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/code_kept.bend as Ckd
import ./lanes_boots_halt.bend as Hl
import ./lanes_open.bend as Opn
import ./lanes_idle_says.bend as Sa
import ./lanes_boots_turn.bend as Tu
import ./lanes_most_turns.bend as Tn2
import ./lanes_main_proof.bend as Mp
import ./lanes_bridge.bend as Brg
import ../../Machine/proofs/touched_there.bend as Tth
import ../../Model/shared/shared/tree.bend as Tr
import ./lanes_boots_opened.bend as Ot
import ./lanes_boots_own.bend as Obw
import ./lanes_boots_laps.bend as Lp
import ./lanes_stay_one.bend as So
import ./lanes_stay_deal.bend as Sd
import ./lanes_boots_deal.bend as Bd
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as Dl2
import ../../Machine/proofs/together.bend as Tg
import ../../Machine/proofs/lane_union.bend as Lu
import ../../Machine/proofs/control_sites.bend as Cs

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def RS(+two: Nat) -> A.Areas():
  Ln.Areas(Y.Halves(two))

# The lane before its end
# -----------------------

def cpu.app(+ws: Vs(), +ys: Vs(), y: S.Cpu, h: S.Vars.cpu(ws, y)) -> S.Vars.cpu(Bl.All(ws, ys), y):
  match y h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, +h5}}}}:
      (Gt.at.app(ws, ys, Ma.Pc(), 0, pc, h1), (Gt.at.app(ws, ys, Ma.Fp(), 0, fp, h2), (Gt.at.app(ws, ys, Ma.Alt(), 0, alt, h3), (Gt.at.app(ws, ys, Ma.Sp(), 0, sp, h4), Gt.at.app(ws, ys, Ma.Acc(), 0, acc, h5)))))

def by.kept(+vs: Vs(), +us: Vs(), +i: U32, +x: U32, e: {Me.At(U32, vs, i, 0) == Me.At(U32, us, i, 0) : Maybe<&2, U32>}, h: S.Vars.has(vs, i, x)) -> S.Vars.has(us, i, x):
  (%e : {_ == Some{x} : Maybe<&2, U32>}; h)

# vs: the variables before the first turn
def lane.is(+two: Nat, +b: Bool, +md: U32, +tn: U32, +lf: U32, +n: Nat, +k: Nat, +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ws: Vs(), +ys: Vs(), +f: B.Full(ws, Ma.Vars.count()), +c: S.Vars.cpu(ws, S.Cpu{pc, fp, alt, spp, acc}), +tw: S.Vars.has(ws, Ma.Two(), Gr.U(two)), +l: S.Vars.has(Bl.All(ws, ys), Ma.Left(), lf),
  bs: Sc.Based(vs, Gr.U(0n)), kp: Tc.Kept(Bl.Names(), vs, Bl.All(ws, ys)), lv: Bf.Lane.vars(vs, n, b, tn), id: B.Idle(two, md, ys)) -> Cl.Lane.is(two, b, md, tn, lf, k, pc, fp, alt, spp, acc, Bl.All(ws, ys)):
  match kp lv id:
    case Tuple{+kb, Tuple{+kt, Tuple{+kk, Tuple{+kv, _}}}} Tuple{+hv, Tuple{+hk, +ht}} Tuple{Tuple{+me, Tuple{+on, Tuple{+rel, Tuple{+mo, _}}}}, Tuple{Tuple{+en, Tuple{+fc, Tuple{+rp, +ag}}}, Tuple{Tuple{_, Tuple{_, Tuple{+jo, Tuple{_, +fa}}}}, Tuple{Tuple{+as, _}, _}}}}:
      +us = Bl.All(ws, ys)
      ((Bl.own(ws, ys, G.Me(), 0, f, me, {==}), (Bl.own(ws, ys, G.On(), 1, f, on, {==}), (Bl.own(ws, ys, G.Rel(), Gr.U(Sl.Slice.links(two)), f, rel, {==}), (Bl.own(ws, ys, G.Mode(), md, f, mo, {==}), Bl.own(ws, ys, G.Aged(), 0, f, ag, {==}))))),
        ((Bl.own(ws, ys, G.Ent(), 0, f, en, {==}), (Bl.own(ws, ys, G.Fc(), 0, f, fc, {==}), (Bl.own(ws, ys, G.Ripe(), 0, f, rp, {==}), (Bl.own(ws, ys, G.Join(), 0, f, jo, {==}), (Bl.own(ws, ys, G.Fail(), 0, f, fa, {==}), Bl.own(ws, ys, G.Aside(), 0, f, as, {==})))))),
          ((by.kept(vs, us, G.Base(), 0, kb, bs), (by.kept(vs, us, G.Bank(), Me.Bit(b), kk, hk), ((%ew : S.Vars.has(us, G.Vars(), Gr.U(_)); by.kept(vs, us, G.Vars(), Gr.U(Wt.Wide(n)), kv, hv)), by.kept(vs, us, G.Turns(), tn, kt, ht)))),
            (Gt.at.app(ws, ys, Ma.Two(), 0, Gr.U(two), tw), (l, cpu.app(ws, ys, S.Cpu{pc, fp, alt, spp, acc}, c))))))

# The end, whole
# --------------

def Ended.at(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, lf => Hl.Ended.some(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds)>

def ended.is(+two: Nat, +b: Bool, +e: U32, +size: U32, +q: U32, +md: U32, +tn: U32, +n: Nat, +k: Nat, +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +hk: Gc.Le(k, 6n), +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ws: Vs(), +ys: Vs(), +f: B.Full(ws, Ma.Vars.count()), +c: S.Vars.cpu(ws, S.Cpu{pc, fp, alt, spp, acc}), +tw: S.Vars.has(ws, Ma.Two(), Gr.U(two)),
  +bs: Sc.Based(vs, Gr.U(0n)), +kp: Tc.Kept(Bl.Names(), vs, Bl.All(ws, ys)), +lv: Bf.Lane.vars(vs, n, b, tn), +id: B.Idle(two, md, ys), +rm: L.Room(Bl.All(ws, ys)), +ds: Mm.Buffers, +w1: Mm.Buffers, +vw: S.View.of(ds, 0n, two, w1), +fine: Fi.Fine(ds, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +g: Et.Longs(two, ds), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool},
  +par: S.Link.is(ds, two, G.At.parity(), Me.Bit(b)), +h0: S.Control.is(w1, 0, q), +h17: S.Link.is(ds, two, 17, 0), +h47: S.Link.is(ds, two, G.At.epoch(), e), l: Sigma<&2, &2, U32, x => S.Vars.has(Bl.All(ws, ys), Ma.Left(), x)>) -> Ended.at(two, b, e, q, md, tn, k, pc, fp, alt, spp, acc, Bl.All(ws, ys), ds):
  match l:
    case Tuple{+lf, +hl}:
      +us = Bl.All(ws, ys)
      +sm = Et.small(two, ds, g)
      (lf, Hl.ended.of(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, g, hk, Cl.ready(two, b, e, size, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, fine, fs, sm, f30, rm,
        lane.is(two, b, md, tn, lf, n, k, ew, pc, fp, alt, spp, acc, vs, ws, ys, f, c, tw, hl, bs, kp, lv, id),
        Op.lk(two, ds, w1, 48n, Me.Bit(b), sm, vw, Bf.in.u(two, w1, ds, 48n, Me.Bit(b), {==}, vw, par), {==}), Op.rg(two, ds, w1, 0, q, fs, vw, {==}, {==}, h0),
        Op.lk(two, ds, w1, 17n, 0, sm, vw, Bf.in.u(two, w1, ds, 17n, 0, {==}, vw, h17), {==}), Op.lk(two, ds, w1, 47n, e, sm, vw, Bf.in.u(two, w1, ds, 47n, e, {==}, vw, h47), {==}))))

# what the end says, from its words
def news.of(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +sp: U32, +lo: U32, +rd: U32, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +kn: Cl.Known(b, e, q, sp, lo, rd, pc, fp, alt, spp, acc, r), h: En.Whole(two, b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> Cl.News(two, b, e, q, pc, fp, alt, spp, acc, c):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+al, _}}}}:
      Cl.news(b, r, two, e, q, sp, lo, rd, pc, fp, alt, spp, acc, c, kn, al)

def says.of(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +sh: U32, +cm: B.Calm.mode(md), +hs: S.Link.is(c, two, G.At.short(), sh), n: Cl.News(two, b, e, q, pc, fp, alt, spp, acc, c), h: En.Whole(two, b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> Cl.Says(two, b, e, k, q, sh, c, zs):
  match n h:
    case Tuple{_, Tuple{_, Tuple{Tuple{+h47, _}, Tuple{+h0, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+al, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +en}}}}}}}}}}:
      Cl.says.of(w, two, b, e, k, q, sh, md, tn, lf, c, zs, cm, Bs.link.back(two, G.At.epoch(), e, c, h47), Bs.reg.of(two, 0, q, c, h0), hs, al, en)

def fin(+two: Nat, +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +sp: U32, +lo: U32, +rd: U32, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +sh: U32, +cm: B.Calm.mode(md), +hs: S.Link.is(ds, two, G.At.short(), sh), +par: S.Link.is(ds, two, G.At.parity(), Me.Bit(b)), +kn: Cl.Known(b, e, q, sp, lo, rd, pc, fp, alt, spp, acc, r), +h: En.Whole(two, b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> Hl.Fin(two, b, e, q, sh, k, pc, fp, alt, spp, acc, ds, zs):
  +n = news.of(two, b, e, q, md, tn, lf, k, sp, lo, rd, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, kn, h)
  Hl.fin.of(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, sh, h, n, says.of(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, sh, cm,
    Hl.link.to(two, ds, c, 89n, sh, Hl.link.first(two, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, 89n, {==}, Cl.free(b, r, 89n, {==}, {==}), h), hs), n, h), par)

# The buffers after it
# --------------------

def some.buffer(m: Maybe<&2, Mm.Buffer>, +n: U32, h: {W.Size.of(m) == Some{n} : Maybe<&2, U32>}) -> Sigma<&2, &2, Mm.Buffer, d => {m == Some{d} : Maybe<&2, Mm.Buffer>}>:
  match m:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, Mm.Buffer, d => {None{} == Some{d} : Maybe<&2, Mm.Buffer>}>, n, h)
    case Some{+d}:
      (d, {==})

def buffer.size(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, e: {Mz.Sizes(cs) == Mz.Sizes(bs) : Tr.Tree<U32>}) -> {W.Size(cs, b) == W.Size(bs, b) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, W.Size(cs, b), Tr.Tree.get(U32, Mz.Sizes(cs), b), W.Size(bs, b), Equal.sym(Maybe<&2, U32>, Tr.Tree.get(U32, Mz.Sizes(cs), b), W.Size(cs, b), Mz.size.at(cs, b)),
    Equal.trans(Maybe<&2, U32>, Tr.Tree.get(U32, Mz.Sizes(cs), b), Tr.Tree.get(U32, Mz.Sizes(bs), b), W.Size(bs, b), Equal.cong(Tr.Tree<U32>, Maybe<&2, U32>, t => Tr.Tree.get(U32, t, b), Mz.Sizes(cs), Mz.Sizes(bs), e), Mz.size.at(bs, b)))

def two.at(+two: Nat, +w1: Mm.Buffers, +u2: Mm.Buffers, +p: Nat, +l: {Nat.is_lt(p, Nat.sub(Sl.Slice.links(two), 39n)) == True{} : Bool}, h: Hl.Body(two, w1, u2)) -> {Me.Read(w1, 0, Gr.U(Nat.add(39n, p))) == Me.Read(u2, 0, Gr.U(Nat.add(39n, p))) : Maybe<&2, U32>}:
  match h:
    case Tuple{Tuple{_, Tuple{_, +a}}, _}:
      Hh.both.at(Nat.sub(Sl.Slice.links(two), 39n), p, w1, 0, 39n, u2, l, a)

# the count of the collections of old before the end and after it
def count.zero(+two: Nat, +w1: Mm.Buffers, +u2: Mm.Buffers, +bo: Hl.Body(two, w1, u2), c: B.Count.zero(w1)) -> B.Count.zero(u2):
  match bo c:
    case _ Inl{+y}:
      Inl{(%two.at(two, w1, u2, 1n, K.le.lt(1n, Nat.sub(Sl.Slice.links(two), 39n), K.le.trans(2n, 16n, Nat.sub(Sl.Slice.links(two), 39n), {==}, K.lt.le(15n, Nat.sub(Sl.Slice.links(two), 39n), Rod.low.mid(two)))), bo) : {_ == Some{0} : Maybe<&2, U32>}; y)}
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+s1, Tuple{+s2, _}}}}} Inr{Tuple{+y, Tuple{+y1, Tuple{+x, +y2}}}}:
      Inr{((%two.at(two, w1, u2, 15n, Rod.low.mid(two), bo) : {_ == Some{8192} : Maybe<&2, U32>}; y), ((%Rod.word(w1, u2, 1, 128, s1) : {_ == Some{0} : Maybe<&2, U32>}; y1), (x, (%Rod.word(w1, u2, 2, 0, s2) : {_ == Some{x} : Maybe<&2, U32>}; y2))))}

# What the other lanes read of it
# -------------------------------

def width.carry(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +w0: Nat, +o: {Q2.Has(Hl.Asked.links(), i) == True{} : Bool}, +ca: Hl.Carried(Hl.Asked.links(), two, bs, ds), h: Cl.Width(bs, two, Gr.U(i), w0)) -> Cl.Width(ds, two, Gr.U(i), w0):
  match h:
    case Inl{Tuple{+n, Tuple{+x, Tuple{+a, +l}}}}:
      Inl{(n, (x, (Hl.carry(two, bs, ds, i, x, o, ca, a), l)))}
    case Inr{+a}:
      Inr{Hl.carry(two, bs, ds, i, Gr.U(w0), o, ca, a)}

def firsts.carry(b: Bool, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +e: U32, +w0: Nat, +ca: Hl.Carried(Hl.Asked.links(), two, bs, ds), f: N.Firsts(bs, two, Me.Bit(b), e, w0, 0, 0, 0, 0)) -> N.Firsts(ds, two, Me.Bit(b), e, w0, 0, 0, 0, 0):
  match b f:
    case True{} Tuple{+f1, Tuple{+f2, +f3}}:
      (Hl.carry(two, bs, ds, 51n, e, {==}, ca, f1), (width.carry(two, bs, ds, 83n, w0, {==}, ca, f2), Hl.carry(two, bs, ds, 53n, N.Pieces.word(0, 0, 0, 0), {==}, ca, f3)))
    case False{} Tuple{+f1, Tuple{+f2, +f3}}:
      (Hl.carry(two, bs, ds, 50n, e, {==}, ca, f1), (width.carry(two, bs, ds, 82n, w0, {==}, ca, f2), Hl.carry(two, bs, ds, 52n, N.Pieces.word(0, 0, 0, 0), {==}, ca, f3)))

def turned(+q: Bool, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +zs: Mm.Buffers, +i: Nat, +o: {Q2.Has(Hl.Asked.links(), i) == True{} : Bool}, +ca: Hl.Carried(Hl.Asked.links(), two, bs, ds), h: Bn.Turned(q, ds, zs, two, 0n, i)) -> Bn.Turned(q, bs, zs, two, 0n, i):
  Hl.turned.from(q, bs, ds, zs, two, i, Hl.carry.of(Hl.Asked.links(), i, two, bs, ds, ca, o), h)

def classes(+two: Nat, +k: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +zs: Mm.Buffers, +ca: Hl.Carried(Hl.Asked.links(), two, bs, ds), t: X2.Classes.turned(6n, ds, zs, two, 0n, Bn.Pow(k))) -> X2.Classes.turned(6n, bs, zs, two, 0n, Bn.Pow(k)):
  match t:
    case Tuple{+t5, Tuple{+t4, Tuple{+t3, Tuple{+t2, Tuple{+t1, Tuple{+t0, _}}}}}}:
      (turned(Nat.is_le(Bn.Pow(k), Bn.Pow(5n)), two, bs, ds, zs, 95n, {==}, ca, t5), (turned(Nat.is_le(Bn.Pow(k), Bn.Pow(4n)), two, bs, ds, zs, 94n, {==}, ca, t4), (turned(Nat.is_le(Bn.Pow(k), Bn.Pow(3n)), two, bs, ds, zs, 93n, {==}, ca, t3),
        (turned(Nat.is_le(Bn.Pow(k), Bn.Pow(2n)), two, bs, ds, zs, 92n, {==}, ca, t2), (turned(Nat.is_le(Bn.Pow(k), Bn.Pow(1n)), two, bs, ds, zs, 91n, {==}, ca, t1), (turned(Nat.is_le(Bn.Pow(k), Bn.Pow(0n)), two, bs, ds, zs, 90n, {==}, ca, t0), Unit{}))))))

# the board of the last dispatch
def board.free(b: Bool, r: En.Old) -> {En.Free.link(En.Old.cells(b, r), Bt.Place(b, 0n)) == True{} : Bool}:
  match b r:
    case True{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      {==}
    case False{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      {==}

def board.old(b: Bool, +two: Nat, +e: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +us: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +u2: Mm.Buffers, +bs: Mm.Buffers, +uw: S.View.of(zs, 0n, two, u2), +ca: Hl.Carried(Hl.Asked.links(), two, bs, ds), +h: En.Whole(two, b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs), x: N.Board.quiet(bs, two, Me.Bit(b), e, 0n)) -> N.Board.quiet(zs, two, Me.Bit(b), e, 0n):
  match b h x:
    case True{} +h Tuple{+v0, Tuple{+vw, Tuple{+x, Tuple{+l, +a}}}}:
      (u2, (uw, (x, (Bf.in.u(two, u2, zs, 114n, x, {==}, uw, Cl.link.old(two, True{}, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 114n, x, {==}, board.free(True{}, r), {==}, h, Hl.carry(two, bs, ds, 114n, x, {==}, ca, Hl.of.view(two, v0, bs, 114n, x, {==}, vw, l)))), a))))
    case False{} +h Tuple{+v0, Tuple{+vw, Tuple{+x, Tuple{+l, +a}}}}:
      (u2, (uw, (x, (Bf.in.u(two, u2, zs, 109n, x, {==}, uw, Cl.link.old(two, False{}, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 109n, x, {==}, board.free(False{}, r), {==}, h, Hl.carry(two, bs, ds, 109n, x, {==}, ca, Hl.of.view(two, v0, bs, 109n, x, {==}, vw, l)))), a))))

# and of this one
def board.new(b: Bool, +two: Nat, +e: U32, +zs: Mm.Buffers, +u2: Mm.Buffers, +uw: S.View.of(zs, 0n, two, u2), +l: S.Link.is(zs, two, Gr.U(Bt.Place(Bool.not(b), 0n)), Cl.Said0(e))) -> N.Board.quiet(zs, two, Me.Bit(Bool.not(b)), e, 0n):
  match b l:
    case True{} +l:
      (u2, (uw, (Cl.Said0(e), (Bf.in.u(two, u2, zs, 109n, Cl.Said0(e), {==}, uw, l), Inr{Cl.quiet.board(e)}))))
    case False{} +l:
      (u2, (uw, (Cl.Said0(e), (Bf.in.u(two, u2, zs, 114n, Cl.Said0(e), {==}, uw, l), Inr{Cl.quiet.board(e)}))))

# Its own state
# -------------

def saved.view(+two: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +zs: Mm.Buffers, +u2: Mm.Buffers, +uw: S.View.of(zs, 0n, two, u2), h: S.Cpu.saved(S.Cpu{pc, fp, alt, spp, acc}, zs)) -> S.Cpu.saved(S.Cpu{pc, fp, alt, spp, acc}, u2):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, +e}}}}:
      (Hl.control.view(two, zs, u2, uw, 6n, pc, {==}, a), (Hl.control.view(two, zs, u2, uw, 7n, fp, {==}, b), (Hl.control.view(two, zs, u2, uw, 8n, alt, {==}, c), (Hl.control.view(two, zs, u2, uw, 9n, spp, {==}, d), Hl.control.view(two, zs, u2, uw, 10n, acc, {==}, e)))))

def memory.view(+zs: Mm.Buffers, +u2: Mm.Buffers, sh: Ne.Shared(u2, zs), h: M.Whole(zs, 1)) -> B.Memory(u2):
  match sh:
    case Tuple{+a, _}:
      Iw.whole(zs, u2, 1, a, h)

def link.view(+two: Nat, +ds: Mm.Buffers, +zs: Mm.Buffers, +w1: Mm.Buffers, +u2: Mm.Buffers, +vw: S.View.of(ds, 0n, two, w1), +uw: S.View.of(zs, 0n, two, u2), +i: Nat, +hi: Gc.Le(1n+i, 128n), +e: Ne.Reads(ds, zs, Nat.add(Sl.Slice.links(two), i))) -> Hl.Link.same(two, w1, u2, i):
  +j = Nat.add(Sl.Slice.links(two), i)
  +z = Sl.Slice.size(two)
  +lt = K.le.lt(j, z, Sl.link.word(two, i, hi))
  Equal.trans(Maybe<&2, U32>, Me.Read(w1, 0, Gr.U(j)), Me.Read(ds, 0, Gr.U(j)), Me.Read(u2, 0, Gr.U(j)), Ft.inside(w1, ds, z, j, lt, vw), Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(j)), Me.Read(zs, 0, Gr.U(j)), Me.Read(u2, 0, Gr.U(j)), e, Equal.sym(Maybe<&2, U32>, Me.Read(u2, 0, Gr.U(j)), Me.Read(zs, 0, Gr.U(j)), Ft.inside(u2, zs, z, j, lt, uw))))

def Fin.rest(+two: Nat, +b: Bool, +e: U32, +q: U32, +sh: U32, +k: Nat, +ds: Mm.Buffers, +zs: Mm.Buffers) -> Data:
  K.P2(K.P2(S.Link.is(zs, two, 17, 0), K.P2(S.Link.is(zs, two, 20, 0), K.P2(S.Link.is(zs, two, 21, 0), K.P2(S.Link.is(zs, two, 44, 0), K.P2(S.Link.is(zs, two, 45, 0), S.Link.is(zs, two, 47, e)))))),
    K.P2(S.Link.is(zs, two, Gr.U(Bt.Place(Bool.not(b), 0n)), Cl.Said0(e)), K.P2(N.Firsts(zs, two, Me.Bit(Bool.not(b)), e, Bn.Pow(k), 0, 0, 0, 0), K.P2(X2.Classes.turned(6n, ds, zs, two, 0n, Bn.Pow(k)), K.P2(Bn.Turned(True{}, ds, zs, two, 0n, 48n), Hl.Status(two, q, sh, ds, zs))))))

def root(+j: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +o: B.Says, +xs: Md3.Bytes(), +b: Bool, +e: U32, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +sh: U32, +w1: Mm.Buffers, +u2: Mm.Buffers, +bs: Mm.Buffers, +vw: S.View.of(ds, 0n, N.Prog.two(g), w1), +uw: S.View.of(zs, 0n, N.Prog.two(g), u2), +fs: Bw.Fits(Sl.Slice.size(N.Prog.two(g))),
  +h: En.Whole(N.Prog.two(g), b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs), +ca: Hl.Carried(Hl.Asked.links(), N.Prog.two(g), bs, ds), +cm: B.Calm.mode(md), +hm: S.Link.is(ds, N.Prog.two(g), G.At.mode(), md), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q), +as: B.Asks.open(N.Prog.two(g), w1, q), +cz: B.Count.zero(w1), +m1: M.Whole(zs, 1), +rq: B.Root.quiet(N.Prog.two(g), e, bs),
  +fi: Hl.Fin(N.Prog.two(g), b, e, q, sh, k, pc, fp, alt, spp, acc, ds, zs), +st: Hl.Status(N.Prog.two(g), q, sh, ds, zs), road: B.Road(j, d, g, fx, s, Sot.Asked(q), o, xs, S.Cpu{pc, fp, alt, spp, acc}, w1)) -> B.Root(False{}, j, d, g, fx, s, e, o, xs, zs):
  +tw = N.Prog.two(g)
  +z = {S.Cpu{pc, fp, alt, spp, acc} : S.Cpu}
  +bo = Hl.body(tw, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, w1, u2, vw, uw, h)
  +el = link.view(tw, ds, zs, w1, u2, vw, uw, 123n, {==}, En.stays.link(tw, b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, 123n, {==}, Cl.free(b, r, 123n, {==}, {==}), Hl.own.no(b, 123n, {==}, {==}), h))
  (u2, (z, ((uw, (saved.view(tw, pc, fp, alt, spp, acc, zs, u2, uw, K.p2.fst(S.Cpu.saved(z, zs), Fin.rest(tw, b, e, q, sh, k, ds, zs), fi)), (Hl.quiet.view(tw, e, zs, u2, uw, Hl.quiet.end(tw, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, bs, sh, h, ca, cm, hm, fi, rq)),
    (memory.view(zs, u2, Op.shared(tw, zs, u2, uw), m1), count.zero(tw, w1, u2, bo, cz))))), Hl.now.of(j, d, g, fx, s, o, xs, z, q, sh, ds, zs, w1, u2, vw, uw, fs, nsh, sw, hw, el, as, bo, road, st))))

# What the dispatch leaves of the rest
# ------------------------------------

def whole.size(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +e: {W.Size(cs, b) == W.Size(bs, b) : Maybe<&2, U32>}, h: M.Whole(bs, b)) -> M.Whole(cs, b):
  match h:
    case Tuple{+n, Tuple{+s, +p}}:
      (n, (Equal.trans(Maybe<&2, U32>, W.Size(cs, b), W.Size(bs, b), Some{n}, e, s), p))

def Same(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  K.P2(Bf.Sizes(bs, cs), {Me.Read(bs, 0, 2) == Me.Read(cs, 0, 2) : Maybe<&2, U32>})

def same.then(+bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, a: Same(bs, cs), b: Same(cs, ds)) -> Same(bs, ds):
  match a b:
    case Tuple{Tuple{+a0, Tuple{+a1, Tuple{+a2, +a3}}}, +a4} Tuple{Tuple{+b0, Tuple{+b1, Tuple{+b2, +b3}}}, +b4}:
      ((Equal.trans(Maybe<&2, U32>, W.Size(ds, 0), W.Size(cs, 0), W.Size(bs, 0), b0, a0), (Equal.trans(Maybe<&2, U32>, W.Size(ds, 1), W.Size(cs, 1), W.Size(bs, 1), b1, a1), (Equal.trans(Maybe<&2, U32>, W.Size(ds, 2), W.Size(cs, 2), W.Size(bs, 2), b2, a2),
        Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 3), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), b3, a3)))), Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, 2), Me.Read(cs, 0, 2), Me.Read(ds, 0, 2), a4, b4))

def fits.after(+n: Nat, +size: U32, +kk: Nat, +two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, a: Same(bs, cs), h: M.Fits(M.Disp{n, size, kk}, two, w, bs)) -> M.Fits(M.Disp{n, size, kk}, two, w, cs):
  match a h:
    case Tuple{Tuple{+s0, Tuple{+s1, Tuple{+s2, +s3}}}, +s4} Tuple{+e, Tuple{+p, Tuple{Tuple{+z, +fz}, Tuple{+room, Tuple{+code, Tuple{Tuple{+t, Tuple{+ht, +hp}}, Tuple{+w1, +w2}}}}}}}:
      (e, (p, ((Equal.trans(Maybe<&2, U32>, W.Size(cs, 0), W.Size(bs, 0), Some{size}, s0, z), fz), (room, (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Rod.word(cs, bs, 3, 4, s3), code),
        ((t, ((%s4 : {_ == Some{t} : Maybe<&2, U32>}; ht), hp)), (whole.size(bs, cs, 1, s1, w1), whole.size(bs, cs, 2, s2, w2))))))))

def fits.memory(+n: Nat, +size: U32, +kk: Nat, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: M.Fits(M.Disp{n, size, kk}, two, w, bs)) -> K.P2(M.Whole(bs, 1), K.P2(M.Whole(bs, 2), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>})):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+code, Tuple{_, Tuple{+w1, +w2}}}}}}}:
      (w1, (w2, code))

def read.buffer(m: Maybe<&2, Mm.Buffer>, +i: U32, +x: U32, h: {Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}) -> Sigma<&2, &2, Mm.Buffer, d => {m == Some{d} : Maybe<&2, Mm.Buffer>}>:
  match m:
    case None{}:
      K.none.some(U32, Sigma<&2, &2, Mm.Buffer, d => {None{} == Some{d} : Maybe<&2, Mm.Buffer>}>, x, h)
    case Some{+d}:
      (d, {==})

def whole.buffer(+bs: Mm.Buffers, +b: U32, h: M.Whole(bs, b)) -> Sigma<&2, &2, Mm.Buffer, d => {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>}>:
  match h:
    case Tuple{+n, Tuple{+s, _}}:
      some.buffer(Mm.Buffers.at(bs, b), n, s)

def three.of(+bs: Mm.Buffers, a: Sigma<&2, &2, Mm.Buffer, d => {Mm.Buffers.at(bs, 1) == Some{d} : Maybe<&2, Mm.Buffer>}>, b: Sigma<&2, &2, Mm.Buffer, d => {Mm.Buffers.at(bs, 2) == Some{d} : Maybe<&2, Mm.Buffer>}>, c: Sigma<&2, &2, Mm.Buffer, d => {Mm.Buffers.at(bs, 3) == Some{d} : Maybe<&2, Mm.Buffer>}>) ->
  Sigma<&2, &2, Mm.Buffer, d1 => Sigma<&2, &2, Mm.Buffer, d2 => Sigma<&2, &2, Mm.Buffer, d3 => Md2.Three(bs, d1, d2, d3)>>>:
  match a b c:
    case Tuple{+d1, +e1} Tuple{+d2, +e2} Tuple{+d3, +e3}:
      (d1, (d2, (d3, (e1, (e2, e3)))))

def three(+bs: Mm.Buffers, +two: Nat, h: K.P2(M.Whole(bs, 1), K.P2(M.Whole(bs, 2), {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}))) -> Sigma<&2, &2, Mm.Buffer, d1 => Sigma<&2, &2, Mm.Buffer, d2 => Sigma<&2, &2, Mm.Buffer, d3 => Md2.Three(bs, d1, d2, d3)>>>:
  match h:
    case Tuple{+w1, Tuple{+w2, +c}}:
      three.of(bs, whole.buffer(bs, 1, w1), whole.buffer(bs, 2, w2), read.buffer(Mm.Buffers.at(bs, 3), 4, Gr.U(two), c))

# the turns
def loop.kept(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, h: {Bp.Loop(p, vs, cs) == Some{Me.St{us, ds}} : Mst()}) -> {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>}:
  Ckd.loop(p, Ma.V(Ma.Run()), Re.Loop(), 0, vs, cs, 3, Me.St{us, ds}, {==}, h)

def turns.same(+two: Nat, +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +u: Mm.Buffers, +w1: Mm.Buffers, +vw: S.View.of(cs, 0n, two, u), +ww: S.View.of(ds, 0n, two, w1), +z: {Mz.Sizes(ds) == Mz.Sizes(cs) : Tr.Tree<U32>}, +hs: B.Host.stay(u, w1), +h: {Bp.Loop(p, vs, cs) == Some{Me.St{us, ds}} : Mst()}) -> Same(cs, ds):
  ((buffer.size(cs, ds, 0, z), (buffer.size(cs, ds, 1, z), (buffer.size(cs, ds, 2, z), loop.kept(p, vs, cs, us, ds, h)))),
    Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 2), Me.Read(u, 0, 2), Me.Read(ds, 0, 2), Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 2), Me.Read(cs, 0, 2), Ft.inside(u, cs, Sl.Slice.size(two), 2n, {==}, vw)),
      Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 2), Me.Read(w1, 0, 2), Me.Read(ds, 0, 2), Hh.both.at(2n, 1n, u, 0, 1n, w1, {==}, hs), Ft.inside(w1, ds, Sl.Slice.size(two), 2n, {==}, ww))))

# the end
def two.nots(b: Bool, +r: En.Old, +two: Nat) -> Bw.Nots(En.Old.cells(b, r), two, 2n):
  match b r:
    case True{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))
    case False{} En.Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))

def two.may(b: Bool, +two: Nat) -> {Of.May(0n, two, b, 2n) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def end.same.of(+two: Nat, +vs: Vs(), +ds: Mm.Buffers, +xv: Vs(), +zs: Mm.Buffers, +run: {T.Code(G.Group.end(), 0, vs, ds) == Some{Me.St{xv, zs}} : Mst()}, +e2: {Me.Read(ds, 0, 2) == Me.Read(zs, 0, 2) : Maybe<&2, U32>}, +e3: {Mm.Buffers.at(zs, 3) == Mm.Buffers.at(ds, 3) : Maybe<&2, Mm.Buffer>}) -> Same(ds, zs):
  +z = Tth.sizes(G.Group.slice(G.Group.end()), 0, 0, 0, vs, ds, Mz.Sizes(ds), Me.St{xv, zs}, run, {==})
  ((buffer.size(ds, zs, 0, z), (buffer.size(ds, zs, 1, z), (buffer.size(ds, zs, 2, z), e3))), e2)

# the whole run
def finish(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +xv: Vs(), +zs: Mm.Buffers, +wd: U32, +hv: S.Vars.has(us, G.Vars(), wd), +lt: {U32.is_lt(0, wd) == True{} : Bool}, +l: {Bp.Loop(p, vs, cs) == Some{Me.St{us, ds}} : Mst()}, +run: {T.Code(G.Group.end(), 0, us, ds) == Some{Me.St{xv, zs}} : Mst()}) -> {Bs.Finish(p, vs, cs) == Some{Me.St{xv, zs}} : Mst()}:
  %Equal.sym(Mst(), Bp.Loop(p, vs, cs), Some{Me.St{us, ds}}, l) : {Me.St.then(_, a => c => Me.Code.run(Il.Close(), 0, 0, 0, a, c)) == Some{Me.St{xv, zs}} : Mst()}
  Equal.trans(Mst(), Me.Code.run(Il.Close(), 0, 0, 0, us, ds), T.Code(G.Group.end(), 0, us, ds), Some{Me.St{xv, zs}}, Il.closes(us, ds, 0, wd, hv, lt), run)

# The middle of the dispatch
# --------------------------

def mid.pack(b: Bool, +j: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +e: U32, +xs: Md3.Bytes(), +w: Nat, +w0: Nat, +zs: Mm.Buffers, root: B.Root(False{}, j, d, g, fx, s, e, o, xs, zs), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool},
  la: N.Lanes.now(63n, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, w}, g, e, 1n, Nil{}, Nil{}, Act.None.cells(), zs, 0, 0, 0), bn: N.Board.quiet(zs, N.Prog.two(g), Me.Bit(Bool.not(b)), e, 0n), fo: N.Firsts(zs, N.Prog.two(g), Me.Bit(b), e, w0, 0, 0, 0, 0), bo: N.Boards.quiet(w0, zs, N.Prog.two(g), Me.Bit(b), e),
  fn: N.Firsts(zs, N.Prog.two(g), Me.Bit(Bool.not(b)), e, w, 0, 0, 0, 0), bk: N.Banks.now(zs, N.Prog.two(g), Me.Bit(Bool.not(b)), 1n, w)) -> B.Mid(j, d, o, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, w}, xs, 1n, w0, zs):
  match b la bn fo bo fn bk:
    case True{} la bn fo bo fn bk:
      (root, (((f30, {==}), (la, (bn, Unit{}))), ((fo, bo), (fn, bk))))
    case False{} la bn fo bo fn bk:
      (root, (((f30, {==}), (la, (bn, Unit{}))), ((fo, bo), (fn, bk))))

def Out(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +j: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w: Nat, +w0: Nat, +n: Nat, +size: U32, +kk: Nat) -> Type:
  Sigma<&2, &1, Vs(), xv => Sigma<&2, &1, Mm.Buffers, zs => {Bs.Finish(p, vs, cs) == Some{Me.St{xv, zs}} : Mst()} & B.Mid(j, d, o, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, w}, xs, 1n, w0, zs) & M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), w, zs)>>

# what the last dispatch left, in bs: the words of the other lanes, both banks
def Before(+g: N.Prog, +b: Bool, +e: U32, +w0: Nat, +k: Nat, +bs: Mm.Buffers) -> Data:
  K.P2(Act.Quiet(63n, N.Prog.nums(g), N.Prog.two(g), e, bs), K.P2(N.Firsts(bs, N.Prog.two(g), Me.Bit(b), e, w0, 0, 0, 0, 0), K.P2(K.P2(Gc.Le(1n, w0), Gc.Le(w0, 64n)), K.P2(N.Boards.quiet(w0, bs, N.Prog.two(g), Me.Bit(b), e), K.P2(N.Board.quiet(bs, N.Prog.two(g), Me.Bit(b), e, 0n), K.P2(N.Banks.now(bs, N.Prog.two(g), Me.Bit(Bool.not(b)), 0n, Bn.Pow(k)), B.Root.quiet(N.Prog.two(g), e, bs)))))))

def pow.one(+k: Nat, h: K.P2(Li.Le(1n, Bn.Pow(k)), Unit)) -> Li.Le(1n, Bn.Pow(k)):
  K.p2.fst(Li.Le(1n, Bn.Pow(k)), Unit, h)

def mid.of(+p: Nat, +vs0: Vs(), +cs0: Mm.Buffers, +j: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w0: Nat, +n: Nat, +size: U32, +kk: Nat, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +sh: U32, +w1: Mm.Buffers, +u2: Mm.Buffers, +bs: Mm.Buffers, +xv: Vs(), +d1: Mm.Buffer, +d2: Mm.Buffer, +d3: Mm.Buffer,
  +fin: {Bs.Finish(p, vs0, cs0) == Some{Me.St{xv, zs}} : Mst()}, +fz: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), zs), +hk: Gc.Le(k, 6n), +p1: Li.Le(1n, Bn.Pow(k)), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +sm: Sw.Small(N.Prog.two(g)), +fs: Bw.Fits(Sl.Slice.size(N.Prog.two(g))), +sz: {W.Size(zs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, +sl: Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, zs), +th: Md2.Three(zs, d1, d2, d3),
  +vw: S.View.of(ds, 0n, N.Prog.two(g), w1), +uw: S.View.of(zs, 0n, N.Prog.two(g), u2), +h: En.Whole(N.Prog.two(g), b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs), +ca: Hl.Carried(Hl.Asked.links(), N.Prog.two(g), bs, ds), +cm: B.Calm.mode(md), +hm: S.Link.is(ds, N.Prog.two(g), G.At.mode(), md), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q), +as: B.Asks.open(N.Prog.two(g), w1, q), +cz: B.Count.zero(w1), +m1: M.Whole(zs, 1),
  be: Before(g, b, e, w0, k, bs), fi: Hl.Fin(N.Prog.two(g), b, e, q, sh, k, pc, fp, alt, spp, acc, ds, zs), road: B.Road(j, d, g, fx, s, Sot.Asked(q), o, xs, S.Cpu{pc, fp, alt, spp, acc}, w1)) -> Out(p, vs0, cs0, j, d, o, g, fx, s, b, e, xs, Bn.Pow(k), w0, n, size, kk):
  match be fi:
    case Tuple{+qu, Tuple{+fo, Tuple{Tuple{_, +w64}, Tuple{+bq, Tuple{+b0, Tuple{+bk, +rq}}}}}} Tuple{+sv, Tuple{+ls, Tuple{+brd, Tuple{+fn, Tuple{+cl, Tuple{+t48, +st}}}}}}:
      +tw = N.Prog.two(g)
      +rn = Me.Bit(Bool.not(b))
      +vl = {Of.Vals{md, tn, lf, 0, 0} : Of.Vals}
      +fi2 = {(sv, (ls, (brd, (fn, (cl, (t48, st)))))) : Hl.Fin(tw, b, e, q, sh, k, pc, fp, alt, spp, acc, ds, zs)}
      +ob = board.old(b, tw, e, md, tn, lf, k, us, ds, r, w, c, zs, u2, bs, uw, ca, h, b0)
      (xv, (zs, (fin, (mid.pack(b, j, d, o, g, fx, s, e, xs, Bn.Pow(k), w0, zs, root(j, d, g, fx, s, o, xs, b, e, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, sh, w1, u2, bs, vw, uw, fs, h, ca, cm, hm, nsh, sw, hw, as, cz, m1, rq, fi2, st, road), f30,
        Act.quiet.to(63n, N.Turn{g, fx, s, rn, e, Bn.Pow(k)}, g, e, 1n, zs, Md2.lanes(63n, N.Prog.nums(g), bs, zs, d1, d2, d3, tw, e, {==}, sl, th, qu)), board.new(b, tw, e, zs, u2, uw, brd),
        Cl.firsts.old(b, tw, r, us, ds, vl, k, w, c, zs, e, w0, h, firsts.carry(b, tw, bs, ds, e, w0, ca, fo)), Md2.boards(w0, bs, zs, d1, d2, d3, tw, Me.Bit(b), e, w64, sl, th, ob, bq), fn,
        Md2.banks(bs, zs, tw, k, rn, sm, sz, hk, p1, sl, turned(True{}, tw, bs, ds, zs, 48n, {==}, ca, t48), classes(tw, k, bs, ds, zs, ca, cl), bk)), fz))))

# From the end of the turns
# -------------------------

def size.zero(+bs: Mm.Buffers, +cs: Mm.Buffers, a: Same(bs, cs)) -> {W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}:
  match a:
    case Tuple{Tuple{+s0, _}, _}:
      s0

def three.on(+p: Nat, +vs0: Vs(), +cs0: Mm.Buffers, +j: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w0: Nat, +n: Nat, +size: U32, +kk: Nat, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +sh: U32, +w1: Mm.Buffers, +bs: Mm.Buffers, +xv: Vs(),
  +fin: {Bs.Finish(p, vs0, cs0) == Some{Me.St{xv, zs}} : Mst()}, +fz: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), zs), +hk: Gc.Le(k, 6n), +p1: Li.Le(1n, Bn.Pow(k)), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +sm: Sw.Small(N.Prog.two(g)), +fs: Bw.Fits(Sl.Slice.size(N.Prog.two(g))), +sz: {W.Size(zs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, +sl: Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, zs),
  +vw: S.View.of(ds, 0n, N.Prog.two(g), w1), +h: En.Whole(N.Prog.two(g), b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs), +ca: Hl.Carried(Hl.Asked.links(), N.Prog.two(g), bs, ds), +cm: B.Calm.mode(md), +hm: S.Link.is(ds, N.Prog.two(g), G.At.mode(), md), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q), +as: B.Asks.open(N.Prog.two(g), w1, q), +cz: B.Count.zero(w1),
  +be: Before(g, b, e, w0, k, bs), +fi: Hl.Fin(N.Prog.two(g), b, e, q, sh, k, pc, fp, alt, spp, acc, ds, zs), road: B.Road(j, d, g, fx, s, Sot.Asked(q), o, xs, S.Cpu{pc, fp, alt, spp, acc}, w1), mm: K.P2(M.Whole(zs, 1), K.P2(M.Whole(zs, 2), {Me.Read(zs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>})),
  th: Sigma<&2, &2, Mm.Buffer, d1 => Sigma<&2, &2, Mm.Buffer, d2 => Sigma<&2, &2, Mm.Buffer, d3 => Md2.Three(zs, d1, d2, d3)>>>, uw: Sigma<&2, &2, Mm.Buffers, u => S.View.of(zs, 0n, N.Prog.two(g), u)>) -> Out(p, vs0, cs0, j, d, o, g, fx, s, b, e, xs, Bn.Pow(k), w0, n, size, kk):
  match mm th uw:
    case Tuple{+m1, _} Tuple{+d1, Tuple{+d2, Tuple{+d3, +tt}}} Tuple{+u2, +ww}:
      mid.of(p, vs0, cs0, j, d, o, g, fx, s, b, e, xs, w0, n, size, kk, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, sh, w1, u2, bs, xv, d1, d2, d3, fin, fz, hk, p1, f30, sm, fs, sz, sl, tt, vw, ww, h, ca, cm, hm, nsh, sw, hw, as, cz, m1, be, fi, road)

def ended.same(+two: Nat, +b: Bool, +md: U32, +tn: U32, +lf: U32, +k: Nat, +us: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +xv: Vs(), +run: {T.Code(G.Group.end(), 0, us, ds) == Some{Me.St{xv, zs}} : Mst()}, +h: En.Whole(two, b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs)) -> Same(ds, zs):
  +vl = {Of.Vals{md, tn, lf, 0, 0} : Of.Vals}
  end.same.of(two, us, ds, xv, zs, run, En.quiet(two, b, r, us, ds, vl, k, w, c, zs, 2n, {==}, two.nots(b, r, two), two.may(b, two), h), En.buffer(two, b, r, us, ds, vl, k, w, c, zs, 3, {==}, {==}, {==}, {==}, h))

def ended.go(+p: Nat, +vs0: Vs(), +cs0: Mm.Buffers, +j: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w0: Nat, +n: Nat, +size: U32, +kk: Nat, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +sh: U32, +w1: Mm.Buffers, +bs: Mm.Buffers, +xv: Vs(),
  +fin: {Bs.Finish(p, vs0, cs0) == Some{Me.St{xv, zs}} : Mst()}, +sd: Same(ds, zs), +sa: Same(bs, ds), +fd: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), ds), +hk: Gc.Le(k, 6n), +p1: Li.Le(1n, Bn.Pow(k)), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +sm: Sw.Small(N.Prog.two(g)), +fs: Bw.Fits(Sl.Slice.size(N.Prog.two(g))), +sl: Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, zs),
  +vw: S.View.of(ds, 0n, N.Prog.two(g), w1), +h: En.Whole(N.Prog.two(g), b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs), +ca: Hl.Carried(Hl.Asked.links(), N.Prog.two(g), bs, ds), +cm: B.Calm.mode(md), +hm: S.Link.is(ds, N.Prog.two(g), G.At.mode(), md), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q), +as: B.Asks.open(N.Prog.two(g), w1, q), +cz: B.Count.zero(w1),
  +be: Before(g, b, e, w0, k, bs), +fi: Hl.Fin(N.Prog.two(g), b, e, q, sh, k, pc, fp, alt, spp, acc, ds, zs), road: B.Road(j, d, g, fx, s, Sot.Asked(q), o, xs, S.Cpu{pc, fp, alt, spp, acc}, w1)) -> Out(p, vs0, cs0, j, d, o, g, fx, s, b, e, xs, Bn.Pow(k), w0, n, size, kk):
  +tw = N.Prog.two(g)
  +fz = fits.after(n, size, kk, tw, Bn.Pow(k), ds, zs, sd, fd)
  +mm = fits.memory(n, size, kk, tw, Bn.Pow(k), zs, fz)
  three.on(p, vs0, cs0, j, d, o, g, fx, s, b, e, xs, w0, n, size, kk, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, sh, w1, bs, xv, fin, fz, hk, p1, f30, sm, fs, size.zero(bs, zs, same.then(bs, ds, zs, sa, sd)), sl, vw, h, ca, cm, hm, nsh, sw, hw, as, cz, be, fi, road, mm,
    three(zs, tw, mm), Sw.view.move(0n, tw, w1, ds, zs, sm, vw, size.zero(ds, zs, sd)))

def ended.run(+p: Nat, +vs0: Vs(), +cs0: Mm.Buffers, +j: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w0: Nat, +n: Nat, +size: U32, +kk: Nat, +q: U32, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers, +r: En.Old, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +sh: U32, +w1: Mm.Buffers, +bs: Mm.Buffers,
  +loop: {Bp.Loop(p, vs0, cs0) == Some{Me.St{us, ds}} : Mst()}, +hv: S.Vars.has(us, G.Vars(), Gr.U(Bn.Pow(k))), +lt: {U32.is_lt(0, Gr.U(Bn.Pow(k))) == True{} : Bool}, +sa: Same(bs, ds), +fd: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), ds), +hk: Gc.Le(k, 6n), +p1: Li.Le(1n, Bn.Pow(k)), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +sm: Sw.Small(N.Prog.two(g)), +fs: Bw.Fits(Sl.Slice.size(N.Prog.two(g))), +sl: Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, ds),
  +vw: S.View.of(ds, 0n, N.Prog.two(g), w1), +h: En.Whole(N.Prog.two(g), b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs), +ca: Hl.Carried(Hl.Asked.links(), N.Prog.two(g), bs, ds), +cm: B.Calm.mode(md), +hm: S.Link.is(ds, N.Prog.two(g), G.At.mode(), md), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q), +as: B.Asks.open(N.Prog.two(g), w1, q), +cz: B.Count.zero(w1),
  +be: Before(g, b, e, w0, k, bs), +fi: Hl.Fin(N.Prog.two(g), b, e, q, sh, k, pc, fp, alt, spp, acc, ds, zs), road: B.Road(j, d, g, fx, s, Sot.Asked(q), o, xs, S.Cpu{pc, fp, alt, spp, acc}, w1), ru: Sigma<&2, &2, Vs(), xv => {T.Code(G.Group.end(), 0, us, ds) == Some{Me.St{xv, zs}} : Mst()}>) -> Out(p, vs0, cs0, j, d, o, g, fx, s, b, e, xs, Bn.Pow(k), w0, n, size, kk):
  match ru:
    case Tuple{+xv, +run}:
      +tw = N.Prog.two(g)
      ended.go(p, vs0, cs0, j, d, o, g, fx, s, b, e, xs, w0, n, size, kk, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, sh, w1, bs, xv, finish(p, vs0, cs0, us, ds, xv, zs, Gr.U(Bn.Pow(k)), hv, lt, loop, run), ended.same(tw, b, md, tn, lf, k, us, ds, r, w, c, zs, xv, run, h), sa, fd, hk, p1, f30, sm, fs,
        Bp.kept.then(64n, 0n, tw, bs, ds, zs, sl, En.slices(64n, tw, b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, {==}, h)), vw, h, ca, cm, hm, nsh, sw, hw, as, cz, be, fi, road)

def ended.out(+p: Nat, +vs0: Vs(), +cs0: Mm.Buffers, +j: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w0: Nat, +n: Nat, +size: U32, +kk: Nat, +q: U32, +md: U32, +tn: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers, +sh: U32, +w1: Mm.Buffers, +bs: Mm.Buffers,
  +loop: {Bp.Loop(p, vs0, cs0) == Some{Me.St{us, ds}} : Mst()}, +hv: S.Vars.has(us, G.Vars(), Gr.U(Bn.Pow(k))), +lt: {U32.is_lt(0, Gr.U(Bn.Pow(k))) == True{} : Bool}, +sa: Same(bs, ds), +fd: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), ds), +hk: Gc.Le(k, 6n), +p1: Li.Le(1n, Bn.Pow(k)), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +sm: Sw.Small(N.Prog.two(g)), +fs: Bw.Fits(Sl.Slice.size(N.Prog.two(g))), +sl: Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, ds),
  +vw: S.View.of(ds, 0n, N.Prog.two(g), w1), +ca: Hl.Carried(Hl.Asked.links(), N.Prog.two(g), bs, ds), +cm: B.Calm.mode(md), +hm: S.Link.is(ds, N.Prog.two(g), G.At.mode(), md), +hs: S.Link.is(ds, N.Prog.two(g), G.At.short(), sh), +par: S.Link.is(ds, N.Prog.two(g), G.At.parity(), Me.Bit(b)), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q), +as: B.Asks.open(N.Prog.two(g), w1, q), +cz: B.Count.zero(w1),
  +be: Before(g, b, e, w0, k, bs), road: B.Road(j, d, g, fx, s, Sot.Asked(q), o, xs, S.Cpu{pc, fp, alt, spp, acc}, w1), en: Ended.at(N.Prog.two(g), b, e, q, md, tn, k, pc, fp, alt, spp, acc, us, ds)) -> Out(p, vs0, cs0, j, d, o, g, fx, s, b, e, xs, Bn.Pow(k), w0, n, size, kk):
  match en:
    case Tuple{+lf, Tuple{+zs, Tuple{+r, Tuple{+sp, Tuple{+lo, Tuple{+rd, Tuple{+w, Tuple{+c, Tuple{+kn, +h}}}}}}}}}:
      +tw = N.Prog.two(g)
      ended.run(p, vs0, cs0, j, d, o, g, fx, s, b, e, xs, w0, n, size, kk, q, md, tn, lf, k, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, sh, w1, bs, loop, hv, lt, sa, fd, hk, p1, f30, sm, fs, sl, vw, h, ca, cm, hm, nsh, sw, hw, as, cz, be,
        fin(tw, b, e, q, md, tn, lf, k, sp, lo, rd, pc, fp, alt, spp, acc, us, ds, r, w, c, zs, sh, cm, hs, par, kn, h), road, En.run.of(tw, b, r, us, ds, Of.Vals{md, tn, lf, 0, 0}, k, w, c, zs, h))

def width.at(+vs: Vs(), +us: Vs(), +n: Nat, +k: Nat, +b: Bool, +tn: U32, +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, kp: Tc.Kept(Bl.Names(), vs, us), lv: Bf.Lane.vars(vs, n, b, tn)) -> S.Vars.has(us, G.Vars(), Gr.U(Bn.Pow(k))):
  match kp lv:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+kv, _}}}} Tuple{+hv, _}:
      %ew : S.Vars.has(us, G.Vars(), Gr.U(_))
      by.kept(vs, us, G.Vars(), Gr.U(Wt.Wide(n)), kv, hv)

def pow.fine(k: Nat, h: Gc.Le(k, 6n)) -> K.P2(Li.Le(1n, Bn.Pow(k)), {U32.is_lt(0, Gr.U(Bn.Pow(k))) == True{} : Bool}):
  match k:
    case 0n:
      ({==}, {==})
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n:
      ({==}, {==})
    case 6n:
      ({==}, {==})
    case 7n++p:
      K.ff(K.P2(Li.Le(1n, Bn.Pow(7n+p)), {U32.is_lt(0, Gr.U(Bn.Pow(7n+p))) == True{} : Bool}), h)

def quiet.words(+two: Nat, +e: U32, +bs: Mm.Buffers, h: B.Root.quiet(two, e, bs)) -> K.P2(S.Link.is(bs, two, 17, 0), S.Link.is(bs, two, G.At.epoch(), e)):
  match h:
    case Tuple{Tuple{+h17, _}, Tuple{Tuple{_, Tuple{_, Tuple{+h47, _}}}, _}}:
      (h17, h47)

def before.quiet(+g: N.Prog, +b: Bool, +e: U32, +w0: Nat, +k: Nat, +bs: Mm.Buffers, h: Before(g, b, e, w0, k, bs)) -> K.P2(S.Link.is(bs, N.Prog.two(g), 17, 0), S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +rq}}}}}}:
      quiet.words(N.Prog.two(g), e, bs, rq)

def short.at(+two: Nat, +u: Mm.Buffers, +w1: Mm.Buffers, +ds: Mm.Buffers, +sh: U32, +vw: S.View.of(ds, 0n, two, w1), l: Bl.Links(two, u, w1), h: S.Link.is(u, two, G.At.short(), sh)) -> S.Link.is(ds, two, G.At.short(), sh):
  match l:
    case Tuple{Tuple{_, +l2}, _}:
      Hl.of.view(two, w1, ds, 89n, sh, {==}, vw, Hl.link.to(two, u, w1, 89n, sh, Hl.at.link(46n, two, u, w1, 50n, 39n, {==}, l2), h))

# The last code of the lane, and all that it touched
# --------------------------------------------------

def ends.known(+two: Nat, +b: Bool, +md: U32, +tn: U32, +lf: U32, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +us: Vs(), +ds: Mm.Buffers, +f: Cs.Fits(two), +g: {Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +r: L.Room(us), +h48: S.Link.is(ds, two, 48, Me.Bit(b)), +h17: S.Link.is(ds, two, 17, 0), h: Cl.Lane.is(two, b, md, tn, lf, k, pc, fp, alt, spp, acc, us)) -> Obw.Ends(two, b, k, us, ds):
  match h:
    case Tuple{Tuple{+me, Tuple{+on, Tuple{+rel, _}}}, Tuple{Tuple{+en, Tuple{+fc, Tuple{+rp, Tuple{_, Tuple{+fa, _}}}}}, Tuple{Tuple{+ba, Tuple{+bk, Tuple{+wi, _}}}, Tuple{+tw, _}}}}:
      (f, (g, (r, ((h48, h17), (on, (rel, (tw, (bk, (wi, (ba, (me, (fa, (fc, (en, rp))))))))))))))

# the end runs, when the whole run ends
def end.runs(+m: Mst(), +us: Vs(), +ds: Mm.Buffers, +x: Me.St, +e: {m == Some{Me.St{us, ds}} : Mst()}, +f: {Me.St.then(m, ws => cs => Me.Code.run(Lu.End(), 0, 0, 0, ws, cs)) == Some{x} : Mst()}) -> {Me.Code.run(Lu.End(), 0, 0, 0, us, ds) == Some{x} : Mst()}:
  (%e : {Me.St.then(_, ws => cs => Me.Code.run(Lu.End(), 0, 0, 0, ws, cs)) == Some{x} : Mst()}; f)

def tail.of(+zs: Zo.Zones(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +e: {Bp.Loop(p, vs, cs) == Some{Me.St{us, ds}} : Mst()}, i: Zo.Inside(Lp.Loop(p, vs, cs), zs), j: Zo.Inside(Ot.End(us, ds), zs)) -> Zo.Inside(Ot.Tail(p, vs, cs), zs):
  %Equal.sym(Mst(), Bp.Loop(p, vs, cs), Some{Me.St{us, ds}}, e) : Zo.Inside(Tg.Both(Lp.Loop(p, vs, cs), Tg.After(_, a => c => Ot.End(a, c))), zs)
  Lu.both(Lp.Loop(p, vs, cs), Ot.End(us, ds), zs, i, j)

def sized.to(+bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +w: Nat, a: Same(bs, cs), +h: Lp.Sized(Ot.Rm(bs, b, w), bs)) -> Lp.Sized(Ot.Rm(bs, b, w), cs):
  match a:
    case Tuple{Tuple{_, Tuple{+s1, Tuple{+s2, +s3}}}, _}:
      Ot.sized.as(bs, cs, b, w, s1, s2, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), s3), h)

def bank(b: Bool) -> {U32.is_eq(N.Other(Me.Bit(Bool.not(b))), 1) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the part of the deal
def own.of(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +bs: Mm.Buffers, +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +pa: Ot.Past(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), n, size, kk, bs, p, vs, cs), +i: Zo.Inside(Ot.Tail(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)))) -> Tu.First.own(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, bs):
  +tw = N.Prog.two(g)
  +h = {Ot.past.over(Ot.Zs(tw, bs, b, Bn.Pow(k)), n, size, kk, bs, p, vs, cs, pa, i) : Zo.Inside(Tg.Touched(G.Group.shader(), Wt.Vars(n, size), kk, 0, bs), Ot.Zs(tw, bs, b, Bn.Pow(k)))}
  %Equal.sym(Bool, U32.is_eq(N.Other(Me.Bit(Bool.not(b))), 1), b, bank(b)) : Zo.Inside(Tg.Touched(G.Group.shader(), Wt.Vars(n, size), kk, 0, bs), Dl2.Zones(0n, Bd.Deal(tw, _, Gr.U(Bn.Pow(k)), Sd.Code(bs), Sd.Arrays(bs), Tu.Mem(bs))))
  h

# After the start (Opened of ./lanes_boots_first.bend) the turns ended without the call
def Shorter(+zs: Zo.Zones(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +k0: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w: Nat, +w0: Nat, +n: Nat, +size: U32, +kk: Nat) -> Type:
  Sigma<Nat, j => Gc.Le(1n+j, k0) & Zo.Inside(Ot.Tail(p, vs, cs), zs) & Out(p, vs, cs, j, d, o, g, fx, s, b, e, xs, w, w0, n, size, kk)>

def halted.go(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +j: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w0: Nat, +n: Nat, +size: U32, +kk: Nat, +tn: U32, +k: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +ys: Vs(), +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +w1: Mm.Buffers, +ds: Mm.Buffers, +q: U32, +md: U32, +sh: U32,
  +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +hk: Gc.Le(k, 6n), +fb: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), bs), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +vb: S.View.of(bs, 0n, N.Prog.two(g), v), +lk: Ne.Links(N.Prog.two(g), v, u), +sl0: Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, cs), +lv: Bf.Lane.vars(vs, n, b, tn), +hs: S.Link.is(u, N.Prog.two(g), G.At.short(), sh), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sa0: Same(bs, cs), +rm: L.Room(vs), +bas: Sc.Based(vs, Gr.U(0n)), +vu: S.View.of(cs, 0n, N.Prog.two(g), u), +par: S.Link.is(bs, N.Prog.two(g), G.At.parity(), Me.Bit(b)), +be: Before(g, b, e, w0, k, bs),
  +loop: {Bp.Loop(p, vs, cs) == Some{Me.St{Bl.All(ws, ys), ds}} : Mst()}, +f: B.Full(ws, Ma.Vars.count()), +cp: S.Vars.cpu(ws, S.Cpu{pc, fp, alt, spp, acc}), +tw2: S.Vars.has(ws, Ma.Two(), Gr.U(N.Prog.two(g))), +vw: S.View.of(ds, 0n, N.Prog.two(g), w1), +sl1: Af.Slices.kept(64n, 0n, N.Prog.two(g), cs, ds), +z: {Mz.Sizes(ds) == Mz.Sizes(cs) : Tr.Tree<U32>}, +kn: Tc.Kept(Bl.Names(), vs, Bl.All(ws, ys)), +shp: {Gt.Shape(Bl.All(ws, ys)) == Gt.Shape(vs) : Vs()}, +hst: B.Host.stay(u, w1), +ln: Bl.Links(N.Prog.two(g), u, w1),
  +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q), +as: B.Asks.open(N.Prog.two(g), w1, q), +id: B.Idle(N.Prog.two(g), md, ys), +cm: B.Calm.mode(md), +hm: S.Link.is(w1, N.Prog.two(g), G.At.mode(), md), +cz: B.Count.zero(w1), road: B.Road(j, d, g, fx, s, Sot.Asked(q), o, xs, S.Cpu{pc, fp, alt, spp, acc}, w1)) -> Out(p, vs, cs, j, d, o, g, fx, s, b, e, xs, Bn.Pow(k), w0, n, size, kk):
  +tw = N.Prog.two(g)
  +us = Bl.All(ws, ys)
  +pf = pow.fine(k, hk)
  +sa = same.then(bs, cs, ds, sa0, turns.same(tw, p, vs, cs, us, ds, u, w1, vu, vw, z, hst, loop))
  +fd = fits.after(n, size, kk, tw, Bn.Pow(k), bs, ds, sa, fb)
  +ft = Iw.fit.of(tw, Bn.Pow(k), n, size, kk, ds, f30, fd)
  +sm = Rd.fit.small(ds, tw, size, ft)
  +fs = Bf.small.fits(tw, sm)
  +ca = Hl.carried(tw, bs, v, u, w1, ds, vb, vw, lk, (hst, ln))
  +pd = Hl.carry(tw, bs, ds, 48n, Me.Bit(b), {==}, ca, par)
  +qw = before.quiet(g, b, e, w0, k, bs, be)
  +r2 = Cl.room.shape(us, vs, shp, rm)
  +h17 = K.p2.fst(S.Link.is(bs, tw, 17, 0), S.Link.is(bs, tw, G.At.epoch(), e), qw)
  +h47 = K.p2.snd(S.Link.is(bs, tw, 17, 0), S.Link.is(bs, tw, G.At.epoch(), e), qw)
  ended.out(p, vs, cs, j, d, o, g, fx, s, b, e, xs, w0, n, size, kk, q, md, tn, k, pc, fp, alt, spp, acc, us, ds, sh, w1, bs, loop, width.at(vs, us, n, k, b, tn, ew, kn, lv), K.p2.snd(Li.Le(1n, Bn.Pow(k)), {U32.is_lt(0, Gr.U(Bn.Pow(k))) == True{} : Bool}, pf), sa, fd, hk, K.p2.fst(Li.Le(1n, Bn.Pow(k)), {U32.is_lt(0, Gr.U(Bn.Pow(k))) == True{} : Bool}, pf), f30, sm, fs,
    Bp.kept.then(64n, 0n, tw, bs, cs, ds, sl0, sl1), vw, ca, cm, Hl.of.view(tw, w1, ds, 49n, md, {==}, vw, hm), short.at(tw, u, w1, ds, sh, vw, ln, hs), pd, nsh, sw, hw, as, cz, be, road,
    ended.is(tw, b, e, size, q, md, tn, n, k, ew, hk, pc, fp, alt, spp, acc, vs, ws, ys, f, cp, tw2, bas, kn, lv, id, r2, ds, w1, vw, Rd.fit.fine(ds, tw, size, ft), fs, Et.longs(M.Disp{n, size, kk}, tw, Bn.Pow(k), ds, fd), f30, pd, hw, Hl.carry(tw, bs, ds, 17n, 0, {==}, ca, h17), Hl.carry(tw, bs, ds, 47n, e, {==}, ca, h47), Cl.value(us, Ma.Left(), L.there(us, Ma.Left(), r2, {==}))))

def ends.left(+two: Nat, +b: Bool, +md: U32, +tn: U32, +n: Nat, +k: Nat, +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +vs: Vs(), +ws: Vs(), +ys: Vs(), +ds: Mm.Buffers, +f: B.Full(ws, Ma.Vars.count()), +c: S.Vars.cpu(ws, S.Cpu{pc, fp, alt, spp, acc}), +tw: S.Vars.has(ws, Ma.Two(), Gr.U(two)), +bas: Sc.Based(vs, Gr.U(0n)), +kp: Tc.Kept(Bl.Names(), vs, Bl.All(ws, ys)), +lv: Bf.Lane.vars(vs, n, b, tn), +id: B.Idle(two, md, ys),
  +fs: Cs.Fits(two), +g: {Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +r: L.Room(Bl.All(ws, ys)), +h48: S.Link.is(ds, two, 48, Me.Bit(b)), +h17: S.Link.is(ds, two, 17, 0), l: Sigma<&2, &2, U32, x => S.Vars.has(Bl.All(ws, ys), Ma.Left(), x)>) -> Obw.Ends(two, b, k, Bl.All(ws, ys), ds):
  match l:
    case Tuple{+lf, +hl}:
      ends.known(two, b, md, tn, lf, k, pc, fp, alt, spp, acc, Bl.All(ws, ys), ds, fs, g, r, h48, h17, lane.is(two, b, md, tn, lf, n, k, ew, pc, fp, alt, spp, acc, vs, ws, ys, f, c, tw, hl, bas, kp, lv, id))

def halted.tail(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +j: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w0: Nat, +n: Nat, +size: U32, +kk: Nat, +tn: U32, +k: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +ys: Vs(), +pc: U32, +fp: U32, +alt: U32, +spp: U32, +acc: U32, +w1: Mm.Buffers, +ds: Mm.Buffers, +q: U32, +md: U32, +sh: U32,
  +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +hk: Gc.Le(k, 6n), +fb: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), bs), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +vb: S.View.of(bs, 0n, N.Prog.two(g), v), +lk: Ne.Links(N.Prog.two(g), v, u), +sl0: Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, cs), +lv: Bf.Lane.vars(vs, n, b, tn), +hs: S.Link.is(u, N.Prog.two(g), G.At.short(), sh), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sa0: Same(bs, cs), +rm: L.Room(vs), +bas: Sc.Based(vs, Gr.U(0n)), +vu: S.View.of(cs, 0n, N.Prog.two(g), u), +par: S.Link.is(bs, N.Prog.two(g), G.At.parity(), Me.Bit(b)), +be: Before(g, b, e, w0, k, bs),
  +loop: {Bp.Loop(p, vs, cs) == Some{Me.St{Bl.All(ws, ys), ds}} : Mst()}, +f: B.Full(ws, Ma.Vars.count()), +cp: S.Vars.cpu(ws, S.Cpu{pc, fp, alt, spp, acc}), +tw2: S.Vars.has(ws, Ma.Two(), Gr.U(N.Prog.two(g))), +vw: S.View.of(ds, 0n, N.Prog.two(g), w1), +sl1: Af.Slices.kept(64n, 0n, N.Prog.two(g), cs, ds), +z: {Mz.Sizes(ds) == Mz.Sizes(cs) : Tr.Tree<U32>}, +kn: Tc.Kept(Bl.Names(), vs, Bl.All(ws, ys)), +shp: {Gt.Shape(Bl.All(ws, ys)) == Gt.Shape(vs) : Vs()}, +hst: B.Host.stay(u, w1), +ln: Bl.Links(N.Prog.two(g), u, w1),
  +sw: B.Short.is(N.Prog.two(g), w1, False{}), +hw: S.Control.is(w1, 0, q), +as: B.Asks.open(N.Prog.two(g), w1, q), +id: B.Idle(N.Prog.two(g), md, ys), +cm: B.Calm.mode(md), +hm: S.Link.is(w1, N.Prog.two(g), G.At.mode(), md), +cz: B.Count.zero(w1), +tch: Zo.Inside(Lp.Loop(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k))), +x: Me.St, +fin: {Bs.Finish(p, vs, cs) == Some{x} : Mst()}) -> Zo.Inside(Ot.Tail(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k))):
  +tw = N.Prog.two(g)
  +us = Bl.All(ws, ys)
  +pf = pow.fine(k, hk)
  +sa = same.then(bs, cs, ds, sa0, turns.same(tw, p, vs, cs, us, ds, u, w1, vu, vw, z, hst, loop))
  +fd = fits.after(n, size, kk, tw, Bn.Pow(k), bs, ds, sa, fb)
  +ft = Iw.fit.of(tw, Bn.Pow(k), n, size, kk, ds, f30, fd)
  +sm = Rd.fit.small(ds, tw, size, ft)
  +fs = Bf.small.fits(tw, sm)
  +ca = Hl.carried(tw, bs, v, u, w1, ds, vb, vw, lk, (hst, ln))
  +pd = Hl.carry(tw, bs, ds, 48n, Me.Bit(b), {==}, ca, par)
  +qw = before.quiet(g, b, e, w0, k, bs, be)
  +r2 = Cl.room.shape(us, vs, shp, rm)
  +h17 = K.p2.fst(S.Link.is(bs, tw, 17, 0), S.Link.is(bs, tw, G.At.epoch(), e), qw)
  +h17d = Hl.carry(tw, bs, ds, 17n, 0, {==}, ca, h17)
  +run = end.runs(Bp.Loop(p, vs, cs), us, ds, x, loop, fin)
  +lf = {Cl.value(us, Ma.Left(), L.there(us, Ma.Left(), r2, {==})) : Sigma<&2, &2, U32, x => S.Vars.has(us, Ma.Left(), x)>}
  tail.of(Ot.Zs(tw, bs, b, Bn.Pow(k)), p, vs, cs, us, ds, loop, tch, Obw.ends(tw, b, k, us, ds, x, Ot.Size(bs, 3), Ot.Size(bs, 2), Ot.Size(bs, 1), sized.to(bs, ds, b, Bn.Pow(k), sa, Ot.sized(tw, n, size, kk, b, Bn.Pow(k), bs, fb)), K.le.lt(k, 7n, hk), run,
    ends.left(tw, b, md, tn, n, k, ew, pc, fp, alt, spp, acc, vs, ws, ys, ds, f, cp, tw2, bas, kn, lv, id, Ot.fits32(ds, tw, size, ft), K.p2.snd(M.Whole(ds, 2), {Me.Read(ds, 3, 4) == Some{Gr.U(tw)} : Maybe<&2, U32>}, K.p2.snd(M.Whole(ds, 1), K.P2(M.Whole(ds, 2), {Me.Read(ds, 3, 4) == Some{Gr.U(tw)} : Maybe<&2, U32>}), fits.memory(n, size, kk, tw, Bn.Pow(k), ds, fd))), r2, pd, h17d, lf)))

def halted.pack(+zs: Zo.Zones(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +k0: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w: Nat, +w0: Nat, +n: Nat, +size: U32, +kk: Nat, +j: Nat, +lj: Gc.Le(1n+j, k0), go: @+x: Me.St -> {Bs.Finish(p, vs, cs) == Some{x} : Mst()} -> Zo.Inside(Ot.Tail(p, vs, cs), zs), h: Out(p, vs, cs, j, d, o, g, fx, s, b, e, xs, w, w0, n, size, kk)) -> Shorter(zs, p, vs, cs, k0, d, o, g, fx, s, b, e, xs, w, w0, n, size, kk):
  match h:
    case Tuple{+xv, Tuple{+zz, Tuple{+f, rest}}}:
      (j, (lj, (go(Me.St{xv, zz})(f), (xv, (zz, (f, rest))))))

def halted(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +k0: Nat, +d: B.Driver, +o: B.Says, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +xs: Md3.Bytes(), +w0: Nat, +n: Nat, +size: U32, +kk: Nat, +tn: U32, +k: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sh: U32,
  +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +hk: Gc.Le(k, 6n), +fb: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), bs), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +vb: S.View.of(bs, 0n, N.Prog.two(g), v), +lk: Ne.Links(N.Prog.two(g), v, u), +sl0: Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, cs), +lv: Bf.Lane.vars(vs, n, b, tn), +hs: S.Link.is(u, N.Prog.two(g), G.At.short(), sh), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sa0: Same(bs, cs), +rm: L.Room(vs), +bas: Sc.Based(vs, Gr.U(0n)), +vu: S.View.of(cs, 0n, N.Prog.two(g), u), +par: S.Link.is(bs, N.Prog.two(g), G.At.parity(), Me.Bit(b)), +be: Before(g, b, e, w0, k, bs),
  h: Bl.Halted(Ot.Rm(bs, b, Bn.Pow(k)), k0, d, g, fx, s, o, xs, p, vs, u, cs)) -> Shorter(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), p, vs, cs, k0, d, o, g, fx, s, b, e, xs, Bn.Pow(k), w0, n, size, kk):
  match h:
    case Tuple{+ws, Tuple{+ys, Tuple{S.Cpu{+pc, +fp, +alt, +spp, +acc}, Tuple{+w1, Tuple{+ds, Tuple{+q, Tuple{+md, Tuple{+j, Tuple{Tuple{Tuple{+loop, +tch}, Tuple{Tuple{+f, Tuple{+cp, +tw2}}, Tuple{Tuple{Tuple{+vw, +sl1}, Tuple{Tuple{+z, _}, Tuple{Tuple{+kn, +shp}, Tuple{+hst, +ln}}}}, Tuple{Tuple{+hw, +as}, Tuple{Tuple{+id, Tuple{+cm, Tuple{+hm, +sw}}}, Tuple{+cz, +lj}}}}}}, road}}}}}}}}}:
      halted.pack(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), p, vs, cs, k0, d, o, g, fx, s, b, e, xs, Bn.Pow(k), w0, n, size, kk, j, lj, +x => +fin => halted.tail(p, vs, cs, j, d, o, g, fx, s, b, e, xs, w0, n, size, kk, tn, k, bs, v, u, ws, ys, pc, fp, alt, spp, acc, w1, ds, q, md, sh, ew, hk, fb, f30, vb, lk, sl0, lv, hs, nsh, sa0, rm, bas, vu, par, be, loop, f, cp, tw2, vw, sl1, z, kn, shp, hst, ln, sw, hw, as, id, cm, hm, cz, tch, x, fin), halted.go(p, vs, cs, j, d, o, g, fx, s, b, e, xs, w0, n, size, kk, tn, k, bs, v, u, ws, ys, pc, fp, alt, spp, acc, w1, ds, q, md, sh, ew, hk, fb, f30, vb, lk, sl0, lv, hs, nsh, sa0, rm, bas, vu, par, be, loop, f, cp, tw2, vw, sl1, z, kn, shp, hst, ln, sw, hw, as, id, cm, hm, cz, road))

# The turns from the start on: the Road is that of the buffers before the start, and the start leaves what is Near
def turns.near(+rm: Lp.Room, k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +o: B.Says, +xs: Md3.Bytes(), +m: Nat, +i: U32, +md: U32, +vs: Vs(), +more: Vs(), +z: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, +fw: Act.Fits(N.Prog.two(g)), +le: Gc.Le(Bl.Need(N.Prog.two(g), md, i), m), +ne: B.Near(keep, N.Prog.two(g), v, u), +sn: Sn.Seeing(o, N.Prog.two(g), Bl.All(vs, more), u, cs), +sz: Lp.Sized(rm, cs), h: Bl.At(N.Prog.two(g), i, md, vs, more, z, u, cs, keep), road: B.Road(k, d, g, fx, s, keep, o, xs, z, v)) ->
  Bl.After(rm, k, d, g, fx, s, o, xs, m, Bl.All(vs, more), u, cs):
  match k h road:
    case 0n _ no:
      Hh.never(Bl.After(rm, 0n, d, g, fx, s, o, xs, m, Bl.All(vs, more), u, cs), no)
    case 1n++p Tuple{Tuple{+runs, Tuple{+idle, +mode}}, Tuple{Tuple{+st, +asks}, Tuple{Tuple{+view, +base}, Tuple{+c, +kept}}}} Tuple{_, f}:
      Bl.at(rm, o, p, d, g, fx, s, xs, m, i, md, vs, more, z, u, cs, fw, le, runs, idle, mode, st, asks, view, base, c, sn, sz, +m2 => +i2 => +md2 => +us => +ys => +y => +w => +ds => +keep2 => +l2 => h2 => +s2 => +z2 => r2 => Bl.turns(rm, p, d, g, fx, s, o, xs, m2, i2, md2, us, ys, y, w, ds, keep2, fw, l2, h2, s2, z2, r2),
        (%Sot.status(u, st) : B.Road.at(Bl.Next(p, d, g, fx, s), d, g, fx, s, xs, z, u, _, o); f(u)(ne)))

# When the call comes, the rest of the dispatch gives this (the call is the task of ./lanes_boots_call.bend)
def Called(+h: Hp.Ex(Nat, t => Tn2.Big(t)), +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers) -> Type:
  Sigma<&2, &1, Vs(), xv => Sigma<&2, &1, Mm.Buffers, zs => {Bs.Finish(p, vs, cs) == Some{Me.St{xv, zs}} : Mst()} & {o == B.Says.has{} : B.Says} & Tu.Reached(h, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, 1n, w0, zs) & M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), zs)>>

def called.after(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +bs: Mm.Buffers, +run: {M.Run(M.Disp{n, size, kk}, 0n, bs) == Bs.Finish(p, vs, cs) : Mst()}, +pa: Ot.Past(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), n, size, kk, bs, p, vs, cs), h: Zo.Inside(Ot.Tail(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k))) & Called(Tn2.big(), g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs)) -> Tu.First.after(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, k0, d, o, xs, bs):
  match h:
    case Tuple{+tl, Tuple{+xv, Tuple{+zs, Tuple{+f, Tuple{+oo, Tuple{m, +fz}}}}}}:
      (Me.St{xv, zs}, (Equal.trans(Mst(), M.Run(M.Disp{n, size, kk}, 0n, bs), Bs.Finish(p, vs, cs), Some{Me.St{xv, zs}}, run, f), (own.of(g, fx, s, b, e, k, n, size, kk, bs, p, vs, cs, pa, tl), (Inr{(oo, m)}, fz))))

def quiet.after(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +bs: Mm.Buffers, +run: {M.Run(M.Disp{n, size, kk}, 0n, bs) == Bs.Finish(p, vs, cs) : Mst()}, +pa: Ot.Past(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), n, size, kk, bs, p, vs, cs), h: Shorter(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), p, vs, cs, k0, d, o, g, fx, s, b, e, xs, Bn.Pow(k), w0, n, size, kk)) -> Tu.First.after(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, k0, d, o, xs, bs):
  match h:
    case Tuple{+j, Tuple{+lj, Tuple{+tl, Tuple{+xv, Tuple{+zs, Tuple{+f, Tuple{m, +fz}}}}}}}:
      (Me.St{xv, zs}, (Equal.trans(Mst(), M.Run(M.Disp{n, size, kk}, 0n, bs), Bs.Finish(p, vs, cs), Some{Me.St{xv, zs}}, run, f), (own.of(g, fx, s, b, e, k, n, size, kk, bs, p, vs, cs, pa, tl), (Inl{(j, (K.le.lt(j, k0, lj), m))}, fz))))

def either.after(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +bs: Mm.Buffers, +tn: U32, +v: Mm.Buffers, +u: Mm.Buffers, +sh: U32, +run: {M.Run(M.Disp{n, size, kk}, 0n, bs) == Bs.Finish(p, vs, cs) : Mst()},
  +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +hk: Gc.Le(k, 6n), +fb: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), bs), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +vb: S.View.of(bs, 0n, N.Prog.two(g), v), +lk: Ne.Links(N.Prog.two(g), v, u), +sl0: Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, cs), +lv: Bf.Lane.vars(vs, n, b, tn), +hs: S.Link.is(u, N.Prog.two(g), G.At.short(), sh), +nsh: {U32.is_eq(sh, 2) == False{} : Bool}, +sa0: Same(bs, cs), +rm: L.Room(vs), +bas: Sc.Based(vs, Gr.U(0n)), +vu: S.View.of(cs, 0n, N.Prog.two(g), u), +par: S.Link.is(bs, N.Prog.two(g), G.At.parity(), Me.Bit(b)), +be: Before(g, b, e, w0, k, bs),
  +pa: Ot.Past(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), n, size, kk, bs, p, vs, cs), call: Bl.Came(Ot.Rm(bs, b, Bn.Pow(k)), g, fx, s, o, p, vs, u, cs) -> Zo.Inside(Ot.Tail(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k))) & Called(Tn2.big(), g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs), h: Bl.After(Ot.Rm(bs, b, Bn.Pow(k)), k0, d, g, fx, s, o, xs, p, vs, u, cs)) -> Tu.First.after(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, k0, d, o, xs, bs):
  match h:
    case Inl{q}:
      quiet.after(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs, bs, run, pa, halted(p, vs, cs, k0, d, o, g, fx, s, b, e, xs, w0, n, size, kk, tn, k, bs, v, u, sh, ew, hk, fb, f30, vb, lk, sl0, lv, hs, nsh, sa0, rm, bas, vu, par, be, q))
    case Inr{q}:
      called.after(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs, bs, run, pa, call(q))

# what the start leaves, for the task of the call
def Begun(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +tn: U32, +bs: Mm.Buffers, +v: Mm.Buffers, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  K.P2(Ne.Links(N.Prog.two(g), v, u), K.P2(Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, cs), K.P2(Bf.Lane.vars(vs, n, b, tn), K.P2(Bf.Heard(N.Prog.two(g), u), K.P2(Same(bs, cs), K.P2(K.P2(L.Room(vs), {List.length(&2, U32, vs) == List.length(&2, U32, M.Vars(M.Disp{n, size, kk})) : Nat}), K.P2(K.P2(S.View.of(bs, 0n, N.Prog.two(g), v), S.View.of(cs, 0n, N.Prog.two(g), u)), K.P2(S.Link.is(bs, N.Prog.two(g), G.At.parity(), Me.Bit(b)), K.P2(Before(g, b, e, w0, k, bs), M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), bs))))))))))

def Call.goes(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +bs: Mm.Buffers, +v: Mm.Buffers) -> Type:
  @+p: Nat -> @+vs: Vs() -> @+u: Mm.Buffers -> @+cs: Mm.Buffers -> @+tn: U32 -> Begun(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, v, vs, u, cs) -> K.P2({1n+p == kk : Nat}, S.Control.is(bs, 2, tn)) -> Bl.Came(Ot.Rm(bs, b, Bn.Pow(k)), g, fx, s, o, p, vs, u, cs) -> Zo.Inside(Ot.Tail(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k))) & Called(Tn2.big(), g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs)

# only when the program has its input
def seeing(o: B.Says, +two: Nat, +zs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +h: Gc.Alt(S.Control.is(u, G.Reg.start(), 0), Sn.Seen(two, zs, u, cs))) -> Sn.Seeing(o, two, zs, u, cs):
  match o:
    case B.Says.has{}:
      h
    case B.Says.wants{}:
      Unit{}
    case B.Says.gives{_}:
      Unit{}

def opened.go(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +bs: Mm.Buffers, +v: Mm.Buffers, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +keep: Bool,
  +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +hk: Gc.Le(k, 6n), +fb: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), bs), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +vb: S.View.of(bs, 0n, N.Prog.two(g), v), +par: S.Link.is(bs, N.Prog.two(g), G.At.parity(), Me.Bit(b)), +be: Before(g, b, e, w0, k, bs),
  call: Call.goes(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, bs, v), road: B.Road(k0, d, g, fx, s, keep, o, xs, S.Cpu{pc, kp, ax, sp, ac}, v), h: Bf.Opened(N.Prog.two(g), b, e, n, size, kk, Bn.Pow(k), pc, kp, ax, sp, ac, keep, v, bs)) -> Tu.First.after(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, k0, d, o, xs, bs):
  match h:
    case Tuple{+q, Tuple{+tn, Tuple{+ws, Tuple{+more, Tuple{+u, Tuple{+cs, Tuple{+p, Tuple{+run, Tuple{Tuple{+need, +ek}, Tuple{Tuple{+a1, Tuple{+a2, Tuple{Tuple{+vu, +bas}, +a3}}}, Tuple{+ne, Tuple{+lk, Tuple{+sl0, Tuple{+lv, Tuple{Tuple{+a0, Tuple{+sh, Tuple{+hs, +nsh}}}, Tuple{+sz, Tuple{Tuple{+rm, +lg}, Tuple{Tuple{+e2, +pa}, +sn}}}}}}}}}}}}}}}}}}:
      +vs = Bl.All(ws, more)
      +sa0 = {(sz, e2) : Same(bs, cs)}
      either.after(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs, bs, tn, v, u, sh, run, ew, hk, fb, f30, vb, lk, sl0, lv, hs, nsh, sa0, rm, bas, vu, par, be, pa,
        call(p)(vs)(u)(cs)(tn)((lk, (sl0, (lv, ((a0, (sh, (hs, nsh))), (sa0, ((rm, lg), ((vb, vu), (par, (be, fb))))))))))(ek),
        turns.near(Ot.Rm(bs, b, Bn.Pow(k)), k0, d, g, fx, s, o, xs, p, tn, De.Md(q), ws, more, S.Cpu{pc, kp, ax, sp, ac}, v, u, cs, keep, f30, need, ne, seeing(o, N.Prog.two(g), vs, u, cs, sn), sized.to(bs, cs, b, Bn.Pow(k), sa0, Ot.sized(N.Prog.two(g), n, size, kk, b, Bn.Pow(k), bs, fb)), (a1, (a2, ((vu, bas), a3))), road))

# From the state before the dispatch
# ----------------------------------

def bit.other(b: Bool) -> {Me.Bit(b) == N.Other(Me.Bit(Bool.not(b))) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bit.two(b: Bool) -> Opn.Two(Me.Bit(Bool.not(b))):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{{==}}

def road.go(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +bs: Mm.Buffers, +v: Mm.Buffers, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +keep: Bool,
  +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +hk: Gc.Le(k, 6n), +fb: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), bs), +f30: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(N.Prog.two(g)))) == True{} : Bool}, +vb: S.View.of(bs, 0n, N.Prog.two(g), v), +par: S.Link.is(bs, N.Prog.two(g), G.At.parity(), Me.Bit(b)), +be: Before(g, b, e, w0, k, bs), +b0: N.Board.quiet(bs, N.Prog.two(g), Me.Bit(b), e, 0n),
  +sv: S.Cpu.saved(S.Cpu{pc, kp, ax, sp, ac}, v), +rq: B.Root.quiet(N.Prog.two(g), e, v), +mem: B.Memory(v), +cz: B.Count.zero(v), +st0: S.Control.is(v, 0, 0), +as: B.Asks.said(N.Prog.two(g), v), +sh: Gc.Alt(B.Short.is(N.Prog.two(g), v, False{}), B.Pages.said(v, 1)), +ke: B.Kept(keep, v),
  call: Call.goes(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, bs, v), road: B.Road(k0, d, g, fx, s, keep, o, xs, S.Cpu{pc, kp, ax, sp, ac}, v)) -> Tu.First.after(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, k0, d, o, xs, bs):
  match k0 call road:
    case 0n _ no:
      Hh.never(Tu.First.after(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, 0n, d, o, xs, bs), no)
    case 1n++p call Tuple{+pl, f}:
      opened.go(g, fx, s, b, e, k, n, size, kk, w0, 1n+p, d, o, xs, bs, v, pc, kp, ax, sp, ac, keep, ew, hk, fb, f30, vb, par, be, call, (pl, f),
        Bf.opened(N.Prog.two(g), b, e, n, size, kk, Bn.Pow(k), pc, kp, ax, sp, ac, keep, v, bs, fb, k, K.le.lt(k, 7n, hk), {==}, f30, vb, par, sv, rq, mem, cz, as, sh, ke, b0, st0, pl))

def parity.of(b: Bool, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: N.Banks.now(bs, two, Me.Bit(Bool.not(b)), 0n, w)) -> S.Link.is(bs, two, G.At.parity(), Me.Bit(b)):
  match b h:
    case True{} Tuple{_, Tuple{+l, _}}:
      l
    case False{} Tuple{_, Tuple{+l, _}}:
      l

def root.go(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +bs: Mm.Buffers,
  +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +hk: Gc.Le(k, 6n), +w1: Gc.Le(1n, w0), +fb: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), bs), call: @+v: Mm.Buffers -> Call.goes(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, bs, v),
  root: B.Root(True{}, k0, d, g, fx, s, e, o, xs, bs), rest: Gc.And(B.Others(N.Turn{g, fx, s, Me.Bit(b), e, w0}, g, Me.Bit(b), e, w0, bs), Gc.And(N.Firsts(bs, N.Prog.two(g), Me.Bit(b), e, w0, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), Me.Bit(b), w0, w0)))) -> Tu.First.after(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, k0, d, o, xs, bs):
  match root rest:
    case Tuple{+v, Tuple{S.Cpu{+pc, +kp, +ax, +sp, +ac}, Tuple{Tuple{+vw, Tuple{+sv, Tuple{+rq, Tuple{+mem, +cz}}}}, Tuple{Tuple{+st0, Tuple{+as, +sh}}, Tuple{+keep, Tuple{+ke, road}}}}}} Tuple{Tuple{Tuple{+f30, +w64}, Tuple{+la, +bq}}, Tuple{+fo, +bk}}:
      +tw = N.Prog.two(g)
      +rn = Me.Bit(Bool.not(b))
      +bn = Opn.banks.now(bs, tw, rn, Bn.Pow(k), w0, w1, bit.two(b), (%bit.other(b) : N.Banks.now(bs, tw, _, w0, w0); bk))
      +b0 = Sa.quiet.at(w0, 0n, bs, tw, Me.Bit(b), e, bq, w1)
      road.go(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, bs, v, pc, kp, ax, sp, ac, keep, ew, hk, fb, f30, vw, parity.of(b, tw, Bn.Pow(k), bs, bn),
        (Act.quiet.of(63n, N.Turn{g, fx, s, Me.Bit(b), e, w0}, g, e, w0, bs, la), (fo, ((w1, w64), (bq, (b0, (bn, Hl.quiet.all(tw, e, v, bs, vw, rq))))))), b0, sv, rq, mem, cz, st0, as, sh, ke, call(v), road)

# The law for the first lane, when the call is proven: the bank r and the width w as they come
def Goes(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +bs: Mm.Buffers) -> Type:
  B.Root(True{}, k0, d, g, fx, s, e, o, xs, bs) -> Gc.And(B.Others(N.Turn{g, fx, s, N.Other(r), e, w0}, g, N.Other(r), e, w0, bs), Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), N.Other(r), w0, w0))) ->
    M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), w, bs) -> Tu.First.after(N.Turn{g, fx, s, r, e, w}, M.Disp{n, size, kk}, w0, k0, d, o, xs, bs)

def Call.law() -> Type:
  @+g: N.Prog -> @+fx: Ss2.Fix -> @+s: Fl2.Step -> @+b: Bool -> @+e: U32 -> @+k: Nat -> @+n: Nat -> @+size: U32 -> @+kk: Nat -> @+w0: Nat -> @+k0: Nat -> @+d: B.Driver -> @+o: B.Says -> @+xs: Md3.Bytes() -> @+bs: Mm.Buffers -> @+v: Mm.Buffers ->
    Tu.Twice(3n+kk, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}) -> M.Few(N.Prog.two(g), bs) -> B.Code.there(g, fx, bs) -> Call.goes(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, bs, v)

def goes.bit(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +bs: Mm.Buffers, +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +hk: Gc.Le(k, 6n), +w1: Gc.Le(1n, w0), call: @+v: Mm.Buffers -> Call.goes(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, bs, v)) -> Goes(g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k), n, size, kk, w0, k0, d, o, xs, bs):
  root => rest => +fb => root.go(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, bs, ew, hk, w1, fb, call, root, (%Equal.sym(U32, Me.Bit(b), N.Other(Me.Bit(Bool.not(b))), bit.other(b)) : Gc.And(B.Others(N.Turn{g, fx, s, _, e, w0}, g, _, e, w0, bs), Gc.And(N.Firsts(bs, N.Prog.two(g), _, e, w0, 0, 0, 0, 0), N.Banks.now(bs, N.Prog.two(g), _, w0, w0))); rest))

# M.Right speaks of the program and the step only
def rights.as(k: Nat, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +r: U32, +e: U32, +w: Nat, +r2: U32, +e2: U32, +w2: Nat, h: M.Rights(k, N.Turn{g, fx, s, r, e, w})) -> M.Rights(k, N.Turn{g, fx, s, r2, e2, w2}):
  match k h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{one, rest}:
      (one, rights.as(p, g, fx, s, r, e, w, r2, e2, w2, rest))

def twice.as(+k: Nat, +g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +r: U32, +e: U32, +w: Nat, +r2: U32, +e2: U32, +w2: Nat, h: Tu.Twice(k, N.Turn{g, fx, s, r, e, w})) -> Tu.Twice(k, N.Turn{g, fx, s, r2, e2, w2}):
  match h:
    case Tuple{a, b}:
      (rights.as(k, g, fx, s, r, e, w, r2, e2, w2, a), rights.as(k, g, fx, s, r, e, w, r2, e2, w2, b))

def law.at(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +bs: Mm.Buffers, +few: M.Few(N.Prog.two(g), bs), +ld: B.Code.there(g, fx, bs), right: Tu.Twice(3n+kk, N.Turn{g, fx, s, 0, 0, 0n}), calls: Call.law()) -> @+v: Mm.Buffers -> Call.goes(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, bs, v):
  +v => calls(g)(fx)(s)(b)(e)(k)(n)(size)(kk)(w0)(k0)(d)(o)(xs)(bs)(v)(twice.as(3n+kk, g, fx, s, 0, 0, 0n, Me.Bit(Bool.not(b)), e, Bn.Pow(k), right))(few)(ld)

def goes.bank(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +r: U32, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +bs: Mm.Buffers, +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +hk: Gc.Le(k, 6n), +w1: Gc.Le(1n, w0), +few: M.Few(N.Prog.two(g), bs), +ld: B.Code.there(g, fx, bs), right: Tu.Twice(3n+kk, N.Turn{g, fx, s, 0, 0, 0n}), calls: Call.law(), h: Opn.Two(r)) -> Goes(g, fx, s, r, e, Bn.Pow(k), n, size, kk, w0, k0, d, o, xs, bs):
  match h:
    case Inl{+q}:
      %Equal.sym(U32, r, 0, q) : Goes(g, fx, s, _, e, Bn.Pow(k), n, size, kk, w0, k0, d, o, xs, bs)
      goes.bit(g, fx, s, True{}, e, k, n, size, kk, w0, k0, d, o, xs, bs, ew, hk, w1, law.at(g, fx, s, True{}, e, k, n, size, kk, w0, k0, d, o, xs, bs, few, ld, right, calls))
    case Inr{+q}:
      %Equal.sym(U32, r, 1, q) : Goes(g, fx, s, _, e, Bn.Pow(k), n, size, kk, w0, k0, d, o, xs, bs)
      goes.bit(g, fx, s, False{}, e, k, n, size, kk, w0, k0, d, o, xs, bs, ew, hk, w1, law.at(g, fx, s, False{}, e, k, n, size, kk, w0, k0, d, o, xs, bs, few, ld, right, calls))

def goes.width(+g: N.Prog, +fx: Ss2.Fix, +s: Fl2.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +bs: Mm.Buffers, +ew: {w == Wt.Wide(n) : Nat}, +w1: Gc.Le(1n, w0), +few: M.Few(N.Prog.two(g), bs), +ld: B.Code.there(g, fx, bs), right: Tu.Twice(3n+kk, N.Turn{g, fx, s, 0, 0, 0n}), calls: Call.law(), +h: Opn.Two(r), pw: Wi.Power(w)) -> Goes(g, fx, s, r, e, w, n, size, kk, w0, k0, d, o, xs, bs):
  match pw:
    case Tuple{+k, Tuple{+hk, +q}}:
      %Equal.sym(Nat, w, Bn.Pow(k), q) : Goes(g, fx, s, r, e, _, n, size, kk, w0, k0, d, o, xs, bs)
      goes.bank(g, fx, s, r, e, k, n, size, kk, w0, k0, d, o, xs, bs, Equal.trans(Nat, Wt.Wide(n), w, Bn.Pow(k), Equal.sym(Nat, w, Wt.Wide(n), ew), q), hk, w1, few, ld, right, calls, h)

def first.at(t: N.Turn, dd: M.Disp, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Md3.Bytes(), +bs: Mm.Buffers, calls: Call.law(), right: Tu.Twice(3n+M.Disp.k(dd), t), +w1: Gc.Le(1n, w0), fw: Mp.Fits(t, dd, Mm.Buffers.settle(bs)), few: M.Few(M.Turn.two(t), Mm.Buffers.settle(bs)), ld: B.Code.of(t, Mm.Buffers.settle(bs)), h: B.Boots(True{}, k0, d, o, M.Turn.last(t, w0), xs, bs)) -> Tu.First.after(t, dd, w0, k0, d, o, xs, Mm.Buffers.settle(bs)):
  match t dd calls right fw few ld h:
    case N.Turn{+g, +fx, +s, +r, +e, +w} M.Disp{+n, +size, +kk} calls right +fw +few +ld Tuple{root, Tuple{+oth, Tuple{+fo, Tuple{+rr, +bk}}}}:
      +us = Mm.Buffers.settle(bs)
      +ew = K.p2.fst({w == Wt.Wide(n) : Nat}, Li.Le(w, n), Iw.wide.is(N.Prog.two(g), w, n, size, kk, us, fw))
      goes.width(g, fx, s, r, e, w, n, size, kk, w0, k0, d, o, xs, us, ew, w1, few, ld, twice.as(3n+kk, g, fx, s, r, e, w, 0, 0, 0n, right), calls, Opn.two.of(r, rr), Iw.power(n, w, ew))(root)((oth, (fo, (rr, bk))))(fw)

# LEMMA. The law for the first lane, when the call is proven
def first(calls: Call.law()) -> Tu.First.law():
  +t => +dd => +w0 => +k0 => +d => +o => +xs => +bs => right => +w1 => fw => few => ld => h => first.at(t, dd, w0, k0, d, o, xs, bs, calls, right, w1, fw, few, ld, h)
