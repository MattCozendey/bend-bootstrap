import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/echo_text.bend as E
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lane_opens.bend as Op
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/width_text.bend as W
import ../../Machine/proofs/writes.bend as Wr
import ./lanes_first_writes.bend as Fw
import ./lanes_boots_given.bend as Bg
import ./lanes_boots_run.bend as Br
import ./lanes_boots_words.bend as Bw
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_lane.bend as Lo2
import ./lanes_idle_law.bend as Il
import ./lanes_idle_ready.bend as Rd
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_known.bend as Kn
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_other_facts.bend as Of
import ./lanes_owner_begins.bend as Be
import ./lanes_state.bend as S

# The first lane starts
# =====================
#
# ./lanes_lane_first.bend with its premises shown: from Fits of ./lanes_main.bend, the words of control that the state names, and what the lane has to say again (./lanes_owner_begins.bend).

def Xs() -> Data:
  List<&2, U32>

# what the words of the slice of the first lane are
def Ws(+two: Nat, +bs: Mm.Buffers) -> Kn.Words:
  Of.Of(bs, two, 0n)

# What it knows at the echo
# -------------------------

def knows(+n: Nat, +size: U32, +two: Nat, +x: U32, +tn: U32, +w: Kn.Words, +b: Bool, +hb: {Fs.Bank(w) == Me.Bit(b) : U32}) -> Be.Knows(Fs.Started(n, size, two, x, tn, w), two, b):
  +vs = Fs.Started(n, size, two, x, tn, w)
  +fs = Fs.Is(0n, two, tn, w, Fs.Bank(w))
  +si = {Fs.first(V.Un(fs, Y.Areas(two)), Fs.More(two, w, W.Wide(n)), vs, Fs.all(n, size, two, x, tn, w)) : L.Has.all(V.Un(fs, Y.Areas(two)), vs)}
  (K.p2.fst(L.Room(vs), K.P2(Le.Enough(vs), {List.length(&2, U32, vs) == List.length(&2, U32, W.Vars(n, size)) : Nat}), Fs.few(n, size, two, x, tn, w)),
    (Kn.var(vs, two, fs, G.Rel(), Ar.Wrd{1n, 0}, si, {==}), (Kn.var(vs, two, fs, G.Base(), Ar.Num{0}, si, {==}), (%hb : Bt.Vars.has(vs, G.Bank(), _); Kn.var(vs, two, fs, G.Bank(), Ar.Num{Fs.Bank(w)}, si, {==})))))

# The clock leaves what the echo reads
# ------------------------------------

def word(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32, +x: U32, +f: Bw.Fits(Sl.Slice.size(two)), +hq: {U32.is_lt(q, 128) == True{} : Bool}, +n: {Nat.is_eq(U32.to_nat(q), 23n) == False{} : Bool}, +p: Ck.Put(bs, cs, two, 0n), h: V.Holds(1n, q, x, Y.Areas(two), 0, bs)) -> V.Holds(1n, q, x, Y.Areas(two), 0, cs):
  Bg.after.one(two, bs, cs, f, p, 1n, q, x, {==}, hq, Bg.clear(two, q, n), h)

def asks(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +f: Bw.Fits(Sl.Slice.size(two)), +p: Ck.Put(bs, cs, two, 0n), h: Be.Asks(two, bs)) -> Be.Asks(two, cs):
  match h:
    case Inl{Tuple{+y, Tuple{+a0, Tuple{+a1, _}}}}:
      Inl{(y, (word(two, bs, cs, 104, 0, f, {==}, {==}, p, a0), (word(two, bs, cs, 105, y, f, {==}, {==}, p, a1), Unit{})))}
    case Inr{Tuple{+id, Tuple{+c, Tuple{+x, Tuple{+u0, Tuple{+u1, Tuple{+f3, Tuple{+a0, Tuple{+a1, Tuple{Tuple{+a2, +g2}, Tuple{Tuple{+a3, +g3}, _}}}}}}}}}}}:
      +rs = Be.Rs(two, id)
      Inr{(id, (c, (x, (u0, (u1, (f3, (word(two, bs, cs, 104, Ar.Real(E.Owes(Some{c}), rs), f, {==}, {==}, p, a0), (word(two, bs, cs, 105, x, f, {==}, {==}, p, a1),
        ((Be.still(bs, cs, 1, Ar.Addr(rs, 0, 2n, 2), u0, Be.clock.kept(two, bs, cs, 1, Ar.Addr(rs, 0, 2n, 2), {==}, p), a2), g2), ((Be.still(bs, cs, 1, Ar.Addr(rs, 0, 2n, 3), u1, Be.clock.kept(two, bs, cs, 1, Ar.Addr(rs, 0, 2n, 3), {==}, p), a3), g3), Unit{}))))))))))}

# What the lane reads
# -------------------

def reads.first(+two: Nat, +tn: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +f: Bw.Fits(Sl.Slice.size(two)), +p: Ck.Put(bs, cs, two, 0n), h: Fs.Reads(two, tn, Ws(two, bs), bs)) -> Fs.Reads(two, tn, Ws(two, bs), cs):
  match h:
    case Tuple{+h2, Tuple{+h4, +al}}:
      (Be.still(bs, cs, 0, 2, tn, Br.kept(bs, cs, two, 2n, f, {==}, {==}, p), h2), (Lo2.code.kept(bs, cs, two, 0n, p, h4), Bg.after.all(Kn.Cells(Ws(two, bs)), two, bs, cs, f, p, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, (Bg.clear(two, 20, {==}), (Bg.clear(two, 21, {==}), (Bg.clear(two, 22, {==}), (Bg.clear(two, G.At.ready(), {==}),
        (Bg.clear(two, 44, {==}), (Bg.clear(two, 45, {==}), (Bg.clear(two, G.At.parity(), {==}), (Bg.clear(two, G.At.ground(), {==}), (Bg.clear(two, G.At.mode(), {==}), (Bg.clear(two, G.At.park(), {==}), (Bg.clear(two, G.At.class(), {==}), Unit{})))))))))))))))), al)))

def second(+x: U32, +two: Nat, +ds: Mm.Buffers, h: V.All([V.Cell{0n, 2, Ar.Num{x}}], Ln.Areas(Ln.Halves(two)), 0, ds)) -> {Me.Read(ds, 0, 2) == Some{x} : Maybe<&2, U32>}:
  match h:
    case Tuple{Tuple{+e, _}, _}:
      e

def reads.last(+two: Nat, +tn: U32, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), +m: Be.Began(two, b, vs, bs, cs, ds), h: Fs.Reads(two, tn, Ws(two, bs), bs)) -> Fs.Reads(two, tn, Ws(two, bs), ds):
  match h:
    case Tuple{+h2, Tuple{+h4, +al}}:
      (second(tn, two, ds, Be.cells([V.Cell{0n, 2, Ar.Num{tn}}], two, b, vs, bs, cs, ds, fi, {==}, m, ((h2, {==}), Unit{}))), (Be.still(bs, ds, 3, 4, Gr.U(two), Be.kept(two, b, vs, bs, cs, ds, 3, 4, fi, ({==}, ({==}, ({==}, Unit{}))), {==}, m), h4),
        Be.cells(Kn.Cells(Ws(two, bs)), two, b, vs, bs, cs, ds, fi, {==}, m, al)))

def short(+u: Nat, +w: Nat, +h: Gc.Le(u, 64n)) -> Li.Le(Nat.add(Nat.min(u, w), 0n), 64n):
  %Equal.sym(Nat, Nat.add(Nat.min(u, w), 0n), Nat.min(u, w), K.add.comm(Nat.min(u, w), 0n)) : Li.Le(_, 64n)
  K.le.trans(Nat.min(u, w), u, 64n, Mx.min.l(u, w), h)

# The boards, when there are many lanes
def Looks(+w: Kn.Words, +n: Nat, +two: Nat, +b: Bool, +e: U32, +u: Nat, +xs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.Alt({Fs.Sees(w) == False{} : Bool}, Gc.And(Bt.Slot.is(bs, two, 0n, Nat.add(82n, As.One(b)), Gr.U(u)), Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), {List.length(&2, U32, xs) == Nat.min(u, W.Wide(n)) : Nat})))

def looks(c: Bool, +w: Kn.Words, +n: Nat, +two: Nat, +b: Bool, +e: U32, +u: Nat, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), +f: Fw.Fit(two), +u64: Gc.Le(u, 64n), +m: Be.Began(two, b, vs, bs, cs, ds), h: Looks(w, n, two, c, e, u, xs, bs)) -> Looks(w, n, two, c, e, u, xs, ds):
  match c h:
    case _ Inl{+no}:
      Inl{no}
    case True{} Inr{Tuple{+hw, Tuple{+hs, +ln}}}:
      +le = {(%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(u, W.Wide(n)), ln) : Li.Le(Nat.add(_, 0n), 64n); short(u, W.Wide(n), u64)) : Li.Le(Nat.add(List.length(&2, U32, xs), 0n), 64n)}
      Inr{(Be.slot(0n, two, b, vs, bs, cs, ds, 83n, Gr.U(u), fi, f, {==}, {==}, {==}, {==}, m, hw), (Be.shown(xs, 0n, two, b, vs, bs, cs, ds, True{}, e, fi, f, le, {==}, {==}, {==}, m, hs), ln))}
    case False{} Inr{Tuple{+hw, Tuple{+hs, +ln}}}:
      +le = {(%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(u, W.Wide(n)), ln) : Li.Le(Nat.add(_, 0n), 64n); short(u, W.Wide(n), u64)) : Li.Le(Nat.add(List.length(&2, U32, xs), 0n), 64n)}
      Inr{(Be.slot(0n, two, b, vs, bs, cs, ds, 82n, Gr.U(u), fi, f, {==}, {==}, {==}, {==}, m, hw), (Be.shown(xs, 0n, two, b, vs, bs, cs, ds, False{}, e, fi, f, le, {==}, {==}, {==}, m, hs), ln))}

# The run
# -------

# x: the clock. cs: the buffers with the new one. ds: after the echo
def Goes(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +n: Nat, +size: U32, +two: Nat, +b: Bool, +xs: Xs(), +bs: Mm.Buffers) -> Data:
  +w = Ws(two, bs)
  Hp.Ex(U32, x => Hp.Ex(U32, tn => Hp.Ex(Mm.Buffers, cs => Hp.Ex(Mm.Buffers, ds => Gc.And(Be.Began(two, b, Fs.Started(n, size, two, x, tn, w), bs, cs, ds), Gc.And(Fs.Reads(two, tn, w, ds),
    Fs.Ends(Fs.Here(g, q, sp, r, e, W.Wide(n), M.Disp{n, size, k}, w0, most, a, j, bs), n, size, two, x, tn, w, bs, ds, xs)))))))

def goes.at(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +n: Nat, +size: U32, +two: Nat, +b: Bool, +u: Nat, +xs: Xs(), +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, k}, two, W.Wide(n), bs), +eb: {Me.Bit(b) == N.Other(r) : U32}, +bk: Bt.Slot.is(bs, two, 0n, 48n, Me.Bit(b)), +ep: Bt.Slot.is(bs, two, 0n, 47n, e), +u64: Gc.Le(u, 64n), +lo: Looks(Ws(two, bs), n, two, b, e, u, xs, bs),
    +ft: Rd.Fit(bs, two, size), +sm: Sw.Small(two), +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), +hb: {Fs.Bank(Ws(two, bs)) == Me.Bit(b) : U32}, +n1: Gc.Le(1n, n), +w1: Gc.Le(1n, W.Wide(n)), +f: Fw.Fit(two),
      +tn: U32, +x: U32, +cs: Mm.Buffers, +hx: Bt.Slot.is(bs, two, 0n, 23n, x), +go: {Bt.Hold.go(bs, two, 0n, 23n, Op.Clock(W.Wide(n), 0n, x)) == Some{cs} : Maybe<&2, Mm.Buffers>}, +rb: Fs.Reads(two, tn, Ws(two, bs), bs), +ac: Be.Asks(two, cs), ec: Hp.Ex(Mm.Buffers, ds => Be.Run(Fs.Started(n, size, two, x, tn, Ws(two, bs)), cs, ds))) -> Goes(g, q, sp, r, e, k, w0, most, a, j, n, size, two, b, xs, bs):
  match ec:
    case Tuple{+ds, +run}:
      +w = Ws(two, bs)
      +vs = Fs.Started(n, size, two, x, tn, w)
      +pt = {(Op.Clock(W.Wide(n), 0n, x), go) : Ck.Put(bs, cs, two, 0n)}
      +m = {(pt, (run, (knows(n, size, two, x, tn, w, b, hb), ac))) : Be.Began(two, b, vs, bs, cs, ds)}
      +rd = reads.last(two, tn, b, vs, bs, cs, ds, fi, m, rb)
      (x, (tn, (cs, (ds, (m, (rd, Fs.starts()(g)(q)(sp)(r)(e)(k)(w0)(most)(a)(j)(n)(size)(two)(x)(tn)(w)(b)(u)(xs)(bs)(cs)(ds)(fi)(n1)(K.le.lt(0n, W.Wide(n), w1))(Il.wide.in(n, W.Wide(n), {==}))(u64)(hb)(Equal.trans(U32, Fs.Bank(w), Me.Bit(b), N.Other(r), hb, eb))(hx)(go)(
        reads.first(two, tn, bs, cs, Ln.fits(two, sm), pt, rb))(run)(rd)(Be.slot(0n, two, b, vs, bs, cs, ds, 47n, e, fi, f, {==}, {==}, {==}, {==}, m, ep))(looks(b, w, n, two, b, e, u, xs, vs, bs, cs, ds, fi, f, u64, m, lo))(Lo2.host(n, size, two, bs, Il.host(two, W.Wide(n), n, size, k, bs, fw)))))))))

def goes.clocked(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +n: Nat, +size: U32, +two: Nat, +b: Bool, +u: Nat, +xs: Xs(), +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, k}, two, W.Wide(n), bs), +eb: {Me.Bit(b) == N.Other(r) : U32}, +bk: Bt.Slot.is(bs, two, 0n, 48n, Me.Bit(b)), +ep: Bt.Slot.is(bs, two, 0n, 47n, e), +u64: Gc.Le(u, 64n), +lo: Looks(Ws(two, bs), n, two, b, e, u, xs, bs),
    +ft: Rd.Fit(bs, two, size), +sm: Sw.Small(two), +fi: Ar.Areas.fine(Ln.Areas(Ln.Halves(two))), +hb: {Fs.Bank(Ws(two, bs)) == Me.Bit(b) : U32}, +n1: Gc.Le(1n, n), +w1: Gc.Le(1n, W.Wide(n)), +f: Fw.Fit(two), +ak: Be.Asks(two, bs), +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>},
      t: Sigma<&2, &2, U32, t => {Me.Read(bs, 0, 2) == Some{t} : Maybe<&2, U32>}>, c: Be.Clocked(n, two, bs)) -> Goes(g, q, sp, r, e, k, w0, most, a, j, n, size, two, b, xs, bs):
  match t c:
    case Tuple{+tn, +ht} Tuple{+x, Tuple{+cs, Tuple{+hx, +go}}}:
      +w = Ws(two, bs)
      +pt = {(Op.Clock(W.Wide(n), 0n, x), go) : Ck.Put(bs, cs, two, 0n)}
      +ac = asks(two, bs, cs, Ln.fits(two, sm), pt, ak)
      goes.at(g, q, sp, r, e, k, w0, most, a, j, n, size, two, b, u, xs, bs, fw, eb, bk, ep, u64, lo, ft, sm, fi, hb, n1, w1, f, tn, x, cs, hx, go, (ht, (c4, Of.cells(bs, two, 0n, size, Rd.fit.fine(bs, two, size, ft), {==}))), ac,
        Be.echoed(Fs.Started(n, size, two, x, tn, w), two, b, cs, knows(n, size, two, x, tn, w, b, hb), fi, ac))

def one(+two: Nat, +w: Nat, +n: Nat, +size: U32, +k: Nat, +bs: Mm.Buffers, h: M.Fits(M.Disp{n, size, k}, two, w, bs)) -> Gc.And(Gc.Le(1n, n), Gc.Le(1n, w)):
  match h:
    case Tuple{_, Tuple{Tuple{+w1, Tuple{+wn, _}}, _}}:
      (K.le.trans(1n, w, n, w1, wn), w1)

def slices(+bs: Mm.Buffers, +two: Nat, +z: U32, h: Rd.Fit(bs, two, z)) -> Fw.Fit(two):
  match h:
    case Tuple{Tuple{_, Tuple{_, +f}}, _}:
      Nu.fits.more(Nm.n30(), 2n, Nat.mul(64n, Sl.Slice.size(two)), f)

# LEMMA. b: the bank that it reads. u: how many lanes the last dispatch had. xs: their boards
def goes(+g: N.Prog, +q: Ss.Fix, +sp: Fl.Step, +r: U32, +e: U32, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +n: Nat, +size: U32, +two: Nat, +b: Bool, +u: Nat, +xs: Xs(), +bs: Mm.Buffers, +fw: M.Fits(M.Disp{n, size, k}, two, W.Wide(n), bs), +eb: {Me.Bit(b) == N.Other(r) : U32}, +bk: Bt.Slot.is(bs, two, 0n, 48n, Me.Bit(b)), +ep: Bt.Slot.is(bs, two, 0n, 47n, e), +u64: Gc.Le(u, 64n), +lo: Looks(Ws(two, bs), n, two, b, e, u, xs, bs), +ak: Be.Asks(two, bs)) ->
    Goes(g, q, sp, r, e, k, w0, most, a, j, n, size, two, b, xs, bs):
  +ft = Be.fit(two, W.Wide(n), n, size, k, bs, fw)
  +sm = Rd.fit.small(bs, two, size, ft)
  +o = one(two, W.Wide(n), n, size, k, bs, fw)
  goes.clocked(g, q, sp, r, e, k, w0, most, a, j, n, size, two, b, u, xs, bs, fw, eb, bk, ep, u64, lo, ft, sm, Ln.fine(two, sm), Rd.slot(bs, two, 0n, 48n, Me.Bit(b), bk), K.p2.fst(Gc.Le(1n, n), Gc.Le(1n, W.Wide(n)), o), K.p2.snd(Gc.Le(1n, n), Gc.Le(1n, W.Wide(n)), o), slices(bs, two, size, ft), ak,
    Lo2.host.two(n, size, two, bs, Il.host(two, W.Wide(n), n, size, k, bs, fw)), Il.turns(two, W.Wide(n), n, size, k, bs, fw), Be.clocked(n, two, bs, size, ft))
