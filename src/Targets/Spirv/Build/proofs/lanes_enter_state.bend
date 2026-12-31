# A lane takes an offer: from the clauses of the state
# ====================================================
#
# The premises on the memory of `fresh` of ./lanes_enter_whole.bend from what the state says of the cells: S.Cells.fine, N.Cells.real, N.Spaces.order, Se.Cells.told and S.Record.at. The lane has a whole memory of its own (./lanes_gather.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_enter.bend as E
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/turn.bend as Tu
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_topped.bend as Td2
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_control.bend as Ec1
import ./lanes_enter_places.bend as Pl
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as T
import ./lanes_clean.bend as Cl
import ./lanes_pieces.bend as P
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_enter_top.bend as Et
import ./lanes_enter_law.bend as Lx
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_over_text.bend as Ov
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/enter_ends.bend as Ee
import ./lanes_areas.bend as Ar
import ./lanes_enter_drops.bend as Dr
import ./lanes_left_law.bend as Ll
import ./lanes_decide_enter.bend as De
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_kept.bend as Ek
import ./lanes_enter_outcome.bend as Oc
import ./lanes_enter_quiet.bend as Qu
import ./lanes_enter_ready.bend as Rd
import ./lanes_enter_starts.bend as Es
import ./lanes_enter_twice.bend as Tw
import ./lanes_links.bend as Ln
import ./lanes_takes_on.bend as To
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_step.bend as Es2
import ./lanes_first.bend as Fi
import ./lanes_gather.bend as Ga
import ./lanes_sees.bend as Se
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slice.bend as Sc

# The record
# ----------

def Told(+shown: H.Spots(), +notes: H.Spots()) -> H.Spots():
  Con{Se.Bottom(), Ap.app(shown, notes)}

def has.right(ps: H.Spots(), +qs: H.Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(qs, a, n)) -> Gc.Spots.has(Ap.app(ps, qs), a, n):
  match ps:
    case Nil{}:
      h
    case Con{Gc.Spot{_, _}, rest}:
      Inr{has.right(rest, qs, a, n, h)}

# half i of the words of the record is there
def half.of(+v: Mm.Buffers, +j: U32, h: W.In(v, 1, j)) -> Hp.Ex(U32, x => {Me.Read(v, 1, j) == Some{x} : Maybe<&2, U32>}):
  (Pw.Val(Me.Read(v, 1, j)), Pw.read.some(v, 1, j, h))

def dropped(+v: Mm.Buffers, +id: Nat, b: Bool, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +hi: Gc.Le(Nat.add(6n, id), Dp.Total(q))) -> Hp.Ex(U32, x => S.Note.is(v, id, U32.add(9, Me.Bit(b)), x)):
  match b:
    case False{}:
      %Equal.sym(U32, U32.add(Ls.At(id), 9), U32.add(Ls.At(4n+id), 1), Qu.nine(id)) : Hp.Ex(U32, x => {Me.Read(v, 1, _) == Some{x} : Maybe<&2, U32>})
      half.of(v, U32.add(Ls.At(4n+id), 1), K.p2.snd(W.In(v, 1, Ls.At(4n+id)), W.In(v, 1, U32.add(Ls.At(4n+id), 1)), Rf.buf.in.slot(v, 1, q, 4n+id, pg, fq, K.le.trans(5n+id, 6n+id, Dp.Total(q), K.le.right(1n, 5n+id), hi))))
    case True{}:
      %Equal.sym(U32, U32.add(Ls.At(id), 10), Ls.At(5n+id), Qu.ten(id)) : Hp.Ex(U32, x => {Me.Read(v, 1, _) == Some{x} : Maybe<&2, U32>})
      half.of(v, Ls.At(5n+id), K.p2.fst(W.In(v, 1, Ls.At(5n+id)), W.In(v, 1, U32.add(Ls.At(5n+id), 1)), Rf.buf.in.slot(v, 1, q, 5n+id, pg, fq, hi)))

# what the lane reads of the record: the pointer to the frame, and whether it was dropped
def Reads(+n: Lr.Nums, +v: Mm.Buffers, +id: Nat, +o: S.Offer, +b: Bool, +w: Nt.Wd, +at: U32) -> Data:
  Hp.Ex(U32, l => Hp.Ex(U32, h => Hp.Ex(U32, x => Ew.Record(n, v, id, o, b, l, h, w, at, x))))

def record.of(+n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +id: Nat, +o: S.Offer, +b: Bool, +w: Nt.Wd, +at: U32, +nm: {n == Lw.Marked(n, ms) : Lr.Nums}, +f: {Nu.fits(Nm.n32(), Nat.mul(8n, id)) == True{} : Bool}, +pl: Lr.Place.at(n, E.Offer.fn(o), at), h: Lw.Has(n, ms, w, v, 1, id), d: Hp.Ex(U32, x => S.Note.is(v, id, U32.add(9, Me.Bit(b)), x))) -> Reads(n, v, id, o, b, w, at):
  (+l, (+r, (+wi, (+x0, +x1)))) = h
  (+x, +dx) = d
  (l, (r, (x, (f, ((%Equal.sym(U32, U32.add(Ls.At(id), 0), Ls.At(id), Gr.zero(Ls.At(id))) : {Me.Read(v, 1, _) == Some{l} : Maybe<&2, U32>}; x0), (x1, ((%Equal.sym(Lr.Nums, n, Lw.Marked(n, ms), nm) : Lr.Is(_, w, l, r); wi), (pl, dx))))))))

# LEMMA. m: the memory of the state
def record(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +v: Mm.Buffers, +id: Nat, +o: S.Offer, +b: Bool, +at: U32, +q: Nat, +nm: {n == Lw.Marked(n, ms) : Lr.Nums}, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +pl: Lr.Place.at(n, E.Offer.fn(o), at), +td: Se.Spots.told(Told(shown, notes), n, ms, m, v), +hn: Gc.Spots.has(notes, id, 6n), +hi: Gc.Le(Nat.add(6n, id), Dp.Total(q))) -> Reads(n, v, id, o, b, Nt.Mem.get(m, id), at):
  +ps = Told(shown, notes)
  +hh = {Ga.here(ps, id, 6n, id, Inr{has.right(shown, notes, id, 6n, hn)}, K.le.refl(id), K.le.right(5n, 1n+id)) : {Ga.Here(ps, id) == True{} : Bool}}
  +bl = {Wa.blank(n, ms, v, q, id, fq, pg, K.le.trans(1n+id, 6n+id, Dp.Total(q), K.le.right(5n, 1n+id), hi)) : Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, id)}
  record.of(n, ms, v, id, o, b, Nt.Mem.get(m, id), at, nm, Dp.fits8(id, q, fq, K.le.trans(id, 6n+id, Dp.Total(q), K.le.right(6n, id), hi)), pl, (%hh : Lw.Has(n, ms, Ga.Told(_, Nt.Mem.get(m, id)), v, 1, id); Ga.told(ps, n, ms, m, v, id, td, bl)), dropped(v, id, b, q, fq, pg, hi))

# The room in the piece
# ---------------------

def Beside(+id: Nat, +a: Nat, +n: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(6n, id), a), Gc.Le(Nat.add(n, a), id))

# a: where the piece starts, and n its words
def placed.of(+two: Nat, +id: Nat, +s: S.Space, +a: Nat, +n: Nat, +q: Nat, +sm: Sw.Small(two), +fq: Wa.Fits16(q), +hid: Gc.And(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), Dp.Total(q))), +ha: Gc.Le(4n, a), +hn: Gc.Le(Nat.add(n, a), Dp.Total(q)), +wd: Gc.Le(2048n, n), +bd: Beside(id, a, n),
  +es: {Ep.Space.start(s) == 1024n+a : Nat}, +ew: {Ar.Watch(s) == 64n+a : Nat}, +e0: {S.Space.watch(s, 0n) == 65n+a : Nat}) -> Ew.Placed(two, id, s):
  +t = Dp.Total(q)
  +hi6 = K.p2.snd(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), t), hid)
  ((%Equal.sym(Nat, Ep.Space.start(s), 1024n+a, es) : {U32.is_ne(Cd.Low8(_), 0) == True{} : Bool}; Dp.address(1024n+a, q, fq, {==}, Dp.inner(a, n, 0n, 1024n, t, hn, K.le.trans(1024n, 2048n, n, {==}, wd)))),
    (Dp.record.areas(two, id, q, fq, sm, hid), ((%Equal.sym(Nat, Ar.Watch(s), 64n+a, ew) : A.Areas.fine(Tw.Rs(two, _)); Dp.watch.areas(two, 64n+a, q, fq, sm, K.le.trans(4n, a, 64n+a, ha, K.le.right(64n, a)), Dp.inner(a, n, 64n, 960n, t, hn, K.le.trans(1024n, 2048n, n, {==}, wd)))),
      ((Wa.fits31(4n+id, q, fq, K.le.trans(4n+id, 6n+id, t, K.le.right(2n, 4n+id), hi6)), Wa.fits31(5n+id, q, fq, K.le.trans(5n+id, 6n+id, t, K.le.right(1n, 5n+id), hi6))),
        (%Equal.sym(Nat, S.Space.watch(s, 0n), 65n+a, e0) : Gc.And(Wa.Fit31(_), Ek.Beside(id, _)); (Wa.fits31(65n+a, q, fq, Dp.inner(a, n, 0n, 65n, t, hn, K.le.trans(65n, 2048n, n, {==}, wd))), Dp.beside(id, a, n, 65n, K.le.trans(66n, 2048n, n, {==}, wd), bd)))))))

def Xs() -> Data:
  List<&2, U32>

# The piece was a note
# --------------------

def later(+x: Gc.Spot, +rest: H.Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(rest, a, n)) -> Gc.Spots.has(Con{x, rest}, a, n):
  match x:
    case Gc.Spot{_, _}:
      Inr{h}

def first.has(+x: Gc.Spot, +rest: H.Spots(), +a: Nat, +n: Nat, e: {x == Gc.Spot{a, n} : Gc.Spot}) -> Gc.Spots.has(Con{x, rest}, a, n):
  %Equal.sym(Gc.Spot, x, Gc.Spot{a, n}, e) : Gc.Spots.has(Con{_, rest}, a, n)
  Inl{({==}, {==})}

def have.has(ns: H.Spots(), +a: Nat, +n: Nat, h: N.Notes.have(ns, Gc.Spot{a, n})) -> Gc.Spots.has(ns, a, n):
  match ns h:
    case Nil{} e:
      e
    case Con{+x, +rest} Inl{e}:
      first.has(x, rest, a, n, e)
    case Con{+x, +rest} Inr{r}:
      later(x, rest, a, n, have.has(rest, a, n, r))

def words.many(+c: U32, h: Mn.Class(c)) -> K.P2(Gc.Le(2048n, En.Words(c)), {Nat.is_eq(6n, En.Words(c)) == False{} : Bool}):
  +w = {K.le.trans(2048n, U32.to_nat(33793), En.Words(c), {==}, Eb0.wide(c, h)) : Gc.Le(2048n, En.Words(c))}
  (w, K.lt.ne(6n, En.Words(c), K.le.lt(6n, En.Words(c), K.le.trans(7n, 2048n, En.Words(c), {==}, w))))

# all pieces end in the memory of the machine
def pages.of(+i: Nat, +p: U32, +k: U32, +c: U32, +ik: Gc.Le(1n+i, U32.to_nat(k)), +pm: Gc.Le(Nat.add(8n, Nat.add(Nat.mul(U32.to_nat(k), N.Piece.pages(c)), U32.to_nat(p))), N.Pages.most())) -> Gc.Le(Nat.add(8n, Nat.add(N.Piece.pages(c), En.Page(i, p, c))), N.Pages.most()):
  +x = N.Piece.pages(c)
  +z = Nat.mul(i, x)
  +y = Nat.mul(U32.to_nat(k), x)
  +l = {Fi.le.times(1n+i, U32.to_nat(k), x, ik) : Gc.Le(Nat.add(x, z), y)}
  K.le.trans(Nat.add(8n, Nat.add(x, Nat.add(U32.to_nat(p), z))), Nat.add(8n, Nat.add(y, U32.to_nat(p))), N.Pages.most(), Li.le([x, z, y, U32.to_nat(p)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{3n}, Li.E.v{1n}}}}, Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (l, Unit{}), {==}), pm)

# WHAT THE STATE SAYS of the cells, for the lane with the view v, in a memory of q pages
def Cells(+n: Lr.Nums, +ms: Lw.Marks(), +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +q: Nat) -> Data:
  Gc.And(Gc.And(Dp.Small(q), Wa.Pages(bs, q)), Gc.And(Gc.And({n == Lw.Marked(n, ms) : Lr.Nums}, Dp.Stands(Tune.layout(), m, shown, notes, ss, q)), Se.Cells.told(n, ms, bs, S.Cells{m, shown, notes, ss})))

# and of the offer: its record, and where its function is
def Offer(+n: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32) -> Data:
  Gc.And(S.Record.at(S.Cells{m, shown, notes, ss}, id, S.Offer.frame(o), fs), Lr.Place.at(n, E.Offer.fn(o), at))

# the numbers of the pieces. i: the lane is 1 + i
def Pieces(+i: Nat, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(En.Small(p, k, c), Gc.And(Gc.Le(1n+i, U32.to_nat(k)), Gc.And(Gc.Le(1n+i, 63n), Gc.Le(Nat.add(8n, Nat.add(Nat.mul(U32.to_nat(k), N.Piece.pages(c)), U32.to_nat(p))), N.Pages.most()))))

# the control of the lane. mk: the word of the piece; next: what the code reads as the next word
def Lane(+two: Nat, +top: Nat, +v: Mm.Buffers, +e: U32) -> Data:
  Gc.And(Ej.Top(two, top), Gc.And(Eb0.Sized(v, two), S.Link.is(v, two, G.At.epoch(), e)))

def not.first(+i: Nat, +h: Gc.Le(1n+i, 63n)) -> {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(Gr.U(1n+i), 0), False{}, Dp.not.zero.if(U32.is_eq(Gr.U(1n+i), 0), 1n+i, Nu.fits.le(Nm.n32(), 1n+i, 63n, h, {==}), K.le.of_zero(i), {==})) : {Bool.not(_) == True{} : Bool}
  {==}

def pages.move(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +q: Nat, +e: Wa.Pages(bs, q), vw: S.View.of(bs, l, two, v)) -> K.P2(Wa.Pages(v, q), Sc.Buffer.same(bs, v, 1)):
  (_, (_, (+a, _))) = vw
  +s = {Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), a) : Sc.Buffer.same(bs, v, 1)}
  (Se.size.moved(bs, v, U32.mul(U32.from_nat(q), 16384), s, e), s)

def Fresh(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +at: U32, +b: Bool, +q: Nat) -> Type:
  Sigma<H.Spots(), xs => Sigma<H.Spots(), ys => Sigma<U32, xw => Gc.And({notes == Ap.app(xs, Con{N.Piece.spot(i, p, c), ys}) : H.Spots()}, S.Note.is(v, id, U32.add(9, Me.Bit(b)), xw)) &
    Ew.Fresh.ends(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, Ga.Whole(q, m, Told(shown, notes)), shown, xs, ys, ss, Nt.Wd.raw{Nil{}}, e, Nt.Mem.get(m, id), at, b, xw)>>>

def fresh.of(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +at: U32, +b: Bool, +lt: U32, +md: U32, +mk: U32, +q: Nat,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pc: Pieces(i, p, k, c), +ln: Lane(two, top, v, e), +hd: S.Link.is(v, two, G.At.made(), mk), +lm: {U32.is_lt(mk, U32.inc(e)) == True{} : Bool}, +bl: Fc.Blank(n, v, Nt.Wd.raw{Nil{}}),
  +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +st: Dp.Stands(Tune.layout(), m, shown, notes, ss, q), +td: Se.Spots.told(Told(shown, notes), n, ms, m, v), +hn: Gc.Spots.has(notes, id, 6n), +ho: S.Holds(m, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id)), +hp: Gc.Spots.has(notes, En.Place(i, p, c), En.Words(c)),
  +sin: Ap.Within(shown, 2n, Dp.Total(q)), x: Em.Split(notes, N.Piece.spot(i, p, c)), r: Reads(n, v, id, o, b, Nt.Mem.get(m, id), at)) -> Fresh(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, e, at, b, q):
  (+sp, (+ik, (+i63, +pm))) = pc
  (+tp, (+sz, +hep)) = ln
  (+xs, (+ys, +en2)) = x
  (+l, (+h, (+xw, +rc))) = r
  +y = Tune.layout()
  +ps = Told(shown, notes)
  +mm = Ga.Whole(q, m, ps)
  +a = En.Place(i, p, c)
  +nw = En.Words(c)
  +t = Dp.Total(q)
  +wm = {words.many(c, En.small.class(p, k, c, sp)) : K.P2(Gc.Le(2048n, nw), {Nat.is_eq(6n, nw) == False{} : Bool})}
  +wd = K.p2.fst(Gc.Le(2048n, nw), {Nat.is_eq(6n, nw) == False{} : Bool}, wm)
  +kid = {Dp.note(y, m, shown, notes, ss, q, id, 6n, st, hn) : Gc.And(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), t))}
  +kp = {Dp.note(y, m, shown, notes, ss, q, a, nw, st, hp) : Gc.And(Gc.Le(4n, a), Gc.Le(Nat.add(nw, a), t))}
  +ha = K.p2.fst(Gc.Le(4n, a), Gc.Le(Nat.add(nw, a), t), kp)
  +hb = K.p2.snd(Gc.Le(4n, a), Gc.Le(Nat.add(nw, a), t), kp)
  +hid = K.p2.snd(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), t), kid)
  +s0 = K.p2.fst(Ar.Stands(y, m, shown, notes, ss), Gc.And(Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, t), Gc.Le(Ar.Top(ss), t)), st)
  +bd = {Ar.note.note(y, m, shown, notes, ss, s0, id, 6n, a, nw, K.p2.snd(Gc.Le(2048n, nw), {Nat.is_eq(6n, nw) == False{} : Bool}, wm), hn, hp) : Beside(id, a, nw)}
  +fi = {K.p2.fst(S.Cells.fine(y, S.Cells{m, shown, notes, ss}), Gc.And(N.Places.real(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)))), Gc.And(N.Spaces.order(ss, y), Ar.Fits(Ar.Top(ss)))), s0) : S.Cells.fine(y, S.Cells{m, shown, notes, ss})}
  +t4 = {K.le.trans(4n, 6n+id, t, {==}, hid) : Gc.Le(4n, t)}
  +sh = {Ga.holds(q, m, ps, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id), t4, Inl{({==}, {==})}, Es2.more(shown, Ap.app(shown, notes), Se.Bottom(), Es2.left.of(shown, shown, notes, Es2.all.self(shown))), sin, ho) : S.Holds(mm, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id))}
  +pl = {placed.of(two, id, Ej.Room(i, p, c, Nt.Wd.raw{Nil{}}), a, nw, q, sm, fq, kid, ha, hb, wd, bd, {==}, {==}, K.add.zero(65n+a)) : Ew.Placed(two, id, Ej.Room(i, p, c, Nt.Wd.raw{Nil{}}))}
  +top1 = {K.le.trans(Nat.add(960n, Ef.Head(a)), Nat.add(nw, a), t, Dp.inner(a, nw, 64n, 960n, Nat.add(nw, a), K.le.refl(Nat.add(nw, a)), K.le.trans(1024n, 2048n, nw, {==}, wd)), hb) : Gc.Le(Nat.add(960n, Ef.Head(a)), t)}
  (xs, (ys, (xw, ((en2, Ew.word.of(n, v, id, o, b, l, h, Nt.Mem.get(m, id), at, xw, rc)), Ew.fresh(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, mm, shown, xs, ys, ss, Nt.Wd.raw{Nil{}}, e, l, h, Nt.Mem.get(m, id), at, b, xw, lt, md, mk, q, sm, vw, not.first(i, i63), en, pl, rc, Nu.fits.le(Nm.n32(), i, 63n, K.le.trans(i, 1n+i, 63n, K.le.right(1n, i), i63), {==}), sp,
    Ek.dropped(id, a, b, Ef.low.fits(Nat.add(960n, Ef.Head(a)), q, fq, top1), Wa.fits31(Ef.Head(a), q, fq, K.le.trans(Ef.Head(a), Nat.add(960n, Ef.Head(a)), t, K.le.right(960n, Ef.Head(a)), top1)), Wa.fits31(Td2.Late(Ef.Head(a)), q, fq, K.le.trans(Td2.Late(Ef.Head(a)), Nat.add(960n, Ef.Head(a)), t, K.le.right(1n, Td2.Late(Ef.Head(a))), top1)),
      Wa.fits31(4n+id, q, fq, K.le.trans(4n+id, 6n+id, t, K.le.right(2n, 4n+id), hid)), Wa.fits31(5n+id, q, fq, K.le.trans(5n+id, 6n+id, t, K.le.right(1n, 5n+id), hid)), Dp.beside(id, a, nw, 64n, K.le.trans(65n, 2048n, nw, {==}, wd), bd), Dp.beside(id, a, nw, 1023n, K.le.trans(1024n, 2048n, nw, {==}, wd), bd)),
    tp, sz, En.small.class(p, k, c, sp), hd, lm, hep, bl, fq, pg, top1, (%en2 : S.Cells.fine(y, S.Cells{mm, shown, _, ss}); fi), Ga.whole(q, m, ps, n, ms, v, fq, pg, td), pages.of(i, p, k, c, ik, pm), sh)))))
