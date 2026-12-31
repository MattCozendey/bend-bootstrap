# A lane takes an offer: the pass whole, from the words that it reads
# ===================================================================
#
# ./lanes_enter_starts.bend up to Enter, ./lanes_enter_join.bend for the memory of the lane, and ./lanes_enter_outcome.bend to the end. The lane is 1 + i. `fresh`: its piece was a note. `again`: it worked before in this epoch.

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

def Xs() -> Data:
  List<&2, U32>

# The variables at Enter
# ----------------------

# pw: the word of the pieces
def Kept(+i: Nat, +two: Nat, +b: Bool, +p: U32, +k: U32, +c: U32, +lt: U32, +md: U32) -> Le.Sets():
  Es.Kept(1n+i, two, b, En.Word.of(p, k, c), Gr.U(N.Piece.pages(c)), lt, md)

def olds(+i: Nat, +two: Nat, +b: Bool, +p: U32, +k: U32, +c: U32, +lt: U32, +md: U32, +us: Xs(), h: Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us)) -> Le.Has.all(V.Un(Ep.Old(Ln.Start(1n+i, two), b, Gr.U(1n+i), md, lt, 0), To.Rs(two)), us):
  (a1, (_, (a3, (a4, (a5, (_, (a7, (a8, (_, (a10, (a11, (a12, (a13, (a14, (a15, _))))))))))))))) = h
  (a1, (a13, (a12, (a3, (a8, (a14, (a15, ((%Equal.sym(U32, A.Real(A.Wrd{1n, 0}, To.Rs(two)), Gr.U(Sl.Slice.links(two)), Es.rel(two)) : S.Vars.has(us, G.Rel(), _); a5), (a4, (a7, (a10, (a11, Unit{}))))))))))))

def lefts(+i: Nat, +two: Nat, +b: Bool, +p: U32, +k: U32, +c: U32, +lt: U32, +md: U32, +us: Xs(), h: Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us)) -> Le.Has.all(Rd.Left(lt), us):
  (a1, (_, (_, (_, (_, (_, (_, (_, (_, (a10, (_, (_, (a13, (a14, (a15, (a16, (a17, _))))))))))))))))) = h
  (a16, (a17, (a1, (a13, (a14, (a15, (a10, Unit{})))))))

def mine(+i: Nat, +two: Nat, +b: Bool, +p: U32, +k: U32, +c: U32, +lt: U32, +md: U32, +us: Xs(), +fl: {Nu.fits(Nm.n32(), i) == True{} : Bool}, +sm: En.Small(p, k, c), h: Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us)) -> Le.Has.all(Ej.Mine(i, p, c, two, Gr.U(1n+i)), us):
  (_, (a2, (a3, (_, (a5, (_, (_, (_, (a9, _))))))))) = h
  (a3, ((%En.place(i, p, k, c, fl, sm) : S.Vars.has(us, G.Lo(), _); a2), (a9, (a5, Unit{}))))

def base.of(+i: Nat, +two: Nat, +b: Bool, +p: U32, +k: U32, +c: U32, +lt: U32, +md: U32, +us: Xs(), h: Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us)) -> K.P2(S.Vars.has(us, G.Base(), Ln.Start(1n+i, two)), S.Vars.has(us, Ma.Two(), Gr.U(two))):
  (_, (_, (_, (a4, (_, (a6, _)))))) = h
  (a4, a6)

# The offer and its record
# ------------------------

# its frame is the word w, l and h in the record, and its function is at the place at. x: the word that says whether it was dropped
def Record(+n: Lr.Nums, +v: Mm.Buffers, +id: Nat, +o: S.Offer, +b: Bool, +l: U32, +h: U32, +w: Nt.Wd, +at: U32, +x: U32) -> Data:
  Gc.And({Nu.fits(Nm.n32(), Nat.mul(8n, id)) == True{} : Bool}, Gc.And(S.Note.is(v, id, 0, l), Gc.And(S.Note.is(v, id, 1, h), Gc.And(Lr.Is(n, w, l, h), Gc.And(Lr.Place.at(n, E.Offer.fn(o), at), S.Note.is(v, id, U32.add(9, Me.Bit(b)), x))))))

def offered(+n: Lr.Nums, +us: Xs(), +v: Mm.Buffers, +two: Nat, +id: Nat, +o: S.Offer, +b: Bool, +l: U32, +h: U32, +w: Nt.Wd, +at: U32, +x: U32, +len: {List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +ht: S.Vars.has(us, Ma.Two(), Gr.U(two)), +hi: S.Vars.has(us, G.T(), S.Bytes(id)), r: Record(n, v, id, o, b, l, h, w, at, x)) -> Ej.Offered(n, us, v, two, id, o, l, h, w, at):
  (a, (c, (d, (e, (f, _))))) = r
  (len, (ht, (hi, (a, (c, (d, (e, f)))))))

def word.of(+n: Lr.Nums, +v: Mm.Buffers, +id: Nat, +o: S.Offer, +b: Bool, +l: U32, +h: U32, +w: Nt.Wd, +at: U32, +x: U32, r: Record(n, v, id, o, b, l, h, w, at, x)) -> S.Note.is(v, id, U32.add(9, Me.Bit(b)), x):
  (_, (_, (_, (_, (_, a))))) = r
  a

# The lane with its memory
# ------------------------

# the room s of the lane: it starts at an address that is not 0, its watched frames are an area of their own beside the machine, and the record is beside the first of them
def Placed(+two: Nat, +id: Nat, +s: S.Space) -> Data:
  Gc.And({U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}, Gc.And(A.Areas.fine(Ov.Areas(Ln.Halves(two), id)), Gc.And(A.Areas.fine(Tw.Rs(two, Ar.Watch(s))), Gc.And(Gc.And(Wa.Fit31(4n+id), Wa.Fit31(5n+id)), Gc.And(Wa.Fit31(S.Space.watch(s, 0n)), Ek.Beside(id, S.Space.watch(s, 0n)))))))

# what is at Enter, for the record id
def Enters(+i: Nat, +two: Nat, +b: Bool, +p: U32, +k: U32, +c: U32, +lt: U32, +md: U32, +vs0: Xs(), +bs: Mm.Buffers, +id: Nat, +us: Xs()) -> Data:
  Es.At(1n+i, two, b, En.Word.of(p, k, c), Gr.U(N.Piece.pages(c)), lt, md, vs0, bs, S.Bytes(id), us)

# both ends of the pass, for the lane 1 + i with the cells cs and the room s, which sees u1 when it has them
def Ends(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +u1: Mm.Buffers, +cs: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32, +b: Bool, +x: U32) -> Type:
  Oc.Outcome(U32.is_ne(x, 0), T1.Code(Y.Rest(), Gr.U(1n+i), vs0, bs), 1n+i, Gr.U(1n+i), n, ms, two, top, id, o, fs, us, v, bs, u1, cs, s, w, at, b, x)

def ends(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +u1: Mm.Buffers, +cs: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32, +b: Bool, +x: U32, +p: U32, +k: U32, +c: U32, +lt: U32, +md: U32,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +nz: {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}, en: Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), pl: Placed(two, id, s), +qx: S.Note.is(u1, id, U32.add(9, Me.Bit(b)), x),
  y: K.P2(Ec.Numbers(S.Cells.mem(cs), s), E.Has(n, ms, 1n+i, cs, s, u1)), g: Lx.Goal(n, ms, two, top, id, o, fs, us, v, cs, s, u1, w, at)) -> Ends(i, n, ms, two, top, id, o, fs, vs0, us, v, bs, u1, cs, s, w, at, b, x):
  (+first, (+ru, (+len, (+ht, +ha)))) = en
  (+hs, (+fi, (+ft, ((+f4, +f5), (+fw, +bd))))) = pl
  (+nu, (+st, _)) = y
  +ko = olds(i, two, b, p, k, c, lt, md, us, ha)
  Oc.outcome(1n+i, Gr.U(1n+i), vs0, n, ms, two, top, id, o, fs, us, v, bs, cs, s, u1, w, at, b, Gr.U(1n+i), md, lt, 0, x, sm, vw, De.not.zero(Gr.U(1n+i), nz), hs, fi, ft, K.p2.fst(S.Vars.has(us, G.Base(), Ln.Start(1n+i, two)), S.Vars.has(us, Ma.Two(), Gr.U(two)), base.of(i, two, b, p, k, c, lt, md, us, ha)), ru, len, ko, first, st, nu, Qu.word(id, S.Space.watch(s, 0n), b, f4, f5, fw, bd), qx, g)

# The piece was a note
# --------------------

def Fresh.ends(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +e: U32, +w: Nt.Wd, +at: U32, +b: Bool, +xw: U32) -> Type:
  Sigma<Nat, x => Sigma<Nat, z => Gc.And(Ec.Numbers(Td2.Mem(mm, Ef.Head(En.Place(i, p, c)), x, z), Ej.Room(i, p, c, next)), E.Has(n, ms, 1n+i, Ef.Got(mm, shown, xs, ys, ss, i, En.Place(i, p, c), Ej.Room(i, p, c, next), x, z), Ej.Room(i, p, c, next), Ej.Fresh(i, p, c, two, e, E.Named(v, two, id)))) &
    Ends(i, n, ms, two, top, id, o, fs, vs0, us, v, bs, Ej.Fresh(i, p, c, two, e, E.Named(v, two, id)), Ef.Got(mm, shown, xs, ys, ss, i, En.Place(i, p, c), Ej.Room(i, p, c, next), x, z), Ej.Room(i, p, c, next), w, at, b, xw)>>

def fresh.of(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +e: U32, +w: Nt.Wd, +at: U32, +b: Bool, +xw: U32, +lt: U32, +md: U32,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +nz: {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}, +en: Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pl: Placed(two, id, Ej.Room(i, p, c, next)), +qx: S.Note.is(Ej.Fresh(i, p, c, two, e, E.Named(v, two, id)), id, U32.add(9, Me.Bit(b)), xw),
  h: Ej.Newly(n, ms, two, top, i, p, c, id, o, fs, us, v, mm, shown, xs, ys, ss, next, e, w, at)) -> Fresh.ends(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, mm, shown, xs, ys, ss, next, e, w, at, b, xw):
  match h:
    case Tuple{+x, Tuple{+z, Tuple{+y, g}}}:
      (x, (z, (y, ends(i, n, ms, two, top, id, o, fs, vs0, us, v, bs, Ej.Fresh(i, p, c, two, e, E.Named(v, two, id)), Ef.Got(mm, shown, xs, ys, ss, i, En.Place(i, p, c), Ej.Room(i, p, c, next), x, z), Ej.Room(i, p, c, next), w, at, b, xw, p, k, c, lt, md, sm, vw, nz, en, pl, qx, y, g))))

def Us(+us: Xs(), +two: Nat, +id: Nat) -> Data:
  Gc.And({List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id))))

def us.of(+i: Nat, +two: Nat, +b: Bool, +p: U32, +k: U32, +c: U32, +lt: U32, +md: U32, +vs0: Xs(), +bs: Mm.Buffers, +id: Nat, +us: Xs(), en: Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us)) -> K.P2(Us(us, two, id), Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us)):
  (_, (ru, (len, (ht, ha)))) = en
  ((len, (ru, ht)), ha)

# LEMMA. m: the epoch for which the piece was made, plus 1
def fresh(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +e: U32, +l: U32, +h: U32, +w: Nt.Wd, +at: U32, +b: Bool, +xw: U32, +lt: U32, +md: U32, +m: U32, +q: Nat,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +nz: {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}, +en: Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pl: Placed(two, id, Ej.Room(i, p, c, next)), +rc: Record(n, v, id, o, b, l, h, w, at, xw), +fl: {Nu.fits(Nm.n32(), i) == True{} : Bool}, +sp: En.Small(p, k, c), +pa: Ek.Past(En.Place(i, p, c), U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))),
  +t: Ej.Top(two, top), +sz: Eb0.Sized(v, two), +hc: Mn.Class(c), +hd: S.Link.is(v, two, G.At.made(), m), +lm: {U32.is_lt(m, U32.inc(e)) == True{} : Bool}, +hep: S.Link.is(v, two, G.At.epoch(), e), +bl: Fc.Blank(n, v, next), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Td2.Long(Ef.Head(En.Place(i, p, c)), q),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{mm, shown, Ap.app(xs, Con{N.Piece.spot(i, p, c), ys}), ss}), +wo: Lw.Words(mm, n, ms, v, 1, 0n), +g: Gc.Le(Nat.add(8n, Nat.add(N.Piece.pages(c), En.Page(i, p, c))), N.Pages.most()), +sh: S.Holds(mm, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), w)) -> Fresh.ends(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, mm, shown, xs, ys, ss, next, e, w, at, b, xw):
  +z = {us.of(i, two, b, p, k, c, lt, md, vs0, bs, id, us, en) : K.P2(Us(us, two, id), Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us))}
  +ha = {K.p2.snd(Us(us, two, id), Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us), z) : Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us)}
  +u3 = {K.p2.fst(Us(us, two, id), Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us), z) : Us(us, two, id)}
  +rh = {K.p2.snd({List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id))), u3) : Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)))}
  +v0 = E.Named(v, two, id)
  +j = U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))
  +s1 = {Ej.named.sized(v, two, id, sz) : Eb0.Sized(v0, two)}
  +pg1 = {Equal.trans(Maybe<&2, U32>, W.Size(v0, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Ej.named.size(v, two, id, 1, sz), pg) : Wa.Pages(v0, q)}
  fresh.of(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, mm, shown, xs, ys, ss, next, e, w, at, b, xw, lt, md, sm, vw, nz, en, pl, Ek.fresh(i, p, c, two, e, v0, j, xw, q, s1, fq, pg1, le, pa, Ek.named(v, two, id, j, xw, sz, word.of(n, v, id, o, b, l, h, w, at, xw, rc))),
    Ej.new(n, ms, i, p, c, mm, shown, xs, ys, ss, next, us, v, two, top, Gr.U(1n+i), e, m, q, id, o, fs, l, h, w, at, t, sz, hc, nz, K.p2.fst(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)), rh), mine(i, two, b, p, k, c, lt, md, us, fl, sp, ha), hd, lm, hep, bl, fq, pg, le, fine, wo, g,
      offered(n, us, v, two, id, o, b, l, h, w, at, xw, K.p2.fst({List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id))), u3), K.p2.snd(S.Vars.has(us, G.Base(), Ln.Start(1n+i, two)), S.Vars.has(us, Ma.Two(), Gr.U(two)), base.of(i, two, b, p, k, c, lt, md, us, ha)), K.p2.snd(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)), rh), rc), sh))

# The lane has its piece
# ----------------------

def Again.ends(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +cs: S.Cells, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +w: Nt.Wd, +at: U32, +b: Bool, +xw: U32) -> Type:
  Gc.And(Ec.Numbers(S.Cells.mem(Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next))), Ej.Emptied(start, lim, base, old, end, next)), E.Has(n, ms, 1n+i, Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next)), Ej.Emptied(start, lim, base, old, end, next), Ej.Again(i, p, c, two, start, lim, old, E.Named(v, two, id)))) &
    Ends(i, n, ms, two, top, id, o, fs, vs0, us, v, bs, Ej.Again(i, p, c, two, start, lim, old, E.Named(v, two, id)), Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next)), Ej.Emptied(start, lim, base, old, end, next), w, at, b, xw)

def again.of(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +cs: S.Cells, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +w: Nt.Wd, +at: U32, +b: Bool, +xw: U32, +lt: U32, +md: U32,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +nz: {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}, +en: Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pl: Placed(two, id, Ej.Emptied(start, lim, base, old, end, next)), +qx: S.Note.is(Ej.Again(i, p, c, two, start, lim, old, E.Named(v, two, id)), id, U32.add(9, Me.Bit(b)), xw),
  h: Gc.And(Ec.Numbers(S.Cells.mem(Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next))), Ej.Emptied(start, lim, base, old, end, next)), E.Has(n, ms, 1n+i, Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next)), Ej.Emptied(start, lim, base, old, end, next), Ej.Again(i, p, c, two, start, lim, old, E.Named(v, two, id)))) &
    Lx.Goal(n, ms, two, top, id, o, fs, us, v, Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next)), Ej.Emptied(start, lim, base, old, end, next), Ej.Again(i, p, c, two, start, lim, old, E.Named(v, two, id)), w, at)) -> Again.ends(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, cs, start, lim, base, old, end, next, w, at, b, xw):
  match h:
    case Tuple{+y, g}:
      (y, ends(i, n, ms, two, top, id, o, fs, vs0, us, v, bs, Ej.Again(i, p, c, two, start, lim, old, E.Named(v, two, id)), Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next)), Ej.Emptied(start, lim, base, old, end, next), w, at, b, xw, p, k, c, lt, md, sm, vw, nz, en, pl, qx, y, g))

# LEMMA. The room that it had is Space.of(..). f: its old space ends before its piece does
def again(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +cs: S.Cells, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay, +e: U32, +l: U32, +h: U32, +w: Nt.Wd, +at: U32, +b: Bool, +xw: U32, +lt: U32, +md: U32,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +nz: {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}, +en: Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pl: Placed(two, id, Ej.Emptied(start, lim, base, old, end, next)), +rc: Record(n, v, id, o, b, l, h, w, at, xw), +fl: {Nu.fits(Nm.n32(), i) == True{} : Bool}, +sp: En.Small(p, k, c),
  +t: Ej.Top(two, top), +sz: Eb0.Sized(v, two), +st: J.Stands(1n+i, cs, Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la), v), +wo: Lw.Words(S.Cells.mem(cs), n, ms, v, 1, 0n), +nu: Ec.Numbers(S.Cells.mem(cs), Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la)),
  +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)), +hep: S.Link.is(v, two, G.At.epoch(), e), +ix: Cc.Idle(n, v, start, lim, base, old, end, next), +a: Gc.Le(base, start), +bb: Gc.Le(start, Nat.add(Rt.Layout.spare(Tune.layout()), lim)), +d: Gc.Le(Nat.add(Rt.Layout.spare(Tune.layout()), lim), old), +f: Gc.Le(1n+old, end), +ee: {end == Nat.add(En.Words(c), En.Place(i, p, c)) : Nat},
  +g: Gc.Le(Nat.add(8n, Nat.add(N.Piece.pages(c), En.Page(i, p, c))), N.Pages.most()), +sh: E.Shown(cs, S.Offer.frame(o), fs, w)) -> Again.ends(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, cs, start, lim, base, old, end, next, w, at, b, xw):
  +z = {us.of(i, two, b, p, k, c, lt, md, vs0, bs, id, us, en) : K.P2(Us(us, two, id), Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us))}
  +ha = {K.p2.snd(Us(us, two, id), Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us), z) : Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us)}
  +u3 = {K.p2.fst(Us(us, two, id), Le.Has.all(Kept(i, two, b, p, k, c, lt, md), us), z) : Us(us, two, id)}
  +rh = {K.p2.snd({List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id))), u3) : Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)))}
  +j = U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))
  again.of(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, cs, start, lim, base, old, end, next, w, at, b, xw, lt, md, sm, vw, nz, en, pl, Ek.again(i, p, c, two, start, lim, old, E.Named(v, two, id), j, xw, Ej.named.sized(v, two, id, sz), Ek.named(v, two, id, j, xw, sz, word.of(n, v, id, o, b, l, h, w, at, xw, rc))),
    Ej.made(n, ms, i, p, c, cs, start, lim, base, old, hp, li, from, to, tp, lm, end, next, la, us, v, two, top, Gr.U(1n+i), e, id, o, fs, l, h, w, at, t, sz, st, wo, nu, nz, K.p2.fst(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)), rh), mine(i, two, b, p, k, c, lt, md, us, fl, sp, ha), hd, hep, ix, a, bb, d, f, ee, g,
      offered(n, us, v, two, id, o, b, l, h, w, at, xw, K.p2.fst({List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id))), u3), K.p2.snd(S.Vars.has(us, G.Base(), Ln.Start(1n+i, two)), S.Vars.has(us, Ma.Two(), Gr.U(two)), base.of(i, two, b, p, k, c, lt, md, us, ha)), K.p2.snd(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)), rh), rc), sh))

# What the decision asks
# ----------------------

def moved(+m: Maybe<&2, Me.St>, +r: Maybe<&2, Me.St>, +l: Nat, +two: Nat, +n: U32, +xs: Xs(), +y: Mm.Buffers, +e: {m == r : Maybe<&2, Me.St>}, h: Rd.Ends(r, l, two, n, xs, y)) -> Rd.Ends(m, l, two, n, xs, y):
  %Equal.sym(Maybe<&2, Me.St>, m, r, e) : Rd.Ends(_, l, two, n, xs, y)
  h

def good(+i: Nat, +two: Nat, +top: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: Xs(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +u1: Mm.Buffers, +cs: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32, +ws: Xs(), +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +xs: Xs(), +y: Mm.Buffers, +m2: List<&2, Nt.Wd>, +lt: U32,
  +ps: {Me.Code.run(Pa.Pass(), Gr.U(1n+i), 0, 0, vs, bs) == T1.Code(Y.Rest(), Gr.U(1n+i), vs0, bs) : Maybe<&2, Me.St>}, +rn: Bt.Vars.has(vs, Ma.Run(), 1), +ne: {U32.is_eq(Gr.U(1n+i), 0) == False{} : Bool}, +l1: Gc.Alt({lt == 0 : U32}, {lt == 1 : U32}), +ru: Le.Room(us), +kl: Le.Has.all(Rd.Left(lt), us), +en: Rd.Ends(T1.Code(Y.Rest(), Gr.U(1n+i), vs0, bs), 1n+i, two, Gr.U(1n+i), xs, y),
  h: Gc.And(Gc.And(J.Sets(us, ws, E.Enter.vars()), Gc.And(J.Sets(Ee.Runs(ws), xs, J.Top.vars()), J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]))), Gc.And(J.Runs(G.Enter(), us, v, ws, u), Gc.And(E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(cs, m), s), Gc.And(S.Vars.has(ws, G.Ripe(), 1), Gc.And(S.Vars.has(ws, G.Ready(), 0), S.Link.is(u, two, 17, 1))))))) -> Ll.Good(Gr.U(1n+i), vs, bs):
  ((+js, (+js2, _)), _) = h
  Rd.good(Gr.U(1n+i), vs, bs, 1n+i, two, lt, us, ws, xs, y, rn, ne, l1, ru, Rd.room.on(us, ws, E.Enter.vars(), ru, js), kl, js, js2, moved(Me.Code.run(Pa.Pass(), Gr.U(1n+i), 0, 0, vs, bs), T1.Code(Y.Rest(), Gr.U(1n+i), vs0, bs), 1n+i, two, Gr.U(1n+i), xs, y, ps, en))

# LEMMA: the pass gives Good or Rest of ./lanes_left_law.bend. vs: when the lane decides; vs0: after the decision
def runs(q: Bool, +i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: Xs(), +vs0: Xs(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +u1: Mm.Buffers, +cs: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32, +b: Bool, +x: U32, +p: U32, +k: U32, +c: U32, +lt: U32, +md: U32,
  +ps: {Me.Code.run(Pa.Pass(), Gr.U(1n+i), 0, 0, vs, bs) == T1.Code(Y.Rest(), Gr.U(1n+i), vs0, bs) : Maybe<&2, Me.St>}, +rn: Bt.Vars.has(vs, Ma.Run(), 1), +nz: {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}, +l1: Gc.Alt({lt == 0 : U32}, {lt == 1 : U32}), en: Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us),
  h: Oc.Outcome(q, T1.Code(Y.Rest(), Gr.U(1n+i), vs0, bs), 1n+i, Gr.U(1n+i), n, ms, two, top, id, o, fs, us, v, bs, u1, cs, s, w, at, b, x)) -> Gc.Alt(Ll.Good(Gr.U(1n+i), vs, bs), Ll.Rest(Gr.U(1n+i), vs, bs)):
  match q en h:
    case False{} Tuple{_, Tuple{+ru, Tuple{_, Tuple{_, +ha}}}} Tuple{+ws, Tuple{+u, Tuple{+m, Tuple{+xs, Tuple{+y, Tuple{+m2, Tuple{Tuple{_, +ends}, +fa}}}}}}}:
      Inl{good(i, two, top, n, ms, id, o, fs, vs, vs0, us, v, bs, u1, cs, s, w, at, ws, u, m, xs, y, m2, lt, ps, rn, De.not.zero(Gr.U(1n+i), nz), l1, ru, lefts(i, two, b, p, k, c, lt, md, us, ha), ends, Rd.runs.of(n, ms, two, top, id, o, fs, us, v, u1, cs, s, w, at, ws, u, m, xs, y, m2, fa))}
    case True{} _ Tuple{+ws, Tuple{+u, Tuple{+m, Tuple{Tuple{+ds, Tuple{+e, _}}, Tuple{+rw, _}}}}}:
      Inr{(rn, (Dr.Idle(ws), (ds, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), Gr.U(1n+i), 0, 0, vs, bs), T1.Code(Y.Rest(), Gr.U(1n+i), vs0, bs), Some{Me.St{Dr.Idle(ws), ds}}, ps, e), Dr.stopped(ws, Gr.U(1n+i), ds, rw)))))}
