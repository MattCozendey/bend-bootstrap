# The pass of the first lane away, when it has no work
# ====================================================
#
# Cases 1 and 2 of handover/away/table.txt: the links 17, 44 and 45 are 0. The lane gives no offer, and looks at the record its program waits for: the pass ends as ./lanes_away_ends.bend says, whole.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/refs.bend as Rf
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/writes.bend as W
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/work_away.bend as Wa
import ./lanes_away_ends.bend as En
import ./lanes_away_front.bend as Af
import ./lanes_away_half.bend as Ah
import ./lanes_away_kept.bend as Ak
import ./lanes_away_look.bend as Al
import ./lanes_away_middle.bend as Am
import ./lanes_away_rests.bend as Ar
import ./lanes_home_kept.bend as Hk
import ./lanes_owner_start.bend as Lo
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

# The word of the start of the room
# ---------------------------------

def in.of(+bs: Mm.Buffers, +two: Nat, +n: U32, +s: {W.Size(bs, 0) == Some{n} : Maybe<&2, U32>}, +f: {Nu.fits(Nm.n30(), U32.to_nat(n)) == True{} : Bool}, +le: Gc.Le(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(n))) -> W.In(bs, 0, G.Reg.start()):
  +m = U32.to_nat(n)
  +b = {K.le.trans(41n, 64n, m, {==}, K.le.trans(64n, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), m, K.le.right(Nat.mul(64n, Sl.Slice.size(two)), 64n), le)) : Gc.Le(41n, m)}
  +e = {Equal.trans(U32, Gr.U(m), U32.from_nat(m), n, Equal.sym(U32, U32.from_nat(m), Gr.U(m), Nu.u32.from(m)), Na.from.to(n)) : {Gr.U(m) == n : U32}}
  (n, (s, K.and.i(U32.is_lt(G.Reg.start(), 1073741824), U32.is_lt(G.Reg.start(), n), {==}, (%e : {U32.is_lt(Gr.U(40n), _) == True{} : Bool}; Sv.u.lt(40n, m, {==}, Nu.fits.more(Nm.n30(), 2n, m, f), K.le.lt(40n, m, b))))))

def reg.of(+bs: Mm.Buffers, h: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, G.Reg.start()) == Some{x} : Maybe<&2, U32>}>) -> Hp.Ex(U32, x => {Me.Read(bs, 0, G.Reg.start()) == Some{x} : Maybe<&2, U32>}):
  match h:
    case Tuple{+x, +a}:
      (x, a)

# LEMMA
def reg(+bs: Mm.Buffers, +two: Nat, h: Hk.Long(two, bs)) -> Hp.Ex(U32, x => {Me.Read(bs, 0, G.Reg.start()) == Some{x} : Maybe<&2, U32>}):
  match h:
    case Tuple{+n, Tuple{+s, Tuple{+f, +le}}}:
      reg.of(bs, Rf.read.in(bs, 0, G.Reg.start(), in.of(bs, two, n, s, f, le)))

# The end of the pass
# -------------------

def End(+two: Nat, +b: Bool, +pk: U32, +ws: Xs(), +cs: Mm.Buffers, +q: Bool, +us: Xs(), +id: Nat, +x: U32, +idle: U32, +solo: U32) -> Data:
  Gc.And(Al.Look(two, cs, b, id, x, idle, solo, pk), Hp.Ex(Mm.Buffers, ds => En.Ends(ws, cs, L.Puts(Wa.Off(), us), cs, Ar.Half(two), id, b, x, Me.Bit(q), idle, solo, pk, ds)))

# what there is at Work.start, and the pass ends from there
def Idles(+two: Nat, +b: Bool, +pk: U32, +pc: U32, +k: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32) -> Data:
  Hp.Ex(Lo.End, e => Hp.Ex(Nat, kk => Hp.Ex(Mm.Buffers, cs => Hp.Ex(Bool, q => Hp.Ex(U32, fr => Hp.Ex(Xs(), ws => Gc.And(Af.Front(two, b, pk, pc, k, 0n, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws),
    Hp.Ex(Xs(), us => Gc.And(Am.Ready(two, b, pk, k, 0, ea, rv, q, fr, pc, us), Hp.Ex(Nat, id => Hp.Ex(U32, x => Hp.Ex(U32, idle => Hp.Ex(U32, solo => End(two, b, pk, ws, cs, q, us, id, x, idle, solo))))))))))))))

def ends(+two: Nat, +b: Bool, +pk: U32, +pc: U32, +k: Nat, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +ws: Xs(), +cs: Mm.Buffers, +f: U32, +sa: U32, +id: Nat, +x: U32, +idle: U32, +solo: U32, +sm: Sw.Small(two), +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +l17: S.Link.is(cs, two, 17, 0), +rg: {Me.Read(cs, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +lk: Al.Look(two, cs, b, id, x, idle, solo, pk),
    h: Ah.Second(ws, cs, cs, f, two, b, pk, k, 0, ea, rv, q, fr, pc)) -> Hp.Ex(Xs(), us => Gc.And(Am.Ready(two, b, pk, k, 0, ea, rv, q, fr, pc, us), Hp.Ex(Nat, id => Hp.Ex(U32, x => Hp.Ex(U32, idle => Hp.Ex(U32, solo => End(two, b, pk, ws, cs, q, us, id, x, idle, solo))))))):
  match h:
    case Tuple{+us, Tuple{+run, Tuple{_, Tuple{_, +rd}}}}:
      (us, (rd, (id, (x, (idle, (solo, (lk, En.ends(ws, cs, us, cs, two, b, pk, k, 0, ea, rv, q, fr, pc, 0, sa, id, x, idle, solo, sm, Ws.goes.of(ws, cs, us, cs, 0, run), {==}, {==}, pz, l17, rg, rd, lk))))))))

def idles.at(+two: Nat, +b: Bool, +pk: U32, +pc: U32, +k: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +e: Lo.End, +kk: Nat, +cs: Mm.Buffers, +q: Bool, +fr: U32, +ws: Xs(), +sm: Sw.Small(two), +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +n64: As.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +o: {As.Open(Gr.Nth(0n, xs)) == 0n : Nat}, +g: {X.Goes(xs, 0n, pk) == False{} : Bool}, +l17: S.Link.is(bs, two, 17, 0),
    +fo: Af.Front(two, b, pk, pc, k, 0n, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws), h: Af.Front(two, b, pk, pc, k, 0n, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws), rg: Hp.Ex(U32, x => {Me.Read(bs, 0, G.Reg.start()) == Some{x} : Maybe<&2, U32>}), l: Al.Looks(two, bs, b, pk)) -> Idles(two, b, pk, pc, k, ea, rv, vs, bs, xs, ep, w):
  match h rg l:
    case Tuple{Tuple{_, Tuple{Tuple{+en, _}, +n}}, Tuple{Tuple{+rd, Tuple{+eh, +hf}}, Tuple{Tuple{+br, +sh}, Tuple{+se, +sw}}}} Tuple{+sa, +rs} Tuple{+id, Tuple{+x, Tuple{+idle, Tuple{+solo, +lk}}}}:
      +fs = {Ak.frees(e, two, en) : Ak.Frees(e, two)}
      (e, (kk, (cs, (q, (fr, (ws, (fo, ends(two, b, pk, pc, k, ea, rv, q, fr, ws, cs, Gr.U(Nat.add(0n, As.Gives(xs, 0n))), sa, id, x, idle, solo, sm, pz,
        Ak.link(e, kk, two, 17n, 17, 0, bs, cs, sm, {==}, {==}, K.p2.fst(Ak.Free(e, two, 17), Ak.Free(e, two, 102), K.p2.fst(Gc.And(Ak.Free(e, two, 17), Ak.Free(e, two, 102)), Gc.And(Gc.And(Ak.Free(e, two, 119), Ak.Free(e, two, 120)), Gc.And(Ak.Free(e, two, 121), Ak.Free(e, two, 122))), fs)), n, l17),
        Ak.reg(e, kk, two, sa, bs, cs, sm, n, rs), Ak.look(e, kk, two, b, id, x, idle, solo, pk, bs, cs, sm, n, fs, lk),
        Ah.half(ws, cs, cs, xs, 0n, w, ep, two, b, pk, k, 0, ea, rv, q, fr, pc, eh, Ah.none(xs, 0n, cs, two, pk, o, g), n64, se, sw, br, sh, hf, rd)))))))))

# LEMMA
def idles(+two: Nat, +b: Bool, +pk: U32, +pc: U32, +k: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32, +w: U32, +sm: Sw.Small(two), +lg: Hk.Long(two, bs), +pz: {U32.is_ne(pk, 0) == True{} : Bool}, +n64: As.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +o: {As.Open(Gr.Nth(0n, xs)) == 0n : Nat}, +g: {X.Goes(xs, 0n, pk) == False{} : Bool}, +l17: S.Link.is(bs, two, 17, 0), +l: Al.Looks(two, bs, b, pk),
    h: Hp.Ex(Lo.End, e => Hp.Ex(Nat, kk => Hp.Ex(Mm.Buffers, cs => Hp.Ex(Bool, q => Hp.Ex(U32, fr => Hp.Ex(Xs(), ws => Af.Front(two, b, pk, pc, k, 0n, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws)))))))) -> Idles(two, b, pk, pc, k, ea, rv, vs, bs, xs, ep, w):
  match h:
    case Tuple{+e, Tuple{+kk, Tuple{+cs, Tuple{+q, Tuple{+fr, Tuple{+ws, +fo}}}}}}:
      idles.at(two, b, pk, pc, k, ea, rv, vs, bs, xs, ep, w, e, kk, cs, q, fr, ws, sm, pz, n64, o, g, l17, fo, fo, reg(bs, two, lg), l)
