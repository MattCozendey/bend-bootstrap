# The second half of Work.start, when the first lane has no work
# ==============================================================
#
# The link 17 is neither 1 nor 4. Then the lane looks at the record its program waits for (work_away_pass.bend), and the pass ends there: Ae.Done.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/park_look_text.bend as Lk
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_away.bend as Aw
import ../../Machine/proofs/work_away_end.bend as Ae
import ../../Machine/proofs/work_away_pass.bend as Ap
import ../../Machine/proofs/work_start_text.bend as W
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_look.bend as Al
import ./lanes_away_middle.bend as Am
import ./lanes_call_knows.bend as Kn
import ./lanes_left_found.bend as Fo
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

def Xs() -> Data:
  List<&2, U32>

def Half(+two: Nat) -> Nat:
  Ln.Halves(two)

def Rs(+two: Nat, +id: Nat) -> A.Areas():
  Lk.Areas(Half(two), id)

# LEMMA. A link, as a word of the areas
def link(+cs: Mm.Buffers, +two: Nat, +id: Nat, +q: U32, +x: U32, h: S.Link.is(cs, two, q, x), +g: {A.Has(Rs(two, id), 1n, q) == True{} : Bool}) -> V.Holds(1n, q, x, Rs(two, id), 0, cs):
  ((%Equal.sym(U32, U32.add(0, U32.add(Gr.U(Nat.double(Half(two))), q)), U32.add(Gr.U(Nat.double(Half(two))), q), Gr.zero.l(U32.add(Gr.U(Nat.double(Half(two))), q))) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}
    %Equal.sym(Nat, Nat.double(Half(two)), Sl.Slice.links(two), Ln.halves(two)) : {Me.Read(cs, 0, U32.add(Gr.U(_), q)) == Some{x} : Maybe<&2, U32>}
    h), g)

def lent(+p: U32, h: {U32.is_ne(p, 0) == True{} : Bool}) -> {W.Is.lent(0, p) == True{} : Bool}:
  %Equal.sym(U32, U32.or(0, p), p, Hf.u32.zero.or(p)) : {U32.is_ne(_, 0) == True{} : Bool}
  h

def has(b: Bool, +two: Nat, +id: Nat) -> {A.Has(Rs(two, id), 2n, U32.add(2, Me.Bit(b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def noted(+two: Nat, +cs: Mm.Buffers, +id: Nat, +b: Bool, +x: U32, h: S.Note.is(cs, id, U32.add(2, Me.Bit(b)), x)) -> V.Holds(2n, U32.add(2, Me.Bit(b)), x, Rs(two, id), 0, cs):
  ((Tk.note(cs, two, 0n, id, U32.add(2, Me.Bit(b)), x, h, has(b, two, id))))

# the words of the look
def words(+two: Nat, +cs: Mm.Buffers, +b: Bool, +id: Nat, +x: U32, +idle: U32, +solo: U32, +pk: U32, h: Al.Look(two, cs, b, id, x, idle, solo, pk)) -> V.All(Lk.Words(b, x, idle, solo, pk), Rs(two, id), 0, cs):
  match h:
    case Tuple{Tuple{_, +nx}, Tuple{Tuple{+lw, +li}, Tuple{+ls, +lp}}}:
      ((%Equal.sym(U32, A.Real(A.Ptr{2n, 0}, Rs(two, id)), S.Bytes(id), Tk.ptr(two, id)) : V.Holds(1n, G.At.wait(), _, Rs(two, id), 0, cs); link(cs, two, id, 120, S.Bytes(id), lw, {==})),
        (link(cs, two, id, 121, idle, li, {==}), (link(cs, two, id, 122, solo, ls, {==}), (link(cs, two, id, 119, pk, lp, {==}), (noted(two, cs, id, b, x, nx), Unit{})))))

def fits(+two: Nat, +cs: Mm.Buffers, +b: Bool, +id: Nat, +x: U32, +idle: U32, +solo: U32, +pk: U32, +sm: Sw.Small(two), h: Al.Look(two, cs, b, id, x, idle, solo, pk)) -> A.Areas.fine(Rs(two, id)):
  match h:
    case Tuple{Tuple{+f, _}, _}:
      Fo.fine(two, id, sm, f)

# what the second half knows
def facts.aged(+ws: Xs(), +two: Nat, +id: Nat, +b: Bool, +p: U32, +k: Nat, +g: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, h: L.Has.all(Am.Stay(two, b, p, k, lt, ea), ws), la: L.Has.all(Am.Later(g, rv, q, fr, pc), ws)) -> L.Has.all(Aw.Facts(0, b, p, q, Half(two), id), ws):
  match h la:
    case Tuple{_, Tuple{+a1, Tuple{+a2, Tuple{_, Tuple{+a4, Tuple{+a5, Tuple{_, Tuple{_, Tuple{_, Tuple{+a9, _}}}}}}}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+w, _}}}}}:
      (Kn.rel.sum(ws, two, a2), (a1, (a5, (a4, (a9, (w, Unit{}))))))

def facts(+ws: Xs(), +two: Nat, +id: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, h: L.Has.all(Am.Stay(two, b, p, k, lt, ea), ws), g: L.Has.all(Am.Later(k, rv, q, fr, pc), ws)) -> L.Has.all(Aw.Facts(0, b, p, q, Half(two), id), ws):
  facts.aged(ws, two, id, b, p, k, k, lt, ea, rv, q, fr, pc, h, g)

def Done(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +two: Nat, +b: Bool, +q: Bool, +p: U32, +id: Nat, +x: U32, +idle: U32, +solo: U32) -> Data:
  Ae.Done(0, v0, b0, L.Puts(Aw.Off(), ws), cs, Half(two), id, 0, b, x, Me.Bit(q), idle, solo, p)

# LEMMA
def rests(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +two: Nat, +b: Bool, +p: U32, +k: Nat, +lt: U32, +ea: U32, +rv: U32, +q: Bool, +fr: U32, +pc: U32, +d: U32, +sa: U32, +id: Nat, +x: U32, +idle: U32, +solo: U32, +sm: Sw.Small(two), +e0: Ap.Seconds(0, v0, b0, ws, cs), +d1: {U32.is_eq(d, 1) == False{} : Bool}, +d4: {U32.is_eq(d, 4) == False{} : Bool}, +pz: {U32.is_ne(p, 0) == True{} : Bool},
    +l17: S.Link.is(cs, two, 17, d), +rg: {Me.Read(cs, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, h: Am.Ready(two, b, p, k, lt, ea, rv, q, fr, pc, ws), +lk: Al.Look(two, cs, b, id, x, idle, solo, p)) -> Done(v0, b0, ws, cs, two, b, q, p, id, x, idle, solo):
  match h:
    case (+r, (Tuple{+me, +st}, Tuple{+sg, +la})):
      Ap.idles(v0, b0, ws, cs, Half(two), id, 0, 0, b, 0, d, p, q, x, idle, solo, p, sa, e0, d1, d4, lent(p, pz), pz, fits(two, cs, b, id, x, idle, solo, p, sm, lk), Ln.fine(two, sm), r,
        sg, me, facts(ws, two, id, b, p, k, lt, ea, rv, q, fr, pc, (me, st), (sg, la)), link(cs, two, id, 17, d, l17, {==}), words(two, cs, b, id, x, idle, solo, p, lk), rg)
