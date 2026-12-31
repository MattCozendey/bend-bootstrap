import Base
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/top_text.bend as To
import ./lanes_kept_same.bend as Ks
import ./lanes_left_again.bend as La
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lf
import ./lanes_left_law.bend as Ll
import ./lanes_left_moves.bend as Lm
import ./lanes_left_owned.bend as Lo
import ./lanes_left_pass.bend as Lp
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_note_areas.bend as Nr
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as Tk

# What a lane that leaves reads, for each outcome
# ===============================================
#
# Reads of ./lanes_left_law.bend, from the parts of Decides as ./lanes_left_facts.bend has them, the boards (./lanes_left_board.bend), and what the state says of the lane and of the records. The lane is 1 + k. bs: the memory that it
# reads; cs: the one of the state.

def Xs() -> Data:
  List<&2, U32>

# what the state says. cl: its cells. id: the record that the lane waits for
def Stands(+k: Nat, +two: Nat, +j: Nat, +id: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells) -> Data:
  Gc.And(S.View.of(cs, 1n+k, two, v), Gc.And(Lf.Left(cs, v, two, N.Cells.notes(cl), j, id), Gc.And(N.Cells.real(ly, cs, cl), Gc.And(M.Whole(cs, 1), S.Cells.fine(ly, cl)))))

# the words 6 and 7 of the record
def Flags(+cs: Mm.Buffers, +id: Nat, +b: Bool) -> Data:
  Hp.Ex(Bool, lf => Hp.Ex(U32, t => Gc.And(S.Note.is(cs, id, U32.add(6, Me.Bit(b)), Me.Bit(lf)), S.Note.is(cs, id, U32.add(6, Me.Bit(Bool.not(b))), t))))

def flag(+cs: Mm.Buffers, +id: Nat, +i: U32, h: N.Flag.right(cs, id, i)) -> Hp.Ex(Bool, l => S.Note.is(cs, id, i, Me.Bit(l))):
  match h:
    case Inl{+a}:
      (False{}, a)
    case Inr{+a}:
      (True{}, a)

def both(b: Bool, +cs: Mm.Buffers, +id: Nat, h: Hp.Ex(Bool, l => S.Note.is(cs, id, 6, Me.Bit(l))), g: Hp.Ex(Bool, l => S.Note.is(cs, id, 7, Me.Bit(l)))) -> Flags(cs, id, b):
  match b h g:
    case True{} Tuple{+l, +a} Tuple{+q, +c}:
      (q, (Me.Bit(l), (c, a)))
    case False{} Tuple{+l, +a} Tuple{+q, +c}:
      (l, (Me.Bit(q), (a, c)))

# LEMMA
def flags(+two: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +notes: List<&2, Gc.Spot>, +j: Nat, +id: Nat, +b: Bool, h: Lf.Left(cs, v, two, notes, j, id)) -> Flags(cs, id, b):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+f6, +f7}}}}}}:
      both(b, cs, id, flag(cs, id, 6, f6), flag(cs, id, 7, f7))

def Is.zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def not.if(q: Bool, +k: Nat, +sl: Se.Small(1n+k), +e: {U32.is_eq(Gr.U(1n+k), 0) == q : Bool}) -> {q == False{} : Bool}:
  match q:
    case True{}:
      +a = {Equal.cong(U32, Nat, z => U32.to_nat(z), Gr.U(1n+k), 0, No.eq.of(Gr.U(1n+k), 0, e)) : {U32.to_nat(Gr.U(1n+k)) == 0n : Nat}}
      +b = {(%Nu.fits.eq(Nm.n32(), 1n+k, Se.small.fits(1n+k, sl)) : {_ == 0n : Nat}; a) : {1n+k == 0n : Nat}}
      Equal.sym(Bool, False{}, True{}, Equal.cong(Nat, Bool, z => Is.zero(z), 1n+k, 0n, b))
    case False{}:
      {==}

def not.first(+k: Nat, +sl: Se.Small(1n+k)) -> {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}:
  not.if(U32.is_eq(Gr.U(1n+k), 0), k, sl, {==})

def turned(+a: Nat, +b: Nat, +h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  %No.neq.sym(a, b) : {_ == False{} : Bool}
  h

def Some.reads(+k: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Ll.Reads, r => Ll.Reads.right(r, 1n+k, vs, bs))

# There is no result
# ------------------

def waits.of(+k: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ks: Ks.Same(bs, cs), h: Lf.Some.words(1n+k, vs, cs)) -> Some.reads(k, vs, bs):
  match h:
    case Tuple{+i, Tuple{+e, +a}}:
      (Ll.Reads.waits{i}, (e, Lm.waits(i, vs, bs, cs, ks, a)))

def waits(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +st: Stands(k, two, j, id, cs, v, ly, cl), +rc: Lf.Record(cs, id, b, y, lf, t)) -> Some.reads(k, vs, bs):
  match d fs st:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{_, Tuple{Tuple{_, Tuple{+hg, +ha}}, _}}} Tuple{+hp, Tuple{+hf, +hw}} Tuple{+vw, Tuple{Tuple{Tuple{+h8, +h17}, Tuple{Tuple{+a20, +a44}, Tuple{+hi, Tuple{+sp, Tuple{+no, _}}}}}, Tuple{+re, Tuple{+wh, +fine}}}}:
      waits.of(k, vs, bs, cs, ks, Lf.found(k, two, tn, b, p, j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Tk.Val(v, two, 45), f, w, lf, y, t, id, bw, e, xs, sa, vs, cs, v, en, sl, not.first(k, sl), Fa.sets(k, two, tn, b, p, j, vs, bs, cs, v, ks, hp, vw, a20, a44, d), Nr.fits(ly, cl, cs, id, re, wh, sp), Fa.said(two, b, cs, G.At.pieces(), p, hp), Fa.said(two, b, cs, G.At.free.said(), f, hf), Lm.board(two, 1n+k, b, bw, e, xs, vs, cs, bs, Ks.flip(bs, cs, ks), bo), hw, rc, sm, vw, hs, h8, h17, hi, ly, cl, re, wh, no))

# There is one, and nobody needs the own work
# -------------------------------------------

def rests.of(+k: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ks: Ks.Same(bs, cs), h: Lo.Some.rests(1n+k, vs, cs)) -> Some.reads(k, vs, bs):
  match h:
    case Tuple{+i, Tuple{+e, +a}}:
      (Ll.Reads.rests{i}, (e, Lm.rests(i, vs, bs, cs, ks, a)))

def rests(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +st: Stands(k, two, j, id, cs, v, ly, cl), +hd: Lt.Heard, +x: U32, +own: Nat, +rc: Lo.Record(cs, id, b, Lt.Heard.word(hd), y, lf, t), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +ne: {Nat.is_eq(own, id) == False{} : Bool}, +wt: Lr.Waits(hd, x)) -> Some.reads(k, vs, bs):
  match d fs st:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{_, Tuple{Tuple{_, Tuple{+hg, +ha}}, _}}} Tuple{+hp, Tuple{+hf, +hw}} Tuple{+vw, Tuple{Tuple{Tuple{+h8, +h17}, Tuple{Tuple{+a20, +a44}, Tuple{+hi, Tuple{+sp, Tuple{+no, _}}}}}, Tuple{+re, Tuple{+wh, +fine}}}}:
      rests.of(k, vs, bs, cs, ks, Lo.rests(k, two, tn, b, p, j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Tk.Val(v, two, 45), f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, vs, cs, v, en, sl, not.first(k, sl), Fa.sets(k, two, tn, b, p, j, vs, bs, cs, v, ks, hp, vw, a20, a44, d), Nr.fits(ly, cl, cs, id, re, wh, sp), Fa.said(two, b, cs, G.At.pieces(), p, hp), Fa.said(two, b, cs, G.At.free.said(), f, hf), Lm.board(two, 1n+k, b, bw, e, xs, vs, cs, bs, Ks.flip(bs, cs, ks), bo), hw, rc, sm, vw, hs, h8, h17, hi, ho, hx, Nr.fits(ly, cl, cs, own, re, wh, so), Nr.apart(ly, cl, id, own, turned(own, id, ne), fine, sp, so), wt, ly, cl, re, wh, no))

# There is one, and the lane works again
# --------------------------------------

def works.of(+k: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ks: Ks.Same(bs, cs), h: Lo.Some.works(1n+k, vs, cs)) -> Some.reads(k, vs, bs):
  match h:
    case Tuple{+i, Tuple{+q, Tuple{+e, +a}}}:
      (Ll.Reads.works{i, q}, (e, Lm.works(i, q, vs, bs, cs, ks, a)))

# what Top reads besides
def Top(+k: Nat, +two: Nat, +j: Nat, +cs: Mm.Buffers, +sa: U32, i: La.Tops) -> Data:
  match i:
    case La.Tops{+a, +o0, +o1, +wa, +ph}:
      Gc.And(A.Areas.fine(To.Areas(Y.Halves(two), a)), Gc.And({U32.is_ne(sa, 0) == True{} : Bool}, V.All(To.Words(1n+j, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), Ln.Start(1n+k, two), cs)))

def works(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +st: Stands(k, two, j, id, cs, v, ly, cl), +hd: Lt.Heard, +x: U32, +own: Nat, +rc: Lo.Record(cs, id, b, Lt.Heard.word(hd), y, lf, t), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +ne: {Nat.is_eq(own, id) == False{} : Bool}, +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == False{} : Bool}, +i: La.Tops, +tp: Top(k, two, j, cs, sa, i)) -> Some.reads(k, vs, bs):
  match d fs st i tp:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{_, Tuple{Tuple{_, Tuple{+hg, +ha}}, _}}} Tuple{+hp, Tuple{+hf, +hw}} Tuple{+vw, Tuple{Tuple{Tuple{+h8, +h17}, Tuple{Tuple{+a20, +a44}, Tuple{+hi, Tuple{+sp, Tuple{+no, _}}}}}, Tuple{+re, Tuple{+wh, +fine}}}} La.Tops{+a, +o0, +o1, +wa, +ph} Tuple{+ft, Tuple{+s0, +tw}}:
      works.of(k, vs, bs, cs, ks, Lo.works(k, two, tn, b, p, j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Tk.Val(v, two, 45), f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, vs, cs, v, en, sl, not.first(k, sl), Fa.sets(k, two, tn, b, p, j, vs, bs, cs, v, ks, hp, vw, a20, a44, d), Nr.fits(ly, cl, cs, id, re, wh, sp), Fa.said(two, b, cs, G.At.pieces(), p, hp), Fa.said(two, b, cs, G.At.free.said(), f, hf), Lm.board(two, 1n+k, b, bw, e, xs, vs, cs, bs, Ks.flip(bs, cs, ks), bo), hw, rc, sm, vw, hs, h8, h17, hi, ho, hx, Nr.fits(ly, cl, cs, own, re, wh, so), Nr.apart(ly, cl, id, own, turned(own, id, ne), fine, sp, so), a, o0, o1, wa, ph, hg, ha, ft, nw, nx, s0, tw, ly, cl, re, wh, no))
