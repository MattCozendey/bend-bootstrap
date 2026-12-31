# What a lane that leaves finds
# =============================
#
# ./lanes_left_reads.bend says that the lane reads what its pass needs. The state after the turn needs more: which of the outcomes it is, and what the record and the own work say. Found keeps it. waits, rests and works take what the
# lemmas of that name there take.

import Base
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/left_rests.bend as Lr
import ./lanes_kept_same.bend as Ks
import ./lanes_left_again.bend as La
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lf
import ./lanes_left_owned.bend as Lo
import ./lanes_left_pass.bend as Lp
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_left_reads.bend as Ld

def Xs() -> Data:
  List<&2, U32>

def Start(+v: Mm.Buffers, +sa: U32) -> Data:
  {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}

# there is no result
def None.found(+id: Nat, +b: Bool, +cs: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, sa => Hp.Ex(Bool, lf => Hp.Ex(U32, t => Hp.Ex(U32, y => Gc.And(Start(v, sa), Lf.Record(cs, id, b, y, lf, t))))))

# the lane works again, for x: whether somebody needs its own work. i: what its memory says
def Again(+k: Nat, +two: Nat, +j: Nat, +cs: Mm.Buffers, +sa: U32, +hd: Lt.Heard, +x: U32) -> Data:
  Gc.And(Lg.Now(hd), Gc.And({U32.is_ne(x, 0) == False{} : Bool}, Hp.Ex(La.Tops, i => Ld.Top(k, two, j, cs, sa, i))))

# there is one, or there never will be: hd. own: the own work
def Some.found(+k: Nat, +two: Nat, +j: Nat, +id: Nat, +b: Bool, +cs: Mm.Buffers, +v: Mm.Buffers, +cl: S.Cells) -> Data:
  Hp.Ex(U32, sa => Hp.Ex(Bool, lf => Hp.Ex(U32, t => Hp.Ex(U32, y => Hp.Ex(Lt.Heard, hd => Hp.Ex(U32, x => Hp.Ex(Nat, own => Gc.And(Gc.And(Start(v, sa), Lo.Record(cs, id, b, Lt.Heard.word(hd), y, lf, t)),
    Gc.And(Gc.And(S.Link.is(v, two, 102, S.Bytes(own)), Gc.And(S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x), Gc.And(Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), {Nat.is_eq(own, id) == False{} : Bool}))), Gc.Alt(Gc.And(Lg.Now(hd), {U32.is_ne(x, 0) == True{} : Bool}), Again(k, two, j, cs, sa, hd, x)))))))))))

def Found(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells) -> Data:
  Gc.Alt(None.found(id, b, cs, v), Some.found(k, two, j, id, b, cs, v, cl))

def waits(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +rc: Lf.Record(cs, id, b, y, lf, t)) -> None.found(id, b, cs, v):
  (sa, (lf, (t, (y, (hs, rc)))))

def rests(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +hd: Lt.Heard, +x: U32, +own: Nat, +rc: Lo.Record(cs, id, b, Lt.Heard.word(hd), y, lf, t), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +ne: {Nat.is_eq(own, id) == False{} : Bool}, +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == True{} : Bool}) -> Found(k, two, tn, b, p, f, w, j, id, bw, e, xs, vs, bs, cs, v, ly, cl):
  Inr{(sa, (lf, (t, (y, (hd, (x, (own, ((hs, rc), ((ho, (hx, (so, ne))), Inl{(nw, nx)})))))))))}

def works(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +hd: Lt.Heard, +x: U32, +own: Nat, +rc: Lo.Record(cs, id, b, Lt.Heard.word(hd), y, lf, t), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +ne: {Nat.is_eq(own, id) == False{} : Bool}, +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == False{} : Bool}, +i: La.Tops, +tp: Ld.Top(k, two, j, cs, sa, i)) -> Found(k, two, tn, b, p, f, w, j, id, bw, e, xs, vs, bs, cs, v, ly, cl):
  Inr{(sa, (lf, (t, (y, (hd, (x, (own, ((hs, rc), ((ho, (hx, (so, ne))), Inr{(nw, (nx, (i, tp)))})))))))))}
