import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/calls.bend as Nc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_left_found.bend as Lf
import ./lanes_takes_on.bend as Tk
import ./lanes_told_entries.bend as Te

# The words of a lane that left, from the state
# =============================================
#
# A lane whose link 17 is 4 has its task still (N.Task.leaves of ./lanes_now.bend), or somebody has given the offer up (N.Lane.gone). Both give Left of ./lanes_left_found.bend.

# Nobody has the task any more
# ----------------------------

# there is nothing in the record, in both banks
def Nothing(+bs: Mm.Buffers, +id: Nat) -> Data:
  Gc.And(S.Note.is(bs, id, 2, 0), S.Note.is(bs, id, 3, 0))

def gone(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +owns: List<&2, Nat>, +wants: List<&2, Nat>, +said: List<&2, Nat>, h: N.Lane.gone(two, v, bs, notes, owns, wants, said)) -> Hp.Ex(Nat, j => Hp.Ex(Nat, id => Gc.And(Lf.Left(bs, v, two, notes, j, id), Nothing(bs, id)))):
  match h:
    case Tuple{+a17, Tuple{_, Tuple{+id, Tuple{+k, Tuple{+h8, Tuple{+a20, Tuple{+ai, Tuple{+sp, Tuple{_, Tuple{_, Tuple{+no, Tuple{_, Tuple{+fl, Tuple{+a44, +en}}}}}}}}}}}}}}:
      (k, (id, (((h8, a17), ((a20, a44), (ai, (sp, (en, fl))))), no)))

# The task is there
# -----------------

# the words 6 and 7: b is the bank that says it
def flags(b: Bool, +bs: Mm.Buffers, +id: Nat, h: S.Note.is(bs, id, U32.add(6, Me.Bit(b)), 1), g: S.Note.is(bs, id, U32.add(6, N.Other(Me.Bit(b))), 0)) -> Gc.And(N.Flag.right(bs, id, 6), N.Flag.right(bs, id, 7)):
  match b h g:
    case True{} +h +g:
      (Inl{g}, Inr{h})
    case False{} +h +g:
      (Inr{h}, Inl{g})

def note(+v: Mm.Buffers, +bs: Mm.Buffers, +l: Nat, +two: Nat, +id: Nat, +i: U32, +x: U32, vw: S.View.of(bs, l, two, v), h: S.Note.is(v, id, i, x)) -> S.Note.is(bs, id, i, x):
  Tk.other(v, bs, l, two, U32.add(Ls.At(id), i), x, vw, h)

# what Left.at says of the word 6 + b
def left.says(+c: S.Cells, +v: Mm.Buffers, +b: U32, +w: S.Own, +l: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, h: N.Left.at(c, v, b, S.Task{Some{w}, S.Hand.leaves{l}, S.Point.waits{id, o, r, fs}, es})) -> S.Note.is(v, id, U32.add(6, b), 1):
  match c w h:
    case S.Cells{+m, +shown, +notes, +ss} S.Own{+own, S.Offer{_, +ob}, +ofs} Tuple{_, Tuple{_, Tuple{+a, _}}}:
      a

def spots(+v: Mm.Buffers, +two: Nat, +w: S.Own, +es: List<&2, S.Entry>, +id: Nat, h: N.Waits.at(v, two, Some{w}, es, id)) -> Gc.And(Gc.Le(2n+List.length(&2, S.Entry, es), 8n), S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(1n+List.length(&2, S.Entry, es)))), S.Bytes(id))):
  match h:
    case Tuple{Tuple{+a, _}, Tuple{_, Tuple{_, Tuple{+b, _}}}}:
      (a, b)

def lane(+g: N.Prog, +l: Nat, +w: S.Own, +es: List<&2, S.Entry>, +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.leaves(g, l, Some{w}, es, r, fs, id, cs, s, v)) ->
    Gc.And(S.Link.is(v, N.Prog.two(g), 17, 4), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 20, Gr.U(2n+List.length(&2, S.Entry, es))), S.Link.is(v, N.Prog.two(g), 44, Gr.U(2n+List.length(&2, S.Entry, es)))), N.Waits.at(v, N.Prog.two(g), Some{w}, es, id))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a17, Tuple{_, Tuple{Tuple{+a20, Tuple{+a44, _}}, +wa}}}}}}}}}}}:
      (a17, ((a20, a44), wa))

def there.of(+g: N.Prog, +b: Bool, +l: Nat, +w: S.Own, +es: List<&2, S.Entry>, +id: Nat, +cs: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(bs, l, N.Prog.two(g), v), +sp: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), +rs: S.Records.at(es, cs), +f1: S.Note.is(v, id, U32.add(6, Me.Bit(b)), 1), +f0: S.Note.is(v, id, U32.add(6, N.Other(Me.Bit(b))), 0),
    +a17: S.Link.is(v, N.Prog.two(g), 17, 4), +a20: S.Link.is(v, N.Prog.two(g), 20, Gr.U(2n+List.length(&2, S.Entry, es))), +a44: S.Link.is(v, N.Prog.two(g), 44, Gr.U(2n+List.length(&2, S.Entry, es))), +wa: N.Waits.at(v, N.Prog.two(g), Some{w}, es, id), sx: Gc.And(Gc.Le(2n+List.length(&2, S.Entry, es), 8n), S.Link.is(v, N.Prog.two(g), Gr.U(Nat.add(64n, Nat.double(1n+List.length(&2, S.Entry, es)))), S.Bytes(id)))) ->
      Lf.Left(bs, v, N.Prog.two(g), N.Cells.notes(cs), 1n+List.length(&2, S.Entry, es), id):
  match sx:
    case Tuple{+h8, +ai}:
      +two = N.Prog.two(g)
      ((h8, a17), ((a20, a44), (ai, (sp, (Te.waits(v, two, w, es, id, cs, sp, rs, wa), flags(b, bs, id, note(v, bs, l, two, id, U32.add(6, Me.Bit(b)), 1, vw, f1), note(v, bs, l, two, id, U32.add(6, N.Other(Me.Bit(b))), 0, vw, f0)))))))

def parts(+g: N.Prog, +b: Bool, +l: Nat, +w: S.Own, +es: List<&2, S.Entry>, +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +bs: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(bs, l, N.Prog.two(g), v), +sp: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), +rs: S.Records.at(es, cs), +f1: S.Note.is(v, id, U32.add(6, Me.Bit(b)), 1), +f0: S.Note.is(v, id, U32.add(6, N.Other(Me.Bit(b))), 0),
    h: Gc.And(S.Link.is(v, N.Prog.two(g), 17, 4), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 20, Gr.U(2n+List.length(&2, S.Entry, es))), S.Link.is(v, N.Prog.two(g), 44, Gr.U(2n+List.length(&2, S.Entry, es)))), N.Waits.at(v, N.Prog.two(g), Some{w}, es, id)))) -> Lf.Left(bs, v, N.Prog.two(g), N.Cells.notes(cs), 1n+List.length(&2, S.Entry, es), id):
  match h:
    case Tuple{+a17, Tuple{Tuple{+a20, +a44}, +wa}}:
      there.of(g, b, l, w, es, id, cs, bs, v, vw, sp, rs, f1, f0, a17, a20, a44, wa, spots(v, N.Prog.two(g), w, es, id, wa))

# who works for no offer does not leave
def no.own(+c: S.Cells, +v: Mm.Buffers, +b: U32, +l: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, h: N.Left.at(c, v, b, S.Task{None{}, S.Hand.leaves{l}, S.Point.waits{id, o, r, fs}, es})) -> Empty:
  match c h:
    case S.Cells{_, _, _, _} h:
      h

# LEMMA. b: the bank in which the lane said that it leaves
def there(+g: N.Prog, +b: Bool, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, own: Maybe<&2, S.Own>, +l: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>, h: N.Task.leaves(g, Me.Bit(b), e, said, cs, bs, S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, r, fs}, es})) ->
    Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), Lf.Left(bs, v, N.Prog.two(g), N.Cells.notes(cs), 1n+List.length(&2, S.Entry, es), id)))):
  match own h:
    case None{} Tuple{_, Tuple{_, Tuple{+v, Tuple{_, Tuple{_, Tuple{Tuple{+la, _}, _}}}}}}:
      Empty.absurd(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), Lf.Left(bs, v, N.Prog.two(g), N.Cells.notes(cs), 1n+List.length(&2, S.Entry, es), id)))), no.own(cs, v, Me.Bit(b), l, id, o, r, fs, es, la))
    case Some{+w} Tuple{+re, Tuple{+rs, Tuple{+v, Tuple{+vw, Tuple{Tuple{+ep, _}, Tuple{Tuple{+la, +f0}, Tuple{+s, Tuple{_, +ll}}}}}}}}:
      (v, (vw, (ep, parts(g, b, l, w, es, r, fs, id, cs, s, bs, v, vw, Te.spot.of(cs, id, S.Offer.frame(o), fs, re), rs, left.says(cs, v, Me.Bit(b), w, l, id, o, r, fs, es, la), f0, lane(g, l, w, es, r, fs, id, cs, s, v, ll)))))
