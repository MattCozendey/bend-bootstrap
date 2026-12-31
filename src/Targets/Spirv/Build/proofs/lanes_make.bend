# lanes: the pieces come, in the state of all lanes
# =================================================
#
# Pieces.make of ../../Machine/group.bend joins the state of lanes_now.bend: from the first lane alone after a collection to N.Check.now with the mode many. The words are those of ../../Machine/proofs/pieces_text.bend, the
# memory is lanes_checkpoint.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as Ar
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../tuning.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_fresh.bend as Fr
import ./lanes_areas.bend as Ae
import ./lanes_links.bend as Ln
import ./lanes_checkpoint.bend as Ck
import ./lanes_ground.bend as E
import ./lanes_make_ground.bend as Mg

# What the state has to say when there are no pieces
# --------------------------------------------------

# the words of a nursery of the first lane, when the class of the pieces is c
def Nursery.words(+c: U32) -> Nat:
  U32.to_nat(U32.shrn(G.Nursery(), U32.to_nat(c)))

# Without pieces the first lane is where it began: without a checkpoint in the nursery of one lane, else in the one that starts at the checkpoint b, which is not smaller than one of the class now
def Rested(+y: Rt.Layout, ck: Maybe<&2, Ss.Call>, +b: Nat, +c: U32, s: S.Space) -> Data:
  match ck s:
    case None{} S.Space{+start, +lim, _, _, _, _}:
      Gc.And({start == Rt.Layout.start(y) : Nat}, {lim == Rt.Layout.lim(y) : Nat})
    case Some{_} S.Space{+start, +lim, _, _, _, _}:
      Gc.And({start == b : Nat}, Gc.Le(Nat.add(Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), lim)))

# As N.Cells.real, but a place of a lane may be empty: the old space of the first lane is, when the program gets more pages for the pieces (../../Machine/proofs/pieces_case.bend, first)
def Places.low(ps: H.Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, _}, rest}:
      Gc.And(Gc.Le(4n, a), Places.low(rest))

def Cells.there(+y: Rt.Layout, +bs: Mm.Buffers, c: S.Cells) -> Data:
  match c:
    case S.Cells{_, +shown, +notes, +ss}:
      Gc.And(Gc.And(N.Places.real(shown), Gc.And(N.Places.real(notes), Places.low(S.Spaces.spans(ss, y)))),
        Hp.Ex(U32, n => Gc.And({Wr.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, U32.to_nat(U32.shrn(n, 1n))))))

# The state before
# ----------------

# the arrays as S.Arrays.at says them, with what the state says of them beside: they are a memory of arrays, and the memory has the pages of the layout at least
def Arrays.full(+y: Rt.Layout, +n: Lr.Nums, +v: Mm.Buffers, +m: H.Mem(), s: S.Space) -> Data:
  match s:
    case S.Space{_, _, _, _, +r, _}:
      Gc.And(Gc.And(Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, v), Hp.Ex(List<&2, Ar.Blk>, ds => Ah.Dir.of(m, ds))),
        Hp.Ex(Nat, p => Gc.And({Gc.Regs.end(r) == Nat.mul(p, Nt.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Ls.Counts(v, 1, 16n, p)))))

# the first lane alone, in the mode m, with its memory s in cs. b: where the checkpoint ends. c: the class of the pieces
def Alone.now(+g: N.Prog, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +b: Nat, +c: U32, +le: U32, +ep: U32, +cs: S.Cells, +s: S.Space, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Spaces.order([S.Lane{0n, s}], N.Prog.layout(g)), Cells.there(N.Prog.layout(g), bs, cs))), Gc.And(Gc.And(S.Space.at(N.Prog.nums(g), bs, s), Gc.And(N.Space.idle(N.Prog.nums(g), bs, s), Arrays.full(N.Prog.layout(g), N.Prog.nums(g), bs, S.Cells.mem(cs), s))),
    Gc.And(Gc.And(Gc.And(N.Check.at(g, q, cs, bs, ck, b), N.Check.kept(N.Prog.layout(g), ck, b, G.Mode.none(), cs)), Rested(N.Prog.layout(g), ck, b, c, s)), Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.class(), c), S.Yes(U32.is_lt(c, 4))), Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.less(), le), S.Link.is(bs, N.Prog.two(g), G.At.epoch(), ep)), S.Link.is(bs, N.Prog.two(g), G.At.last(), 0))))))

# what makes the call a checkpoint, when there is none: the old space of the lane is that of one lane, and has the n words of the call from the word a on; there is no array; and what is shown, with the old cells of the lane,
# points only to such cells
def First(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +olds: H.Spots(), +old: Nat, +top: Nat, +a: Nat, +n: Nat) -> Data:
  Gc.And({old == Rt.Layout.old(y) : Nat}, Gc.And(Gc.And(Gc.Le(Rt.Layout.old(y), a), Gc.Le(Nat.add(n, a), top)), Gc.And(H.Flat.none(m), Mg.Shut(m, shown, olds))))

# the call c goes on now: its function has the place fx, and its words are at the word a of the memory, which the local fr of the machine says
def Comes.now(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +e: Hp.Eng, +m: H.Mem(), +r: Gc.Regs, +olds: H.Spots(), +shown: H.Spots(), +old: Nat, +fr: Nat, +fx: U32, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(List<&2, Nt.Wd>, ws => Gc.And(Ls.Has(N.Prog.nums(g), Nt.Wd.adr{a}, bs, 0, fr), Gc.And(Lr.Place.at(N.Prog.nums(g), Ss.Call.fn(c), fx), Gc.And({ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), m, a) : List<&2, Nt.Wd>},
    Gc.And(Ss.Here.tight(q, Ss.Here{m, r, e, Nil{}, olds}), Gc.And(Ss.Here.all(Ss.Here{m, r, e, Nil{}, olds}, Ss.Call.trees(c), ws), Gc.And(N.Call.goes(c), First(N.Prog.layout(g), m, shown, olds, old, E.Regs.top(r), a, List.length(&2, Nt.Wd, ws))))))))))

# With a checkpoint only the machine has to say such a word: the first lane has its nursery and its old space behind the checkpoint then, so its memory is not that of one lane, of which Ss.Here speaks
def Comes.if(ck: Maybe<&2, Ss.Call>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +e: Hp.Eng, +m: H.Mem(), +r: Gc.Regs, +olds: H.Spots(), +shown: H.Spots(), +old: Nat, +fr: Nat, +fx: U32, +bs: Mm.Buffers) -> Data:
  match ck:
    case None{}:
      Comes.now(g, q, c, e, m, r, olds, shown, old, fr, fx, bs)
    case Some{_}:
      Hp.Ex(Nat, a => Ls.Has(N.Prog.nums(g), Nt.Wd.adr{a}, bs, 0, fr))

# The state after
# ---------------

# the checkpoint that there is then
def Check.next(ck: Maybe<&2, Ss.Call>, c: Ss.Call) -> Ss.Call:
  match ck:
    case None{}:
      c
    case Some{d}:
      d

# the first page of the pieces, for an old space that ends at the word top
def Page.of(+top: Nat) -> U32:
  Pt.Up(S.Bytes(top))

# each of the k pieces from the page p on is a note, for the lane 1 + l
def Pieces.noted(k: Nat, +l: Nat, +p: U32, +c: U32, +notes: H.Spots()) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+j:
      Gc.And(N.Notes.have(notes, N.Piece.spot(l, p, c)), Pieces.noted(j, 1n+l, p, c, notes))

# the pieces are there, and the lanes may come. s: the memory of the first lane
def Pieces.now(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +p: U32, +k: U32, +cl: U32, +cs: S.Cells, +s: S.Space, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), cs), Gc.And(N.Spaces.order([S.Lane{0n, s}], N.Prog.layout(g)), Cells.there(N.Prog.layout(g), bs, cs))), Gc.And(Gc.And(S.Space.at(N.Prog.nums(g), bs, s), Arrays.full(N.Prog.layout(g), N.Prog.nums(g), bs, S.Cells.mem(cs), s)),
    Gc.And(N.Check.now(g, q, cs, bs, G.Mode.many(), Some{c}), Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.many()), N.Pieces.are(bs, N.Prog.two(g), G.Mode.many(), p, k, cl)), Pieces.noted(U32.to_nat(k), 0n, p, cl, N.Cells.notes(cs))))))

def Piece.words(+c: U32) -> Nat:
  Nat.mul(N.Piece.pages(c), N.Page.words())

def First.word(+p: U32) -> Nat:
  Nat.mul(U32.to_nat(p), N.Page.words())

# the memory of the first lane behind the pieces. k: how many there are; k0: Slack(); e: the end of the pages that the program uses
def Behind(+y: Rt.Layout, +base: Nat, +p: U32, +k: U32, +c: U32, +e: Nat, +next: Nt.Wd) -> S.Space:
  Ck.After(y, U32.to_nat(G.Slack()), base, U32.to_nat(k), First.word(p), Piece.words(c), Nursery.words(c), e, next)

def Cells.next(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +olds: H.Spots(), +base: Nat, +p: U32, +k: U32, +c: U32, +e: Nat, +next: Nt.Wd) -> S.Cells:
  Ck.Cells.made(y, m, shown, notes, olds, U32.to_nat(G.Slack()), base, U32.to_nat(k), First.word(p), Piece.words(c), Nursery.words(c), e, next)

# there is memory for the pieces: pg pages are there
def Fits(+top: Nat, +w: U32, +le: U32, +ep: U32, +cl: U32, +pg: U32) -> Data:
  Gc.And({U32.is_ne(Pt.Most(w, le, ep), 0) == True{} : Bool}, {U32.is_ge(pg, Pt.Need(Page.of(top), cl, Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool})

def Fix.layout(q: Ss.Fix) -> Rt.Layout:
  match q:
    case Ss.Fix{y, _, _, _, _}:
      y

# what there is after the run
def Makes.done(+g: N.Prog, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +cl: U32, +le: U32, +ep: U32, +w: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +base: Nat, +top: Nat, +olds: H.Spots(), +next: Nt.Wd, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32) -> Type:
  Sigma<&2, &2, List<&2, U32>, ws => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, Nat, e2 => Gc.And({Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, Pieces.now(g, q, Check.next(ck, c), Page.of(top), Pt.Most(w, le, ep), cl, Cells.next(N.Prog.layout(g), m, shown, notes, olds, base, Page.of(top), Pt.Most(w, le, ep), cl, e2, next), Behind(N.Prog.layout(g), base, Page.of(top), Pt.Most(w, le, ep), cl, e2, next), cs))>>>

# STATEMENT. The first lane is alone, has just collected, and there is memory for the pieces: they are there after Pieces.make, and the call c, which goes on now, is the checkpoint when there was none. fp, pd: the variables of the
# machine that say where the frame of the call is. The layout is that of the module
def Makes.of(+g: N.Prog, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, +b: Nat, +cl: U32, +le: U32, +ep: U32, +w: U32, +pg: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e: Hp.Eng, +fr: Nat, +fp: U32, +pd: U32, +fx: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +v: Mm.Buffers) -> Type:
  {Fix.layout(q) == N.Prog.layout(g) : Rt.Layout} -> Sw.Small(N.Prog.two(g)) -> S.View.of(bs, 0n, N.Prog.two(g), v) -> Ae.Framed(N.Prog.two(g), fr, 1n) -> {U32.add(fp, U32.add(pd, 6)) == Gr.U(fr) : U32} -> Le.Room(vs) -> Le.Has.all(V.Un(Pt.Facts(0, fp, pd, fx, w, Pt.Piece.of(cl)), Ln.Areas(Ln.Halves(N.Prog.two(g)))), vs) -> {Me.Read(bs, 0, G.Pages.all()) == Some{pg} : Maybe<&2, U32>} -> Alone.now(g, q, ck, b, cl, le, ep, S.Cells{m, shown, notes, [S.Lane{0n, Ck.Before(hp, lim, base, old, hp, from, to, top, full, end, next, olds)}]}, Ck.Before(hp, lim, base, old, hp, from, to, top, full, end, next, olds), bs) -> Comes.if(ck, g, q, c, e, m, Gc.Regs{hp, lim, from, to, top, full, end, next}, olds, shown, old, fr, fx, bs) -> Fits(top, w, le, ep, cl, pg) -> Makes.done(g, q, ck, c, cl, le, ep, w, m, shown, notes, base, top, olds, next, vs, bs, n)

def Makes() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+ck: Maybe<&2, Ss.Call> -> @+c: Ss.Call -> @+b: Nat -> @+cl: U32 -> @+le: U32 -> @+ep: U32 -> @+w: U32 -> @+pg: U32 -> @+m: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+lim: Nat -> @+base: Nat -> @+old: Nat -> @+hp: Nat -> @+from: Nt.Wd -> @+to: Nt.Wd -> @+top: Nat -> @+full: Nat -> @+end: Nat -> @+next: Nt.Wd -> @+olds: H.Spots() -> @+e: Hp.Eng -> @+fr: Nat -> @+fp: U32 -> @+pd: U32 -> @+fx: U32 -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+n: U32 -> @+v: Mm.Buffers -> {N.Prog.layout(g) == Tu.layout() : Rt.Layout} -> Makes.of(g, q, ck, c, b, cl, le, ep, w, pg, m, shown, notes, lim, base, old, hp, from, to, top, full, end, next, olds, e, fr, fp, pd, fx, vs, bs, n, v)
