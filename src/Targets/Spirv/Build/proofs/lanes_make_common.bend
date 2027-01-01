# lanes: Pieces.make joins the state: what does not depend on the checkpoint
# =========================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/slide_word.bend as Sj
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_show.bend as Sh
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_words.bend as Mw
import ./lanes_make_places.bend as Mp
import ./lanes_make_regs.bend as Mr
import ./lanes_make_space.bend as Ms
import ./lanes_make.bend as Mk
import ./lanes_make_links.bend as Ml
import ./lanes_make_memory.bend as Mx
import ./lanes_checkpoint.bend as Ck
import ./lanes_checkpoint_proof.bend as Cp
import ./lanes_fresh.bend as Fr
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ../../tuning.bend as Tu
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Shared/proofs/u32.bend as U321
import ./lanes_clean_code.bend as Cc
import ../../../../Shared/proofs/numop.bend as Q
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/turn.bend as Tn
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/spares.bend as Sp

def page.nat(+top: Nat, +near: Mn.Near(top)) -> {U32.to_nat(Mk.Page.of(top)) == Mn.Pages(top) : Nat}:
  %Equal.sym(U32, Mk.Page.of(top), Gr.U(Mn.Pages(top)), Mn.up(top, near)) : {U32.to_nat(_) == Mn.Pages(top) : Nat}
  Mn.small.to(Mn.Pages(top), Mn.pages.most(top, near))

def first.word(+top: Nat, +near: Mn.Near(top)) -> {Mk.First.word(Mk.Page.of(top)) == Mn.W(Mn.Pages(top)) : Nat}:
  Equal.cong(Nat, Nat, x => Mn.W(x), U32.to_nat(Mk.Page.of(top)), Mn.Pages(top), page.nat(top, near))

def nursery(+cl: U32, +hc: Mn.Class(cl)) -> {N.Nursery.words(cl) == Mn.W(Mn.Nursery.pages(cl)) : Nat}:
  Equal.trans(Nat, N.Nursery.words(cl), Mn.T(13n, Mn.Nursery.pages(cl)), Mn.W(Mn.Nursery.pages(cl)), Mn.nursery.words(cl, hc), Equal.sym(Nat, Mn.W(Mn.Nursery.pages(cl)), Mn.T(13n, Mn.Nursery.pages(cl)), Fm.mul.times2(13n, Mn.Nursery.pages(cl))))

# LEMMA: the memory of the statement, in pages
def behind(+w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +base: Nat, +p2: Nat, +next: Nt.Wd, +near: Mn.Near(top), +hc: Mn.Class(cl)) -> {Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(p2), next) == Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), p2, next) : S.Space}:
  %Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), first.word(top, near)) : {Ck.After(Tu.layout(), U32.to_nat(G.Slack()), base, U32.to_nat(Pt.Most(w, le, ep)), _, Mk.Piece.words(cl), N.Nursery.words(cl), Mn.W(p2), next) == Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), p2, next) : S.Space}
  %Equal.sym(Nat, N.Nursery.words(cl), Mn.W(Mn.Nursery.pages(cl)), nursery(cl, hc)) : {Ck.After(Tu.layout(), U32.to_nat(G.Slack()), base, U32.to_nat(Pt.Most(w, le, ep)), Mn.W(Mn.Pages(top)), Mk.Piece.words(cl), _, Mn.W(p2), next) == Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), p2, next) : S.Space}
  %Equal.sym(Nat, Fr.Pieces.end(U32.to_nat(Pt.Most(w, le, ep)), Mn.W(Mn.Pages(top)), Mn.W(N.Piece.pages(cl))), Mn.W(Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), Mn.end.is(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))) : {Sh.Space.empty(U32.to_nat(G.Slack()), _, Nat.sub(Nat.add(Mn.W(Mn.Nursery.pages(cl)), _), 64n), base, Nat.add(Mn.W(Mn.Nursery.pages(cl)), _), Mn.W(p2), next) == Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), p2, next) : S.Space}
  %Mn.words.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))) : {Sh.Space.empty(U32.to_nat(G.Slack()), Mn.W(Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), Nat.sub(_, 64n), base, _, Mn.W(p2), next) == Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), p2, next) : S.Space}
  {==}

def cells(+w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +olds: H.Spots(), +base: Nat, +p2: Nat, +next: Nt.Wd, +near: Mn.Near(top), +hc: Mn.Class(cl)) -> {Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(p2), next) == S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(U32.to_nat(Pt.Most(w, le, ep)), Mn.W(Mn.Pages(top)), Mn.W(N.Piece.pages(cl))), notes), [S.Lane{0n, Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), p2, next)}]} : S.Cells}:
  %Equal.sym(S.Space, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(p2), next), Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), p2, next), behind(w, cl, le, ep, top, base, p2, next, near, hc)) : {S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(U32.to_nat(Pt.Most(w, le, ep)), Mk.First.word(Mk.Page.of(top)), Mk.Piece.words(cl)), notes), [S.Lane{0n, _}]} == S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(U32.to_nat(Pt.Most(w, le, ep)), Mn.W(Mn.Pages(top)), Mn.W(N.Piece.pages(cl))), notes), [S.Lane{0n, Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), p2, next)}]} : S.Cells}
  %Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), first.word(top, near)) : {S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(U32.to_nat(Pt.Most(w, le, ep)), _, Mk.Piece.words(cl)), notes), [S.Lane{0n, Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), p2, next)}]} == S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(U32.to_nat(Pt.Most(w, le, ep)), Mn.W(Mn.Pages(top)), Mn.W(N.Piece.pages(cl))), notes), [S.Lane{0n, Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), p2, next)}]} : S.Cells}
  {==}

def whole(+w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +near: Mn.Near(top), +hc: Mn.Class(cl)) -> {Nat.add(N.Nursery.words(cl), Fr.Pieces.end(U32.to_nat(Pt.Most(w, le, ep)), Mk.First.word(Mk.Page.of(top)), Mk.Piece.words(cl))) == Mn.W(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))) : Nat}:
  %Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), first.word(top, near)) : {Nat.add(N.Nursery.words(cl), Fr.Pieces.end(U32.to_nat(Pt.Most(w, le, ep)), _, Mk.Piece.words(cl))) == Mn.W(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))) : Nat}
  %Equal.sym(Nat, N.Nursery.words(cl), Mn.W(Mn.Nursery.pages(cl)), nursery(cl, hc)) : {Nat.add(_, Fr.Pieces.end(U32.to_nat(Pt.Most(w, le, ep)), Mn.W(Mn.Pages(top)), Mk.Piece.words(cl))) == Mn.W(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))) : Nat}
  %Equal.sym(Nat, Fr.Pieces.end(U32.to_nat(Pt.Most(w, le, ep)), Mn.W(Mn.Pages(top)), Mn.W(N.Piece.pages(cl))), Mn.W(Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), Mn.end.is(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))) : {Nat.add(Mn.W(Mn.Nursery.pages(cl)), _) == Mn.W(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))) : Nat}
  Equal.sym(Nat, Mn.W(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), Nat.add(Mn.W(Mn.Nursery.pages(cl)), Mn.W(Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), Mn.words.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))))

def top.word(+top: Nat, +near: Mn.Near(top)) -> Gc.Le(top, Mn.W(Mn.Pages(top))):
  %Equal.sym(Nat, Mn.W(Mn.Pages(top)), Mn.T(13n, Mn.Pages(top)), Fm.mul.times2(13n, Mn.Pages(top))) : Gc.Le(top, _)
  Mn.behind(top)

def pieces.some(+c: U32, h: Mn.Class(c)) -> Gc.Le(1n, N.Piece.pages(c)):
  match h:
    case Inl{e}:
      %Equal.sym(U32, c, 0, e) : Gc.Le(1n, N.Piece.pages(_))
      {==}
    case Inr{Inl{e}}:
      %Equal.sym(U32, c, 1, e) : Gc.Le(1n, N.Piece.pages(_))
      {==}
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, c, 2, e) : Gc.Le(1n, N.Piece.pages(_))
      {==}
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, c, 3, e) : Gc.Le(1n, N.Piece.pages(_))
      {==}

# what the numbers are. p0: the pages that the program used; qq: those that it has
def Known(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat) -> Data:
  Gc.And(Gc.And({Mw.X(bs, two, 0n, 24) == S.Bytes(top) : U32}, Gc.And({Mw.X(bs, two, 1n, G.At.class()) == cl : U32}, Gc.And(Gc.And({Mw.X(bs, two, 1n, G.At.less()) == le : U32}, {Mw.X(bs, two, 1n, G.At.epoch()) == ep : U32}), Gc.And(Mn.Near(top), Mn.Class(cl))))),
    Gc.And(Gc.And({Mw.X(bs, two, 0n, 28) == S.Bytes(Mn.W(p0)) : U32}, {U32.is_lt(Mw.X(bs, two, 0n, 28), Pt.End(Pt.Up(Mw.X(bs, two, 0n, 24)), Pt.Most(w, Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch())), Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.class()))) == g : Bool}), Gc.And(Mr.Room(w, cl, le, ep, top), Gc.And(Gc.Le(p0, qq), Gc.And(Gc.Le(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), qq), {Nat.is_lt(qq, Nm.n65536()) == True{} : Bool})))))

# and the pages, in the words of the machine
def Paged(+bs: Mm.Buffers, +p0: Nat, +qq: Nat) -> Data:
  Gc.And({Wr.Size(bs, 1) == Some{U32.mul(U32.from_nat(qq), 16384)} : Maybe<&2, U32>}, Gc.And(Gc.And({Me.Read(bs, 0, 32) == Some{U32.from_nat(p0)} : Maybe<&2, U32>}, {Me.Read(bs, 0, 33) == Some{0} : Maybe<&2, U32>}), Gc.And({Me.Read(bs, 0, 34) == Some{U32.from_nat(qq)} : Maybe<&2, U32>}, {Me.Read(bs, 0, 35) == Some{0} : Maybe<&2, U32>})))

def Memory(+bs: Mm.Buffers, +nn: Lr.Nums, +p0: Nat, +top: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots()) -> Data:
  Gc.And(Gc.And(S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}), Gc.And(N.Spaces.order([S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}], Tu.layout()), N.Cells.real(Tu.layout(), bs, S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}))), Gc.And(Cc.Idle(nn, bs, hp, lim, base, old, Mn.W(p0), next), Gc.And(Gc.And(Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), nn, bs), S.Arrays.zero(bs, Nt.Mem.get(m, Nt.Flat.at()))), Gc.Le(Rt.Layout.pages(Tu.layout()), p0))))

def Then(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +cs: Mm.Buffers, +nn: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots()) -> Data:
  Gc.And(Gc.And(S.Cells.fine(Tu.layout(), Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)), Gc.And(N.Spaces.order([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()), N.Cells.real(Tu.layout(), cs, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)))),
    Gc.And(Gc.And(S.Space.at(nn, cs, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)), S.Arrays.at(0n, nn, cs, m, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next))), Gc.And(N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top))), N.Spaces.pages([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()))))

# Its parts
# ---------

def nursed.of(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]})) -> Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds):
  match h:
    case ((f, _), _):
      Cp.nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, full, end, next, olds, f)

def w4.of(+hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: N.Places.real(S.Spaces.spans([S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}], Tu.layout()))) -> Gc.Le(4n, Nat.sub(base, S.Watch.words())):
  match h:
    case (a, _):
      a

def there.w4(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +bs: Mm.Buffers, h: N.Cells.real(Tu.layout(), bs, S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]})) -> Gc.Le(4n, Nat.sub(base, S.Watch.words())):
  match h:
    case (+a, _):
      w4.of(hp, lim, base, old, from, to, top, full, end, next, olds, L.snd(N.Places.real(notes), N.Places.real(S.Spaces.spans([S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}], Tu.layout())), Mx.real.split(notes, S.Spaces.spans([S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}], Tu.layout()), L.snd(N.Places.real(shown), N.Places.real(Ap.app(notes, S.Spaces.spans([S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}], Tu.layout()))), Mx.real.split(shown, Ap.app(notes, S.Spaces.spans([S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}], Tu.layout())), a)))))

def done.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +cs: Mm.Buffers, h: Ms.After(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, cs)) -> Mw.Done(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, Pt.Piece.of(cl), cs):
  match h:
    case (_, (d, _)):
      d

def order.of(+hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), od: N.Spaces.order([S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}], Tu.layout())) -> Gc.And(Gc.Le(base, hp), Gc.Le(Sh.Near(Tu.layout(), lim), old)):
  match od:
    case ((a, b), _):
      (a, b)

def then.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +cs: Mm.Buffers, +nn: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +af: Ms.After(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, cs), +al: V.All(Mw.Next(p, g, x0, fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 23), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 27), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide())), Ln.Areas(Ln.Halves(two)), 0, cs), kn: Known(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq), pd2: Paged(bs, p0, qq), me: Memory(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds), ns: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds)) -> Then(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds):
  match kn pd2 me ns:
    case Tuple{(+e24, (+ecl, ((+ele, +eep), (+near, +hc)))), ((+e28, +eg), (+ro, (+a, (+hq, +b))))} Tuple{+c, ((+d1, +d2), (+d3, +d4))} Tuple{(+fine, (+od, +wa)), (idle, (arrs, lpy))} Tuple{_, (+l2, (+l3, (+ag, _)))}:
      +hp0 = {K.le.trans(p0, qq, U32.to_nat(65535), a, Mx.q.most(qq, b)) : Gc.Le(p0, U32.to_nat(65535))}
      +gr = {Mr.grown(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, e24, ecl, ele, eep, near, hc, p0, ro, hp0, e28, eg) : Gc.Le(Mn.W(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)))}
      +w4 = {there.w4(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, bs, wa) : Gc.Le(4n, Nat.sub(base, S.Watch.words()))}
      +e1 = {Mw.others(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, Pt.Piece.of(cl), cs, 1, done.of(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, af), {==}) : {Mm.Buffers.at(cs, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}}
      +tw = {top.word(top, near) : Gc.Le(top, Mn.W(Mn.Pages(top)))}
      +tb = {(%Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), first.word(top, near)) : Gc.Le(top, _); tw) : Gc.Le(top, Mk.First.word(Mk.Page.of(top)))}
      +sn = {(%Equal.sym(Nat, N.Nursery.words(cl), Mn.W(Mn.Nursery.pages(cl)), nursery(cl, hc)) : Gc.Le(64n, _); Mr.whole64(Mn.Nursery.pages(cl), Mr.nursery.some(cl, hc))) : Gc.Le(64n, N.Nursery.words(cl))}
      +ne = {(%Equal.sym(Nat, Nat.add(N.Nursery.words(cl), Fr.Pieces.end(U32.to_nat(Pt.Most(w, le, ep)), Mk.First.word(Mk.Page.of(top)), Mk.Piece.words(cl))), Mn.W(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), whole(w, cl, le, ep, top, near, hc)) : Gc.Le(_, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top))); gr) : Gc.Le(Nat.add(N.Nursery.words(cl), Fr.Pieces.end(U32.to_nat(Pt.Most(w, le, ep)), Mk.First.word(Mk.Page.of(top)), Mk.Piece.words(cl))), Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)))}
      +md = {Cp.made()(Tu.layout())(U32.to_nat(G.Slack()))(m)(shown)(notes)(hp)(lim)(base)(old)(hp)(from)(to)(top)(full)(end)(next)(olds)(U32.to_nat(Pt.Most(w, le, ep)))(Mk.First.word(Mk.Page.of(top)))(Mk.Piece.words(cl))(N.Nursery.words(cl))(Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)))(fine)(od)(w4)(tb)(sn)(ne) : Gc.And(S.Cells.fine(Tu.layout(), Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)), Gc.And(N.Spaces.order([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()), N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top)))))}
      +or = {order.of(hp, lim, base, old, from, to, top, full, end, next, olds, od) : Gc.And(Gc.Le(base, hp), Gc.Le(Sh.Near(Tu.layout(), lim), old))}
      +bh = {L.fst(Gc.Le(base, hp), Gc.Le(Sh.Near(Tu.layout(), lim), old), or) : Gc.Le(base, hp)}
      +bo = {K.le.trans(base, hp, old, bh, K.le.trans(hp, Sh.Near(Tu.layout(), lim), old, l3, L.snd(Gc.Le(base, hp), Gc.Le(Sh.Near(Tu.layout(), lim), old), or))) : Gc.Le(base, old)}
      +nb = {K.le.trans(base, old, Mn.T(13n, U32.to_nat(65535)), bo, K.le.trans(old, top, Mn.T(13n, U32.to_nat(65535)), Ap.aged.le(olds, old, top, Gc.Wd.place(from), ag), near)) : Mn.Near(base)}
      ((L.fst(S.Cells.fine(Tu.layout(), Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)), Gc.And(N.Spaces.order([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()), N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top)))), md), (L.fst(N.Spaces.order([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()), N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top))), L.snd(S.Cells.fine(Tu.layout(), Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)), Gc.And(N.Spaces.order([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()), N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top)))), md)),
          (%Equal.sym(S.Cells, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next), S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(U32.to_nat(Pt.Most(w, le, ep)), Mn.W(Mn.Pages(top)), Mn.W(N.Piece.pages(cl))), notes), [S.Lane{0n, Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), Mr.Pages.next(g, p0, w, cl, le, ep, top), next)}]}, cells(w, cl, le, ep, top, m, shown, notes, olds, base, Mr.Pages.next(g, p0, w, cl, le, ep, top), next, near, hc)) : N.Cells.real(Tu.layout(), cs, _);
           Mx.places(m, shown, notes, olds, old, top, Gc.Wd.place(from), U32.to_nat(G.Slack()), base, Mn.Pages(top), U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Nursery.pages(cl), Mr.Pages.next(g, p0, w, cl, le, ep, top), next, qq, cs, bs, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds), Equal.trans(Maybe<&2, U32>, Wr.Size(cs, 1), Wr.Size(bs, 1), Some{U32.mul(U32.from_nat(qq), 16384)}, Ms.size.same(bs, cs, 1, e1), c), c, b, wa, ag, w4, bo, tw, pieces.some(cl, hc), gr, Mr.next.most(g, p0, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), qq, a, hq), Mr.over(w, cl, le, ep, top, hc))))),
        (((%Equal.sym(S.Space, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next), Mx.Bare(U32.to_nat(G.Slack()), base, Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), Mn.Nursery.pages(cl), Mr.Pages.next(g, p0, w, cl, le, ep, top), next), behind(w, cl, le, ep, top, base, Mr.Pages.next(g, p0, w, cl, le, ep, top), next, near, hc)) : S.Space.at(nn, cs, _); Ms.space(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, e24, ecl, ele, eep, near, hc, cs, af, al, nn, hp, lim, base, old, next, p0, ro, hp0, e28, idle, nb)),
            (Ms.arrays(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, af, nn, Nt.Mem.get(m, Nt.Flat.at()), Mw.others(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, Pt.Piece.of(cl), cs, 2, done.of(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, af), {==}), arrs), (Mr.Pages.next(g, p0, w, cl, le, ep, top), ({==}, Ms.counts(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, e24, ecl, ele, eep, near, hc, cs, af, al, p0, qq, ro, e1, hq, a, b, c, d1, d2, d3, d4))))),
          (L.snd(N.Spaces.order([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()), N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top))), L.snd(S.Cells.fine(Tu.layout(), Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)), Gc.And(N.Spaces.order([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()), N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top)))), md)), ((Mr.Pages.next(g, p0, w, cl, le, ep, top), ({==}, (Mr.more(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, e24, ecl, ele, eep, near, hc, p0, ro, hp0, e28, eg, Rt.Layout.pages(Tu.layout()), lpy),
            K.le.trans(Mr.Pages.next(g, p0, w, cl, le, ep, top), U32.to_nat(65535), N.Pages.most(), Mr.next.most(g, p0, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), U32.to_nat(65535), hp0, K.le.trans(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), qq, U32.to_nat(65535), hq, Mx.q.most(qq, b))), {==})))), (ne, Unit{})))))
