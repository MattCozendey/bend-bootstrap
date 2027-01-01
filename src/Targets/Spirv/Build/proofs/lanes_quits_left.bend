# What a lane left that gave its offer back
# =========================================
#
# Left of ./lanes_quits_went.bend from the pass and the save: the work is lost, what was lost is lost, and the words that say how far the program is are as they were.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/zones.bend as Zo
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ./lanes_jumps.bend as J
import ./lanes_lost.bend as Lo
import ./lanes_marked.bend as Mr
import ./lanes_make_numbers.bend as Mn
import ./lanes_noted_left.bend as Nl
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_state.bend as Q
import ./lanes_quits_went.bend as Qw
import ./lanes_quits_thin.bend as Qh
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_zones.bend as Qz
import ./lanes_rest.bend as Re
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_word.bend as Wo
import ./lanes_saved.bend as Sa
import ./lanes_saves_writes.bend as Sw2
import ./lanes_turn_keeps.bend as Tk
import ./lanes_went.bend as We
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_cells.bend as Qc
import ./lanes_quits_done.bend as Qd
import ./lanes_rest_seen.bend as Sn

def Es() -> Data:
  List<&2, S.Entry>

def Nats() -> Data:
  Q.Nats()

# The records
# -----------

def noted(es: Es(), +notes: H.Spots(), +ps: H.Spots(), +q: Nat, +lt: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +wi: Ap.Within(notes, 0n, Mn.W(q)), h: N.Noted(S.Entries.ids(es), notes)) -> Mr.Noted(es, Ap.app(notes, ps)):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} h:
      noted(rest, notes, ps, q, lt, wi, h)
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{+a, h}:
      ((H.app.left(notes, ps, id, 6n, a), Qn.fits(id, q, lt, Nl.one(notes, id, 6n, 0n, Mn.W(q), a, wi))), noted(rest, notes, ps, q, lt, wi, h))

def known(ids: Nats(), +notes: H.Spots(), +ps: H.Spots(), +q: Nat, +lt: {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}, +wi: Ap.Within(notes, 0n, Mn.W(q)), h: N.Noted(ids, notes)) -> Mr.Known(ids, Ap.app(notes, ps)):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, +rest} Tuple{+a, h}:
      ((H.app.left(notes, ps, id, 6n, a), Qn.fits(id, q, lt, Nl.one(notes, id, 6n, 0n, Mn.W(q), a, wi))), known(rest, notes, ps, q, lt, wi, h))

def lost.same(+v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +e: Sc.Buffer.same(v, u, 1)) -> {We.Is.lost(v, i) == We.Is.lost(u, i) : Bool}:
  +a = U32.add(Ls.At(i), 2)
  +b = U32.add(Ls.At(i), 3)
  %Tk.read.one(v, u, a, e) : {Bool.or(Mr.Is3(Me.Read(v, 1, a)), Mr.Is3(Me.Read(v, 1, b))) == Bool.or(Mr.Is3(_), Mr.Is3(Me.Read(u, 1, b))) : Bool}
  %Tk.read.one(v, u, b, e) : {Bool.or(Mr.Is3(Me.Read(v, 1, a)), Mr.Is3(Me.Read(v, 1, b))) == Bool.or(Mr.Is3(Me.Read(v, 1, a)), Mr.Is3(_)) : Bool}
  {==}

# the same of these numbers are lost
def Losts(ids: Nats(), +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And({We.Is.lost(v, i) == We.Is.lost(u, i) : Bool}, Losts(rest, v, u))

def lost.words(+v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +e: {Me.Read(v, 1, U32.add(Ls.At(i), 2)) == Me.Read(u, 1, U32.add(Ls.At(i), 2)) : Maybe<&2, U32>}, +f: {Me.Read(v, 1, U32.add(Ls.At(i), 3)) == Me.Read(u, 1, U32.add(Ls.At(i), 3)) : Maybe<&2, U32>}) -> {We.Is.lost(v, i) == We.Is.lost(u, i) : Bool}:
  +a = U32.add(Ls.At(i), 2)
  +b = U32.add(Ls.At(i), 3)
  %e : {Bool.or(Mr.Is3(Me.Read(v, 1, a)), Mr.Is3(Me.Read(v, 1, b))) == Bool.or(Mr.Is3(_), Mr.Is3(Me.Read(u, 1, b))) : Bool}
  %f : {Bool.or(Mr.Is3(Me.Read(v, 1, a)), Mr.Is3(Me.Read(v, 1, b))) == Bool.or(Mr.Is3(Me.Read(v, 1, a)), Mr.Is3(_)) : Bool}
  {==}

# LEMMA: what the lane sees behind the pass has the marks of before, as the cells that the turn wrote are in no record
def losts(ids: Nats(), +g: N.Prog, +l: Nat, +ps: Wi.Ps(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +p: Sn.Parts(g, S.Cells{m, shown, notes, ss}), +ri: Qc.Right(l, ps, ss),
  +sh: Qd.Shared(l, N.Prog.two(g), ps, u, ds), +ev: Sc.Buffer.same(v, ds, 1), n: N.Noted(ids, notes)) -> Losts(ids, v, u):
  match ids n:
    case Nil{} _:
      Unit{}
    case Con{+i, +rest} Tuple{+a, n}:
      +two = N.Prog.two(g)
      (lost.words(v, u, i,
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 1, U32.add(Ls.At(i), 2)), Me.Read(ds, 1, U32.add(Ls.At(i), 2)), Me.Read(u, 1, U32.add(Ls.At(i), 2)), Tk.read.one(v, ds, U32.add(Ls.At(i), 2), ev), Qd.shared.word(l, two, ps, u, ds, U32.add(Ls.At(i), 2), Qc.miss(g, l, ps, m, shown, notes, ss, i, 2, {==}, fine, p, a, ri), sh)),
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 1, U32.add(Ls.At(i), 3)), Me.Read(ds, 1, U32.add(Ls.At(i), 3)), Me.Read(u, 1, U32.add(Ls.At(i), 3)), Tk.read.one(v, ds, U32.add(Ls.At(i), 3), ev), Qd.shared.word(l, two, ps, u, ds, U32.add(Ls.At(i), 3), Qc.miss(g, l, ps, m, shown, notes, ss, i, 3, {==}, fine, p, a, ri), sh))),
        losts(rest, g, l, ps, m, shown, notes, ss, u, ds, v, fine, p, ri, sh, ev, n))

def marked.same(ids: Nats(), +v: Mm.Buffers, +y: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, a: Losts(ids, v, u), +b: Sc.Buffer.same(y, w, 1), h: Lo.Marked(ids, v, y)) -> Lo.Marked(ids, u, w):
  match ids a h:
    case Nil{} _ _:
      Unit{}
    case Con{+i, +rest} Tuple{+a0, a} Tuple{x, h}:
      ((%a0 : Gc.Alt({_ == False{} : Bool}, {We.Is.lost(w, i) == True{} : Bool}); (%lost.same(y, w, i, b) : Gc.Alt({We.Is.lost(v, i) == False{} : Bool}, {_ == True{} : Bool}); x)), marked.same(rest, v, y, u, w, a, b, h))

def marked.of(+ids: Nats(), +y0: Rl.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +es: Es(), +js: List<&2, U32>, +id: Nat, +b: U32, +u: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +hb: Qn.Bank(b), +fine: S.Cells.fine(y0, S.Cells{m, shown, notes, ss}), +re: N.Cells.real(y0, u, S.Cells{m, shown, notes, ss}),
  +t: S.Note.is(y, id, U32.add(2, J.Other(b)), 3), +ws: J.Writes(v, y, js, Sw2.Notes(es, b, id)), +n: N.Noted(S.Entries.ids(es), notes), +k: N.Noted(ids, notes), p: Hp.Ex(Nat, q => Nl.Sized(u, q))) -> Lo.Marked(ids, v, y):
  match p:
    case Tuple{+q, Tuple{+e, +lt}}:
      +ps = {S.Spaces.spans(ss, y0) : H.Spots()}
      +wi = {Nl.ends(y0, m, shown, notes, ss, u, q, (e, lt), re) : Ap.Within(notes, 0n, Mn.W(q))}
      Mr.marked(ids, es, Ap.app(notes, ps), js, v, y, id, b, hb, Lo.fst(S.Yes(S.Spots.are_apart(Ap.app(notes, ps))), Ap.Apart(shown, Ap.app(notes, ps)), Ap.are.app(shown, Ap.app(notes, ps), Ap.places.are(y0, m, shown, notes, ss, fine))),
        noted(es, notes, ps, q, lt, wi, n), t, ws, known(ids, notes, ps, q, lt, wi, k))

# The links
# ---------

def Mu() -> Data:
  Maybe<&2, U32>

def link.first(+two: Nat, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +ro: Re.Room(two), +h: S.Yes(Re.Told.has(Re.Told.links(), i)), +o: Qh.No(Zo.Zones.have(Qh.Four(), Wo.At0(i))), +k: Sa.Keeps(Qh.Zones(0n, two, ks), u, w)) -> Lo.Link.same(two, u, w, i):
  Equal.sym(Mu(), S.Link(w, two, i), S.Link(u, two, i), Qh.link(two, ks, u, w, i, ro, h, o, k))

def quiet(l: Nat, +g: N.Prog, +rs: Re.Recs(), +cs: S.Cells, +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, Qz.Links(), Nil{}), u, w), +t: Qs.Thin(l, N.Prog.two(g), ks, u, w)) -> Gc.And(Lo.Quiet(N.Prog.two(g), u, w), Lo.Link.same(N.Prog.two(g), u, w, G.At.ground())):
  match l k t:
    case 0n +k +t:
      +two = N.Prog.two(g)
      +zs = Re.Zones(g, 0n, cs, rs, Qz.Links(), Nil{})
      (((link.first(two, ks, u, w, G.At.mode(), ro, {==}, {==}, t), (link.first(two, ks, u, w, G.At.class(), ro, {==}, {==}, t), (link.first(two, ks, u, w, G.At.less(), ro, {==}, {==}, t), (link.first(two, ks, u, w, G.At.last(), ro, {==}, {==}, t),
        (link.first(two, ks, u, w, G.At.short(), ro, {==}, {==}, t), link.first(two, ks, u, w, G.At.idle(), ro, {==}, {==}, t)))))),
        (Equal.sym(Mu(), Me.Read(w, 0, G.Pages.all()), Me.Read(u, 0, G.Pages.all()), Lo.snd(Gc.And({Me.Read(w, 0, 28) == Me.Read(u, 0, 28) : Mu()}, {Me.Read(w, 0, 29) == Me.Read(u, 0, 29) : Mu()}), {Me.Read(w, 0, G.Pages.all()) == Me.Read(u, 0, G.Pages.all()) : Mu()}, Qh.fixed(two, ks, u, w, t))),
          (Qu.sizes(zs, u, w, 1, k, {==}), Qu.sizes(zs, u, w, 2, k, {==})))), link.first(two, ks, u, w, G.At.ground(), ro, {==}, {==}, t))
    case 1n+(+j) +k _:
      (Qu.quiet(g, 1n+j, rs, Qz.Links(), Nil{}, cs, u, w, Qz.fine(), ro, {==}, k), Qu.link(g, 1n+j, rs, Qz.Links(), Nil{}, cs, u, w, 124n, Qz.fine(), ro, {==}, {==}, k))

# LEMMA
def left(+g: N.Prog, +l: Nat, +ps: Wi.Ps(), +rs: Re.Recs(), +ids: Nats(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +es: Es(), +id: Nat, +b: U32, +u: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +w: Mm.Buffers, +hb: Qn.Bank(b),
  +fine: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, ss}), +wh: M.Whole(u, 1), +n: N.Noted(S.Entries.ids(es), notes), +k: N.Noted(ids, notes), +ro: Re.Room(N.Prog.two(g)),
  +eu: Losts(ids, v, u), +ew: Sc.Buffer.same(y, w, 1), lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b), +kp: Sa.Keeps(Re.Zones(g, l, S.Cells{m, shown, notes, ss}, rs, Qz.Links(), Nil{}), u, w), +th: Qs.Thin(l, N.Prog.two(g), Qh.Ls(ps, Sw2.Notes(es, b, id)), u, w)) ->
  Qw.Left(N.Prog.two(g), id, ids, u, w):
  match lf:
    case Tuple{_, Tuple{+ws, +t}}:
      ((Equal.trans(Bool, We.Is.lost(w, id), We.Is.lost(y, id), True{}, Equal.sym(Bool, We.Is.lost(y, id), We.Is.lost(w, id), lost.same(y, w, id, ew)), Mr.is.lost(y, id, b, hb, t)),
        marked.same(ids, v, y, u, w, eu, ew, marked.of(ids, N.Prog.layout(g), m, shown, notes, ss, es, Sw2.Words(Sw2.Calm(N.Prog.two(g)), N.Prog.two(g)), id, b, u, v, y, hb, fine, re, t, ws, n, k, Nl.pages(u, wh)))),
        quiet(l, g, rs, S.Cells{m, shown, notes, ss}, Qh.Ls(ps, Sw2.Notes(es, b, id)), u, w, ro, kp, th))
