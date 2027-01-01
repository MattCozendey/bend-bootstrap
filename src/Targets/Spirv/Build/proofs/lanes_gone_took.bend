# The save of a lane that left and whose work nobody needs, on the state
# ======================================================================
#
# u: what the state speaks of. c1: behind the pass: the same but the link 17, which is 5 now. The save gives the offer back and the entries, and the entry that the lane waited for has the phase 5 (./lanes_five_saves.bend).
# So it did what ./lanes_quits_turn.bend asks of a turn that fails. LEMMA took.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_alike.bend as Ak
import ./lanes_back_save.bend as Sb
import ./lanes_back_waits.bend as Bk
import ./lanes_fail_writes.bend as Fw
import ./lanes_failed.bend as Fd
import ./lanes_fails.bend as F
import ./lanes_five_saves.bend as Fs5
import ./lanes_gives_back.bend as B
import ./lanes_gone_words.bend as Gw
import ./lanes_jumps.bend as J
import ./lanes_kept_back.bend as Kb
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_own_zones.bend as Oz
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_keeps.bend as Qk
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_run.bend as Qr2
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_thin.bend as Qh
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zones.bend as Qz
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saves_on.bend as So
import ./lanes_saves_writes.bend as Sw2
import ./lanes_state.bend as S
import ./lanes_turn_keeps.bend as Tk

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Not(b: Bool) -> Data:
  {b == False{} : Bool}

def Es() -> Data:
  List<&2, S.Entry>

def Vs() -> Data:
  List<&2, U32>

def N17(+two: Nat, +l: Nat) -> U32:
  Sb.L17(two, l)

# What the pass wrote lies in the zones
# -------------------------------------

def like.word(+zn: Zo.Zones(), +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +j: U32, +h: Yes(Tt.Writes(zn, 0, N17(two, l))), o: Sb.One(two, l, u, c1, j)) -> Gc.Alt(Yes(Tt.Writes(zn, 0, j)), {Me.Read(u, 0, j) == Me.Read(c1, 0, j) : Mu()}):
  match o:
    case Inl{e}:
      Inl{(%Equal.sym(U32, j, N17(two, l), No.eq.of(j, N17(two, l), e)) : Yes(Tt.Writes(zn, 0, _)); h)}
    case Inr{e}:
      Inr{Equal.sym(Mu(), Me.Read(c1, 0, j), Me.Read(u, 0, j), e)}

def like.words(n: Nat, +zn: Zo.Zones(), +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +h: Yes(Tt.Writes(zn, 0, N17(two, l))), o: Sb.All(n, two, l, u, c1)) -> Sa.Words.but(n, zn, u, c1, 0):
  match n o:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, rest}:
      (like.word(zn, two, l, u, c1, Gr.U(p), h, a), like.words(p, zn, two, l, u, c1, h, rest))

def like(+x: U32, +zn: Zo.Zones(), +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +on: Yes(Sa.Zones.on(zn, 0)), +h: Yes(Tt.Writes(zn, 0, N17(two, l))), w: Gw.Went(x, two, l, u, c1)) -> Sa.Like(zn, u, c1):
  match w:
    case Tuple{Tuple{+z, Tuple{+a, Tuple{+b, +c}}}, Tuple{_, Tuple{_, al}}}:
      (Inr{(on, (z, like.words(Sa.Long(u, 0), zn, two, l, u, c1, h, al)))}, (Inl{a}, (Inl{b}, Inl{c})))

# The entries behind the pass
# ---------------------------

def same.at(n: Nat, +x: U32, +two: Nat, +v: Mm.Buffers, +ro: Re.Room(two), +i: Sb.At17(two, v), +hn: Gc.Le(n, 16n)) -> Am.Both(n, Sb.With(two, x, v), 0, Pr.Ent0(two), v, 0, Pr.Ent0(two)):
  match n hn:
    case 0n _:
      Unit{}
    case 1n+(+p) +hn:
      +z = Sl.Slice.links(two)
      +q = Nat.add(64n, p)
      +e = {Equal.sym(Nat, Nat.add(Nat.add(z, 64n), p), Nat.add(z, q), K.add.assoc(z, 64n, p)) : {Nat.add(z, q) == Nat.add(Pr.Ent0(two), p) : Nat}}
      +hq = {Li.le([p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{65n}, Li.E.v{0n}}, Li.E.k{128n}, (hn, Unit{}), {==}) : Gc.Le(1n+q, 128n)}
      ((%e : {Me.Read(Sb.With(two, x, v), 0, Gr.U(_)) == Me.Read(v, 0, Gr.U(_)) : Mu()};
        Sb.same.if(False{}, two, x, v, Gr.U(Nat.add(z, q)), i, Sb.not17(two, Nat.add(z, q), ro, Sl.link.word(two, q, hq), (%Equal.sym(Nat, Nat.sub(Nat.add(z, q), z), q, K.sub.add(z, q)) : Not(Nat.is_eq(_, 17n)); {==})))),
        same.at(p, x, two, v, ro, i, K.le.trans(p, 1n+p, 16n, K.le.succ(p, p, K.le.refl(p)), hn)))

def own(+x: U32, +two: Nat, +v: Mm.Buffers, +id: Nat, +o: S.Offer, +fs: S.Frames(), +ro: Re.Room(two), +i: Sb.At17(two, v), h: S.Own.at(Some{S.Own{id, o, fs}}, v, two)) -> S.Own.at(Some{S.Own{id, o, fs}}, Sb.With(two, x, v), two):
  match h:
    case Tuple{a, Tuple{b, c}}:
      (Sb.link(two, x, v, 64n, S.Bytes(id), ro, i, {==}, {==}, a), (Sb.link(two, x, v, 65n, 3, ro, i, {==}, {==}, b), Sb.link(two, x, v, 102n, S.Bytes(id), ro, i, {==}, {==}, c)))

def few(+n: Nat, +l: Gc.Le(2n+n, 8n)) -> Gc.Le(Nat.add(Nat.double(n), 2n), 16n):
  Li.le([n], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{2n}}, Li.E.k{16n}, (l, (l, Unit{})), {==})

def last(+n: Nat, +l: Gc.Le(2n+n, 8n)) -> Gc.Le(1n+Nat.add(66n, Nat.double(n)), 128n):
  Li.le([n], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{67n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{128n}, (l, (l, Unit{})), {==})

def last5(+n: Nat, +l: Gc.Le(2n+n, 8n)) -> Gc.Le(1n+Nat.add(67n, Nat.double(n)), 128n):
  Li.le([n], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{68n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{128n}, (l, (l, Unit{})), {==})

def waits(+x: U32, +two: Nat, +v: Mm.Buffers, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +id1: Nat, +ro: Re.Room(two), +i: Sb.At17(two, v), h: N.Waits.at(v, two, Some{S.Own{id, o, fs}}, es, id1)) -> N.Waits.at(Sb.With(two, x, v), two, Some{S.Own{id, o, fs}}, es, id1):
  match h:
    case Tuple{Tuple{+le, +op}, Tuple{+ho, Tuple{+hs, Tuple{+a, +c}}}}:
      +n = List.length(&2, S.Entry, es)
      +w = Sb.With(two, x, v)
      ((le, op), (own(x, two, v, id, o, fs, ro, i, ho), (Bk.offers(es, two, 2n, v, w, few(n, le), same.at(16n, x, two, v, ro, i, {==}), hs),
        (Sb.link(two, x, v, Nat.add(66n, Nat.double(n)), S.Bytes(id1), ro, i, last(n, le), {==}, a), Sb.link(two, x, v, Nat.add(67n, Nat.double(n)), 5, ro, i, last5(n, le), {==}, c)))))

# The save
# --------

def view.word(+l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), h: S.View.of(u, l, two, v)) -> {Me.Read(v, 0, Gr.U(p)) == Me.Read(u, 0, U32.add(Ln.Start(l, two), Gr.U(p))) : Mu()}:
  Kb.in.view(v, u, l, two, p, K.le.lt(p, Sl.Slice.size(two), hp), h)

def third(+zn: Zo.Zones(), +two: Nat, +l: Nat, h: Tk.Control.in(Sw2.Words(Sw2.Calm(two), two), zn, Ln.Start(l, two))) -> Yes(Tt.Writes(zn, 0, N17(two, l))):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

# the pass and the save together lie in zones with the link 17
def both(+zn: Zo.Zones(), +two: Nat, +l: Nat, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +c1: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +on: Yes(Sa.Zones.on(zn, 0)), +ic: Tk.Control.in(Sw2.Words(Sw2.Calm(two), two), zn, Ln.Start(l, two)), +ik: Tk.Cells.in(Sw2.Notes(es, b, id), zn),
  +go: Gw.Went(5, two, l, u, c1), +t: Tk.Turn(L.Save.code(), Gr.U(l), ys, v, c1, us, y, w, Ln.Start(l, two), Sl.Slice.size(two)), +wr: J.Writes(v, y, Sw2.Words(Sw2.Calm(two), two), Sw2.Notes(es, b, id))) -> Sa.Keeps(zn, u, w):
  Ak.keeps(zn, u, w, Ak.then(zn, u, c1, w, like(5, zn, two, l, u, c1, on, third(zn, two, l, ic), go), Tk.like(L.Save.code(), Gr.U(l), ys, v, c1, us, y, w, Ln.Start(l, two), Sl.Slice.size(two), Sw2.Words(Sw2.Calm(two), two), Sw2.Notes(es, b, id), zn, on, t, ic, ik, wr)))

def zones(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +c1: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +ri: Fd.Records.in(es, b, v),
  +go: Gw.Went(5, N.Prog.two(g), l, u, c1), +t: Tk.Turn(L.Save.code(), Gr.U(l), ys, v, c1, us, y, w, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), +wr: J.Writes(v, y, Sw2.Words(Sw2.Calm(N.Prog.two(g)), N.Prog.two(g)), Sw2.Notes(es, b, id))) -> Sa.Keeps(Qz.Zones(g, l, cs, id, es, b, w), u, w):
  +two = N.Prog.two(g)
  +rs = {Qr.Recs(id, es, b, w) : Re.Recs()}
  both(Qz.Zones(g, l, cs, id, es, b, w), two, l, id, es, b, u, ys, c1, v, us, y, w, Oz.on(g, l, cs, rs, Qz.Links(), Nil{}), Qz.control(g, l, cs, rs, hl, ro), Qz.cells(g, l, cs, id, es, b, v, w, ri), go, t, wr)

def plus(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +c1: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +ri: Fd.Records.in(es, b, v),
  +go: Gw.Went(5, N.Prog.two(g), l, u, c1), +t: Tk.Turn(L.Save.code(), Gr.U(l), ys, v, c1, us, y, w, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))), +wr: J.Writes(v, y, Sw2.Words(Sw2.Calm(N.Prog.two(g)), N.Prog.two(g)), Sw2.Notes(es, b, id))) -> Sa.Keeps(Qz.Plus(g, l, cs, id, es, b, w, Nil{}), u, w):
  %Equal.sym(Zo.Zones(), Qz.Plus(g, l, cs, id, es, b, w, Nil{}), Qz.Zones(g, l, cs, id, es, b, w), Qz.plus.none(g, l, cs, id, es, b, w)) : Sa.Keeps(_, u, w)
  zones(g, l, cs, id, es, b, u, ys, c1, v, us, y, w, hl, ro, ri, go, t, wr)

def thin(+two: Nat, +l: Nat, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +c1: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +go: Gw.Went(5, two, l, u, c1), +t: Tk.Turn(L.Save.code(), Gr.U(l), ys, v, c1, us, y, w, Ln.Start(l, two), Sl.Slice.size(two)), +wr: J.Writes(v, y, Sw2.Words(Sw2.Calm(two), two), Sw2.Notes(es, b, id))) -> Qs.Thin(l, two, Qh.Ls(Nil{}, Sw2.Notes(es, b, id)), u, w):
  +ks = {Sw2.Notes(es, b, id) : Vs()}
  both(Qh.Zones(l, two, ks), two, l, id, es, b, u, ys, c1, v, us, y, w, {==}, Qh.control(l, two, ks, hl, ro), Qh.cells(l, two, ks), go, t, wr)

def sized(+two: Nat, +v: Mm.Buffers, sm: Sw.Small(two), s: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}) -> So.Sized(two, v):
  match sm:
    case Tuple{f, h}:
      (h, s)

def sees(+two: Nat, +l: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, sm: Sw.Small(two), hb: S.Vars.has(vs, G.Base(), Ln.Start(l, two)), h: S.View.of(bs, l, two, v)) -> V.Sees(vs, v, bs, Ln.Start(l, two), Sl.Slice.size(two)):
  match sm:
    case Tuple{f, _}:
      (f, (hb, h))

def fst(+js: Vs(), +v: Mm.Buffers, +y: Mm.Buffers, +two: Nat, +id: Nat, +es: Es(), +b: U32, h: Sw2.Left(js, v, y, two, id, es, b)) -> J.Writes(v, y, Sw2.Words(js, two), Sw2.Notes(es, b, id)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def full.word(+x: U32, +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, +v: Mm.Buffers, +ro: Re.Room(two), +i: Sb.At17(two, v), +a: S.View.of(u, l, two, v), +b: S.View.of(c1, l, two, Sb.With(two, x, v))) -> Fw.Bits(Fw.Spot(Ln.Start(l, two), Fd.Rl(two)), u, c1):
  +p = Nat.add(Sl.Slice.links(two), 87n)
  +w = Sb.With(two, x, v)
  Inl{(%Gr.nat(Sl.Slice.links(two), 87n) : {Me.Read(c1, 0, U32.add(Ln.Start(l, two), _)) == Me.Read(u, 0, U32.add(Ln.Start(l, two), _)) : Mu()};
    K.trans3(Mu(), Me.Read(c1, 0, U32.add(Ln.Start(l, two), Gr.U(p))), Me.Read(w, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, U32.add(Ln.Start(l, two), Gr.U(p))),
      Equal.sym(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(c1, 0, U32.add(Ln.Start(l, two), Gr.U(p))), view.word(l, two, c1, w, p, Sl.link.word(two, 87n, {==}), b)),
      Sb.same.if(False{}, two, x, v, Gr.U(p), i, Sb.not17(two, p, ro, Sl.link.word(two, 87n, {==}), (%Equal.sym(Nat, Nat.sub(p, Sl.Slice.links(two)), 87n, K.sub.add(Sl.Slice.links(two), 87n)) : Not(Nat.is_eq(_, 17n)); {==}))),
      view.word(l, two, u, v, p, Sl.link.word(two, 87n, {==}), a)))}

# what the save behind the pass is
def Took(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +c1: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Qu.Took(g, l, cs, Nil{}, id, es, b, u, ys, c1, v, us, y, w))))

def ended(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +c1: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +ri: Fd.Records.in(es, b, v), +s2: V.Sees(ys, v, c1, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))),
  +go: Gw.Went(5, N.Prog.two(g), l, u, c1), +bt: Fw.Bits(Fw.Spot(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g))), u, c1), +sh: Qd.Shared(l, N.Prog.two(g), Nil{}, u, c1), +vw: S.View.of(c1, l, N.Prog.two(g), v), +run: J.Runs(L.Save.code(), ys, v, us, y), +lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b),
  k: V.Ended(L.Save.code(), Gr.U(l), ys, c1, us, y, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g)))) -> Took(g, l, cs, id, es, b, u, ys, c1, v):
  match k:
    case Tuple{+w, Tuple{+d, _}}:
      +two = N.Prog.two(g)
      +sz = Sl.Slice.size(two)
      +st = Ln.Start(l, two)
      +t = {(Qk.local(), (s2, (run, d))) : Tk.Turn(L.Save.code(), Gr.U(l), ys, v, c1, us, y, w, st, sz)}
      +wr = {fst(Sw2.Calm(two), v, y, two, id, es, b, lf) : J.Writes(v, y, Sw2.Words(Sw2.Calm(two), two), Sw2.Notes(es, b, id))}
      (us, (y, (w, ((t, (lf, ((zones(g, l, cs, id, es, b, u, ys, c1, v, us, y, w, hl, ro, ri, go, t, wr), plus(g, l, Qs.Bare(), id, es, b, u, ys, c1, v, us, y, w, hl, ro, ri, go, t, wr)), thin(two, l, id, es, b, u, ys, c1, v, us, y, w, hl, ro, go, t, wr)))), (bt, (sh, vw))))))

def ran(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +c1: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +ri: Fd.Records.in(es, b, v), +s2: V.Sees(ys, v, c1, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))),
  +go: Gw.Went(5, N.Prog.two(g), l, u, c1), +bt: Fw.Bits(Fw.Spot(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g))), u, c1), +sh: Qd.Shared(l, N.Prog.two(g), Nil{}, u, c1), +vw: S.View.of(c1, l, N.Prog.two(g), v), h: Sw2.Ends(Sw2.Calm(N.Prog.two(g)), L.Save.code(), ys, v, us, v, N.Prog.two(g), id, es, b)) -> Took(g, l, cs, id, es, b, u, ys, c1, v):
  match h:
    case Tuple{+y, Tuple{+run, +lf}}:
      ended(g, l, cs, id, es, b, u, ys, c1, v, us, y, hl, ro, ri, s2, go, bt, sh, vw, run, lf, V.does(L.Save.code(), Gr.U(l), ys, v, c1, us, y, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g)), Qk.local(), s2, run))

# the records behind the pass are those of before
def shared(+x: U32, +two: Nat, +l: Nat, +u: Mm.Buffers, +c1: Mm.Buffers, h: Gw.Went(x, two, l, u, c1)) -> Qd.Shared(l, two, Nil{}, u, c1):
  match h:
    case Tuple{Tuple{_, Tuple{+a, _}}, _}:
      (c1, (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(c1, 1), a), Pl.from.none(Wi.Words(Ln.Start(l, two), Fd.Rl(two), Nil{}), c1)))

# LEMMA. v: what the lane sees before the pass. k: the word 44
def took(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +c1: Mm.Buffers, +v: Mm.Buffers, +ys: Vs(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +k: Nat, +b: U32, +ready: U32, +me: U32, +as: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +rm: Le.Room(ys),
  +kn: F.Known(ys, Fd.Rl(N.Prog.two(g)), b, Gr.U(k), ready, 1, me, as), +hb: S.Vars.has(ys, G.Base(), Ln.Start(l, N.Prog.two(g))), +nz: {U32.is_ne(U32.or(me, as), 0) == True{} : Bool}, +vu: S.View.of(u, l, N.Prog.two(g), v), +go: Gw.Went(5, N.Prog.two(g), l, u, c1), +hc: S.Control.is(v, 0, 0), +ho: S.Own.at(Some{S.Own{id, o, fs}}, v, N.Prog.two(g)), +wt: N.Waits.at(v, N.Prog.two(g), Some{S.Own{id, o, fs}}, es, id1),
  +n8: Gc.Le(2n+List.length(&2, S.Entry, es), 8n), +le: Gc.Le(k, 2n+List.length(&2, S.Entry, es)), +hn: Qn.Has(Sb.With(N.Prog.two(g), 5, v), id, Con{Fs5.Last(id1, o1, f1), es}, b)) -> Took(g, l, cs, id, Con{Fs5.Last(id1, o1, f1), es}, b, u, ys, c1, Sb.With(N.Prog.two(g), 5, v)):
  match hn:
    case Tuple{+ri, Tuple{+hi, +wn}}:
      +two = N.Prog.two(g)
      +sd = {sized(two, v, sm, Qr2.size(u, l, two, v, vu)) : So.Sized(two, v)}
      +i = {Sb.in17(two, v, sd) : Sb.At17(two, v)}
      +v1 = {Sb.With(two, 5, v) : Mm.Buffers}
      +vw = {Gw.view(5, two, l, u, c1, v, sd, vu, go) : S.View.of(c1, l, two, v1)}
      +s1 = Qr2.size(c1, l, two, v1, vw)
      ran(g, l, cs, id, Con{Fs5.Last(id1, o1, f1), es}, b, u, ys, c1, v1, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, as, 0), ys)), hl, ro, ri, sees(two, l, ys, c1, v1, sm, hb, vw), go, full.word(5, two, l, u, c1, v, ro, i, vu, vw), shared(5, two, l, u, c1, go), vw,
        Fs5.saves(ys, c1, v1, two, l, id, o, fs, es, id1, o1, f1, k, b, ready, 1, me, as, 0, Qr2.gives(me, as, 0, {==}, nz), sm, rm, kn, vw, Sb.ctl(two, 5, v, 0n, 0, ro, i, {==}, {==}, hc), own(5, two, v, id, o, fs, ro, i, ho), waits(5, two, v, id, o, fs, es, id1, ro, i, wt), n8, le, ri, hi, wn, Qr2.low(two, v1, sm, s1), Qr2.up(two, v1, sm, s1), Qr2.right(me, as, 0, {==})))
