# Fresh and Clean with what the state says of the lane
# ====================================================
#
# ./lanes_enter_memory.bend joins the run of Begin with the memory after it. It asks for many small facts: that each word can be written, that the addresses are small, that the machine's numbers are those of the piece. Here they come from the
# size of the slice, the bound of the memory and ./lanes_enter_numbers.bend.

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
import ./lanes_enter_numbers.bend as En

# The words can be written
# ------------------------

def Rel(+two: Nat) -> U32:
  Gr.U(Sl.Slice.links(two))

def Sized(+v: Mm.Buffers, +two: Nat) -> Data:
  Ec1.Size(v, Sl.Slice.links(two))

# a register
def reg(+v: Mm.Buffers, +two: Nat, +i: Nat, +h: Sized(v, two), +le: Gc.Le(1n+i, 128n)) -> W.In(v, 0, Gr.U(i)):
  Ec1.in.slice(v, Sl.Slice.links(two), i, K.le.trans(1n+i, 128n, Nat.add(128n, Sl.Slice.links(two)), le, K.le.add(128n, Sl.Slice.links(two))), h)

def link(+v: Mm.Buffers, +two: Nat, +i: Nat, +h: Sized(v, two), +le: Gc.Le(1n+i, 128n)) -> W.In(v, 0, U32.add(Rel(two), Gr.U(i))):
  Pl.link.in(v, Sl.Slice.links(two), i, le, h)

# writes leave the size
def sized(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +t: St.There(cs, v), h: Sized(v, two)) -> Sized(St.After(cs, v), two):
  (f, e) = h
  (f, Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, v), 0), W.Size(v, 0), Some{Gr.U(Nat.add(128n, Sl.Slice.links(two)))}, St.after.size(cs, v, 0, t), e))

def ended(+v: Mm.Buffers, +two: Nat, +lo: U32, +pc: U32, +h: Sized(v, two)) -> St.There(Ag.Ended(lo, pc), v):
  (reg(v, two, 28n, h, {==}), Unit{})

def cleaned(+v: Mm.Buffers, +two: Nat, +a: Nat, +b: Nat, +c: Nat, +h: Sized(v, two)) -> St.There(Be.Cleaned(a, b, c, Rel(two)), v):
  (reg(v, two, 27n, h, {==}), (reg(v, two, 26n, h, {==}), (reg(v, two, 23n, h, {==}), (reg(v, two, 22n, h, {==}), (reg(v, two, 24n, h, {==}), (reg(v, two, 20n, h, {==}), (reg(v, two, 56n, h, {==}), (reg(v, two, 42n, h, {==}), (link(v, two, 97n, h, {==}), (link(v, two, 96n, h, {==}), (reg(v, two, 18n, h, {==}), (reg(v, two, 16n, h, {==}), Unit{}))))))))))))

def far.nat(+j: Nat, +f: {Nu.fits(Nm.n32(), j) == True{} : Bool}, +le: Gc.Le(64n, j)) -> {U32.is_le(64, Gr.U(j)) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(64, Gr.U(j)), Nat.is_le(64n, U32.to_nat(Gr.U(j))), Na.le.to(64, Gr.U(j))) : {_ == True{} : Bool}
  %Nu.u32.from(j) : {Nat.is_le(64n, U32.to_nat(_)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(j)), j, Ut.to.from(j, f)) : {Nat.is_le(64n, _) == True{} : Bool}
  le

# the links are behind the registers
def far(+v: Mm.Buffers, +two: Nat, +i: Nat, h: Sized(v, two), +le: Gc.Le(1n+i, 128n)) -> {U32.is_le(64, U32.add(Rel(two), Gr.U(i))) == True{} : Bool}:
  (+f, _) = h
  +a = Sl.Slice.links(two)
  %Equal.sym(U32, U32.add(Gr.U(a), Gr.U(i)), Gr.U(Nat.add(a, i)), Pl.link(a, i)) : {U32.is_le(64, _) == True{} : Bool}
  far.nat(Nat.add(a, i), Pl.link.fits(a, i, le, f), K.le.trans(64n, a, Nat.add(a, i), {==}, K.le.add(a, i)))

# The addresses are small
# -----------------------

def most() -> {N.Pages.most() == Mn.T(16n, 1n) : Nat}:
  Equal.trans(Nat, N.Pages.most(), 1n+U32.to_nat(65535), Mn.T(16n, 1n), {==}, Mn.most())

def fits29(+x: Nat, +p: Nat, +h: Gc.Le(1n+x, Mn.W(p)), +g: Gc.Le(p, N.Pages.most())) -> {Nu.fits(Nm.n29(), x) == True{} : Bool}:
  +g1 = {(%most() : Gc.Le(p, _); g) : Gc.Le(p, Mn.T(16n, 1n))}
  +h1 = {(%Fm.mul.times2(13n, p) : Gc.Le(1n+x, _); h) : Gc.Le(1n+x, Mn.T(13n, p))}
  Wr.lt.fits.of(Nm.n29(), x, (%Mn.twice.up(13n, 16n, 1n) : Gc.Le(1n+x, _); K.le.trans(1n+x, Mn.T(13n, p), Mn.T(13n, Mn.T(16n, 1n)), h1, D0.times2.le(13n, p, Mn.T(16n, 1n), g1))))

# LEMMA: a word before the end of 65536 pages has a small address
def low(+x: Nat, +p: Nat, +h: Gc.Le(1n+x, Mn.W(p)), +g: Gc.Le(p, N.Pages.most())) -> Cc.Low(x):
  +f = fits29(x, p, h, g)
  +f32 = {Nu.fits.more(Nm.n29(), 3n, x, f) : {Nu.fits(Nm.n32(), x) == True{} : Bool}}
  (f32, (%Equal.sym(U32, U32.shrn(U32.from_nat(x), Nm.n29()), U32.from_nat(Q.halved(Nm.n29(), x)), Ut.shrn(Nm.n29(), x, f32)) : {_ == 0 : U32}; (%Equal.sym(Nat, Q.halved(Nm.n29(), x), 0n, Tu.fits.halved(Nm.n29(), x, f)) : {U32.from_nat(_) == 0 : U32}; {==})))

def Slack() -> Nat:
  U32.to_nat(65536)

def eight() -> {Mn.W(8n) == Slack() : Nat}:
  {==}

# the pages in front of the end that a slack more needs
def slack.le(+x: Nat, +p: Nat, +h: Gc.Le(1n+x, Mn.W(p))) -> Gc.Le(1n+Nat.add(Slack(), x), Mn.W(Nat.add(8n, p))):
  %Equal.sym(Nat, Mn.W(Nat.add(8n, p)), Nat.add(Mn.W(8n), Mn.W(p)), Mn.words.add(8n, p)) : Gc.Le(1n+Nat.add(Slack(), x), _)
  %Equal.sym(Nat, Mn.W(8n), Slack(), eight()) : Gc.Le(1n+Nat.add(Slack(), x), Nat.add(_, Mn.W(p)))
  Li.le([Slack(), x, Mn.W(p)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (h, Unit{}), {==})

def wider(+x: Nat, +p: Nat, +h: Gc.Le(x, Mn.W(p))) -> Gc.Le(1n+x, Mn.W(Nat.add(8n, p))):
  %Equal.sym(Nat, Mn.W(Nat.add(8n, p)), Nat.add(Mn.W(8n), Mn.W(p)), Mn.words.add(8n, p)) : Gc.Le(1n+x, _)
  K.le.trans(1n+x, 1n+Mn.W(p), Nat.add(Mn.W(8n), Mn.W(p)), h, Li.le([Mn.W(p)], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{65536n}, Li.E.v{0n}}, Unit{}, {==}))

# LEMMA: all places of a lane whose memory ends with the page p. sp: the spare words behind the room
def lows(+start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +sp: Nat, +p: Nat, +a: Gc.Le(base, start), +b: Gc.Le(start, Nat.add(sp, lim)), +c: Gc.Le(Nat.add(sp, lim), old), +d: Gc.Le(1n+old, end), +e: {end == Mn.W(p) : Nat}, +g: Gc.Le(Nat.add(8n, p), N.Pages.most())) -> Cc.Lows(Slack(), start, lim, base, old, end):
  +q = {Nat.add(8n, p) : Nat}
  +ho = {(%e : Gc.Le(1n+old, _); d) : Gc.Le(1n+old, Mn.W(p))}
  +he = {(%e : Gc.Le(end, _); K.le.refl(end)) : Gc.Le(end, Mn.W(p))}
  +oe = {K.le.trans(old, 1n+old, Mn.W(p), K.le.right(1n, old), ho) : Gc.Le(old, Mn.W(p))}
  +hn = {K.le.trans(Nat.add(sp, lim), old, Mn.W(p), c, oe) : Gc.Le(Nat.add(sp, lim), Mn.W(p))}
  +hs = {K.le.trans(start, Nat.add(sp, lim), Mn.W(p), b, hn) : Gc.Le(start, Mn.W(p))}
  (low(start, q, wider(start, p, hs), g), (low(lim, q, wider(lim, p, K.le.trans(lim, Nat.add(sp, lim), Mn.W(p), K.le.right(sp, lim), hn)), g), (low(base, q, wider(base, p, K.le.trans(base, start, Mn.W(p), a, hs)), g), (low(old, q, wider(old, p, oe), g), (low(end, q, wider(end, p, he), g), ({==}, {==}))))))

# A lane that has its piece
# -------------------------

def next.epoch(+e: U32) -> {U32.is_eq(U32.inc(e), U32.add(e, 1)) == True{} : Bool}:
  %Equal.sym(U32, U32.add(e, 1), U32.inc(e), Oi.u32.inc_eq(e)) : {U32.is_eq(U32.inc(e), _) == True{} : Bool}
  Q.eq.same(U32.inc(e))

# the end of the piece of the lane, in pages
def end.page(+l: Nat, +p: U32, +c: U32) -> {Nat.add(En.Words(c), En.Place(l, p, c)) == Mn.W(Nat.add(N.Piece.pages(c), En.Page(l, p, c))) : Nat}:
  Equal.sym(Nat, Mn.W(Nat.add(N.Piece.pages(c), En.Page(l, p, c))), Nat.add(En.Words(c), En.Place(l, p, c)), Mn.words.add(N.Piece.pages(c), En.Page(l, p, c)))

def Space.of(+start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay) -> S.Space:
  S.Space{start, lim, base, old, Gc.Regs{hp, li, from, to, top, lm, end, next}, la}

# LEMMA. i: the lane is 1 + i. p, c: where the pieces start and their class
def made(+n: Lr.Nums, +ms: Lw.Marks(), +i: Nat, +p: U32, +c: U32, +cs: S.Cells, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +me: U32, +e: U32,
  +sz: Sized(v, two), +st: J.Stands(1n+i, cs, Space.of(start, lim, base, old, hp, li, from, to, top, lm, end, next, la), v), +w: Lw.Words(S.Cells.mem(cs), n, ms, v, 1, 0n), +nu: Ec.Numbers(S.Cells.mem(cs), Space.of(start, lim, base, old, hp, li, from, to, top, lm, end, next, la)),
  +hm: S.Vars.has(vs, G.Me(), me), +nz: {U32.is_ne(me, 0) == True{} : Bool}, +r: Le.Room(vs), +kn: Le.Has.all(Fc.Known(Cd.Low8(En.Place(i, p, c)), Gr.U(N.Piece.pages(c)), Rel(two)), vs), +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)), +hep: S.Link.is(v, two, G.At.epoch(), e), +id: Cc.Idle(n, v, start, lim, base, old, end, next),
  +a: Gc.Le(base, start), +b: Gc.Le(start, Nat.add(Rt.Layout.spare(Tune.layout()), lim)), +d: Gc.Le(Nat.add(Rt.Layout.spare(Tune.layout()), lim), old), +f: Gc.Le(1n+old, end), +ee: {end == Nat.add(En.Words(c), En.Place(i, p, c)) : Nat}, +g: Gc.Le(Nat.add(8n, Nat.add(N.Piece.pages(c), En.Page(i, p, c))), N.Pages.most())) ->
  K.P2(Em.Ran(vs, v, Cd.Low8(old), Ag.Begun(Cd.Low8(En.Place(i, p, c)), Gr.U(N.Piece.pages(c)), Rel(two), start, lim, old, v)), K.P2(E.Has(n, ms, 1n+i, Ea.With(cs, 1n+i, Shw.Space.empty(Slack(), start, lim, base, old, end, next)), Shw.Space.empty(Slack(), start, lim, base, old, end, next), Ag.Begun(Cd.Low8(En.Place(i, p, c)), Gr.U(N.Piece.pages(c)), Rel(two), start, lim, old, v)),
    Ec.Numbers(S.Cells.mem(Ea.With(cs, 1n+i, Shw.Space.empty(Slack(), start, lim, base, old, end, next))), Shw.Space.empty(Slack(), start, lim, base, old, end, next)))):
  +s = Space.of(start, lim, base, old, hp, li, from, to, top, lm, end, next, la)
  +lo = Cd.Low8(En.Place(i, p, c))
  +pc = Gr.U(N.Piece.pages(c))
  +t = {ended(v, two, lo, pc, sz) : St.There(Ag.Ended(lo, pc), v)}
  +v1 = St.After(Ag.Ended(lo, pc), v)
  +u = {cleaned(v1, two, start, lim, old, sized(Ag.Ended(lo, pc), v, two, t, sz)) : St.There(Be.Cleaned(start, lim, old, Rel(two)), v1)}
  +en = {(%Equal.sym(Nat, end, Nat.add(En.Words(c), En.Place(i, p, c)), ee) : {U32.add(lo, O.Left(pc, 16n)) == Cd.Low8(_) : U32}; En.ends(En.Place(i, p, c), c)) : {U32.add(lo, O.Left(pc, 16n)) == Cd.Low8(end) : U32}}
  Em.made(n, ms, 1n+i, cs, s, Slack(), vs, v, me, lo, pc, Rel(two), Cd.Low8(old), hm, nz, kn, t, u, st, w, nu,
    Ag.later(n, 0, vs, v, lo, pc, Rel(two), U32.inc(e), e, Slack(), start, lim, base, old, end, next, r, t, u, hd, hep, next.epoch(e), far(v, two, 97n, sz, {==}), far(v, two, 96n, sz, {==}), en, {==},
      lows(start, lim, base, old, end, Rt.Layout.spare(Tune.layout()), Nat.add(N.Piece.pages(c), En.Page(i, p, c)), a, b, d, f, Equal.trans(Nat, end, Nat.add(En.Words(c), En.Place(i, p, c)), Mn.W(Nat.add(N.Piece.pages(c), En.Page(i, p, c))), ee, end.page(i, p, c)), g), id))

# A lane whose piece is a note
# ----------------------------

def Nurs() -> Nat:
  U32.to_nat(32768)

# from the start of the piece to the end of the room
def Upto() -> Nat:
  U32.to_nat(33728)

def before.ne(+x: U32, +e: U32, h: {U32.is_lt(x, U32.inc(e)) == True{} : Bool}) -> {U32.is_eq(x, U32.add(e, 1)) == False{} : Bool}:
  %Equal.sym(U32, U32.add(e, 1), U32.inc(e), Oi.u32.inc_eq(e)) : {U32.is_eq(x, _) == False{} : Bool}
  Q.lt.ne(x, U32.inc(e), h)

def half(+v: Mm.Buffers, +q: Nat, +k: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(1n+k, Q.times2(13n, q))) -> W.In(v, 1, U32.add(Ls.At(k), 1)):
  K.p2.snd(W.In(v, 1, Ls.At(k)), W.In(v, 1, U32.add(Ls.At(k), 1)), Rf.buf.in.slot(v, 1, q, k, pg, fq, le))

def freshed(+v: Mm.Buffers, +two: Nat, +b: Nat, +pc: U32, +e: U32, +q: Nat, +sz: Sized(v, two), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Td2.Long(Ef.Head(b), q)) -> St.There(Fc.Freshed(Cd.Low8(b), pc, Rel(two), e), v):
  +f = {Ef.low.fits(Nat.add(960n, Ef.Head(b)), q, fq, le) : {Nu.fits(Nm.n32(), Q.times2(3n, Nat.add(960n, Ef.Head(b)))) == True{} : Bool}}
  +bl = {(%Equal.sym(U32, Fc.Bells.place(Cd.Low8(b)), U32.add(Ls.At(Td2.Late(Ef.Head(b))), 1), Ef.bells.at(b, f)) : W.In(v, 1, _); half(v, q, Td2.Late(Ef.Head(b)), fq, pg, le)) : W.In(v, 1, Fc.Bells.place(Cd.Low8(b)))}
  +ct = {(%Equal.sym(U32, Fc.Count.place(Cd.Low8(b)), U32.add(Ls.At(Ef.Head(b)), 1), Ef.count.at(b, f)) : W.In(v, 1, _); half(v, q, Ef.Head(b), fq, pg, Td2.long.low(Ef.Head(b), q, le))) : W.In(v, 1, Fc.Count.place(Cd.Low8(b)))}
  (reg(v, two, 28n, sz, {==}), (reg(v, two, 50n, sz, {==}), (reg(v, two, 42n, sz, {==}), (bl, (ct, (reg(v, two, 54n, sz, {==}), (reg(v, two, 40n, sz, {==}), (link(v, two, 86n, sz, {==}), Unit{}))))))))

# a piece of any class has room for the nursery and an old space
def wide(+c: U32, h: Mn.Class(c)) -> Gc.Le(U32.to_nat(33793), En.Words(c)):
  match h:
    case Inl{e}:
      %Equal.sym(U32, c, 0, e) : Gc.Le(U32.to_nat(33793), En.Words(_))
      {==}
    case Inr{Inl{e}}:
      %Equal.sym(U32, c, 1, e) : Gc.Le(U32.to_nat(33793), En.Words(_))
      {==}
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, c, 2, e) : Gc.Le(U32.to_nat(33793), En.Words(_))
      {==}
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, c, 3, e) : Gc.Le(U32.to_nat(33793), En.Words(_))
      {==}

def upto(+x: Nat, +y: Nat, +b: Nat, +h: Gc.Le(x, y)) -> Gc.Le(Nat.add(x, b), Nat.add(y, b)):
  Ef.le.both(x, y, b, h)

# what comes out of it
def Newly(+n: Lr.Nums, +ms: Lw.Marks(), +i: Nat, +p: U32, +c: U32, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  K.P2(Em.Ran(vs, v, Cd.Low8(Nat.add(Nat.add(Nurs(), Rt.Layout.start(Tune.layout())), En.Place(i, p, c))), Be.Begun(Tune.layout(), Nurs(), Upto(), En.Place(i, p, c), Gr.U(N.Piece.pages(c)), Rel(two), e, v)),
    Ef.Out(n, ms, mm, shown, xs, ys, ss, i, En.Place(i, p, c), Ef.Mine(Slack(), Nurs(), En.Place(i, p, c), En.Words(c), next), Be.Begun(Tune.layout(), Nurs(), Upto(), En.Place(i, p, c), Gr.U(N.Piece.pages(c)), Rel(two), e, v)))

# LEMMA. m: the epoch in which the lane made its piece last
def new(+n: Lr.Nums, +ms: Lw.Marks(), +i: Nat, +p: U32, +c: U32, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +me: U32, +e: U32, +m: U32, +q: Nat,
  +sz: Sized(v, two), +hc: Mn.Class(c), +hm: S.Vars.has(vs, G.Me(), me), +nz: {U32.is_ne(me, 0) == True{} : Bool}, +r: Le.Room(vs), +kn: Le.Has.all(Fc.Known(Cd.Low8(En.Place(i, p, c)), Gr.U(N.Piece.pages(c)), Rel(two)), vs), +hd: S.Link.is(v, two, G.At.made(), m), +lt: {U32.is_lt(m, U32.inc(e)) == True{} : Bool}, +hep: S.Link.is(v, two, G.At.epoch(), e),
  +bk: Fc.Blank(n, v, next), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Td2.Long(Ef.Head(En.Place(i, p, c)), q), +fine: S.Cells.fine(Tune.layout(), S.Cells{mm, shown, Ap.app(xs, Con{N.Piece.spot(i, p, c), ys}), ss}), +w: Lw.Words(mm, n, ms, v, 1, 0n), +g: Gc.Le(Nat.add(8n, Nat.add(N.Piece.pages(c), En.Page(i, p, c))), N.Pages.most())) -> Newly(n, ms, i, p, c, mm, shown, xs, ys, ss, next, vs, v, two, e):
  +y = Tune.layout()
  +b = En.Place(i, p, c)
  +j = En.Words(c)
  +pc = Gr.U(N.Piece.pages(c))
  +o = {U32.to_nat(33792) : Nat}
  +t = {freshed(v, two, b, pc, e, q, sz, fq, pg, le) : St.There(Fc.Freshed(Cd.Low8(b), pc, Rel(two), e), v)}
  +v1 = Be.Placed(b, pc, Rel(two), e, v)
  +u = {cleaned(v1, two, Nat.add(Rt.Layout.start(y), b), Nat.add(Upto(), b), Nat.add(Nat.add(Nurs(), Rt.Layout.start(y)), b), sized(Fc.Freshed(Cd.Low8(b), pc, Rel(two), e), v, two, t, sz)) : St.There(Be.Cleaned(Nat.add(Rt.Layout.start(y), b), Nat.add(Upto(), b), Nat.add(Nat.add(Nurs(), Rt.Layout.start(y)), b), Rel(two)), v1)}
  +wj = {wide(c, hc) : Gc.Le(U32.to_nat(33793), j)}
  +hj = {K.le.trans(o, U32.to_nat(33793), j, {==}, wj) : Gc.Le(Nat.add(Nurs(), Rt.Layout.start(y)), j)}
  +ez = {Equal.trans(U32, Cd.Low8(j), S.Bytes(j), O.Left(pc, 16n), Equal.sym(U32, S.Bytes(j), Cd.Low8(j), En.low8(j)), Mn.page(N.Piece.pages(c))) : {Cd.Low8(j) == O.Left(pc, 16n) : U32}}
  +ls = {lows(Nat.add(Rt.Layout.start(y), b), Nat.add(Upto(), b), Nat.add(Rt.Layout.start(y), b), Nat.add(Nat.add(Nurs(), Rt.Layout.start(y)), b), Nat.add(j, b), 0n, Nat.add(N.Piece.pages(c), En.Page(i, p, c)), K.le.refl(Nat.add(Rt.Layout.start(y), b)), upto(Rt.Layout.start(y), Upto(), b, {==}), upto(Upto(), o, b, {==}), upto(U32.to_nat(33793), j, b, wj), end.page(i, p, c), g) :
    Cc.Lows(Slack(), Nat.add(Rt.Layout.start(y), b), Nat.add(Upto(), b), Nat.add(Rt.Layout.start(y), b), Nat.add(Nat.add(Nurs(), Rt.Layout.start(y)), b), Nat.add(j, b))}
  Em.new(n, ms, mm, shown, xs, ys, ss, i, Slack(), Nurs(), b, j, Upto(), next, vs, v, me, pc, Rel(two), e, q, Cd.Low8(Nat.add(Nat.add(Nurs(), Rt.Layout.start(y)), b)), hm, nz, kn, fq, pg, le, t, u, fine, {==}, hj, w,
    Be.first(n, y, 0, vs, v, pc, Rel(two), m, e, b, Slack(), Nurs(), Upto(), j, next, r, t, u, hd, hep, before.ne(m, e, lt), far(v, two, 86n, sz, {==}), far(v, two, 97n, sz, {==}), far(v, two, 96n, sz, {==}), ({==}, ({==}, ({==}, ez))), bk, {==}, {==}, ls))
