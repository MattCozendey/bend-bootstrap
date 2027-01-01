# A lane takes an offer: the words of its call
# ============================================
#
# The pass of ./lanes_enter_pass.bend says nothing of the two words in the frame where the call finds them. Enter.law of ./lanes_enter.bend has them: Framed. The premises are those of `fresh` and `again` of ./lanes_enter_whole.bend, and of fresh.of and
# again.of of ./lanes_enter_state.bend and ./lanes_enter_had.bend. Generated from them. LEMMA words: then they are there in each run of Enter that is known.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ../../Link/proofs/state.bend as Ls
import ./lanes_enter.bend as E
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_topped.bend as Td2
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Machine/impl.bend as Ma
import ./lanes_enter_law.bend as Lx
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_areas.bend as Ar
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_kept.bend as Ek
import ./lanes_links.bend as Ln
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_step.bend as Es2
import ./lanes_gather.bend as Ga
import ./lanes_sees.bend as Se
import ./lanes_enter_state.bend as Es3
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Link/proofs/frames.bend as Fr0
import ../../Shader/proofs/code.bend as C
import ./lanes_enter_had.bend as Eh

def Xs() -> Data:
  List<&2, U32>

# the run of Enter writes the words of the call into its frame
def Framed(+n: Lr.Nums, +top: Nat, +us: Xs(), +v: Mm.Buffers, +w: Nt.Wd) -> Data:
  Hp.Ex(Xs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(J.Runs(G.Enter(), us, v, ws, u), Ls.Words(E.Words(w), n, u, 0, Fr0.Fp(1n, top, False{})))))

def framed(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: Xs(), +v: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, h: Lx.Goal(n, ms, two, top, id, o, fs, vs, v, c, s, u1, w, at)) -> Framed(n, top, vs, v, w):
  (+ws, h1) = h
  (+u, h2) = h1
  (_, h3) = h2
  (a, (_, (_, (b, _)))) = h3
  (ws, (u, (a, b)))

def newly(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +i: Nat, +p: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: Xs(), +v: Mm.Buffers, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +e: U32, +w: Nt.Wd, +at: U32, h: Ej.Newly(n, ms, two, top, i, p, c, id, o, fs, vs, v, mm, shown, xs, ys, ss, next, e, w, at)) -> Framed(n, top, vs, v, w):
  match h:
    case Tuple{+x, Tuple{+z, Tuple{_, g}}}:
      framed(n, ms, two, top, id, o, fs, vs, v, Ef.Got(mm, shown, xs, ys, ss, i, En.Place(i, p, c), Ej.Room(i, p, c, next), x, z), Ej.Room(i, p, c, next), Ej.Fresh(i, p, c, two, e, E.Named(v, two, id)), w, at, g)

def made(-X: Data, +i: Nat, +p: U32, +c: U32, +cs: S.Cells, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: Xs(), +v: Mm.Buffers, +w: Nt.Wd, +at: U32, h: X & Lx.Goal(n, ms, two, top, id, o, fs, vs, v, Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next)), Ej.Emptied(start, lim, base, old, end, next), Ej.Again(i, p, c, two, start, lim, old, E.Named(v, two, id)), w, at)) -> Framed(n, top, vs, v, w):
  (_, g) = h
  framed(n, ms, two, top, id, o, fs, vs, v, Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next)), Ej.Emptied(start, lim, base, old, end, next), Ej.Again(i, p, c, two, start, lim, old, E.Named(v, two, id)), w, at, g)

def fresh(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Ew.Xs(), +us: Ew.Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +mm: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +next: Nt.Wd, +e: U32, +l: U32, +h: U32, +w: Nt.Wd, +at: U32, +b: Bool, +xw: U32, +lt: U32, +md: U32, +m: U32, +q: Nat,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +nz: {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}, +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pl: Ew.Placed(two, id, Ej.Room(i, p, c, next)), +rc: Ew.Record(n, v, id, o, b, l, h, w, at, xw), +fl: {Nu.fits(Nm.n32(), i) == True{} : Bool}, +sp: En.Small(p, k, c), +pa: Ek.Past(En.Place(i, p, c), U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))),
  +t: Ej.Top(two, top), +sz: Eb0.Sized(v, two), +hc: Mn.Class(c), +hd: S.Link.is(v, two, G.At.made(), m), +lm: {U32.is_lt(m, U32.inc(e)) == True{} : Bool}, +hep: S.Link.is(v, two, G.At.epoch(), e), +bl: Fc.Blank(n, v, next), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Td2.Long(Ef.Head(En.Place(i, p, c)), q),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{mm, shown, Ap.app(xs, Con{N.Piece.spot(i, p, c), ys}), ss}), +wo: Lw.Words(mm, n, ms, v, 1, 0n), +g: Gc.Le(Nat.add(8n, Nat.add(N.Piece.pages(c), En.Page(i, p, c))), N.Pages.most()), +sh: S.Holds(mm, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), w)) -> Framed(n, top, us, v, w):
  +z = {Ew.us.of(i, two, b, p, k, c, lt, md, vs0, bs, id, us, en) : K.P2(Ew.Us(us, two, id), Le.Has.all(Ew.Kept(i, two, b, p, k, c, lt, md), us))}
  +ha = {K.p2.snd(Ew.Us(us, two, id), Le.Has.all(Ew.Kept(i, two, b, p, k, c, lt, md), us), z) : Le.Has.all(Ew.Kept(i, two, b, p, k, c, lt, md), us)}
  +u3 = {K.p2.fst(Ew.Us(us, two, id), Le.Has.all(Ew.Kept(i, two, b, p, k, c, lt, md), us), z) : Ew.Us(us, two, id)}
  +rh = {K.p2.snd({List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id))), u3) : Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)))}
  +v0 = E.Named(v, two, id)
  +j = U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))
  +s1 = {Ej.named.sized(v, two, id, sz) : Eb0.Sized(v0, two)}
  +pg1 = {Equal.trans(Maybe<&2, U32>, W.Size(v0, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Ej.named.size(v, two, id, 1, sz), pg) : Wa.Pages(v0, q)}
  newly(n, ms, two, top, i, p, c, id, o, fs, us, v, mm, shown, xs, ys, ss, next, e, w, at,
    Ej.new(n, ms, i, p, c, mm, shown, xs, ys, ss, next, us, v, two, top, Gr.U(1n+i), e, m, q, id, o, fs, l, h, w, at, t, sz, hc, nz, K.p2.fst(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)), rh), Ew.mine(i, two, b, p, k, c, lt, md, us, fl, sp, ha), hd, lm, hep, bl, fq, pg, le, fine, wo, g,
      Ew.offered(n, us, v, two, id, o, b, l, h, w, at, xw, K.p2.fst({List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id))), u3), K.p2.snd(S.Vars.has(us, G.Base(), Ln.Start(1n+i, two)), S.Vars.has(us, Ma.Two(), Gr.U(two)), Ew.base.of(i, two, b, p, k, c, lt, md, us, ha)), K.p2.snd(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)), rh), rc), sh))

def again(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Ew.Xs(), +us: Ew.Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +cs: S.Cells, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay, +e: U32, +l: U32, +h: U32, +w: Nt.Wd, +at: U32, +b: Bool, +xw: U32, +lt: U32, +md: U32,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +nz: {U32.is_ne(Gr.U(1n+i), 0) == True{} : Bool}, +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pl: Ew.Placed(two, id, Ej.Emptied(start, lim, base, old, end, next)), +rc: Ew.Record(n, v, id, o, b, l, h, w, at, xw), +fl: {Nu.fits(Nm.n32(), i) == True{} : Bool}, +sp: En.Small(p, k, c),
  +t: Ej.Top(two, top), +sz: Eb0.Sized(v, two), +st: J.Stands(1n+i, cs, Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la), v), +wo: Lw.Words(S.Cells.mem(cs), n, ms, v, 1, 0n), +nu: Ec.Numbers(S.Cells.mem(cs), Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la)),
  +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)), +hep: S.Link.is(v, two, G.At.epoch(), e), +ix: Cc.Idle(n, v, start, lim, base, old, end, next), +a: Gc.Le(base, start), +bb: Gc.Le(start, Nat.add(Rt.Layout.spare(Tune.layout()), lim)), +d: Gc.Le(Nat.add(Rt.Layout.spare(Tune.layout()), lim), old), +f: Gc.Le(1n+old, end), +ee: {end == Nat.add(En.Words(c), En.Place(i, p, c)) : Nat},
  +g: Gc.Le(Nat.add(8n, Nat.add(N.Piece.pages(c), En.Page(i, p, c))), N.Pages.most()), +sh: E.Shown(cs, S.Offer.frame(o), fs, w)) -> Framed(n, top, us, v, w):
  +z = {Ew.us.of(i, two, b, p, k, c, lt, md, vs0, bs, id, us, en) : K.P2(Ew.Us(us, two, id), Le.Has.all(Ew.Kept(i, two, b, p, k, c, lt, md), us))}
  +ha = {K.p2.snd(Ew.Us(us, two, id), Le.Has.all(Ew.Kept(i, two, b, p, k, c, lt, md), us), z) : Le.Has.all(Ew.Kept(i, two, b, p, k, c, lt, md), us)}
  +u3 = {K.p2.fst(Ew.Us(us, two, id), Le.Has.all(Ew.Kept(i, two, b, p, k, c, lt, md), us), z) : Ew.Us(us, two, id)}
  +rh = {K.p2.snd({List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id))), u3) : Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)))}
  +j = U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))
  made(Gc.And(Ec.Numbers(S.Cells.mem(Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next))), Ej.Emptied(start, lim, base, old, end, next)), E.Has(n, ms, 1n+i, Ea.With(cs, 1n+i, Ej.Emptied(start, lim, base, old, end, next)), Ej.Emptied(start, lim, base, old, end, next), Ej.Again(i, p, c, two, start, lim, old, E.Named(v, two, id)))), i, p, c, cs, start, lim, base, old, end, next, n, ms, two, top, id, o, fs, us, v, w, at,
    Ej.made(n, ms, i, p, c, cs, start, lim, base, old, hp, li, from, to, tp, lm, end, next, la, us, v, two, top, Gr.U(1n+i), e, id, o, fs, l, h, w, at, t, sz, st, wo, nu, nz, K.p2.fst(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)), rh), Ew.mine(i, two, b, p, k, c, lt, md, us, fl, sp, ha), hd, hep, ix, a, bb, d, f, ee, g,
      Ew.offered(n, us, v, two, id, o, b, l, h, w, at, xw, K.p2.fst({List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id))), u3), K.p2.snd(S.Vars.has(us, G.Base(), Ln.Start(1n+i, two)), S.Vars.has(us, Ma.Two(), Gr.U(two)), Ew.base.of(i, two, b, p, k, c, lt, md, us, ha)), K.p2.snd(Le.Room(us), S.Vars.has(us, G.T(), S.Bytes(id)), rh), rc), sh))

def fresh.of(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Es3.Xs(), +us: Es3.Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +at: U32, +b: Bool, +lt: U32, +md: U32, +mk: U32, +q: Nat,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pc: Es3.Pieces(i, p, k, c), +ln: Es3.Lane(two, top, v, e), +hd: S.Link.is(v, two, G.At.made(), mk), +lm: {U32.is_lt(mk, U32.inc(e)) == True{} : Bool}, +bl: Fc.Blank(n, v, Nt.Wd.raw{Nil{}}),
  +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +st: Dp.Stands(Tune.layout(), m, shown, notes, ss, q), +td: Se.Spots.told(Es3.Told(shown, notes), n, ms, m, v), +hn: Gc.Spots.has(notes, id, 6n), +ho: S.Holds(m, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id)), +hp: Gc.Spots.has(notes, En.Place(i, p, c), En.Words(c)),
  +sin: Ap.Within(shown, 2n, Dp.Total(q)), x: Em.Split(notes, N.Piece.spot(i, p, c)), r: Es3.Reads(n, v, id, o, b, Nt.Mem.get(m, id), at)) -> Framed(n, top, us, v, Nt.Mem.get(m, id)):
  (+sp, (+ik, (+i63, +pm))) = pc
  (+tp, (+sz, +hep)) = ln
  (+xs, (+ys, +en2)) = x
  (+l, (+h, (+xw, +rc))) = r
  +y = Tune.layout()
  +ps = Es3.Told(shown, notes)
  +mm = Ga.Whole(q, m, ps)
  +a = En.Place(i, p, c)
  +nw = En.Words(c)
  +t = Dp.Total(q)
  +wm = {Es3.words.many(c, En.small.class(p, k, c, sp)) : K.P2(Gc.Le(2048n, nw), {Nat.is_eq(6n, nw) == False{} : Bool})}
  +wd = K.p2.fst(Gc.Le(2048n, nw), {Nat.is_eq(6n, nw) == False{} : Bool}, wm)
  +kid = {Dp.note(y, m, shown, notes, ss, q, id, 6n, st, hn) : Gc.And(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), t))}
  +kp = {Dp.note(y, m, shown, notes, ss, q, a, nw, st, hp) : Gc.And(Gc.Le(4n, a), Gc.Le(Nat.add(nw, a), t))}
  +ha = K.p2.fst(Gc.Le(4n, a), Gc.Le(Nat.add(nw, a), t), kp)
  +hb = K.p2.snd(Gc.Le(4n, a), Gc.Le(Nat.add(nw, a), t), kp)
  +hid = K.p2.snd(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), t), kid)
  +s0 = K.p2.fst(Ar.Stands(y, m, shown, notes, ss), Gc.And(Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, t), Gc.Le(Ar.Top(ss), t)), st)
  +bd = {Ar.note.note(y, m, shown, notes, ss, s0, id, 6n, a, nw, K.p2.snd(Gc.Le(2048n, nw), {Nat.is_eq(6n, nw) == False{} : Bool}, wm), hn, hp) : Es3.Beside(id, a, nw)}
  +fi = {K.p2.fst(S.Cells.fine(y, S.Cells{m, shown, notes, ss}), Gc.And(N.Places.real(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)))), Gc.And(N.Spaces.order(ss, y), Ar.Fits(Ar.Top(ss)))), s0) : S.Cells.fine(y, S.Cells{m, shown, notes, ss})}
  +t4 = {K.le.trans(4n, 6n+id, t, {==}, hid) : Gc.Le(4n, t)}
  +sh = {Ga.holds(q, m, ps, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id), t4, Inl{({==}, {==})}, Es2.more(shown, Ap.app(shown, notes), Se.Bottom(), Es2.left.of(shown, shown, notes, Es2.all.self(shown))), sin, ho) : S.Holds(mm, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id))}
  +pl = {Es3.placed.of(two, id, Ej.Room(i, p, c, Nt.Wd.raw{Nil{}}), a, nw, q, sm, fq, kid, ha, hb, wd, bd, {==}, {==}, K.add.zero(65n+a)) : Ew.Placed(two, id, Ej.Room(i, p, c, Nt.Wd.raw{Nil{}}))}
  +top1 = {K.le.trans(Nat.add(960n, Ef.Head(a)), Nat.add(nw, a), t, Dp.inner(a, nw, 64n, 960n, Nat.add(nw, a), K.le.refl(Nat.add(nw, a)), K.le.trans(1024n, 2048n, nw, {==}, wd)), hb) : Gc.Le(Nat.add(960n, Ef.Head(a)), t)}
  fresh(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, mm, shown, xs, ys, ss, Nt.Wd.raw{Nil{}}, e, l, h, Nt.Mem.get(m, id), at, b, xw, lt, md, mk, q, sm, vw, Es3.not.first(i, i63), en, pl, rc, Nu.fits.le(Nm.n32(), i, 63n, K.le.trans(i, 1n+i, 63n, K.le.right(1n, i), i63), {==}), sp,
    Ek.dropped(id, a, b, Ef.low.fits(Nat.add(960n, Ef.Head(a)), q, fq, top1), Wa.fits31(Ef.Head(a), q, fq, K.le.trans(Ef.Head(a), Nat.add(960n, Ef.Head(a)), t, K.le.right(960n, Ef.Head(a)), top1)), Wa.fits31(Td2.Late(Ef.Head(a)), q, fq, K.le.trans(Td2.Late(Ef.Head(a)), Nat.add(960n, Ef.Head(a)), t, K.le.right(1n, Td2.Late(Ef.Head(a))), top1)),
      Wa.fits31(4n+id, q, fq, K.le.trans(4n+id, 6n+id, t, K.le.right(2n, 4n+id), hid)), Wa.fits31(5n+id, q, fq, K.le.trans(5n+id, 6n+id, t, K.le.right(1n, 5n+id), hid)), Dp.beside(id, a, nw, 64n, K.le.trans(65n, 2048n, nw, {==}, wd), bd), Dp.beside(id, a, nw, 1023n, K.le.trans(1024n, 2048n, nw, {==}, wd), bd)),
    tp, sz, En.small.class(p, k, c, sp), hd, lm, hep, bl, fq, pg, top1, (%en2 : S.Cells.fine(y, S.Cells{mm, shown, _, ss}); fi), Ga.whole(q, m, ps, n, ms, v, fq, pg, td), Es3.pages.of(i, p, k, c, ik, pm), sh)

def again.of(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs0: Eh.Xs(), +us: Eh.Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +at: U32, +b: Bool, +lt: U32, +md: U32, +q: Nat,
  +start: Nat, +lim: Nat, +j: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay, +a: Nat, +x: Nat,
  +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pc: Es3.Pieces(i, p, k, c), +ln: Es3.Lane(two, top, v, e), +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)),
  +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +st: Dp.Stands(Tune.layout(), m, shown, notes, ss, q), +td: Se.Spots.told(Es3.Told(shown, notes), n, ms, m, v), +hn: Gc.Spots.has(notes, id, 6n), +ho: S.Holds(m, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id)),
  +nm: {n == Lw.Marked(n, ms) : Lr.Nums}, +of: Ap.Of(ss, 1n+i, Eh.Had(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la)), +b64: Gc.Le(64n, j), +ix: Cc.Idle(n, v, start, lim, 960n+j, old, end, next), +ct: Eh.Counts(n, v, Eh.Had(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la), a, x),
  +f: Gc.Le(1n+old, end), +ee: {end == Nat.add(En.Words(c), En.Place(i, p, c)) : Nat}, +ly: Eh.Lies(start, lim, j, old, end, Dp.Total(q)), r: Es3.Reads(n, v, id, o, b, Nt.Mem.get(m, id), at)) -> Framed(n, top, us, v, Nt.Mem.get(m, id)):
  (+sp, (+ik, (+i63, +pm))) = pc
  (+tp0, (+sz, +hep)) = ln
  ((+j4, (+s4, +jt)), ((+js, +sl), (+lo, +et))) = ly
  (+l, (+h, (+xw, +rc))) = r
  +y = Tune.layout()
  +ps = Es3.Told(shown, notes)
  +mm = Ga.Whole(q, m, ps)
  +t = Dp.Total(q)
  +s = Eh.Had(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la)
  +w0 = {Eh.watch.first(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la) : {S.Space.watch(s, 0n) == 1n+j : Nat}}
  +w9 = {Eh.watch.last(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la) : {S.Space.watch(s, 958n) == 959n+j : Nat}}
  +sj = {K.sub.add(960n, j) : {Nat.sub(960n+j, 960n) == j : Nat}}
  +s0 = K.p2.fst(Ar.Stands(y, m, shown, notes, ss), Gc.And(Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, t), Gc.Le(Ar.Top(ss), t)), st)
  +fi = {K.p2.fst(S.Cells.fine(y, S.Cells{m, shown, notes, ss}), Gc.And(N.Places.real(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)))), Gc.And(N.Spaces.order(ss, y), Ar.Fits(Ar.Top(ss)))), s0) : S.Cells.fine(y, S.Cells{m, shown, notes, ss})}
  +kid = {Dp.note(y, m, shown, notes, ss, q, id, 6n, st, hn) : Gc.And(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), t))}
  +hid = K.p2.snd(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), t), kid)
  +bd = {(%sj : Es3.Beside(id, _, 960n); Ar.note.front(y, m, shown, notes, ss, s0, 1n+i, s, of, id, 6n, Ar.Watch(s), 960n, hn, Ar.watch.in(y, s))) : Es3.Beside(id, j, 960n)}
  +ap = {(%sj : Ap.Apart(shown, Con{Gc.Spot{_, 960n}, Eh.Rest(start, lim, old, end)}); Ap.spans.of(ss, y, 1n+i, s, shown, of, K.p2.snd(Ap.Apart(shown, notes), Ap.Apart(shown, S.Spaces.spans(ss, y)), Ar.shown.rest(y, m, shown, notes, ss, s0)))) : Ap.Apart(shown, Con{Gc.Spot{j, 960n}, Eh.Rest(start, lim, old, end)})}
  +t4 = {K.le.trans(4n, 6n+id, t, {==}, hid) : Gc.Le(4n, t)}
  +sh = {Ga.holds(q, m, ps, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id), t4, Inl{({==}, {==})}, Es2.more(shown, Ap.app(shown, notes), Se.Bottom(), Es2.left.of(shown, shown, notes, Es2.all.self(shown))), Eh.shown.in(m, shown, notes, ss, q, st), ho) : S.Holds(mm, S.Lay{Nil{}, Nil{}}, shown, Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id))}
  +cn = {Eh.counts.at(n, ms, v, s, a, x, j, nm, w0, w9, ct) : K.P2(Lw.Has(n, ms, Nt.Wd.num{a}, v, 1, j), Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, 959n+j))}
  +ot = {K.le.trans(old, end, t, K.le.trans(old, 1n+old, end, K.le.right(1n, old), f), et) : Gc.Le(old, t)}
  +o4 = {K.le.trans(4n, start, old, s4, K.le.trans(start, Nat.add(64n, lim), old, sl, lo)) : Gc.Le(4n, old)}
  again(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, S.Cells{Td2.Mem(mm, j, a, x), shown, notes, ss}, start, lim, 960n+j, old, hp, li, from, to, tp, lm, end, next, la, e, l, h, Nt.Mem.get(m, id), at, b, xw, lt, md, sm, vw, Es3.not.first(i, i63), en,
      Eh.placed.of(two, id, start, lim, j, old, end, next, q, sm, fq, kid, ly, bd, ot), rc, Nu.fits.le(Nm.n32(), i, 63n, K.le.trans(i, 1n+i, 63n, K.le.right(1n, i), i63), {==}), sp, tp0, sz,
      (fi, (of, (%Equal.sym(Nat, S.Space.watch(s, 958n), 959n+j, w9) : J.Reaches(v, _); (q, (fq, (pg, jt)))))),
      Eh.two.words(mm, j, a, x, n, ms, v, K.le.trans(960n+j, t, Nv.Wds.length(mm), jt, Eh.long(t, 0n, m, ps)), Ga.whole(q, m, ps, n, ms, v, fq, pg, td), K.p2.fst(Lw.Has(n, ms, Nt.Wd.num{a}, v, 1, j), Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, 959n+j), cn), K.p2.snd(Lw.Has(n, ms, Nt.Wd.num{a}, v, 1, j), Lw.Has(n, ms, Nt.Wd.num{x}, v, 1, 959n+j), cn)),
      Eh.numbers.of(mm, s, a, x, j, w0, w9), hd, hep, ix, js, sl, lo, f, ee, Es3.pages.of(i, p, k, c, ik, pm),
      Eh.holds.two(mm, shown, j, a, x, Eh.Rest(start, lim, old, end), Re.Frames.tree(Con{S.Offer.frame(o), fs}), Nt.Mem.get(m, id), b64, ap, (Inl{j4}, (Inl{s4}, (Inl{o4}, Unit{}))), sh))

# LEMMA. A run has one end, so the words are in the frame of any run that is known
def words(+n: Lr.Nums, +top: Nat, +us: Xs(), +v: Mm.Buffers, +w: Nt.Wd, +ws: Xs(), +u: Mm.Buffers, +r: J.Runs(G.Enter(), us, v, ws, u), h: Framed(n, top, us, v, w)) -> Ls.Words(E.Words(w), n, u, 0, Fr0.Fp(1n, top, False{})):
  (+ws2, (+u2, (+r2, +f))) = h
  +e = {K.some.inj(Me.St, Me.St{ws2, u2}, Me.St{ws, u}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws2, u2}}, Me.Code.run(G.Enter(), 0, 0, 0, us, v), Some{Me.St{ws, u}}, Equal.sym(Maybe<&2, Me.St>, Me.Code.run(G.Enter(), 0, 0, 0, us, v), Some{Me.St{ws2, u2}}, r2), r)) : {Me.St{ws2, u2} == Me.St{ws, u} : Me.St}}
  %Equal.cong(Me.St, Mm.Buffers, x => C.St.bs(x), Me.St{ws2, u2}, Me.St{ws, u}, e) : Ls.Words(E.Words(w), n, _, 0, Fr0.Fp(1n, top, False{}))
  f
