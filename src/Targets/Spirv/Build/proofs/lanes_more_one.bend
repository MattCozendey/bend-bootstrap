# The record of one noted frame
# =============================
#
# one: for the frame that the word b of the memory holds there is a new entry (New of ./lanes_records_links.bend). The lane finds the pointer to the frame in b and its flag in the second half of its header (Finds of ./lanes_records.bend),
# and with the flag 1 the offer is fine.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_program.bend as Pr
import ./lanes_live.bend as V
import ./lanes_frame.bend as Fr
import ./lanes_jumps.bend as J
import ./lanes_chain.bend as Ch
import ./lanes_copies.bend as Cp
import ./lanes_apart.bend as Ap
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ./lanes_records_links.bend as Rl
import ./lanes_shows_task.bend as Ta
import ./lanes_flag_quiet.bend as Fq
import ./lanes_more_offer.bend as Mo
import ./lanes_more_head.bend as Hd
import ./lanes_more_aside.bend as As
import ./lanes_more_moved.bend as Mo2
import ./lanes_topped.bend as Td2

def New.fine(x: Rl.New, +pb: S.Blocks()) -> Data:
  match x:
    case Rl.New.offer{+o, _, _, _, _, _, _}:
      S.Offer.fine(pb, o)
    case Rl.New.closed{_, _, _, _, _, _, _}:
      Unit

# the new entry i of the frame z, which the word b holds
def One(+pb: S.Blocks(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +m: H.Mem(), +b: Nat, +hp: Nat, +i: U32, +ba: U32, +z: S.Noted) -> Data:
  Hp.Ex(Rl.New, x => Gc.And({Ta.Of(x) == z : S.Noted}, Gc.And(Rs.Finds(Rl.New.one(x), i, ba, Nil{}, v, hp), Gc.And(Ra.Pointer(Rl.New.one(x), n, ms, Nt.Mem.get(m, b)), New.fine(x, pb)))))

# The numbers
# -----------

def at.one(+b: Nat) -> {U32.add(Ls.At(b), 1) == Gr.U(Nat.add(Nat.double(b), 1n)) : U32}:
  %Equal.sym(U32, Ls.At(b), Gr.U(Nat.double(b)), Ls.at.u(b)) : {U32.add(_, 1) == Gr.U(Nat.add(Nat.double(b), 1n)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(b), 1n)), U32.add(Gr.U(Nat.double(b)), 1), Gr.nat(Nat.double(b), 1n))

def lo.at(+v: Mm.Buffers, +b: Nat, +x: U32, +y: U32, h: W.Holds(v, 1, Ls.At(b), x, y)) -> Rs.Word.is(Nil{}, v, Nat.double(b), x):
  (a, _) = h
  %Ls.at.u(b) : {Me.Read(v, 1, _) == Some{x} : Maybe<&2, U32>}
  a

def hi.at(+v: Mm.Buffers, +b: Nat, +x: U32, +y: U32, h: W.Holds(v, 1, Ls.At(b), x, y)) -> Rs.Word.is(Nil{}, v, Nat.add(Nat.double(b), 1n), y):
  (_, a) = h
  %at.one(b) : {Me.Read(v, 1, _) == Some{y} : Maybe<&2, U32>}
  a

def fits3(+a: Nat, +q: Nat, +fq: Wa.Fits16(q), +le: Gc.Le(a, Q.times2(13n, q))) -> {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}:
  D.fits.times2(3n, Nu.n29(), a, N.fits.le(Nu.n29(), a, Q.times2(13n, q), le, D.fits.times2(13n, Nu.n16(), q, fq)))

# where the flag of the frame at a is
def flag.at(+a: Nat, +fl: U32, +f: {N.fits(Nu.n32(), Q.times2(3n, a)) == True{} : Bool}, +e: {fl == Cd.Low8(a) : U32}) -> {U32.add(O.Right(fl, 2n), 1) == Gr.U(Nat.add(Nat.double(a), 1n)) : U32}:
  %Equal.sym(U32, fl, Cd.Low8(a), e) : {U32.add(O.Right(_, 2n), 1) == Gr.U(Nat.add(Nat.double(a), 1n)) : U32}
  %Equal.sym(U32, O.Right(Cd.Low8(a), 2n), Ls.At(a), Rf.low8.right2(a, f)) : {U32.add(_, 1) == Gr.U(Nat.add(Nat.double(a), 1n)) : U32}
  at.one(a)

def odd.le(+a: Nat, +q: Nat, +l: Gc.Le(1n+a, Q.times2(13n, q))) -> Gc.Le(Nat.add(Nat.double(a), 1n), Q.times2(14n, q)):
  +p = Q.times2(13n, q)
  %Q.times2.out(13n, q) : Gc.Le(Nat.add(Nat.double(a), 1n), _)
  Li.le([a, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}, Li.E.d{Li.E.v{1n}}, (l, (l, Unit{})), {==})

def odd.fits(+a: Nat, +q: Nat, +fq: Wa.Fits16(q), +l: Gc.Le(1n+a, Q.times2(13n, q))) -> Pc.Fits(Nat.add(Nat.double(a), 1n)):
  Rs.fits.wide(Nat.add(Nat.double(a), 1n), N.fits.le(Nu.n30(), Nat.add(Nat.double(a), 1n), Q.times2(14n, q), odd.le(a, q, l), D.fits.times2(14n, Nu.n16(), q, fq)))

def even.fits(+a: Nat, +q: Nat, +fq: Wa.Fits16(q), +l: Gc.Le(1n+a, Q.times2(13n, q))) -> Pc.Fits(Nat.double(a)):
  N.fits.le(Nu.n32(), Nat.double(a), Nat.add(Nat.double(a), 1n), K.le.add(Nat.double(a), 1n), odd.fits(a, q, fq, l))

def below(+b: Nat, +hp: Nat, +l: Gc.Le(1n+b, hp)) -> Gc.Le(1n+Nat.add(Nat.double(b), 1n), Nat.double(hp)):
  Li.le([b, hp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}}, Li.E.d{Li.E.v{1n}}, (l, (l, Unit{})), {==})

# The entry
# ---------

def Found(+k: Bool, +v: Mm.Buffers, +b: Nat, +hp: Nat, +i: U32, +ba: U32, +c: Nat, +fl: U32, +fh: U32, +fw: U32) -> Data:
  Rs.Finds(Rs.One{True{}, k, Nat.double(b), c, fl, fh, fw}, i, ba, Nil{}, v, hp)

def offer(+pb: S.Blocks(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +m: H.Mem(), +b: Nat, +hp: Nat, +i: U32, +ba: U32, +f: Fl.Frame, +fs: S.Frames(), +c: Nat, +fl: U32, +fh: U32, +fw: U32, fo: Found(True{}, v, b, hp, i, ba, c, fl, fh, fw), p: Lw.Is(n, ms, Nt.Mem.get(m, b), fl, fh), o: Mo.Fine(pb, f)) -> One(pb, n, ms, v, m, b, hp, i, ba, S.Noted{f, fs}):
  (+r, +g) = o
  (Rl.New.offer{S.Offer{f, r}, fs, Nat.double(b), c, fl, fh, fw}, ({==}, (fo, (p, g))))

def waits(k: Bool, +n: Lr.Nums, +y: Rt.Layout, +st: Fq.Bs(), +ps: Fq.Pts(), +v: Mm.Buffers, +m: H.Mem(), +b: Nat, +hp: Nat, +i: U32, +ba: U32, +g: Nt.Fn, +vs: Fl.Val, +fs: S.Frames(), +c: Nat, +lo: U32, +fl: U32, +fh: U32, +fw: U32, +nd: Fi.Named(st, ps), +e: {Rc.Waits(fw) == k : Bool},
  hd: Lr.Header(Lw.Marked(n, Pr.Marks(y, st, ps)), 2n+Fl.Val.length(vs), g, lo, fw), kn: V.Known(Fq.Whole(st, ps), Fl.Frame{g, vs}), +fo: Found(k, v, b, hp, i, ba, c, fl, fh, fw), +p: Lw.Is(n, Pr.Marks(y, st, ps), Nt.Mem.get(m, b), fl, fh)) -> One(Fq.Whole(st, ps), n, Pr.Marks(y, st, ps), v, m, b, hp, i, ba, S.Noted{Fl.Frame{g, vs}, fs}):
  match k:
    case False{}:
      (Rl.New.closed{Fl.Frame{g, vs}, fs, Nat.double(b), c, fl, fh, fw}, ({==}, (fo, (Unit{}, Unit{}))))
    case True{}:
      (+a, +q) = kn
      offer(Fq.Whole(st, ps), n, Pr.Marks(y, st, ps), v, m, b, hp, i, ba, Fl.Frame{g, vs}, fs, c, fl, fh, fw, fo, p, Mo.choose(Fq.Whole(st, ps), g, vs, a, q, Fq.quiet(n, y, st, ps, 2n+Fl.Val.length(vs), g, lo, fw, a, nd, q, hd, e)))

# the word b has the halves fl and fh, and the first word of the frame the halves lo and fw
def known(+n: Lr.Nums, +y: Rt.Layout, +st: Fq.Bs(), +ps: Fq.Pts(), +v: Mm.Buffers, +m: H.Mem(), +b: Nat, +hp: Nat, +i: U32, +ba: U32, +g: Nt.Fn, +vs: Fl.Val, +fs: S.Frames(), +a: Nat, +o: Bool, +q: Nat, +nd: Fi.Named(st, ps), +u: Mm.Buffers, +bb: Nat, +mv: Mo2.Moved(u, v, bb), +bl: Gc.Le(1n+bb, b), +bh: Gc.Le(1n+b, Td2.Late(bb)), +ht: Gc.Le(1n+Td2.Late(bb), Q.times2(13n, q)), +fq: Wa.Fits16(q), +ro: {Rc.Root(ba, i) == Gr.U(Nat.double(b)) : U32}, +lb: Gc.Le(1n+b, hp),
  +ew: {Nt.Mem.get(m, b) == Ch.Frame.ptr(a, o) : Nt.Wd}, +eh: {Nt.Mem.get(m, a) == Nt.Wd.hdr{2n+Fl.Val.length(vs), g} : Nt.Wd}, +la: Gc.Le(1n+a, Q.times2(13n, q)), +off: As.Off(a, hp), kn: V.Known(Fq.Whole(st, ps), Fl.Frame{g, vs}),
  hb: Lw.Has(n, Pr.Marks(y, st, ps), Nt.Mem.get(m, b), v, 1, b), ha: Lw.Has(n, Pr.Marks(y, st, ps), Nt.Mem.get(m, a), v, 1, a)) -> One(Fq.Whole(st, ps), n, Pr.Marks(y, st, ps), u, m, b, hp, i, ba, S.Noted{Fl.Frame{g, vs}, fs}):
  (+fl, (+fh, (+ib, +wb))) = hb
  (+lo, (+fw, (+ia, +wa))) = ha
  +ms = Pr.Marks(y, st, ps)
  +lt = {K.le.trans(1n+b, 1n+Td2.Late(bb), Q.times2(13n, q), K.le.trans(1n+b, Td2.Late(bb), 1n+Td2.Late(bb), bh, K.le.right(1n, Td2.Late(bb))), ht) : Gc.Le(1n+b, Q.times2(13n, q))}
  +f1 = {even.fits(bb, q, fq, K.le.trans(1n+bb, 1n+b, Q.times2(13n, q), K.le.trans(1n+bb, b, 1n+b, bl, K.le.right(1n, b)), lt)) : Pc.Fits(Nat.double(bb))}
  +f2 = {even.fits(Td2.Late(bb), q, fq, ht) : Pc.Fits(Nat.double(Td2.Late(bb)))}
  +el = {Fr.low(Lw.Marked(n, ms), a, o, fl, fh, (%ew : Lr.Is(Lw.Marked(n, ms), _, fl, fh); ib)) : {fl == Cd.Low8(a) : U32}}
  +c = Nat.add(Nat.double(a), 1n)
  waits(Rc.Waits(fw), n, y, st, ps, u, m, b, hp, i, ba, g, vs, fs, c, lo, fl, fh, fw, nd, {==}, (%eh : Lr.Is(Lw.Marked(n, ms), _, lo, fw); ia), kn,
    ((ro, (flag.at(a, fl, fits3(a, q, fq, K.le.trans(a, 1n+a, Q.times2(13n, q), K.le.right(1n, a), la)), el), {==})), ((below(b, hp, lb), As.half(a, hp, odd.fits(a, q, fq, la), off)), (Mo2.even(u, v, bb, b, fl, mv, even.fits(b, q, fq, lt), f1, f2, bl, bh, lo.at(v, b, fl, fh, wb)), (Mo2.odd(u, v, bb, b, fh, mv, odd.fits(b, q, fq, lt), f1, f2, hi.at(v, b, fl, fh, wb)), Mo2.odd(u, v, bb, a, fw, mv, odd.fits(a, q, fq, la), f1, f2, hi.at(v, a, lo, fw, wa)))))), ib)

def length.of(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +a: Nat, +k: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +wm: Lw.Words(m, n, ms, v, 1, 0n), +z: {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}) -> Gc.Le(1n+a, Q.times2(13n, q)):
  K.le.trans(1n+a, Nv.Wds.length(m), Q.times2(13n, q), Wa.snd(J.Read.some(v, 1, U32.add(Ls.At(Nat.add(a, 0n)), 1)), Gc.Le(1n+a, Nv.Wds.length(m)), Fr.there(m, a, n, ms, v, 0n, k, wm, z)), Wa.long(m, n, ms, v, q, fq, pg, wm))

def headed(+n: Lr.Nums, +y: Rt.Layout, +st: Fq.Bs(), +ps: Fq.Pts(), +v: Mm.Buffers, +m: H.Mem(), +b: Nat, +i: U32, +ba: U32, +g: Nt.Fn, +vs: Fl.Val, +fs: S.Frames(), +q: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +shown: H.Spots(),
  +nd: Fi.Named(st, ps), +u: Mm.Buffers, +bb: Nat, +mv: Mo2.Moved(u, v, bb), +bl: Gc.Le(1n+bb, b), +bh: Gc.Le(1n+b, Td2.Late(bb)), +ht: Gc.Le(1n+Td2.Late(bb), Q.times2(13n, q)), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +wm: Lw.Words(m, n, Pr.Marks(y, st, ps), v, 1, 0n), +hq: Gc.Le(hp, Q.times2(13n, q)), +ro: {Rc.Root(ba, i) == Gr.U(Nat.double(b)) : U32}, +lb: Gc.Le(1n+b, hp),
  +sp: {Rt.Layout.spare(y) == 64n : Nat}, +h4: Gc.Le(4n, hp), +ti: Gc.Le(hp, lr), +od: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old), +ap: Ap.Apart(shown, S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, fr, to, tp, full, en, next}, S.Lay{new, olds}})),
  +fit: S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, fr, to, tp, full, en, next}, S.Lay{new, olds}}), kn: V.Known(Fq.Whole(st, ps), Fl.Frame{g, vs}), h: Hd.Head(Nt.Wd.hdr{2n+Fl.Val.length(vs), g}, m, new, olds, shown, Nt.Mem.get(m, b))) ->
  One(Fq.Whole(st, ps), n, Pr.Marks(y, st, ps), u, m, b, hp, i, ba, S.Noted{Fl.Frame{g, vs}, fs}):
  (+a, (+o, (+k, (+ew, ((+z, +some), (+pl, +eh)))))) = h
  +ms = Pr.Marks(y, st, ps)
  +la = length.of(m, n, ms, v, q, a, k, fq, pg, wm, z)
  known(n, y, st, ps, v, m, b, hp, i, ba, g, vs, fs, a, o, q, nd, u, bb, mv, bl, bh, ht, fq, ro, lb, ew, eh, la, As.of(y, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, new, olds, shown, a, k, sp, h4, ti, od, some, ap, fit, pl), kn,
    Cp.word.at(m, n, ms, v, q, b, fq, pg, K.le.trans(1n+b, hp, Q.times2(13n, q), lb, hq), wm), Cp.word.at(m, n, ms, v, q, a, fq, pg, la, wm))

# LEMMA. hp: the free memory of the lane
def one(+n: Lr.Nums, +y: Rt.Layout, +st: Fq.Bs(), +ps: Fq.Pts(), +v: Mm.Buffers, +m: H.Mem(), +b: Nat, +i: U32, +ba: U32, f: Fl.Frame, +fs: S.Frames(), +q: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nt.Wd, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +shown: H.Spots(),
  +nd: Fi.Named(st, ps), +u: Mm.Buffers, +bb: Nat, +mv: Mo2.Moved(u, v, bb), +bl: Gc.Le(1n+bb, b), +bh: Gc.Le(1n+b, Td2.Late(bb)), +ht: Gc.Le(1n+Td2.Late(bb), Q.times2(13n, q)), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +wm: Lw.Words(m, n, Pr.Marks(y, st, ps), v, 1, 0n), +hq: Gc.Le(hp, Q.times2(13n, q)), +ro: {Rc.Root(ba, i) == Gr.U(Nat.double(b)) : U32}, +lb: Gc.Le(1n+b, hp),
  +sp: {Rt.Layout.spare(y) == 64n : Nat}, +h4: Gc.Le(4n, hp), +ti: Gc.Le(hp, lr), +od: Gc.Le(Nat.add(Rt.Layout.spare(y), lim), old), +ap: Ap.Apart(shown, S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, fr, to, tp, full, en, next}, S.Lay{new, olds}})),
  +fit: S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, fr, to, tp, full, en, next}, S.Lay{new, olds}}), kn: V.Known(Fq.Whole(st, ps), f), h: S.Holds(m, S.Lay{new, olds}, shown, Re.Frames.tree(Con{f, fs}), Nt.Mem.get(m, b))) ->
  One(Fq.Whole(st, ps), n, Pr.Marks(y, st, ps), u, m, b, hp, i, ba, S.Noted{f, fs}):
  match f:
    case Fl.Frame{+g, +vs}:
      headed(n, y, st, ps, v, m, b, i, ba, g, vs, fs, q, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, new, olds, shown, nd, u, bb, mv, bl, bh, ht, fq, pg, wm, hq, ro, lb, sp, h4, ti, od, ap, fit, kn, Hd.of(Fl.Frame{g, vs}, fs, m, new, olds, shown, Nt.Mem.get(m, b), h))
