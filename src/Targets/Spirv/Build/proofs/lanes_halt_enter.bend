# The way into a stop
# ===================
#
# The first lane has a call, and stops the others: from the state of the lanes, through the run of Halt of ../../Machine/group.bend, to the state of a stop at this call (Halted.memory of lanes_now.bend), at the place where
# the collection begins. What the collection does then is `stopped` of lanes_halt_trees.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../../../Shared/proofs/eight.bend as Ei
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_words.bend as Mw
import ./lanes_halt_into.bend as Hi
import ./lanes_halt_start.bend as Hs
import ./lanes_halt_numbers.bend as Hn
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_regs.bend as Hr0
import ./lanes_halt_means.bend as Hd
import ./lanes_halt_memory.bend as Hm
import ./lanes_halt_same.bend as Hx
import ./lanes_halt_plan.bend as Hp0

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Lanes() -> Data:
  List<&2, S.Lane>

# What is known
# -------------

# the words of the machine that Halt reads: the checkpoint ends at b, the hole has hn words, the pieces are of the class c and use us pages, and the word of the last stop is not 1
def Reads(q: Hr.Vals, +mo: U32, +pc: U32, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32) -> Data:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Gc.And(Gc.And({gd == S.Bytes(b) : U32}, {U32.is_ne(gd, 0) == True{} : Bool}), Gc.And({ho == S.Bytes(hn) : U32}, Gc.And(Gc.And({cl == c : U32}, {pc == Pt.Piece.of(c) : U32}),
        Gc.And(Mn.Class(c), Gc.And(Hn.Told(U32.is_eq(mo, G.Mode.many()), us, many, c, Me.Pick(aw, U32.mul(many, Pt.Piece.of(c)), ud)), {U32.is_eq(la, 1) == False{} : Bool})))))

# the memory: the words ws of the call k and the watched frames xs hold their trees, and no cell before b points behind it
def Memory(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +k: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>) -> Data:
  Gc.And(Hm.Held(m, k, ws, xs, ks, start, lim, base, od, Gc.Regs{hp, l, from, to, top, full, end, next}, new, olds),
    Gc.And(Sh.Closed(N.Shown.low(ks, b), N.Shown.low(ks, b), m),
    Gc.And(Ah.Flats(m, N.Pages.most()),
    Hp.Ex(Nat, j => Gc.And({end == Nat.mul(j, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), j), Gc.Le(j, N.Pages.most())))))))

# and the registers, the arrays and the checkpoint of the call d
def Machine(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +bs: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +two: Nat, +bu: Mm.Buffers) -> Data:
  Gc.And(Hr0.Regs.before(nn, bu, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds),
    Gc.And(Gc.And(Gc.And(Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), nn, bu), S.Arrays.zero(bu, Nt.Mem.get(m, Nt.Flat.at()))), Hp.Ex(Nat, j => Gc.And({end == Nat.mul(j, Nt.Page.words()) : Nat}, Ls.Counts(True{}, bu, 1, 16n, j)))),
    N.Check.at(N.Prog{bs, nn, y, tp, two, ms}, fx, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, bu, Some{d}, b)))

# the state of a stop at the call k. The cells are those of the first lane, and those that the lanes see before the place o where the cells of the stop start
def Stopped(+y: Rt.Layout, +b: Nat, +base: Nat, +ks: Spots(), +new: Spots(), +olds: Spots(), +g: N.Prog, +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +m: Words(), +cs: Mm.Buffers) -> Data:
  Hp.Ex(Nat, o => N.Halted.memory(g, fx, k, Some{d}, ws, m, cs, N.Halted.spots(y, b, Hi.Low(ks, o), new, Hi.Olds(ks, olds, o), base)))

# THE STATEMENT: Halt goes on to the collection, on the buffers cs, and they are those of a stop at the call k
def Enters(+q: Hr.Vals, +vs: List<&2, U32>, +bu: Mm.Buffers, +two: Nat, +n: U32, +mo: U32, +pc: U32, +wi: U32, +y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +bs: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>) -> Data:
  Hp.Ex(Mm.Buffers, cs => Gc.And(Hr.Done(q, vs, bu, two, n, 0, mo, pc, wi, cs), Stopped(y, b, base, ks, new, olds, N.Prog{bs, nn, y, tp, two, ms}, fx, k, d, ws, m, cs)))

# The proof
# ---------

def known(q: Hr.Vals, +mo: U32, +pc: U32, +hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32, +few: Hn.Few(us, N.Piece.pages(c)), va: Hr0.Vals.are(q, hp, l, top, start, lim), h: Reads(q, mo, pc, b, hn, us, c)) -> Hd.Known(q, mo, pc, hp, l, top, start, lim, b, hn, us, c):
  match q va h:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} v0 Tuple{a, Tuple{x, Tuple{y, Tuple{z, Tuple{t, _}}}}}:
      (v0, (a, (x, (y, (z, (few, t))))))

def not.last(q: Hr.Vals, +mo: U32, +pc: U32, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32, h: Reads(q, mo, pc, b, hn, us, c)) -> {U32.is_eq(Hd.Last.is(q), 1) == False{} : Bool}:
  match q h:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, e}}}}}:
      e

# some word that Halt does not write
def some.miss(q: Hr.Vals, +two: Nat, +sm: Sw.Small(two)) -> R.Miss(Hr.Before(q), Ln.Areas(Ln.Halves(two)), 0, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 17)):
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Mw.misses(Hr.Before(Hr.Vals{la, gd, ho, many, ud, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st}), 0n, 17, Ln.Areas(Ln.Halves(two)), Ln.fine(two, sm), {==}, {==}, {==})

def number.fits(+g: Nat, +h: Mn.Near(g)) -> Mn.Fits(g):
  Ei.small.fits(g, Hn.bytes.fits(g, h))

# the class is less than 4, and the machine has it still
def class.lt(+c: U32, h: Mn.Class(c)) -> S.Yes(U32.is_lt(c, 4)):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, c, 0, e) : S.Yes(U32.is_lt(_, 4))
      {==}
    case Inr{Inl{+e}}:
      %Equal.sym(U32, c, 1, e) : S.Yes(U32.is_lt(_, 4))
      {==}
    case Inr{Inr{Inl{+e}}}:
      %Equal.sym(U32, c, 2, e) : S.Yes(U32.is_lt(_, 4))
      {==}
    case Inr{Inr{Inr{+e}}}:
      %Equal.sym(U32, c, 3, e) : S.Yes(U32.is_lt(_, 4))
      {==}

def Classed(+q: Hr.Vals, +c: U32) -> Data:
  Gc.And({Hx.Class(q) == c : U32}, S.Yes(U32.is_lt(c, 4)))

def classed(q: Hr.Vals, +mo: U32, +pc: U32, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32, h: Reads(q, mo, pc, b, hn, us, c)) -> Classed(q, c):
  match q h:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} Tuple{_, Tuple{_, Tuple{Tuple{e, _}, Tuple{l, _}}}}:
      (e, class.lt(c, l))

# where the cells go in a stop that is not the last one
def Room(+x: U32, +b: Nat, +z: Nat, +c: U32) -> Data:
  Gc.Alt({x == 1 : U32}, {z == Nat.add(N.Nursery.words(c), b) : Nat})

def room.of(+d: Ss.Call, +cs: Mm.Buffers, +two: Nat, +x: U32, +b: Nat, +z: Nat, +c: U32, +e: S.Yes(U32.is_lt(c, 4)), +l: S.Link.is(cs, two, G.At.class(), c), h: Room(x, b, z, c)) -> N.Halted.room(Some{d}, two, cs, b, x, z):
  match h:
    case Inl{e1}:
      Inl{e1}
    case Inr{e2}:
      Inr{(c, (l, (e, e2)))}

def snd.are(+a: Nat, +n: Nat, +xs: Spots(), h: P.Are(Con{Gc.Spot{a, n}, xs})) -> P.Are(xs):
  (_, t) = h
  t

def left.are(+xs: Spots(), +ys: Spots(), h: P.Split(xs, ys)) -> P.Are(xs):
  (r, _) = h
  r

def shown.are(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +ss: Lanes(), h: S.Cells.fine(y, S.Cells{m, ks, notes, ss})) -> P.Are(ks):
  (_, (_, +a)) = h
  left.are(ks, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), P.are.split(ks, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), snd.are(0n, 4n, List.append(&2, Gc.Spot, ks, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y))), P.are.of(Con{S.Low.words(), List.append(&2, Gc.Spot, ks, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)))}, a))))

# one of the two ways: o and z are where the stop starts and where the cells go, fn the words of the first nursery that it takes
def finish(+q: Hr.Vals, +vs: List<&2, U32>, +bu: Mm.Buffers, +two: Nat, +n: U32, +mo: U32, +pc: U32, +wi: U32, +y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +bs: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +cs: Mm.Buffers, +fn: Nat, +o: Nat, +z: Nat,
  +h: Hr.Ready(q, vs, bu, two, n, 0, mo, pc, wi), +dn: Hr.Done(q, vs, bu, two, n, 0, mo, pc, wi, cs), +al: V.All(R.State.ps(Hr.After(q, 0, mo, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs), +mem: Memory(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, k, ws, xs), +mac: Machine(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, two, bu), +near: Hp0.Alls(hp, l, start, lim, od), +nt: Mn.Near(top), +no: Mn.Near(o), +nz: Mn.Near(z),
  +four: Gc.Le(4n, Rt.Layout.start(y)), +up: Gc.Le(Rt.Layout.start(y), o), +sides: Hi.Sides(ks, Rt.Layout.start(y), o), +closed: Sh.Closed(Hi.Low(ks, o), Hi.Low(ks, o), m), +pl: Hp0.Placed(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, fn, o, z), +w: Hr0.Means(q, 0, mo, pc, wi, o, z, Hd.Gaps(fn, hp, l, start, lim, hn, us, c)), +fr: N.Halted.from(Some{d}, y, b, Hr0.Way(q, 0, mo, pc, wi), Hi.Low(ks, o), o, z), +ps: Gc.Le(b, start), +eb: {base == Rt.Layout.start(y) : Nat}, +cq: Classed(q, c), +rm: Room(Hr0.Way(q, 0, mo, pc, wi), b, z, c), +ka: P.Are(ks), +so: Hi.Sides(ks, Rt.Layout.old(y), b), +te: Gc.Le(top, end)) ->
  Stopped(y, b, base, ks, new, olds, N.Prog{bs, nn, y, tp, two, ms}, fx, k, d, ws, m, cs):
  (+held, (_, (+flats, +paged))) = mem
  (+rb, (+ar, +ck)) = mac
  (+n1, (+n2, (+n3, (+n4, +nd)))) = near
  (+pp, +ng) = pl
  (+ec, +lt) = cq
  +sm = Hr0.ready.small(q, vs, bu, two, n, 0, mo, pc, wi, h)
  +rd = Hr0.ready.all(q, vs, bu, two, n, 0, mo, pc, wi, h)
  +gr = Hx.ground(q, bu, cs, two, 0, mo, pc, wi, rd, al)
  +gp = {Hd.Gaps(fn, hp, l, start, lim, hn, us, c) : Nat}
  (o, Hm.stop(bs, nn, y, tp, two, ms, fx, k, d, ws, xs, m, cs, ks, start, lim, base, od, o, z, gp, Gc.Regs{hp, l, from, to, top, full, end, next}, hp, l, top, end, next, new, olds, b, Hr0.Way(q, 0, mo, pc, wi), four, up, sides, closed, pp, held,
    (Hr0.regs(q, vs, bu, two, n, 0, mo, pc, wi, cs, nn, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, o, z, gp, h, dn, al, rb, w, (n1, (n2, (nt, (n3, (n4, (no, nz)))))), nd, number.fits(gp, ng)),
      (Hx.arrays.go(bu, cs, nn, m, end, Hx.counted(q, vs, bu, two, n, 0, mo, pc, wi, cs, h, dn, sm, Hx.pages(q, bu, cs, two, 0, mo, pc, wi, rd, al)), Hx.others(q, vs, bu, two, n, 0, mo, pc, wi, cs, 1, dn, {==}), Hx.others(q, vs, bu, two, n, 0, mo, pc, wi, cs, 2, dn, {==}), ar),
        (Hx.check(N.Prog{bs, nn, y, tp, two, ms}, fx, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, Nil{}, Nil{}, Nil{}, bu, cs, d, b, Hx.marks(q, vs, bu, two, n, 0, mo, pc, wi, cs, h, dn, sm, gr), ck), Hx.last(q, cs, two, 0, mo, pc, wi, al)))), (flats, paged), fr, ps, eb, room.of(d, cs, two, Hr0.Way(q, 0, mo, pc, wi), b, z, c, lt, (%ec : S.Link.is(cs, two, G.At.class(), _); Hx.class(q, cs, two, 0, mo, pc, wi, al)), rm), ka, so, te))

def both.way(+q: Hr.Vals, +vs: List<&2, U32>, +bu: Mm.Buffers, +two: Nat, +n: U32, +mo: U32, +pc: U32, +wi: U32, +y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +bs: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +cs: Mm.Buffers, +fl: Gc.Layout.fine(y), +sn: Gc.Le(Rt.Layout.spare(y), N.Nursery.words(c)),
  +h: Hr.Ready(q, vs, bu, two, n, 0, mo, pc, wi), +dn: Hr.Done(q, vs, bu, two, n, 0, mo, pc, wi, cs), +al: V.All(R.State.ps(Hr.After(q, 0, mo, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs), +mem: Memory(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, k, ws, xs), +mac: Machine(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, two, bu), +bf: Hp0.Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c), +near: Hp0.Alls(hp, l, start, lim, od),
  +nt: Mn.Near(top), +nz: Mn.Near(Nat.add(N.Nursery.words(c), b)), +nb0: Mn.Near(b), +no: Mn.Near(Rt.Layout.old(y)), +sb: Hi.Sides(ks, Rt.Layout.start(y), b), +sa: Hi.Sides(ks, Rt.Layout.start(y), Rt.Layout.start(y)), +four: Gc.Le(4n, Rt.Layout.start(y)), +ps: Gc.Le(b, start), +up: Gc.Le(Rt.Layout.start(y), b),
  +cb: Sh.Closed(Hi.Low(ks, b), Hi.Low(ks, b), m), +ca: Sh.Closed(Hi.Low(ks, Rt.Layout.start(y)), Hi.Low(ks, Rt.Layout.start(y)), m), +eb: {base == Rt.Layout.start(y) : Nat}, +cq: Classed(q, c), +ka: P.Are(ks), +so: Hi.Sides(ks, Rt.Layout.old(y), b), +te: Gc.Le(top, end), de: Hd.Decides(y, q, mo, pc, wi, hp, l, start, lim, b, hn, us, c)) -> Stopped(y, b, base, ks, new, olds, N.Prog{bs, nn, y, tp, two, ms}, fx, k, d, ws, m, cs):
  match de:
    case Inl{Tuple{+f, +w}}:
      finish(q, vs, bu, two, n, mo, pc, wi, y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, cs, 0n, b, Nat.add(N.Nursery.words(c), b), h, dn, al, mem, mac, near, nt, nb0, nz, four, up, sb, cb, Hp0.keeps(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bf, sn), w, Inl{(f, {==})}, ps, eb, cq, Inr{{==}}, ka, so, te)
    case Inr{Tuple{+f, +w}}:
      +s0 = Rt.Layout.start(y)
      finish(q, vs, bu, two, n, mo, pc, wi, y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, cs, Rt.Layout.nursery(y), s0, Rt.Layout.old(y), h, dn, al, mem, mac, near, nt, Hn.near.up(s0, Rt.Layout.old(y), K.le.add(s0, Rt.Layout.nursery(y)), no), no, four, K.le.refl(s0), sa, ca, Hp0.drops(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bf, fl), w, Inr{(f, (Hm.low.none(ks, s0, s0, sa, K.le.refl(s0)), ({==}, {==})))}, ps, eb, cq, Inl{f}, ka, so, te)

def both(+q: Hr.Vals, +vs: List<&2, U32>, +bu: Mm.Buffers, +two: Nat, +n: U32, +mo: U32, +pc: U32, +wi: U32, +y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +bs: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +cs: Mm.Buffers, +fl: Gc.Layout.fine(y), +sn: Gc.Le(Rt.Layout.spare(y), N.Nursery.words(c)),
  +h: Hr.Ready(q, vs, bu, two, n, 0, mo, pc, wi), +dn: Hr.Done(q, vs, bu, two, n, 0, mo, pc, wi, cs), +al: V.All(R.State.ps(Hr.After(q, 0, mo, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs), +mem: Memory(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, k, ws, xs), +mac: Machine(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, two, bu), +bf: Hp0.Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c), +near: Hp0.Alls(hp, l, start, lim, od), +cq: Classed(q, c),
  de: Hd.Decides(y, q, mo, pc, wi, hp, l, start, lim, b, hn, us, c)) -> Stopped(y, b, base, ks, new, olds, N.Prog{bs, nn, y, tp, two, ms}, fx, k, d, ws, m, cs):
  (_, (+cl, _)) = mem
  (+fine, (+sp, (+low, (+eb, (+sides, (+ob, (+kb, (+nb, (+nh, (+pa, (+hs, (+nu, (+used, (+big, (+ne, +te))))))))))))))) = bf
  (_, (_, (_, (_, +nd)))) = near
  +old = Rt.Layout.old(y)
  +s0 = Rt.Layout.start(y)
  +so = K.le.add(s0, Rt.Layout.nursery(y))
  +bo = K.le.trans(old, Nat.add(Rt.Layout.spare(y), old), b, L.le.up(Rt.Layout.spare(y), old), ob)
  +zd = K.le.trans(Nat.add(N.Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), lim), od, nu, sp)
  +nz = Hn.near.up(Nat.add(N.Nursery.words(c), b), od, zd, nd)
  +nb0 = Hn.near.up(b, Nat.add(N.Nursery.words(c), b), L.le.up(N.Nursery.words(c), b), nz)
  +no = Hn.near.up(old, b, bo, nb0)
  +sb = Hp0.sides.low(ks, old, s0, b, so, sides)
  +sa = Hp0.sides.all(ks, old, b, s0, so, sides)
  +four = K.le.trans(4n, Nat.add(4n, S.Watch.words()), s0, {==}, K.le.trans(Nat.add(4n, S.Watch.words()), base, s0, low, L.le.eq(base, s0, eb)))
  +nt = Hn.near.up(top, end, te, ne)
  both.way(q, vs, bu, two, n, mo, pc, wi, y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, cs, fl, sn, h, dn, al, mem, mac, bf, near, nt, nz, nb0, no, sb, sa, four, K.le.trans(b, Nat.add(hn, b), start, L.le.up(hn, b), hs), K.le.trans(s0, old, b, so, bo), Hm.closed.at(ks, m, s0, b, sb, cl), Hm.closed.none(ks, m, s0, s0, sa, K.le.refl(s0)), eb, cq, shown.are(y, m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, fine), sides, te, de)

def near.four(+hp: Nat, +l: Nat, +start: Nat, +lim: Nat, +od: Nat, h: Hp0.Alls(hp, l, start, lim, od)) -> Hd.Near.all(hp, l, start, lim):
  (a, (b, (c, (d, _)))) = h
  (a, (b, (c, d)))

def placed.near(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +fn: Nat, +o: Nat, +z: Nat, h: Hp0.Placed(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, fn, o, z)) -> Mn.Near(Hd.Gaps(fn, hp, l, start, lim, hn, us, c)):
  (_, e) = h
  e

def before.fine(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, h: Hp0.Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c)) -> Gc.And(S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), Gc.And(Gc.Le(Nat.add(Rt.Layout.spare(y), lim), od), Gc.And(Mn.Near(end), Hn.Few(us, N.Piece.pages(c))))):
  (+fine, (+sp, (+low, (+eb, (+sides, (+ob, (+kb, (+nb, (+nh, (+pa, (+hs, (+nu, (+used, (+big, (+ne, +te))))))))))))))) = h
  (Hp0.fit.of(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, fine), (sp, (ne, Hp0.few(us, rest, notes, p, c, 0n, used))))

def enter.near(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, h: Gc.And(S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), Gc.And(Gc.Le(Nat.add(Rt.Layout.spare(y), lim), od), Gc.And(Mn.Near(end), Hn.Few(us, N.Piece.pages(c)))))) -> Gc.And(Hp0.Alls(hp, l, start, lim, od), Hn.Few(us, N.Piece.pages(c))):
  (f, (+e, (+j, w))) = h
  (Hp0.nears(y, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, f, e, j), w)

def enter.vals(+q: Hr.Vals, +vs: List<&2, U32>, +bu: Mm.Buffers, +two: Nat, +n: U32, +mo: U32, +pc: U32, +wi: U32, +y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +bs: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +h: Hr.Ready(q, vs, bu, two, n, 0, mo, pc, wi), mac: Machine(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, two, bu)) -> Hr0.Vals.are(q, hp, l, top, start, lim):
  (+rb, _) = mac
  Hr0.vals(q, nn, bu, two, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, Hr0.ready.all(q, vs, bu, two, n, 0, mo, pc, wi, h), Hr0.before.space(nn, bu, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, rb))

def enter.go(+q: Hr.Vals, +vs: List<&2, U32>, +bu: Mm.Buffers, +two: Nat, +n: U32, +mo: U32, +pc: U32, +wi: U32, +y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +bs: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +cs: Mm.Buffers, +fl: Gc.Layout.fine(y), +la: Hd.Lays(y), +sn: Gc.Le(Rt.Layout.spare(y), N.Nursery.words(c)), +h: Hr.Ready(q, vs, bu, two, n, 0, mo, pc, wi), +rs: Reads(q, mo, pc, b, hn, us, c), +bf: Hp0.Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c), +mem: Memory(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, k, ws, xs), +mac: Machine(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, two, bu),
  +dn: Hr.Done(q, vs, bu, two, n, 0, mo, pc, wi, cs), +al: V.All(R.State.ps(Hr.After(q, 0, mo, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs), nf: Gc.And(Hp0.Alls(hp, l, start, lim, od), Hn.Few(us, N.Piece.pages(c)))) -> Stopped(y, b, base, ks, new, olds, N.Prog{bs, nn, y, tp, two, ms}, fx, k, d, ws, m, cs):
  (+near, +few) = nf
  both(q, vs, bu, two, n, mo, pc, wi, y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, cs, fl, sn, h, dn, al, mem, mac, bf, near, classed(q, mo, pc, b, hn, us, c, rs),
    Hd.decides(y, la, q, mo, pc, wi, hp, l, top, start, lim, b, hn, us, c, known(q, mo, pc, hp, l, top, start, lim, b, hn, us, c, few, enter.vals(q, vs, bu, two, n, mo, pc, wi, y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, h, mac), rs), near.four(hp, l, start, lim, od, near), placed.near(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, 0n, b, Nat.add(N.Nursery.words(c), b), Hp0.keeps(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bf, sn)), placed.near(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, Rt.Layout.nursery(y), Rt.Layout.start(y), Rt.Layout.old(y), Hp0.drops(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bf, fl)), not.last(q, mo, pc, b, hn, us, c, rs)))

def enter.got(+q: Hr.Vals, +vs: List<&2, U32>, +bu: Mm.Buffers, +two: Nat, +n: U32, +mo: U32, +pc: U32, +wi: U32, +y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +bs: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +fl: Gc.Layout.fine(y), +la: Hd.Lays(y), +sn: Gc.Le(Rt.Layout.spare(y), N.Nursery.words(c)), +h: Hr.Ready(q, vs, bu, two, n, 0, mo, pc, wi), +rs: Reads(q, mo, pc, b, hn, us, c), +bf: Hp0.Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c), +mem: Memory(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, k, ws, xs), +mac: Machine(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, two, bu),
  g: Sigma<&2, &2, Mm.Buffers, cs => K.P2(Hr.Done(q, vs, bu, two, n, 0, mo, pc, wi, cs), V.All(R.State.ps(Hr.After(q, 0, mo, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs))>) -> Enters(q, vs, bu, two, n, mo, pc, wi, y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs):
  match g:
    case Tuple{+cs, Tuple{+dn, +al}}:
      (cs, (dn, enter.go(q, vs, bu, two, n, mo, pc, wi, y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, cs, fl, la, sn, h, rs, bf, mem, mac, dn, al, enter.near(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, before.fine(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bf)))))

# LEMMA: THE WAY INTO A STOP
def enter(+q: Hr.Vals, +vs: List<&2, U32>, +bu: Mm.Buffers, +two: Nat, +n: U32, +mo: U32, +pc: U32, +wi: U32, +y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +bs: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +fl: Gc.Layout.fine(y), +la: Hd.Lays(y), +sn: Gc.Le(Rt.Layout.spare(y), N.Nursery.words(c)), +h: Hr.Ready(q, vs, bu, two, n, 0, mo, pc, wi), +rs: Reads(q, mo, pc, b, hn, us, c), +bf: Hp0.Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c), +mem: Memory(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, k, ws, xs), +mac: Machine(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, two, bu)) -> Enters(q, vs, bu, two, n, mo, pc, wi, y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs):
  enter.got(q, vs, bu, two, n, mo, pc, wi, y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, bs, nn, tp, ms, fx, k, d, ws, xs, fl, la, sn, h, rs, bf, mem, mac, Hr.got(q, vs, bu, two, n, 0, mo, pc, wi, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, 17), h, some.miss(q, two, Hr0.ready.small(q, vs, bu, two, n, 0, mo, pc, wi, h))))
