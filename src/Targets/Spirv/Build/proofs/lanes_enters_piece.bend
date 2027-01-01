# A lane takes an offer: what is known when it has entered it
# ==========================================================
#
# As ./lanes_enter_piece.bend, but nothing is left out: Full has the run, the memory and the piece, which the state behind the pass needs. Generated from it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_fresh_code.bend as Fc
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_state.bend as Es3
import ./lanes_enter_had.bend as Eh
import ./lanes_enter_piece.bend as Ec2
import ./lanes_enters_words.bend as Wd

def Xs() -> Data:
  List<&2, U32>

# the piece was a note, and the lane had no memory in this epoch
def New(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32) -> Type:
  Sigma<U32, mk => Gc.And(Gc.And(S.Link.is(v, two, G.At.made(), mk), {U32.is_lt(mk, U32.inc(e)) == True{} : Bool}), Gc.And(Fc.Blank(n, v, Nt.Wd.raw{Nil{}}), N.Notes.have(notes, N.Piece.spot(i, p, c)))) & Es3.Fresh(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, e, at, b, q)>

# the lane had a room, with no cell in it
def Old(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32) -> Type:
  Sigma<Nat, start => Sigma<Nat, lim => Sigma<Nat, j => Sigma<Nat, old => Sigma<Nat, hp => Sigma<Nat, li => Sigma<Nt.Wd, from => Sigma<Nt.Wd, to => Sigma<Nat, tp => Sigma<Nat, lm => Sigma<Nat, end => Sigma<Nt.Wd, next => Sigma<S.Lay, la => Sigma<Nat, a => Sigma<Nat, x => 
    Gc.And(Ec2.Room(n, v, ss, i, p, c, a, x, Eh.Had(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la)), Gc.And(S.Link.is(v, two, G.At.made(), U32.inc(e)), Gc.And(Gc.Le(64n, j), Eh.Lies(start, lim, j, old, end, Dp.Total(q))))) &
      Eh.Again(i, n, ms, two, top, p, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, start, lim, j, old, end, next, a, x, at, b, q)>>>>>>>>>>>>>>>

def Case(f: Bool, +i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32) -> Type:
  match f:
    case True{}:
      New(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md)
    case False{}:
      Old(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md)

# all that is known when the lane has entered the offer id
def Full(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32) -> Type:
  Gc.And(Gc.And(Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at)), Gc.And(Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), Gc.And(Ec2.Passes(i, vs, vs0, bs, lt), Gc.And(Es3.Pieces(i, p, k, c), Wd.Framed(n, top, us, v, Nt.Mem.get(m, id)))))) & Sigma<Bool, f => Case(f, i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md)>

def noted.of(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +mk: U32, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +r: Es3.Reads(n, v, id, o, b, Nt.Mem.get(m, id), at), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c),
  +hd: S.Link.is(v, two, G.At.made(), mk), +lm: {U32.is_lt(mk, U32.inc(e)) == True{} : Bool}, +bl: Fc.Blank(n, v, Nt.Wd.raw{Nil{}}), +hh: N.Notes.have(notes, N.Piece.spot(i, p, c))) -> Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md):
  ((+sm, +vw), ((+fq, +pg), ((+nm, +st), (+td, +ln)))) = cx
  ((+hn, (_, +ho)), +pl) = rc
  (((cx, rc), (en, (pa, (pc, Wd.fresh.of(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, e, at, b, lt, md, mk, q, sm, vw, en, pc, ln, hd, lm, bl, fq, pg, st, td, hn, ho,
    Es3.have.has(notes, En.Place(i, p, c), En.Words(c), hh), Eh.shown.in(m, shown, notes, ss, q, st), Em.split(notes, N.Piece.spot(i, p, c), hh), r))))), (True{}, (mk, (((hd, lm), (bl, hh)), Es3.fresh.of(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, e, at, b, lt, md, mk, q, sm, vw, en, pc, ln, hd, lm, bl, fq, pg, st, td, hn, ho,
    Es3.have.has(notes, En.Place(i, p, c), En.Words(c), hh), Eh.shown.in(m, shown, notes, ss, q, st), Em.split(notes, N.Piece.spot(i, p, c), hh), r)))))

def noted(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +mk: U32, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c),
  +hd: S.Link.is(v, two, G.At.made(), mk), +lm: {U32.is_lt(mk, U32.inc(e)) == True{} : Bool}, +bl: Fc.Blank(n, v, Nt.Wd.raw{Nil{}}), +hh: N.Notes.have(notes, N.Piece.spot(i, p, c))) -> Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md):
  noted.of(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, mk, cx, rc, Ec2.reads(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, id, o, fs, at, b, cx, rc), en, pa, pc, hd, lm, bl, hh)

def had.at(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +start: Nat, +lim: Nat, +j: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay, +a: Nat, +x: Nat, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +ro: Ec2.Room(n, v, ss, i, p, c, a, x, Eh.Had(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la)), +r: Es3.Reads(n, v, id, o, b, Nt.Mem.get(m, id), at), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c),
  +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)), +b64: Gc.Le(64n, j), +ly: Eh.Lies(start, lim, j, old, end, Dp.Total(q))) -> Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md):
  ((+sm, +vw), ((+fq, +pg), ((+nm, +st), (+td, +ln)))) = cx
  ((+hn, (_, +ho)), +pl) = rc
  (+of, ((+ix, +ct), (+f, +ee))) = ro
  (((cx, rc), (en, (pa, (pc, Wd.again.of(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, e, at, b, lt, md, q, start, lim, j, old, hp, li, from, to, tp, lm, end, next, la, a, x, sm, vw, en, pc, ln, hd, fq, pg, st, td, hn, ho, nm, of, b64, ix, ct, f, ee, ly, r))))), (False{}, (start, (lim, (j, (old, (hp, (li, (from, (to, (tp, (lm, (end, (next, (la, (a, (x, ((ro, (hd, (b64, ly))), Eh.again.of(i, n, ms, two, top, p, k, c, id, o, fs, vs0, us, v, bs, m, shown, notes, ss, e, at, b, lt, md, q, start, lim, j, old, hp, li, from, to, tp, lm, end, next, la, a, x, sm, vw, en, pc, ln, hd, fq, pg, st, td, hn, ho, nm, of, b64, ix, ct, f, ee, ly, r)))))))))))))))))))

def had.base(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +start: Nat, +lim: Nat, +j: Nat, +old: Nat, +hp: Nat, +li: Nat, +from: Nt.Wd, +to: Nt.Wd, +tp: Nat, +lm: Nat, +end: Nat, +next: Nt.Wd, +la: S.Lay, +base: Nat, +a: Nat, +x: Nat, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +ro: Ec2.Room(n, v, ss, i, p, c, a, x, Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la)), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c),
  +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)), +f0: S.Space.fit(Tune.layout(), Eb0.Space.of(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la)), +eb: {base == 960n+j : Nat}) -> Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md):
  +s = Eh.Had(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la)
  +r2 = {(%eb : Ec2.Room(n, v, ss, i, p, c, a, x, Eb0.Space.of(start, lim, _, old, hp, li, from, to, tp, lm, end, next, la)); ro) : Ec2.Room(n, v, ss, i, p, c, a, x, s)}
  +f2 = {(%eb : S.Space.fit(Tune.layout(), Eb0.Space.of(start, lim, _, old, hp, li, from, to, tp, lm, end, next, la)); f0) : S.Space.fit(Tune.layout(), s)}
  +st = {Ec2.ctx.stands(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, cx) : Dp.Stands(Tune.layout(), m, shown, notes, ss, q)}
  +of = K.p2.fst(Ap.Of(ss, 1n+i, s), Gc.And(Gc.And(N.Space.idle(n, v, s), Eh.Counts(n, v, s, a, x)), Gc.And(Gc.Le(1n+Ap.Space.old(s), N.Space.last(s)), {N.Space.last(s) == Nat.add(En.Words(c), En.Place(i, p, c)) : Nat})), r2)
  had.at(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, start, lim, j, old, hp, li, from, to, tp, lm, end, next, la, a, x, cx, rc, r2, Ec2.reads(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, id, o, fs, at, b, cx, rc), en, pa, pc, hd, Ec2.far(start, lim, 960n+j, old, hp, li, from, to, tp, lm, end, next, la, f2), Ec2.lies(start, lim, j, old, hp, li, from, to, tp, lm, end, next, la, q, 1n+i, m, shown, notes, ss, st, of, f2))

def had(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, s: S.Space, +a: Nat, +x: Nat, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +ro: Ec2.Room(n, v, ss, i, p, c, a, x, s), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c),
  +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)), +f0: S.Space.fit(Tune.layout(), s)) -> Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md):
  match s:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +li, +from, +to, +tp, +lm, +end, +next}, +la}:
      +le = {K.le.trans(960n, 1024n, base, {==}, Ec2.far(start, lim, base, old, hp, li, from, to, tp, lm, end, next, la, f0)) : Gc.Le(960n, base)}
      +j = Nat.sub(base, 960n)
      had.base(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, start, lim, j, old, hp, li, from, to, tp, lm, end, next, la, base, a, x, cx, rc, ro, en, pa, pc, hd, f0, Equal.sym(Nat, 960n+j, base, K.le.sub(960n, base, le)))
