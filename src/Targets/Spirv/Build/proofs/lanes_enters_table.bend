# A lane takes an offer: what is known in each state
# =================================================
#
# As ./lanes_enter_table.bend, with Full of ./lanes_enters_piece.bend at the end.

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
import ./lanes_make_numbers.bend as Mn
import ./lanes_areas.bend as Ar
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_state.bend as Es3
import ./lanes_enter_had.bend as Eh
import ./lanes_enter_piece.bend as Ec2
import ./lanes_enter_table.bend as Eta
import ./lanes_enters_piece.bend as Ef2

def Xs() -> Data:
  List<&2, U32>

def made(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +p0: U32, +c0: U32, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c), +hc: Mn.Class(c), +hd: S.Link.is(v, two, G.At.made(), U32.inc(e)), +s: S.Space, +a: Nat, +x: Nat, +of: Ap.Of(ss, 1n+i, s), +ix: N.Space.idle(n, v, s), +cn: Eh.Counts(n, v, s, a, x), +le: Gc.Le(1n+Ap.Space.old(s), N.Space.last(s)),
  +h0: Eta.Pieced(s, i, p0, c0), sa: Eta.Same(ss, i, p, c, p0, c0), du: Eta.Due(ss, notes, i, p, c)) -> Ef2.Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md):
  match sa du:
    case Inr{+e0} _:
      Eta.none.of(Ef2.Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md), ss, 1n+i, s, e0, of)
    case Inl{Tuple{+ep, +ek}} Inl{+hh}:
      +st = {Ec2.ctx.stands(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, cx) : Dp.Stands(Tune.layout(), m, shown, notes, ss, q)}
      +s0 = K.p2.fst(Ar.Stands(Tune.layout(), m, shown, notes, ss), Gc.And(Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, Tune.layout()))), 0n, Dp.Total(q)), Gc.Le(Ar.Top(ss), Dp.Total(q))), st)
      +h1 = {(%ep : Eta.Pieced(s, i, _, c); (%ek : Eta.Pieced(s, i, p0, _); h0)) : Eta.Pieced(s, i, p, c)}
      Eta.note.not(Ef2.Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md), m, shown, notes, ss, i, s, p, c, s0, hc, of, h1, hh)
    case Inl{_} Inr{Tuple{+z, Tuple{+og, +hz}}}:
      +es = {Eta.same.of(ss, 1n+i, z, s, og, of) : {z == s : S.Space}}
      +h1 = {(%es : Eta.Pieced(_, i, p, c); hz) : Eta.Pieced(s, i, p, c)}
      Ef2.had(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, s, a, x, cx, rc, Eta.room.of(n, v, ss, i, s, p, c, a, x, of, ix, cn, le, h1), en, pa, pc, hd, Eta.fits.of(m, shown, notes, ss, i, s, q, Ec2.ctx.stands(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, cx), of))

def new(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +mk: U32, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c), +hd: S.Link.is(v, two, G.At.made(), mk), +lm: {U32.is_lt(mk, U32.inc(e)) == True{} : Bool}, +bl: Fc.Blank(n, v, Nt.Wd.raw{Nil{}}), +no: {S.Spaces.of(ss, 1n+i) == None{} : Maybe<&2, S.Space>}, du: Eta.Due(ss, notes, i, p, c)) -> Ef2.Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md):
  match du:
    case Inl{+hh}:
      Ef2.noted(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, mk, cx, rc, en, pa, pc, hd, lm, bl, hh)
    case Inr{Tuple{+s, Tuple{+of, _}}}:
      Eta.none.of(Ef2.Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md), ss, 1n+i, s, no, of)

def takes(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +q: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +vs0: Xs(), +us: Xs(), +p: U32, +k: U32, +c: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +at: U32, +b: Bool, +lt: U32, +md: U32, +p0: U32, +c0: U32, +cx: Ec2.Ctx(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e), +rc: Ec2.Rec(n, m, shown, notes, ss, id, o, fs, at), +en: Ew.Enters(i, two, b, p, k, c, lt, md, vs0, bs, id, us), +pa: Ec2.Passes(i, vs, vs0, bs, lt), +pc: Es3.Pieces(i, p, k, c), +hc: Mn.Class(c), il: Eta.Idle(n, v, two, e, ss, i), ha: Eta.Has(v, two, e, ss, i, p0, c0), +sa: Eta.Same(ss, i, p, c, p0, c0), +du: Eta.Due(ss, notes, i, p, c)) -> Ef2.Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md):
  match il ha:
    case Inl{Tuple{+be, _}} Inl{Tuple{+hd, _}}:
      Eta.made.not(Ef2.Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md), v, two, e, hd, be)
    case Inl{Tuple{Tuple{+x, Tuple{+hd, +lm}}, +bl}} Inr{Tuple{_, +no}}:
      new(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, x, cx, rc, en, pa, pc, hd, lm, bl, no, du)
    case Inr{Tuple{+s, Tuple{+of, _}}} Inr{Tuple{_, +no}}:
      Eta.none.of(Ef2.Full(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md), ss, 1n+i, s, no, of)
    case Inr{Tuple{+s, Tuple{+of, Tuple{+ix, Tuple{+a, Tuple{+x, +cn}}}}}} Inl{Tuple{+hd, Tuple{+z, Tuple{+og, Tuple{+hz, +le}}}}}:
      +es = {Eta.same.of(ss, 1n+i, z, s, og, of) : {z == s : S.Space}}
      made(i, n, ms, two, top, q, v, bs, m, shown, notes, ss, e, vs, vs0, us, p, k, c, id, o, fs, at, b, lt, md, p0, c0, cx, rc, en, pa, pc, hc, hd, s, a, x, of, ix, cn, (%es : Gc.Le(1n+Ap.Space.old(_), N.Space.last(_)); le), (%es : Eta.Pieced(_, i, p0, c0); hz), sa, du)
