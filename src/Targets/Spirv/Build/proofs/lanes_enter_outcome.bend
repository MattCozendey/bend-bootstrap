# A lane takes an offer, or it was dropped before: both ends of the pass
# ======================================================================
#
# From Enter.law (Goal of ./lanes_enter_law.bend) to the end of Group.decide. The word 9 or 10 of the record says which: 0 when somebody still needs the value. Taken of ./lanes_enter_ready.bend: the lane is ready for its first turn.
# Dropped: it has said 5 in its link 17 and rests (./lanes_enter_drops.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_over_text.bend as O
import ./lanes_areas.bend as Ar
import ./lanes_enter.bend as E
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_drops.bend as Dr
import ./lanes_enter_law.bend as Lx
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_quiet.bend as Qu
import ./lanes_enter_ready.bend as Rd
import ./lanes_enter_twice.bend as Tw
import ./lanes_jumps.bend as J
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_steps.bend as St
import ./lanes_takes_on.bend as To
import ./lanes_words.bend as Lw

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# what Enter leaves. x: the word of the record
def Facts(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +u1: Mm.Buffers, +c: S.Cells, +s: S.Space, +b: Bool, +x: U32, +ws: Xs(), +u: Mm.Buffers, +m: List<&2, Nt.Wd>) -> Data:
  Gc.And(L.Room(ws), Gc.And(E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s), Gc.And(S.Link.is(u, two, 17, 1), Gc.And(S.Wrote(S.Cells.mem(c), m, [Gc.Spot{S.Space.watch(s, 0n), 1n}]), Gc.And(J.Sets(us, ws, E.Enter.vars()),
    Gc.And(J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]), Gc.And(J.Runs(G.Enter(), us, v, ws, u), Gc.And(S.Note.is(u, id, U32.add(9, Me.Bit(b)), x), {U32.is_ne(x, 0) == True{} : Bool}))))))))

def Dropped(+r: End(), +l: Nat, +nn: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +u1: Mm.Buffers, +c: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32, +b: Bool, +x: U32) -> Type:
  Sigma<Xs(), ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => To.Ran(r, l, two, bs, Dr.Idle(ws), Dr.Quit(u, two)) & Facts(n, ms, two, top, id, o, fs, us, v, u1, c, s, b, x, ws, u, m)>>>

# q: the offer was dropped
def Outcome(q: Bool, +r: End(), +l: Nat, +nn: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +u1: Mm.Buffers, +c: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32, +b: Bool, +x: U32) -> Type:
  match q:
    case False{}:
      Rd.Taken(r, l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at)
    case True{}:
      Dropped(r, l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at, b, x)

def drops(+l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +x: U32,
  +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}, +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ft: A.Areas.fine(Tw.Rs(two, Ar.Watch(s))), +ba: Sc.Based(us, Ln.Start(l, two)), +ru: L.Room(us), +len: {List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
  +ko: L.Has.all(V.Un(Ep.Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), us), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : End()}, +st: J.Stands(l, c, s, u1), +nu: Ec.Numbers(S.Cells.mem(c), s), +ms9: {St.Miss([Ls.At(S.Space.watch(s, 0n)), U32.inc(Ls.At(S.Space.watch(s, 0n)))], U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))) == True{} : Bool},
  +qx: S.Note.is(u1, id, U32.add(9, Me.Bit(b)), x), +hx: {U32.is_ne(x, 0) == True{} : Bool}, g: Lx.Goal(n, ms, two, top, id, o, fs, us, v, c, s, u1, w, at)) -> Dropped(T.Code(Y.Rest(), nn, vs0, bs), l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at, b, x):
  (+ws, g1) = g
  (+u, g2) = g1
  (+m, g3) = g2
  (+run, (+wk, (_, (_, (_, (+h17, (_, (+hd, (+wr, (+js, (+wt, _))))))))))) = g3
  +s0 = Ln.Start(l, two)
  +rw = {Rd.room.on(us, ws, E.Enter.vars(), ru, js) : L.Room(ws)}
  +c1 = {S.Cells.with(c, m) : S.Cells}
  +h9 = {Qu.kept(u1, u, two, top, s, id, b, x, ms9, qx, wt) : S.Note.is(u, id, U32.add(9, Me.Bit(b)), x)}
  (ws, (u, (m, (Dr.drops(l, two, nn, vs0, v, bs, us, ws, u, id, b, x, me, md, lt, fl, Cd.Low8(Ep.Space.start(s)), sm, vw, nz, hx, rw, fi, ba, Rd.news(two, s0, b, me, md, lt, fl, ws, Rd.works.vars(id, o, fs, ws, u, n, ms, two, c1, s, wk), hd, Ep.olds(two, s0, b, me, md, lt, fl, us, ws, ru, js, ko)), Dr.seen(id, o, fs, ws, u, n, ms, two, c1, s, b, x, wk, h17, h9), first, run),
    (rw, (wk, (h17, (wr, (js, (wt, (run, (h9, hx))))))))))))

def not.no(q: Bool, h: {Bool.not(q) == False{} : Bool}) -> {q == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Bool, True{}, False{}, h)

def zero(+x: U32, h: {Bool.not(U32.is_eq(x, 0)) == False{} : Bool}) -> {x == 0 : U32}:
  Q.eq.of(x, 0, not.no(U32.is_eq(x, 0), h))

def takes(+l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +x: U32,
  +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}, +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ft: A.Areas.fine(Tw.Rs(two, Ar.Watch(s))), +ba: Sc.Based(us, Ln.Start(l, two)), +ru: L.Room(us), +len: {List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
  +ko: L.Has.all(V.Un(Ep.Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), us), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : End()}, +st: J.Stands(l, c, s, u1), +nu: Ec.Numbers(S.Cells.mem(c), s), +ms9: {St.Miss([Ls.At(S.Space.watch(s, 0n)), U32.inc(Ls.At(S.Space.watch(s, 0n)))], U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))) == True{} : Bool},
  +qx: S.Note.is(u1, id, U32.add(9, Me.Bit(b)), x), +ex: {x == 0 : U32}, g: Lx.Goal(n, ms, two, top, id, o, fs, us, v, c, s, u1, w, at)) -> Rd.Taken(T.Code(Y.Rest(), nn, vs0, bs), l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at):
  +q0 = {(%ex : S.Note.is(u1, id, U32.add(9, Me.Bit(b)), _); qx) : S.Note.is(u1, id, U32.add(9, Me.Bit(b)), 0)}
  Rd.taken(l, nn, vs0, n, ms, two, top, id, o, fs, us, v, bs, c, s, u1, w, at, b, me, md, lt, fl, sm, vw, nz, hs, fi, ft, ba, ru, ko, first, st, +u => wt => Qu.kept(u1, u, two, top, s, id, b, 0, ms9, q0, wt), Ep.entered(l, nn, vs0, n, ms, two, top, id, o, fs, us, v, bs, c, s, u1, w, at, b, me, md, lt, fl, sm, vw, nz, hs, fi, ba, ru, len, ko, first, st, nu, +u => wt => Qu.kept(u1, u, two, top, s, id, b, 0, ms9, q0, wt), g))

def outcome.if(q: Bool, +l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +x: U32,
  +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}, +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ft: A.Areas.fine(Tw.Rs(two, Ar.Watch(s))), +ba: Sc.Based(us, Ln.Start(l, two)), +ru: L.Room(us), +len: {List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
  +ko: L.Has.all(V.Un(Ep.Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), us), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : End()}, +st: J.Stands(l, c, s, u1), +nu: Ec.Numbers(S.Cells.mem(c), s), +ms9: {St.Miss([Ls.At(S.Space.watch(s, 0n)), U32.inc(Ls.At(S.Space.watch(s, 0n)))], U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))) == True{} : Bool},
  +qx: S.Note.is(u1, id, U32.add(9, Me.Bit(b)), x), +e: {U32.is_ne(x, 0) == q : Bool}, g: Lx.Goal(n, ms, two, top, id, o, fs, us, v, c, s, u1, w, at)) -> Outcome(q, T.Code(Y.Rest(), nn, vs0, bs), l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at, b, x):
  match q:
    case False{}:
      takes(l, nn, vs0, n, ms, two, top, id, o, fs, us, v, bs, c, s, u1, w, at, b, me, md, lt, fl, x, sm, vw, nz, hs, fi, ft, ba, ru, len, ko, first, st, nu, ms9, qx, zero(x, e), g)
    case True{}:
      drops(l, nn, vs0, n, ms, two, top, id, o, fs, us, v, bs, c, s, u1, w, at, b, me, md, lt, fl, x, sm, vw, nz, hs, fi, ft, ba, ru, len, ko, first, st, nu, ms9, qx, e, g)

# LEMMA. x: the word of the record, which says whether somebody dropped the offer
def outcome(+l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +x: U32,
  +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}, +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ft: A.Areas.fine(Tw.Rs(two, Ar.Watch(s))), +ba: Sc.Based(us, Ln.Start(l, two)), +ru: L.Room(us), +len: {List.length(&2, U32, us) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat},
  +ko: L.Has.all(V.Un(Ep.Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), us), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : End()}, +st: J.Stands(l, c, s, u1), +nu: Ec.Numbers(S.Cells.mem(c), s), +ms9: {St.Miss([Ls.At(S.Space.watch(s, 0n)), U32.inc(Ls.At(S.Space.watch(s, 0n)))], U32.add(Ls.At(id), U32.add(9, Me.Bit(b)))) == True{} : Bool},
  +qx: S.Note.is(u1, id, U32.add(9, Me.Bit(b)), x), g: Lx.Goal(n, ms, two, top, id, o, fs, us, v, c, s, u1, w, at)) -> Outcome(U32.is_ne(x, 0), T.Code(Y.Rest(), nn, vs0, bs), l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at, b, x):
  outcome.if(U32.is_ne(x, 0), l, nn, vs0, n, ms, two, top, id, o, fs, us, v, bs, c, s, u1, w, at, b, me, md, lt, fl, x, sm, vw, nz, hs, fi, ft, ba, ru, len, ko, first, st, nu, ms9, qx, {==}, g)
