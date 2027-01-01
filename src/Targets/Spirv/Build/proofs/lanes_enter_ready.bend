# A lane that took an offer is ready for its first turn
# =====================================================
#
# Good of ./lanes_left_law.bend, from the runs of Enter and of Top (./lanes_enter_pass.bend) and what the lane had in its variables before Enter.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/enter_ends.bend as Ee
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/top_text.bend as Tt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/work_over_text.bend as O
import ../../Machine/proofs/writes.bend as W
import ./lanes_apart.bend as Ap
import ./lanes_stands.bend as Sd
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../Link/proofs/rel.bend as Lr
import ./lanes_areas.bend as Ar
import ./lanes_enter.bend as E
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_twice.bend as Tw
import ./lanes_jumps.bend as J
import ./lanes_left_law.bend as Ll
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_takes_on.bend as To
import ./lanes_topped.bend as Td2
import ./lanes_watch.bend as Wa
import ./lanes_lane.bend as La
import ../../Machine/proofs/again.bend as Ag

def Xs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# the machine, the links and the watched frames
def areas(+y: Rt.Layout, +m0: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +st: Ar.Stands(y, m0, shown, notes, ss), +two: Nat, +sm: Sw.Small(two), +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s)) -> A.Areas.fine(Tt.Areas(Ln.Halves(two), Ar.Watch(s))):
  (({==}, {==}), ((Ar.slice.apart(two, sm), ({==}, Unit{})), ((Ar.slice.fits(two, sm), {==}), (({==}, Unit{}), (Ar.known.fits(y, m0, shown, notes, ss, st, Ar.Watch(s), 960n, 1920, {==}, Ar.front.known(y, m0, shown, notes, ss, st, l, s, e, Ar.Watch(s), 960n, Ar.watch.in(y, s))), (Unit{}, Unit{}))))))

# The variables
# -------------

# those that the pass leaves, but for Run
def Left(+lt: U32) -> L.Sets():
  [L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Stage(), 0}, L.Known{G.Flat(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Wish(), 0}, L.Known{G.Late.var(), lt}]

def left.not.enter(+lt: U32) -> L.Sets.not(Left(lt), E.Enter.vars()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def left.not.top(+lt: U32) -> L.Sets.not(Con{L.Known{Ma.Run(), 1}, Left(lt)}, J.Top.vars()):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))

def left.run(+lt: U32, +ws: Xs(), +r: L.Room(ws), h: L.Has.all(Left(lt), ws)) -> L.Has.all(Con{L.Known{Ma.Run(), 1}, Left(lt)}, Ee.Runs(ws)):
  (To.is.run(ws, r), L.keep(Left(lt), [L.Known{Ma.Run(), 1}], [Ma.Run()], ws, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))

def left.all(+lt: U32, +us: Xs(), +ws: Xs(), +xs: Xs(), +ru: L.Room(us), +rw: L.Room(ws), js: J.Sets(us, ws, E.Enter.vars()), js2: J.Sets(Ee.Runs(ws), xs, J.Top.vars()), h: L.Has.all(Left(lt), us)) -> L.Has.all(Con{L.Known{Ma.Run(), 1}, Left(lt)}, xs):
  Ep.all.stay(Con{L.Known{Ma.Run(), 1}, Left(lt)}, Ee.Runs(ws), xs, J.Top.vars(), L.room.puts([L.Known{Ma.Run(), 1}], ws, rw), js2, left.run(lt, ws, rw, Ep.all.stay(Left(lt), us, ws, E.Enter.vars(), ru, js, h, left.not.enter(lt))), left.not.top(lt))

def room.on(+vs: Xs(), +ws: Xs(), +js: Xs(), +r: L.Room(vs), h: J.Sets(vs, ws, js)) -> L.Room(ws):
  (+us, (+e, _)) = h
  %Equal.sym(Xs(), ws, L.Puts(us, vs), e) : L.Room(_)
  L.room.puts(us, vs, r)

def rows(+lt: U32, +xs: Xs(), h: L.Has.all(Con{L.Known{Ma.Run(), 1}, Left(lt)}, xs)) -> K.P2(L.Has.all(Ll.Rows(), xs), Bt.Vars.has(xs, G.Late.var(), lt)):
  (a, (b, (c, (d, (e, (f, (g, (i, _)))))))) = h
  ((b, (c, (d, (a, (e, (f, (g, Unit{}))))))), i)

def late(+lt: U32, +xs: Xs(), +h: Bt.Vars.has(xs, G.Late.var(), lt), o: Gc.Alt({lt == 0 : U32}, {lt == 1 : U32})) -> Gc.Alt(Bt.Vars.has(xs, G.Late.var(), 0), Bt.Vars.has(xs, G.Late.var(), 1)):
  match o:
    case Inl{+e}:
      Inl{(%e : Bt.Vars.has(xs, G.Late.var(), _); h)}
    case Inr{+e}:
      Inr{(%e : Bt.Vars.has(xs, G.Late.var(), _); h)}

# what Top reads of the variables. ag, sp: any two words
def Tops(+s: U32, +me: U32, +md: U32, +ag: U32, +sp: U32, +two: Nat, +b: Nat) -> L.Sets():
  V.Un(Tt.Facts(s, 1n, me, md, ag, 1, 1, sp, 0), Tw.Rs(two, b))

# The end of the pass
# -------------------

def seen.first(+u: Mm.Buffers, +two: Nat, +id: Nat, +b: Bool, +sa: U32, h: To.Seen(u, two, id, b, sa)) -> S.Link.is(u, two, 65, 3):
  (_, (_, (_, (a, _)))) = h
  a

# Top changes nothing, and the phase is that of the last entry
def Again(+n: U32, +xs: Xs(), +cs: Mm.Buffers) -> Data:
  Gc.And({T.Code(G.Top(), n, xs, cs) == Some{Me.St{xs, cs}} : End()}, Ag.Still(G.Group.slice(La.Phase.code()), n, xs, cs))

# The run m ends with xs and the buffers cs, where the lane l sees y, and it is so there
def Ends(+m: End(), +l: Nat, +two: Nat, +n: U32, +xs: Xs(), +y: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, cs => Gc.And({m == Some{Me.St{xs, cs}} : End()}, Gc.And(S.View.of(cs, l, two, y), Again(n, xs, cs))))

def ends.of(+m: End(), +l: Nat, +two: Nat, +n: U32, +vs: Xs(), +cs0: Mm.Buffers, +xs: Xs(), +y: Mm.Buffers, +bs: Mm.Buffers, +e: {m == T.Code(G.Top(), n, vs, cs0) : End()}, go: @+cs: Mm.Buffers -> {T.Code(G.Top(), n, vs, cs0) == Some{Me.St{xs, cs}} : End()} -> Again(n, xs, cs), h: To.Ran(m, l, two, bs, xs, y)) -> To.Ran(m, l, two, bs, xs, y) & Ends(m, l, two, n, xs, y):
  (+cs, h1) = h
  (+a, h2) = h1
  (+vw, h3) = h2
  (+ba, k) = h3
  ((cs, (a, (vw, (ba, k)))), (cs, (a, (vw, go(cs)(Equal.trans(End(), T.Code(G.Top(), n, vs, cs0), m, Some{Me.St{xs, cs}}, Equal.sym(End(), m, T.Code(G.Top(), n, vs, cs0), e), a))))))

def ends.enter(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +us: Xs(), +ws: Xs(), +u: Mm.Buffers, +xs: Xs(), +y: Mm.Buffers, +id: Nat, +bk: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +sa: U32, +ag: U32, +sp: U32, +b: Nat, +p: Nat, +sm: Sw.Small(two), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +r: L.Room(ws),
  +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ha: L.Has.all(V.Un(To.Vars(Ln.Start(l, two), bk, me, md, lt, fl), To.Rs(two)), ws), +se: To.Seen(u, two, id, bk, sa), +ft: A.Areas.fine(Tw.Rs(two, b)), +tp: L.Has.all(Tops(Ln.Start(l, two), me, md, ag, sp, two, b), Ee.Runs(ws)),
  +fq: Wa.Fits16(p), +pg: Wa.Pages(u, p), +le: Td2.Long(b, p), +h54: {Me.Read(u, 0, 54) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, +first: {T.Code(X.First(), n, vs, bs) == T.Code(G.Enter(), n, us, bs) : End()}, h: To.Ran(T.Code(G.Enter(), n, us, bs), l, two, bs, ws, u), g: To.Ran(T.Code(Y.Rest(), n, vs, bs), l, two, bs, xs, y)) -> To.Ran(T.Code(Y.Rest(), n, vs, bs), l, two, bs, xs, y) & Ends(T.Code(Y.Rest(), n, vs, bs), l, two, n, xs, y):
  (+cs, h1) = h
  (+a, h2) = h1
  (+vw, _) = h2
  +s = Ln.Start(l, two)
  +e1 = Ee.entered()(vs, bs, us, bs, ws, cs, Ln.Halves(two), id, s, n, bk, me, 0, 0, first, a, To.lent(me, nz), {==}, fi, Ln.fine(two, sm), r, To.to.over(ws, two, id, s, bk, me, md, lt, fl, ha), To.over.words(cs, l, two, id, u, bk, sa, sm, vw, se))
  +e2 = To.ends(l, two, n, ws, cs, u, id, bk, me, md, lt, fl, sa, sm, vw, nz, r, ha, se)
  +h65 = {seen.first(u, two, id, bk, sa, se) : S.Link.is(u, two, 65, 3)}
  ends.of(T.Code(Y.Rest(), n, vs, bs), l, two, n, Ee.Runs(ws), cs, xs, y, bs, Equal.trans(End(), T.Code(Y.Rest(), n, vs, bs), T.Code(Y.Last(), n, Ee.Runs(ws), cs), T.Code(G.Top(), n, Ee.Runs(ws), cs), e1, e2),
    +ds => +r1 => (Tw.fixed(Ln.Halves(two), b, s, 1n, me, md, ag, 1, 1, sp, 0, Tw.Seen(u, b, 0n), Tw.Seen(u, b, 959n), A.Num{Tw.Seen(u, b, 1n)}, A.Num{3}, n, Ee.Runs(ws), cs, {==}, ft, L.room.puts([L.Known{Ma.Run(), 1}], ws, r), tp, Tw.words(two, l, b, u, cs, p, sm, fq, pg, le, vw, h54, h65), xs, ds, r1), Tw.phase(Ln.Halves(two), b, s, 0n, me, md, ag, 1, 1, sp, 0, Tw.Seen(u, b, 0n), Tw.Seen(u, b, 959n), A.Num{Tw.Seen(u, b, 1n)}, A.Num{3}, n, Ee.Runs(ws), cs, {==}, {==}, ft, L.room.puts([L.Known{Ma.Run(), 1}], ws, r), tp, Tw.words(two, l, b, u, cs, p, sm, fq, pg, le, vw, h54, h65), xs, ds, r1)), g)

# What Watches and Knows of ./lanes_lane.bend ask
# -----------------------------------------------

def good.of(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +lt: U32, +xs: Xs(), +y: Mm.Buffers, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +ne: {U32.is_eq(n, 0) == False{} : Bool}, +o: Gc.Alt({lt == 0 : U32}, {lt == 1 : U32}), +rx: L.Room(xs), +ks: K.P2(L.Has.all(Ll.Rows(), xs), Bt.Vars.has(xs, G.Late.var(), lt)), h: Ends(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), l, two, n, xs, y)) -> Ll.Good(n, vs, bs):
  (+cs, (+a, (_, (+t, +ph)))) = h
  (xs, (cs, ((a, ru), (K.p2.fst(L.Has.all(Ll.Rows(), xs), Bt.Vars.has(xs, G.Late.var(), lt), ks), (late(lt, xs, K.p2.snd(L.Has.all(Ll.Rows(), xs), Bt.Vars.has(xs, G.Late.var(), lt), ks), o), (t, (rx, (ne, ph))))))))

# LEMMA. us: the variables at Enter; ws, u: after it; xs, y: after Top
def good(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +lt: U32, +us: Xs(), +ws: Xs(), +xs: Xs(), +y: Mm.Buffers, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +ne: {U32.is_eq(n, 0) == False{} : Bool}, +o: Gc.Alt({lt == 0 : U32}, {lt == 1 : U32}), +r0: L.Room(us), +rw: L.Room(ws), +ks: L.Has.all(Left(lt), us), +js: J.Sets(us, ws, E.Enter.vars()), +js2: J.Sets(Ee.Runs(ws), xs, J.Top.vars()),
  h: Ends(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), l, two, n, xs, y)) -> Ll.Good(n, vs, bs):
  good.of(n, vs, bs, l, two, lt, xs, y, ru, ne, o, room.on(Ee.Runs(ws), xs, J.Top.vars(), L.room.puts([L.Known{Ma.Run(), 1}], ws, rw), js2), rows(lt, xs, left.all(lt, us, ws, xs, r0, rw, js, js2, ks)), h)

# With the state
# --------------

def sub.one(+base: Nat, +b: Nat, +e: {Nat.add(960n, b) == base : Nat}) -> {Nat.sub(base, 959n) == 1n+b : Nat}:
  %e : {Nat.sub(_, 959n) == 1n+b : Nat}
  K.sub.add(959n, 1n+b)

# the register of the watched frames, and that they are in the memory of q pages
def Watched(+s: S.Space, +u: Mm.Buffers, +q: Nat) -> Data:
  K.P2({Me.Read(u, 0, 54) == Some{Cd.Low8(Nat.add(960n, Ar.Watch(s)))} : Maybe<&2, U32>}, Td2.Long(Ar.Watch(s), q))

def watched(s: S.Space, +n: Lr.Nums, +u: Mm.Buffers, +q: Nat, h: S.Space.at(n, u, s), +lo: Gc.Le(960n, Sd.Base(s)), +le: Gc.Le(1n+S.Space.watch(s, 958n), Q.times2(13n, q))) -> Watched(s, u, q):
  match s h:
    case S.Space{_, _, +base, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +f}}}}}:
      +b = Nat.sub(base, 960n)
      +e = {K.le.sub(960n, base, lo) : {Nat.add(960n, b) == base : Nat}}
      +l2 = {(%sub.one(base, b, e) : Gc.Le(1n+Nat.add(_, 958n), Q.times2(13n, q)); le) : Gc.Le(1n+Nat.add(1n+b, 958n), Q.times2(13n, q))}
      ((%Equal.sym(Nat, Nat.add(960n, b), base, e) : {Me.Read(u, 0, 54) == Some{Cd.Low8(_)} : Maybe<&2, U32>}; Tw.base.of(n, u, base, f)),
        K.le.trans(960n+b, 1n+Nat.add(1n+b, 958n), Q.times2(13n, q), Li.le([b], [], Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{958n}}}, Unit{}, {==}), l2))

def held(+vs: Xs(), +i: U32, +r: L.Room(vs), +g: L.Yes(L.Ok(i))) -> Hp.Ex(U32, a => Bt.Vars.has(vs, i, a)):
  Ll.some(Me.At(U32, vs, i, 0), L.there(vs, i, r, g))

def works.vars(+id: Nat, +o: S.Offer, +fs: S.Frames(), +ws: Xs(), +u: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, c: S.Cells, +s: S.Space, h: E.Works(id, o, fs, ws, u, n, ms, two, c, s)) -> K.P2(Bt.Vars.has(ws, G.Ent(), 1), Bt.Vars.has(ws, G.Fc(), 1)):
  match c h:
    case S.Cells{_, _, _, _} Tuple{Tuple{_, Tuple{a, Tuple{b, _}}}, _}:
      (a, b)

# what Top reads, on the variables ws and then with Run
def tops(+two: Nat, +b: Nat, +s: U32, +bk: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +ag: U32, +sp: U32, +ws: Xs(), +rw: L.Room(ws), +ho: L.Has.all(V.Un(Ep.Old(s, bk, me, md, lt, fl), To.Rs(two)), ws), +he: K.P2(Bt.Vars.has(ws, G.Ent(), 1), Bt.Vars.has(ws, G.Fc(), 1)), +ha: Bt.Vars.has(ws, G.Aged(), ag), +hrp: Bt.Vars.has(ws, G.Ripe(), 1), +hs: Bt.Vars.has(ws, G.Spec(), sp), +hd: Bt.Vars.has(ws, G.Ready(), 0)) -> L.Has.all(Tops(s, me, md, ag, sp, two, b), Ee.Runs(ws)):
  (_, (_, (h1, (h2, (_, (_, (_, (h3, (h4, _))))))))) = ho
  (e1, e2) = he
  L.keep(Tops(s, me, md, ag, sp, two, b), [L.Known{Ma.Run(), 1}], [Ma.Run()], ws, rw, {==}, {==}, (h3, (h4, (e1, (h2, (h1, (ha, (e2, (hrp, (hs, (hd, Unit{})))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))

def news(+two: Nat, +s: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +ws: Xs(), +he: K.P2(Bt.Vars.has(ws, G.Ent(), 1), Bt.Vars.has(ws, G.Fc(), 1)), +hd: S.Vars.has(ws, G.Ready(), 0), h: L.Has.all(V.Un(Ep.Old(s, b, me, md, lt, fl), To.Rs(two)), ws)) -> L.Has.all(V.Un(To.Vars(s, b, me, md, lt, fl), To.Rs(two)), ws):
  Ep.news(two, s, b, me, md, lt, fl, ws, K.p2.snd(Bt.Vars.has(ws, G.Ent(), 1), Bt.Vars.has(ws, G.Fc(), 1), he), hd, h)

# WHAT THE PASS GIVES, as Done of ./lanes_enter_pass.bend, and that the lane is ready
def Taken(+r: End(), +l: Nat, +nn: U32, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +u1: Mm.Buffers, +c: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32) -> Type:
  Sigma<Xs(), ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m => Sigma<Xs(), xs => Sigma<Mm.Buffers, y => Sigma<List<&2, Nt.Wd>, m2 => (To.Ran(r, l, two, bs, xs, y) & Ends(r, l, two, nn, xs, y)) & Ep.Facts(n, ms, two, top, id, o, fs, us, v, u1, c, s, w, at, ws, u, m, xs, y, m2)>>>>>>

def seen.of(+u: Mm.Buffers, +two: Nat, +id: Nat, +b: Bool, +n: Lr.Nums, +ms: Lw.Marks(), +o: S.Offer, +fs: S.Frames(), +ws: Xs(), +c: S.Cells, +s: S.Space, +wk: E.Works(id, o, fs, ws, u, n, ms, two, c, s), +h17: S.Link.is(u, two, 17, 1), +q: S.Note.is(u, id, U32.add(9, Me.Bit(b)), 0), +hs: {U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}) -> To.Seen(u, two, id, b, Cd.Low8(Ep.Space.start(s))):
  +ow = Ep.own.links(id, o, fs, ws, u, n, ms, two, c, s, wk)
  (h17, (K.p2.snd(S.Link.is(u, two, 65, 3), S.Link.is(u, two, G.At.own(), S.Bytes(id)), ow), (q, (K.p2.fst(S.Link.is(u, two, 65, 3), S.Link.is(u, two, G.At.own(), S.Bytes(id)), ow), (Ep.start(n, u, s, Ep.space.of(id, o, fs, ws, u, n, ms, two, c, s, wk)), hs)))))

def both.of(+ws: Xs(), a: Hp.Ex(U32, a => Bt.Vars.has(ws, G.Aged(), a)), b: Hp.Ex(U32, b => Bt.Vars.has(ws, G.Spec(), b))) -> Hp.Ex(U32, a => Hp.Ex(U32, b => K.P2(Bt.Vars.has(ws, G.Aged(), a), Bt.Vars.has(ws, G.Spec(), b)))):
  (+x, +e) = a
  (+z, +f) = b
  (x, (z, (e, f)))

def held.two(+ws: Xs(), +r: L.Room(ws)) -> Hp.Ex(U32, a => Hp.Ex(U32, b => K.P2(Bt.Vars.has(ws, G.Aged(), a), Bt.Vars.has(ws, G.Spec(), b)))):
  both.of(ws, held(ws, G.Aged(), r, {==}), held(ws, G.Spec(), r, {==}))

# the lemma, with the words that it reads of the state
def taken.of(+l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +ag: U32, +sp: U32, +p: Nat, +ws: Xs(), +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +xs: Xs(), +y: Mm.Buffers, +m2: List<&2, Nt.Wd>,
  +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}, +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ft: A.Areas.fine(Tw.Rs(two, Ar.Watch(s))), +ba: Sc.Based(us, Ln.Start(l, two)), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : End()},
  +rw: L.Room(ws), +k2: L.Has.all(V.Un(Ep.Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), ws), +as: K.P2(Bt.Vars.has(ws, G.Aged(), ag), Bt.Vars.has(ws, G.Spec(), sp)), +q: S.Note.is(u, id, U32.add(9, Me.Bit(b)), 0), +fq: Wa.Fits16(p), +pg: Wa.Pages(u, p), +wd: Watched(s, u, p),
  +fa: Ep.Facts(n, ms, two, top, id, o, fs, us, v, u1, c, s, w, at, ws, u, m, xs, y, m2), +run: J.Runs(G.Enter(), us, v, ws, u), +wk: E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s), +hrp: S.Vars.has(ws, G.Ripe(), 1), +hd: S.Vars.has(ws, G.Ready(), 0), +h17: S.Link.is(u, two, 17, 1),
  g: To.Ran(T.Code(Y.Rest(), nn, vs0, bs), l, two, bs, xs, y)) -> Taken(T.Code(Y.Rest(), nn, vs0, bs), l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at):
  +s0 = Ln.Start(l, two)
  +he = {works.vars(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s, wk) : K.P2(Bt.Vars.has(ws, G.Ent(), 1), Bt.Vars.has(ws, G.Fc(), 1))}
  (ws, (u, (m, (xs, (y, (m2, (ends.enter(l, two, nn, vs0, bs, us, ws, u, xs, y, id, b, me, md, lt, fl, Cd.Low8(Ep.Space.start(s)), ag, sp, Ar.Watch(s), p, sm, nz, rw, fi, news(two, s0, b, me, md, lt, fl, ws, he, hd, k2), seen.of(u, two, id, b, n, ms, o, fs, ws, S.Cells.with(c, m), s, wk, h17, q, hs), ft,
    tops(two, Ar.Watch(s), s0, b, me, md, lt, fl, ag, sp, ws, rw, k2, he, K.p2.fst(Bt.Vars.has(ws, G.Aged(), ag), Bt.Vars.has(ws, G.Spec(), sp), as), hrp, K.p2.snd(Bt.Vars.has(ws, G.Aged(), ag), Bt.Vars.has(ws, G.Spec(), sp), as), hd), fq, pg, K.p2.snd({Me.Read(u, 0, 54) == Some{Cd.Low8(Nat.add(960n, Ar.Watch(s)))} : Maybe<&2, U32>}, Td2.Long(Ar.Watch(s), p), wd), K.p2.fst({Me.Read(u, 0, 54) == Some{Cd.Low8(Nat.add(960n, Ar.Watch(s)))} : Maybe<&2, U32>}, Td2.Long(Ar.Watch(s), p), wd),
    first, To.ran(G.Enter(), l, nn, two, us, v, bs, ws, u, sm, {==}, ba, vw, run), g), fa)))))))

def aged(+l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +p: Nat, +ws: Xs(), +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +xs: Xs(), +y: Mm.Buffers, +m2: List<&2, Nt.Wd>,
  +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}, +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ft: A.Areas.fine(Tw.Rs(two, Ar.Watch(s))), +ba: Sc.Based(us, Ln.Start(l, two)), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : End()},
  +rw: L.Room(ws), +k2: L.Has.all(V.Un(Ep.Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), ws), +q: S.Note.is(u, id, U32.add(9, Me.Bit(b)), 0), +fq: Wa.Fits16(p), +pg: Wa.Pages(u, p), +wd: Watched(s, u, p),
  +fa: Ep.Facts(n, ms, two, top, id, o, fs, us, v, u1, c, s, w, at, ws, u, m, xs, y, m2), +run: J.Runs(G.Enter(), us, v, ws, u), +wk: E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s), +hrp: S.Vars.has(ws, G.Ripe(), 1), +hd: S.Vars.has(ws, G.Ready(), 0), +h17: S.Link.is(u, two, 17, 1),
  x: Hp.Ex(U32, a => Hp.Ex(U32, b => K.P2(Bt.Vars.has(ws, G.Aged(), a), Bt.Vars.has(ws, G.Spec(), b)))), g: To.Ran(T.Code(Y.Rest(), nn, vs0, bs), l, two, bs, xs, y)) -> Taken(T.Code(Y.Rest(), nn, vs0, bs), l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at):
  (+ag, (+sp, +as)) = x
  taken.of(l, nn, vs0, n, ms, two, top, id, o, fs, us, v, bs, c, s, u1, w, at, b, me, md, lt, fl, ag, sp, p, ws, u, m, xs, y, m2, sm, vw, nz, hs, fi, ft, ba, first, rw, k2, as, q, fq, pg, wd, fa, run, wk, hrp, hd, h17, g)

def runs.of(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +u1: Mm.Buffers, +c: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32, +ws: Xs(), +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +xs: Xs(), +y: Mm.Buffers, +m2: List<&2, Nt.Wd>, h: Ep.Facts(n, ms, two, top, id, o, fs, us, v, u1, c, s, w, at, ws, u, m, xs, y, m2)) ->
  Gc.And(Gc.And(J.Sets(us, ws, E.Enter.vars()), Gc.And(J.Sets(Ee.Runs(ws), xs, J.Top.vars()), J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]))), Gc.And(J.Runs(G.Enter(), us, v, ws, u), Gc.And(E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s), Gc.And(S.Vars.has(ws, G.Ripe(), 1), Gc.And(S.Vars.has(ws, G.Ready(), 0), S.Link.is(u, two, 17, 1)))))):
  (_, (_, (_, (_, (_, (_, (a, (b, (d, (_, (e, (f, (g, (j, (k, _))))))))))))))) = h
  ((a, (b, d)), (e, (f, (g, (j, k)))))

def join(+l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +p: Nat, +ws: Xs(), +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +xs: Xs(), +y: Mm.Buffers, +m2: List<&2, Nt.Wd>,
  +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}, +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ft: A.Areas.fine(Tw.Rs(two, Ar.Watch(s))), +ba: Sc.Based(us, Ln.Start(l, two)), +ru: L.Room(us), +ko: L.Has.all(V.Un(Ep.Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), us), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : End()},
  +lo: Gc.Le(960n, Sd.Base(s)), +q: S.Note.is(u, id, U32.add(9, Me.Bit(b)), 0), +fa: Ep.Facts(n, ms, two, top, id, o, fs, us, v, u1, c, s, w, at, ws, u, m, xs, y, m2),
  z: Gc.And(Gc.And(J.Sets(us, ws, E.Enter.vars()), Gc.And(J.Sets(Ee.Runs(ws), xs, J.Top.vars()), J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]))), Gc.And(J.Runs(G.Enter(), us, v, ws, u), Gc.And(E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s), Gc.And(S.Vars.has(ws, G.Ripe(), 1), Gc.And(S.Vars.has(ws, G.Ready(), 0), S.Link.is(u, two, 17, 1)))))),
  +fq: Wa.Fits16(p), +pg: Wa.Pages(u1, p), +le: Gc.Le(1n+S.Space.watch(s, 958n), Q.times2(13n, p)), g: To.Ran(T.Code(Y.Rest(), nn, vs0, bs), l, two, bs, xs, y)) -> Taken(T.Code(Y.Rest(), nn, vs0, bs), l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at):
  ((+js, (_, +wt)), (+run, (+wk, (+hrp, (+hd, +h17))))) = z
  +rw = {room.on(us, ws, E.Enter.vars(), ru, js) : L.Room(ws)}
  +pg2 = {Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(u1, 1), Some{U32.mul(U32.from_nat(p), 16384)}, Ep.size.of(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))], wt), pg) : Wa.Pages(u, p)}
  aged(l, nn, vs0, n, ms, two, top, id, o, fs, us, v, bs, c, s, u1, w, at, b, me, md, lt, fl, p, ws, u, m, xs, y, m2, sm, vw, nz, hs, fi, ft, ba, first, rw, Ep.olds(two, Ln.Start(l, two), b, me, md, lt, fl, us, ws, ru, js, ko), q, fq, pg2, watched(s, n, u, p, Ep.space.of(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s, wk), lo, le), fa, run, wk, hrp, hd, h17, held.two(ws, rw), g)

def reach(+l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +ws: Xs(), +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +xs: Xs(), +y: Mm.Buffers, +m2: List<&2, Nt.Wd>,
  +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}, +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ft: A.Areas.fine(Tw.Rs(two, Ar.Watch(s))), +ba: Sc.Based(us, Ln.Start(l, two)), +ru: L.Room(us), +ko: L.Has.all(V.Un(Ep.Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), us), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : End()},
  +lo: Gc.Le(960n, Sd.Base(s)), +q: S.Note.is(u, id, U32.add(9, Me.Bit(b)), 0), +fa: Ep.Facts(n, ms, two, top, id, o, fs, us, v, u1, c, s, w, at, ws, u, m, xs, y, m2),
  z: Gc.And(Gc.And(J.Sets(us, ws, E.Enter.vars()), Gc.And(J.Sets(Ee.Runs(ws), xs, J.Top.vars()), J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]))), Gc.And(J.Runs(G.Enter(), us, v, ws, u), Gc.And(E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s), Gc.And(S.Vars.has(ws, G.Ripe(), 1), Gc.And(S.Vars.has(ws, G.Ready(), 0), S.Link.is(u, two, 17, 1)))))),
  x: J.Reaches(u1, S.Space.watch(s, 958n)), g: To.Ran(T.Code(Y.Rest(), nn, vs0, bs), l, two, bs, xs, y)) -> Taken(T.Code(Y.Rest(), nn, vs0, bs), l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at):
  (+p, (+fq, (+pg, +le))) = x
  join(l, nn, vs0, n, ms, two, top, id, o, fs, us, v, bs, c, s, u1, w, at, b, me, md, lt, fl, p, ws, u, m, xs, y, m2, sm, vw, nz, hs, fi, ft, ba, ru, ko, first, lo, q, fa, z, fq, pg, le, g)

def reaches.of(+l: Nat, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, h: J.Stands(l, c, s, u1)) -> J.Reaches(u1, S.Space.watch(s, 958n)):
  (_, (_, r)) = h
  r

def wrote.of(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +u1: Mm.Buffers, +c: S.Cells, +s: S.Space, +w: Nt.Wd, +at: U32, +ws: Xs(), +u: Mm.Buffers, +m: List<&2, Nt.Wd>, +xs: Xs(), +y: Mm.Buffers, +m2: List<&2, Nt.Wd>, h: Ep.Facts(n, ms, two, top, id, o, fs, us, v, u1, c, s, w, at, ws, u, m, xs, y, m2)) -> J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]):
  (_, (_, (_, (_, (_, (_, (_, (_, (d, _))))))))) = h
  d

# LEMMA: what the pass of ./lanes_enter_pass.bend gives, and the lane is ready. The premises are those of Ep.entered
def taken(+l: Nat, +nn: U32, +vs0: Xs(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +us: Xs(), +v: Mm.Buffers, +bs: Mm.Buffers, +c: S.Cells, +s: S.Space, +u1: Mm.Buffers, +w: Nt.Wd, +at: U32, +b: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32,
  +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +hs: {U32.is_ne(Cd.Low8(Ep.Space.start(s)), 0) == True{} : Bool}, +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ft: A.Areas.fine(Tw.Rs(two, Ar.Watch(s))), +ba: Sc.Based(us, Ln.Start(l, two)), +ru: L.Room(us), +ko: L.Has.all(V.Un(Ep.Old(Ln.Start(l, two), b, me, md, lt, fl), To.Rs(two)), us), +first: {T.Code(X.First(), nn, vs0, bs) == T.Code(G.Enter(), nn, us, bs) : End()},
  +st: J.Stands(l, c, s, u1), qu: Ep.Quiet(u1, two, top, s, id, b), d: Ep.Done(T.Code(Y.Rest(), nn, vs0, bs), l, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at)) -> Taken(T.Code(Y.Rest(), nn, vs0, bs), l, nn, n, ms, two, top, id, o, fs, us, v, bs, u1, c, s, w, at):
  match d:
    case Tuple{+ws, Tuple{+u, Tuple{+m, Tuple{+xs, Tuple{+y, Tuple{+m2, Tuple{g, +fa}}}}}}}:
      +z = {runs.of(n, ms, two, top, id, o, fs, us, v, u1, c, s, w, at, ws, u, m, xs, y, m2, fa) : Gc.And(Gc.And(J.Sets(us, ws, E.Enter.vars()), Gc.And(J.Sets(Ee.Runs(ws), xs, J.Top.vars()), J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]))), Gc.And(J.Runs(G.Enter(), us, v, ws, u), Gc.And(E.Works(id, o, fs, ws, u, n, ms, two, S.Cells.with(c, m), s), Gc.And(S.Vars.has(ws, G.Ripe(), 1), Gc.And(S.Vars.has(ws, G.Ready(), 0), S.Link.is(u, two, 17, 1))))))}
      reach(l, nn, vs0, n, ms, two, top, id, o, fs, us, v, bs, c, s, u1, w, at, b, me, md, lt, fl, ws, u, m, xs, y, m2, sm, vw, nz, hs, fi, ft, ba, ru, ko, first, Ep.low(l, c, s, u1, st), qu(u)(wrote.of(n, ms, two, top, id, o, fs, us, v, u1, c, s, w, at, ws, u, m, xs, y, m2, fa)), fa, z, reaches.of(l, c, s, u1, st), g)
