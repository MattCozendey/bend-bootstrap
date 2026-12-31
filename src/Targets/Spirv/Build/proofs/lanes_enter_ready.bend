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
import ../../Machine/proofs/work_over_text.bend as O
import ./lanes_apart.bend as Ap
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

# The run m ends with xs and the buffers cs, where the lane l sees y, and there Top changes nothing
def Ends(+m: End(), +l: Nat, +two: Nat, +n: U32, +xs: Xs(), +y: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, cs => Gc.And({m == Some{Me.St{xs, cs}} : End()}, Gc.And(S.View.of(cs, l, two, y), {T.Code(G.Top(), n, xs, cs) == Some{Me.St{xs, cs}} : End()})))

def ends.of(+m: End(), +l: Nat, +two: Nat, +n: U32, +vs: Xs(), +cs0: Mm.Buffers, +xs: Xs(), +y: Mm.Buffers, +bs: Mm.Buffers, +e: {m == T.Code(G.Top(), n, vs, cs0) : End()}, go: @+cs: Mm.Buffers -> {T.Code(G.Top(), n, vs, cs0) == Some{Me.St{xs, cs}} : End()} -> {T.Code(G.Top(), n, xs, cs) == Some{Me.St{xs, cs}} : End()}, h: To.Ran(m, l, two, bs, xs, y)) -> Ends(m, l, two, n, xs, y):
  (+cs, h1) = h
  (+a, h2) = h1
  (+vw, _) = h2
  (cs, (a, (vw, go(cs)(Equal.trans(End(), T.Code(G.Top(), n, vs, cs0), m, Some{Me.St{xs, cs}}, Equal.sym(End(), m, T.Code(G.Top(), n, vs, cs0), e), a)))))

def ends.enter(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +us: Xs(), +ws: Xs(), +u: Mm.Buffers, +xs: Xs(), +y: Mm.Buffers, +id: Nat, +bk: Bool, +me: U32, +md: U32, +lt: U32, +fl: U32, +sa: U32, +ag: U32, +sp: U32, +b: Nat, +p: Nat, +sm: Sw.Small(two), +nz: {U32.is_eq(me, 0) == False{} : Bool}, +r: L.Room(ws),
  +fi: A.Areas.fine(O.Areas(Ln.Halves(two), id)), +ha: L.Has.all(V.Un(To.Vars(Ln.Start(l, two), bk, me, md, lt, fl), To.Rs(two)), ws), +se: To.Seen(u, two, id, bk, sa), +ft: A.Areas.fine(Tw.Rs(two, b)), +tp: L.Has.all(Tops(Ln.Start(l, two), me, md, ag, sp, two, b), Ee.Runs(ws)),
  +fq: Wa.Fits16(p), +pg: Wa.Pages(u, p), +le: Td2.Long(b, p), +h54: {Me.Read(u, 0, 54) == Some{Cd.Low8(Nat.add(960n, b))} : Maybe<&2, U32>}, +first: {T.Code(X.First(), n, vs, bs) == T.Code(G.Enter(), n, us, bs) : End()}, h: To.Ran(T.Code(G.Enter(), n, us, bs), l, two, bs, ws, u), g: To.Ran(T.Code(Y.Rest(), n, vs, bs), l, two, bs, xs, y)) -> Ends(T.Code(Y.Rest(), n, vs, bs), l, two, n, xs, y):
  (+cs, h1) = h
  (+a, h2) = h1
  (+vw, _) = h2
  +s = Ln.Start(l, two)
  +e1 = Ee.entered()(vs, bs, us, bs, ws, cs, Ln.Halves(two), id, s, n, bk, me, 0, 0, first, a, To.lent(me, nz), {==}, fi, Ln.fine(two, sm), r, To.to.over(ws, two, id, s, bk, me, md, lt, fl, ha), To.over.words(cs, l, two, id, u, bk, sa, sm, vw, se))
  +e2 = To.ends(l, two, n, ws, cs, u, id, bk, me, md, lt, fl, sa, sm, vw, nz, r, ha, se)
  +h65 = {seen.first(u, two, id, bk, sa, se) : S.Link.is(u, two, 65, 3)}
  ends.of(T.Code(Y.Rest(), n, vs, bs), l, two, n, Ee.Runs(ws), cs, xs, y, bs, Equal.trans(End(), T.Code(Y.Rest(), n, vs, bs), T.Code(Y.Last(), n, Ee.Runs(ws), cs), T.Code(G.Top(), n, Ee.Runs(ws), cs), e1, e2),
    +ds => +r1 => Tw.fixed(Ln.Halves(two), b, s, 1n, me, md, ag, 1, 1, sp, 0, Tw.Seen(u, b, 0n), Tw.Seen(u, b, 959n), A.Num{Tw.Seen(u, b, 1n)}, A.Num{3}, n, Ee.Runs(ws), cs, {==}, ft, L.room.puts([L.Known{Ma.Run(), 1}], ws, r), tp, Tw.words(two, l, b, u, cs, p, sm, fq, pg, le, vw, h54, h65), xs, ds, r1), g)

# What Watches and Knows of ./lanes_lane.bend ask
# -----------------------------------------------

def good.of(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +lt: U32, +xs: Xs(), +y: Mm.Buffers, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +ne: {U32.is_eq(n, 0) == False{} : Bool}, +o: Gc.Alt({lt == 0 : U32}, {lt == 1 : U32}), +rx: L.Room(xs), +ks: K.P2(L.Has.all(Ll.Rows(), xs), Bt.Vars.has(xs, G.Late.var(), lt)), h: Ends(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), l, two, n, xs, y)) -> Ll.Good(n, vs, bs):
  (+cs, (+a, (_, +t))) = h
  (xs, (cs, ((a, ru), (K.p2.fst(L.Has.all(Ll.Rows(), xs), Bt.Vars.has(xs, G.Late.var(), lt), ks), (late(lt, xs, K.p2.snd(L.Has.all(Ll.Rows(), xs), Bt.Vars.has(xs, G.Late.var(), lt), ks), o), (t, (rx, ne)))))))

# LEMMA. us: the variables at Enter; ws, u: after it; xs, y: after Top
def good(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +l: Nat, +two: Nat, +lt: U32, +us: Xs(), +ws: Xs(), +xs: Xs(), +y: Mm.Buffers, +ru: Bt.Vars.has(vs, Ma.Run(), 1), +ne: {U32.is_eq(n, 0) == False{} : Bool}, +o: Gc.Alt({lt == 0 : U32}, {lt == 1 : U32}), +r0: L.Room(us), +rw: L.Room(ws), +ks: L.Has.all(Left(lt), us), +js: J.Sets(us, ws, E.Enter.vars()), +js2: J.Sets(Ee.Runs(ws), xs, J.Top.vars()),
  h: Ends(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), l, two, n, xs, y)) -> Ll.Good(n, vs, bs):
  good.of(n, vs, bs, l, two, lt, xs, y, ru, ne, o, room.on(Ee.Runs(ws), xs, J.Top.vars(), L.room.puts([L.Known{Ma.Run(), 1}], ws, rw), js2), rows(lt, xs, left.all(lt, us, ws, xs, r0, rw, js, js2, ks)), h)
