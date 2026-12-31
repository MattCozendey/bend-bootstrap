import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/owner_gives.bend as Og
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_first_writes.bend as Fa
import ./lanes_make_words.bend as Mw
import ./lanes_owner_start.bend as Lo
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/owner_marks.bend as Mk
import ./lanes_owner_pass.bend as Po
import ./lanes_owner_work.bend as Ow
import ./lanes_owner_last.bend as La
import ./lanes_owner_writes.bend as Lw
import ./lanes_now.bend as N

# THE PASS IN WHICH THE FIRST LANE DECIDES, at its place, from its start to its end
# ==================================================================================
#
# Group.decide of ../../Machine/group.bend, when the first lane did not park its place: the results of its entries (./lanes_owner_pass.bend), Owner.start (./lanes_owner_start.bend), the offers that it gives (./lanes_owner_work.bend), and
# the last entry (./lanes_owner_last.bend).

def Rs(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# WHAT IS KNOWN AT THE START. f: how many entries are offered. k: the entries. fx, rp, sp: Flat, Ripe and Spec. ep: the epoch. xs, wb: what the lanes show on their boards, and this lane. a: where the watched frames are. o0, o1, wt, po: the
# words of the memory there. sa: where its memory starts. x: the first word of the flat arrays. wi: whether it wanted a stop
def Premises(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32) -> Data:
  Gc.And(Po.Premises(0, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, b, Gr.U(f), rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, U32.from_nat(k), fr), Gc.And(L.Has.all([L.Known{Ma.Run(), 1}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Aside(), 0}, L.Known{G.Flat(), fx}, L.Known{G.Ripe(), rp}, L.Known{G.Spec(), sp}, L.Known{G.Wish(), wi}], vs),
    Gc.And(Gc.And(Bt.Slot.is(bs, two, 0n, 47n, ep), Og.Board(vs, bs, two, b, ep, xs, f, wb)), Gc.And(Gc.And(Fa.Fit(two), Gc.And(Li.Le(f, 8n), {Nat.is_lt(k, 9n) == True{} : Bool})),
      Gc.And(Gc.And(Ar.Areas.fine(La.Ts(two, a)), V.All(To.Words(k, o0, o1, wt, po), La.Ts(two, a), 0, bs)), Gc.And(S.Control.is(bs, G.Reg.start(), sa), Gc.And({U32.is_ne(sa, 0) == True{} : Bool}, {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>})))))))

# how many entries it marked: none, or what the boards give
def Count(+g: Nat, +xs: List<&2, U32>) -> Data:
  Gc.Alt({g == 0n : Nat}, {g == As.Gives(xs, 0n) : Nat})

# STATEMENT. The pass is a run. From bs to ds: Owner.start, which ends as e says. From ds to cs: the marks. From cs to es: the last entry, unless the lane asks the host again. ws: the variables before the last part, ws2: at the end
def Goal(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32) -> Data:
  Hp.Ex(Lo.End, e => Hp.Ex(Nat, kk => Hp.Ex(Mm.Buffers, ds => Hp.Ex(Nat, g => Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, cs => Hp.Ex(List<&2, U32>, ws2 => Hp.Ex(Mm.Buffers, es => Gc.And({Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == Some{Me.St{ws2, es}} : Maybe<&2, Me.St>},
    Gc.And(Gc.And(Nr.Near(kk, Rs(two), 0, Lo.End.words(e), bs, ds), Gc.And(Lw.Wrote(Lw.Start.places(), two, a, bs, ds), Gc.And(Lo.Common(two, bs, ds, Lo.End.mode(e, m)), Lo.End.says(e, 0, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)), two, bs, ds, m, t2, u0, fl, fh)))),
      Gc.And(Gc.And(Gc.And(Gc.And(Count(g, xs), L.Has.all(Ow.Others(e, Pt.Piece.of(cl), fr, wi), ws)), L.Room(ws)), Gc.And({Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, Lw.Wrote(Lw.Last.places(), two, a, cs, es))), Gc.And(L.Has.all(La.Vars(two, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b), ws),
        Gc.Alt(Gc.And({Ow.End.runs(e) == False{} : Bool}, La.Quits(ws, cs, ws2, es)), Gc.And({Ow.End.runs(e) == True{} : Bool}, La.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b)))))))))))))))

def Law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+v: Mm.Buffers -> @+two: Nat -> @+m: U32 -> @+cl: U32 -> @+t2: U32 -> @+u0: U32 -> @+fl: U32 -> @+fh: U32 -> @+w: U32 -> @+b: Bool -> @+f: Nat -> @+k: Nat -> @+rd: U32 -> @+lt: U32 -> @+r0: U32 -> @+p0: U32 -> @+r1: U32 -> @+p1: U32 -> @+r2: U32 -> @+p2: U32 -> @+r3: U32 -> @+p3: U32 -> @+r4: U32 -> @+p4: U32 -> @+r5: U32 -> @+p5: U32 -> @+r6: U32 -> @+p6: U32 -> @+r7: U32 -> @+p7: U32 -> @+v0: U32 -> @+v1: U32 -> @+v2: U32 -> @+v3: U32 -> @+v4: U32 -> @+v5: U32 -> @+v6: U32 -> @+v7: U32 -> @+fr: U32 -> @+fx: U32 -> @+rp: U32 -> @+sp: U32 -> @+ep: U32 -> @+xs: List<&2, U32> -> @+wb: U32 -> @+a: Nat -> @+o0: U32 -> @+o1: U32 -> @+wt: Ar.Val -> @+po: Ar.Val -> @+sa: U32 -> @+x: U32 -> @+wi: U32 -> Premises(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi) -> Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi)

# Proof
# -----

# The variables
# -------------

def rel(+two: Nat, +vs: List<&2, U32>, h: Bt.Vars.has(vs, G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0))) -> Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))):
  %Ln.halves(two) : Bt.Vars.has(vs, G.Rel(), Gr.U(_))
  %Gr.zero(Gr.U(Nat.double(Ln.Halves(two)))) : Bt.Vars.has(vs, G.Rel(), _)
  h

# those that stay up to the marks
def Stay(+two: Nat, +b: Bool, +f: Nat, +k: Nat, +lt: U32, +fx: U32, +rp: U32, +sp: U32) -> L.Sets():
  [L.Known{G.Me(), 0}, L.Known{G.Flat(), fx}, L.Known{G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)}, L.Known{G.Base(), 0}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Late.var(), lt}, L.Known{G.Ent(), U32.from_nat(k)}, L.Known{G.Ripe(), rp}, L.Known{G.Spec(), sp}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Aside(), 0}, L.Known{G.Fc(), Gr.U(f)}]

# and those that the results of the entries set
def Seen(+k: Nat, +rv: U32) -> L.Sets():
  [L.Known{G.Stage(), 0}, L.Known{G.Ready(), rv}, L.Known{G.Aged(), U32.from_nat(k)}]

def Now(+two: Nat, +b: Bool, +f: Nat, +k: Nat, +lt: U32, +fx: U32, +rp: U32, +sp: U32, +rv: U32, +vs: List<&2, U32>) -> Data:
  K.P2(L.Has.all(Stay(two, b, f, k, lt, fx, rp, sp), vs), L.Has.all(Seen(k, rv), vs))

def met(+vs: List<&2, U32>, +two: Nat, +b: Bool, +f: Nat, +k: Nat, +lt: U32, +fx: U32, +rp: U32, +sp: U32, +rv: U32, +fr: U32, +r: L.Room(vs), +h: L.Has.all(Stay(two, b, f, k, lt, fx, rp, sp), vs)) -> Now(two, b, f, k, lt, fx, rp, sp, rv, De.Met(vs, U32.from_nat(k), fr, rv)):
  +us = {[L.Known{G.Ready(), rv}, L.Known{G.Aged(), U32.from_nat(k)}, L.Known{G.Allowed(), fr}, L.Known{G.Stage(), 0}] : L.Sets()}
  (L.keep(Stay(two, b, f, k, lt, fx, rp, sp), us, [G.Ready(), G.Aged(), G.Allowed(), G.Stage()], vs, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))), (L.look(us, vs, G.Stage(), r, {==}), (L.look(us, vs, G.Ready(), r, {==}), (L.look(us, vs, G.Aged(), r, {==}), Unit{}))))

def place.at(+ws: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +ep: U32, +f: Nat, +k: Nat, +lt: U32, +fx: U32, +rp: U32, +sp: U32, +r: L.Room(ws), +z: Bt.Slot.is(bs, two, 0n, 47n, ep), h: L.Has.all(Stay(two, b, f, k, lt, fx, rp, sp), ws)) -> Og.Place(ws, bs, two, b, ep, f):
  match h:
    case (m, (_, (l, (s, (q, (_, (_, (_, (_, (t, (a, (g, _)))))))))))):
      ((r, (m, (s, (rel(two, ws, l), (t, (q, z)))))), (a, g))

def board.at(+vs: List<&2, U32>, +us: L.Sets(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +ep: U32, +xs: List<&2, U32>, +f: Nat, +w: U32, +r: L.Room(vs), +g: L.Yes(L.Sets.ok(us)), +a: L.Yes(L.Sets.of(us, [G.Ready(), G.Aged(), G.Allowed(), G.Stage()])), h: Og.Board(vs, bs, two, b, ep, xs, f, w)) -> Og.Board(L.Puts(us, vs), bs, two, b, ep, xs, f, w):
  match h:
    case Inl{q}:
      Inl{q}
    case Inr{(o, ((+j, ((+v0, +v1), ((+v2, +v3), ((+v4, +v5), (+v6, +v7))))), s))}:
      Inr{(o, (Ow.read.of(L.Puts(us, vs), xs, L.keep(Ow.Read.vars(xs), us, [G.Ready(), G.Aged(), G.Allowed(), G.Stage()], vs, r, g, a, (j, (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, Unit{}))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))), s))}

# Work.start
# ----------

def Work(+ws0: List<&2, U32>, +ds: Mm.Buffers, +two: Nat, +b: Bool, +f: Nat, +xs: List<&2, U32>, +ks: L.Sets()) -> Data:
  Hp.Ex(Nat, g => Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, cs => Gc.And(Gc.And(Count(g, xs), Li.Le(Nat.add(f, g), 31n)), Gc.And(Og.Gave(g, ws0, ds, two, f, ws, cs), L.Has.all(ks, ws))))))

def work.given(+ws0: List<&2, U32>, +ds: Mm.Buffers, +two: Nat, +b: Bool, +ep: U32, +f: Nat, +xs: List<&2, U32>, +w: U32, +ks: L.Sets(), +hf: Li.Le(Nat.add(f, As.Gives(xs, 0n)), 31n), +h: L.Has.all(ks, ws0), +n: L.Sets.not(ks, X.First.vars()), q: Og.Given(ws0, ds, two, b, ep, xs, f, w)) -> Work(ws0, ds, two, b, f, xs, ks):
  match q:
    case (+ws, (+cs, (+o, (+run, +al)))):
      (As.Gives(xs, 0n), (ws, (cs, ((Inr{{==}}, hf), (o, Og.keep(ks, ws0, ds, two, b, ep, xs, f, w, ws, cs, al, run, h, n))))))

# the first part of Work.start sets T2 too
def fewer(ks: L.Sets(), n: L.Sets.not(ks, X.First.vars())) -> L.Sets.not(ks, [G.T2()]):
  match ks n:
    case Nil{} _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{n0, n1}:
      (L.among([G.T2()], X.First.vars(), i, {==}, n0), fewer(rest, n1))

def place.room(+ws: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +b: Bool, +ep: U32, +f: Nat, p: Og.Place(ws, bs, two, b, ep, f)) -> L.Room(ws):
  match p:
    case ((r, _), _):
      r

def work.quiet(+ws0: List<&2, U32>, +ds: Mm.Buffers, +two: Nat, +b: Bool, +f: Nat, +xs: List<&2, U32>, +w: U32, +ks: L.Sets(), +hf: Li.Le(f, 8n), +r: L.Room(ws0), +h: L.Has.all(ks, ws0), +n: L.Sets.not(ks, X.First.vars()), q: Og.Told(ws0, ds, two, f, w)) -> Work(ws0, ds, two, b, f, xs, ks):
  match q:
    case (+ws, (+k, +g)):
      (0n, (ws, (ds, ((Inl{{==}}, Li.lin([f], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.k{31n}, {==}, (hf, {==}))), (g, Og.kept.all(ks, ws0, w, ws, r, h, fewer(ks, n), k))))))

def work(+ws0: List<&2, U32>, +ds: Mm.Buffers, +two: Nat, +b: Bool, +ep: U32, +f: Nat, +xs: List<&2, U32>, +w: U32, +ks: L.Sets(), +v: Mm.Buffers, +sm: Sw.Small(two), +vw: Sw.View.of(ds, 0n, two, v), +hf: Li.Le(f, 8n), +p: Og.Place(ws0, ds, two, b, ep, f), +h: L.Has.all(ks, ws0), +n: L.Sets.not(ks, X.First.vars()), q: Og.Board(ws0, ds, two, b, ep, xs, f, w)) -> Work(ws0, ds, two, b, f, xs, ks):
  match q:
    case Inl{q}:
      work.quiet(ws0, ds, two, b, f, xs, w, ks, hf, place.room(ws0, ds, two, b, ep, f, p), h, n, Og.quiet(ws0, ds, two, b, ep, f, w, p, q))
    case Inr{+r}:
      work.given(ws0, ds, two, b, ep, f, xs, w, ks, Og.few(xs, f, hf, Og.four(ws0, ds, two, b, ep, xs, f, w, r)), h, n, Og.given(ws0, ds, two, b, ep, xs, f, w, v, sm, vw, hf, p, r))

# The memory
# ----------

def size.near(+two: Nat, +e: Lo.End, +kk: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +sm: Sw.Small(two), +n: Nr.Near(kk, Rs(two), 0, Lo.End.words(e), bs, ds)) -> {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}:
  +j = Ar.Addr(Rs(two), 0, 0n, G.Reg.start())
  K.p2.snd({Me.Read(ds, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Nr.kept(kk, Rs(two), 0, Lo.End.words(e), bs, ds, Ln.fine(two, sm), 0, j, Mw.misses(Lo.End.words(e), 0n, G.Reg.start(), Rs(two), Ln.fine(two, sm), {==}, {==}, K.p2.snd(La.Control.free(e, two, G.Reg.base()), La.Control.free(e, two, G.Reg.start()), La.frees(e, two))), n))

def size.marks(+two: Nat, +g: Nat, +f: Nat, +ds: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +h: Li.Le(Nat.add(f, g), 31n), +mk: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> {W.Size(cs, 0) == W.Size(ds, 0) : Maybe<&2, U32>}:
  K.p2.snd({Me.Read(cs, 0, Gr.U(0n)) == Me.Read(ds, 0, Gr.U(0n)) : Maybe<&2, U32>}, {W.Size(cs, 0) == W.Size(ds, 0) : Maybe<&2, U32>}, Mk.marked(g, f, ds, cs, two, 0, Gr.U(0n), sm, Inr{(0n, ({==}, La.before(two, 0n, {==})))}, h, mk))

# All that is known after Owner.start, but Fc
def Known(+e: Lo.End, +two: Nat, +m: U32, +b: Bool, +k: Nat, +lt: U32, +fx: U32, +rp: U32, +sp: U32, +rv: U32, +pc: U32, +fr: U32, +wi: U32) -> L.Sets():
  Con{L.Known{Ma.Run(), Me.Bit(Ow.End.runs(e))}, Con{L.Known{G.Mode(), Lo.End.mode(e, m)}, [L.Known{G.Me(), 0}, L.Known{G.Flat(), fx}, L.Known{G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)}, L.Known{G.Base(), 0}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Late.var(), lt}, L.Known{G.Ent(), U32.from_nat(k)}, L.Known{G.Ripe(), rp}, L.Known{G.Spec(), sp}, L.Known{G.Stage(), 0}, L.Known{G.Ready(), rv}, L.Known{G.Aged(), U32.from_nat(k)}, L.Known{G.Piece(), Ow.End.piece(e, pc)}, L.Known{G.Allowed(), Ow.End.allowed(e, fr)}, L.Known{G.Wish(), Ow.End.wish(e, wi)}]}}

def known(+e: Lo.End, +two: Nat, +m: U32, +b: Bool, +k: Nat, +lt: U32, +fx: U32, +rp: U32, +sp: U32, +rv: U32, +pc: U32, +fr: U32, +wi: U32, +f: Nat, +ws: List<&2, U32>, h: Now(two, b, f, k, lt, fx, rp, sp, rv, ws), g: L.Has.all([L.Known{Ma.Run(), Me.Bit(Ow.End.runs(e))}, L.Known{G.Mode(), Lo.End.mode(e, m)}], ws), o: L.Has.all(Ow.Others(e, pc, fr, wi), ws)) -> L.Has.all(Known(e, two, m, b, k, lt, fx, rp, sp, rv, pc, fr, wi), ws):
  match h g:
    case Tuple{(h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, _))))))))), (s0, (s1, (s2, _)))} Tuple{r, (q, _)}:
      (r, (q, (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, (s0, (s1, (s2, o))))))))))))))

def more(+e: Lo.End, +two: Nat, +m: U32, +b: Bool, +k: Nat, +lt: U32, +fx: U32, +rp: U32, +sp: U32, +rv: U32, +pc: U32, +fr: U32, +wi: U32, +ws: List<&2, U32>, h: L.Has.all(Known(e, two, m, b, k, lt, fx, rp, sp, rv, pc, fr, wi), ws)) -> L.Has.all(Ow.Others(e, pc, fr, wi), ws):
  match h:
    case (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, o)))))))))))))):
      o

def sorted(+e: Lo.End, +two: Nat, +m: U32, +b: Bool, +k: Nat, +lt: U32, +fx: U32, +rp: U32, +sp: U32, +rv: U32, +pc: U32, +fr: U32, +wi: U32, +fc: U32, +ws: List<&2, U32>, +hf: Bt.Vars.has(ws, G.Fc(), fc), h: L.Has.all(Known(e, two, m, b, k, lt, fx, rp, sp, rv, pc, fr, wi), ws)) -> L.Has.all(La.Vars(two, k, Lo.End.mode(e, m), Ow.End.runs(e), fc, rv, lt, rp, sp, fx, b), ws):
  match h:
    case (r, (q, (h0, (h1, (h2, (h3, (h4, (h5, (h6, (h7, (h8, (s0, (s1, (s2, _)))))))))))))):
      (s0, (r, (h0, (h1, (q, (h2, (h3, (h4, (hf, (s1, (h5, (h6, (s2, (h7, (h8, Unit{})))))))))))))))

# The last part
# -------------

def base.of(+k: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +ph: U32, +two: Nat, +a: Nat, +cs: Mm.Buffers, h: V.All(To.Words(k, o0, o1, wt, Ar.Num{ph}), La.Ts(two, a), 0, cs)) -> S.Control.is(cs, G.Reg.base(), Lw.Space.end(two, a)):
  match h:
    case ((e, _), _):
      e

def lasting(+two: Nat, +a: Nat, +f: Nat, +g: Nat, +k: Nat, +md: U32, +ru: Bool, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fx: U32, +b: Bool, +ws: List<&2, U32>, +cs: Mm.Buffers, +ws2: List<&2, U32>, +es: Mm.Buffers, +cb: S.Control.is(cs, G.Reg.base(), Lw.Space.end(two, a)), +run: {T.Code(De.Last(), 0, ws, cs) == Some{Me.St{ws2, es}} : Maybe<&2, Me.St>},
    h: L.Has.all(La.Vars(two, k, md, ru, fc, rv, lt, rp, sp, fx, b), ws)) -> Lw.Wrote(Lw.Last.places(), two, a, cs, es):
  match h:
    case (_, (_, (+m, (_, (_, (+l, (+s, _))))))):
      Lw.last(two, Lw.Space.end(two, a), 0, ws, cs, ws2, es, m, rel(two, ws, l), s, cb, run)

# from the run of Owner.start
def starting(+two: Nat, +a: Nat, +b: Bool, +f: Nat, +k: Nat, +lt: U32, +fx: U32, +rp: U32, +sp: U32, +ws: List<&2, U32>, +bs: Mm.Buffers, +ws1: List<&2, U32>, +ds: Mm.Buffers, +ak: N.Asks.now(bs, two), +run: {T.Code(G.Owner.start(), 0, ws, bs) == Some{Me.St{ws1, ds}} : Maybe<&2, Me.St>}, h: L.Has.all(Stay(two, b, f, k, lt, fx, rp, sp), ws)) -> Lw.Wrote(Lw.Start.places(), two, a, bs, ds):
  match h:
    case (+m, (_, (+l, (+s, _)))):
      Lw.start.of(two, Lw.Space.end(two, a), 0, ws, bs, ws1, ds, m, rel(two, ws, l), s, ak, run)

def end.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +e: Lo.End, +kk: Nat, +ds: Mm.Buffers, +g: Nat, +ws: List<&2, U32>, +cs: Mm.Buffers, +cb: S.Control.is(cs, G.Reg.base(), Lw.Space.end(two, a)), +n: Nr.Near(kk, Rs(two), 0, Lo.End.words(e), bs, ds), +cs1: Gc.And(Lw.Wrote(Lw.Start.places(), two, a, bs, ds), Gc.And(Lo.Common(two, bs, ds, Lo.End.mode(e, m)), Lo.End.says(e, 0, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)), two, bs, ds, m, t2, u0, fl, fh))), +cg: Gc.And(Gc.And(Count(g, xs), L.Has.all(Ow.Others(e, Pt.Piece.of(cl), fr, wi), ws)), L.Room(ws)), +mk: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, +hv: L.Has.all(La.Vars(two, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b), ws), +rr: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Last(), 0, ws, cs) : Maybe<&2, Me.St>}, h: La.Ended(ws, cs, two, a, o0, o1, wt, x, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b)) -> Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match h:
    case (+ws2, (+es, (+run, alt))):
      (e, (kk, (ds, (g, (ws, (cs, (ws2, (es, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs), T.Code(De.Last(), 0, ws, cs), Some{Me.St{ws2, es}}, rr, run), ((n, cs1), ((cg, (mk, lasting(two, a, f, g, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b, ws, cs, ws2, es, cb, run, hv))), (hv, alt))))))))))))

def end.last(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +e: Lo.End, +kk: Nat, +ds: Mm.Buffers, +g: Nat, +ws: List<&2, U32>, +cs: Mm.Buffers, +sm: Sw.Small(two), +fit: Fa.Fit(two), +hf: Li.Le(f, 8n), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +gi: Ar.Areas.fine(La.Ts(two, a)), +al: V.All(To.Words(k, o0, o1, wt, po), La.Ts(two, a), 0, bs), +hst: S.Control.is(bs, G.Reg.start(), sa), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +hx: {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, +run: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Rest(), 0, L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), ds) : Maybe<&2, Me.St>}, +n: Nr.Near(kk, Rs(two), 0, Lo.End.words(e), bs, ds), +cs1: Gc.And(Lw.Wrote(Lw.Start.places(), two, a, bs, ds), Gc.And(Lo.Common(two, bs, ds, Lo.End.mode(e, m)), Lo.End.says(e, 0, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)), two, bs, ds, m, t2, u0, fl, fh))), +cg: Gc.And(Count(g, xs), L.Has.all(Ow.Others(e, Pt.Piece.of(cl), fr, wi), ws)), +mk: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, +hv: L.Has.all(La.Vars(two, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b), ws), +rr: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Last(), 0, ws, cs) : Maybe<&2, Me.St>}, +le: Li.Le(Nat.add(f, g), 31n), +rm: L.Room(ws), +u: Mm.Buffers, +uw: S.View.of(cs, 0n, two, u), l: La.Lasts(k, o0, o1, wt, two, a, cs)) -> Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match l:
    case (+ph, +al2):
      +pt = {(sm, (n, (le, mk))) : La.Path(two, bs, ds, cs, e, kk, g, f)}
      end.of(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, e, kk, ds, g, ws, cs, base.of(k, o0, o1, wt, ph, two, a, cs, al2), n, cs1, (cg, rm), mk, hv, rr, La.ended(Ow.End.runs(e), ws, cs, two, a, o0, o1, wt, x, k, Lo.End.mode(e, m), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b, ph, sa,
        Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, G.Reg.start()), Me.Read(bs, 0, G.Reg.start()), Some{sa}, La.control(two, bs, ds, cs, e, kk, g, f, G.Reg.start(), {==}, {==}, K.p2.snd(La.Control.free(e, two, G.Reg.base()), La.Control.free(e, two, G.Reg.start()), La.frees(e, two)), pt), hst), hs, hk,
        Equal.trans(Maybe<&2, U32>, Me.Read(cs, 2, 0), Me.Read(bs, 2, 0), Some{x}, La.memory(two, bs, ds, cs, e, kk, g, f, 2, 0, {==}, pt), hx), sm, rm, gi, u, uw, al2, hv))

def end.view(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +e: Lo.End, +kk: Nat, +ds: Mm.Buffers, +g: Nat, +ws: List<&2, U32>, +cs: Mm.Buffers, +sm: Sw.Small(two), +fit: Fa.Fit(two), +hf: Li.Le(f, 8n), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +gi: Ar.Areas.fine(La.Ts(two, a)), +al: V.All(To.Words(k, o0, o1, wt, po), La.Ts(two, a), 0, bs), +hst: S.Control.is(bs, G.Reg.start(), sa), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +hx: {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, +run: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Rest(), 0, L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), ds) : Maybe<&2, Me.St>}, +n: Nr.Near(kk, Rs(two), 0, Lo.End.words(e), bs, ds), +cs1: Gc.And(Lw.Wrote(Lw.Start.places(), two, a, bs, ds), Gc.And(Lo.Common(two, bs, ds, Lo.End.mode(e, m)), Lo.End.says(e, 0, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)), two, bs, ds, m, t2, u0, fl, fh))), +cg: Gc.And(Count(g, xs), L.Has.all(Ow.Others(e, Pt.Piece.of(cl), fr, wi), ws)), +mk: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, +hv: L.Has.all(La.Vars(two, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b), ws), +rr: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Last(), 0, ws, cs) : Maybe<&2, Me.St>}, +le: Li.Le(Nat.add(f, g), 31n), +rm: L.Room(ws), s: Sigma<&2, &2, Mm.Buffers, u => Sw.View.of(cs, 0n, two, u)>) -> Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match s:
    case (+u, +uw):
      end.last(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, e, kk, ds, g, ws, cs, sm, fit, hf, hk, gi, al, hst, hs, hx, run, n, cs1, cg, mk, hv, rr, le, rm, u, uw, La.lasts(k, o0, o1, wt, po, two, a, bs, ds, cs, u, e, kk, g, f, (sm, (n, (le, mk))), sm, uw, al))

def end.work(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +e: Lo.End, +kk: Nat, +ds: Mm.Buffers, +sm: Sw.Small(two), +fit: Fa.Fit(two), +hf: Li.Le(f, 8n), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +gi: Ar.Areas.fine(La.Ts(two, a)), +al: V.All(To.Words(k, o0, o1, wt, po), La.Ts(two, a), 0, bs), +hst: S.Control.is(bs, G.Reg.start(), sa), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +hx: {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, +run: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Rest(), 0, L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), ds) : Maybe<&2, Me.St>}, +n: Nr.Near(kk, Rs(two), 0, Lo.End.words(e), bs, ds), +cs1: Gc.And(Lw.Wrote(Lw.Start.places(), two, a, bs, ds), Gc.And(Lo.Common(two, bs, ds, Lo.End.mode(e, m)), Lo.End.says(e, 0, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)), two, bs, ds, m, t2, u0, fl, fh))), +u: Mm.Buffers, +uw: Sw.View.of(ds, 0n, two, u), q: Work(L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), ds, two, b, f, xs, Known(e, two, m, b, k, lt, fx, rp, sp, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), Pt.Piece.of(cl), fr, wi))) -> Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match q:
    case (+g, (+ws, (+cs, ((+cg, +le), ((+wr, (+mk, (+fc, +rm))), +hv))))):
      end.view(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, e, kk, ds, g, ws, cs, sm, fit, hf, hk, gi, al, hst, hs, hx, run, n, cs1, (cg, more(e, two, m, b, k, lt, fx, rp, sp, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), Pt.Piece.of(cl), fr, wi, ws, hv)), mk, sorted(e, two, m, b, k, lt, fx, rp, sp, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), Pt.Piece.of(cl), fr, wi, Gr.U(Nat.add(f, g)), ws, fc, hv),
        Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs), T.Code(De.Rest(), 0, L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), ds), T.Code(De.Last(), 0, ws, cs), run, Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, De.Last(), 0), T.Code(G.Work.start(), 0, L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), ds), Some{Me.St{ws, cs}}, wr)),
        le, rm, Sw.view.move(0n, two, u, ds, cs, sm, uw, size.marks(two, g, f, ds, cs, sm, le, mk)))

# after Owner.start
def end.start(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +e: Lo.End, +kk: Nat, +ds: Mm.Buffers, +sm: Sw.Small(two), +fit: Fa.Fit(two), +hf: Li.Le(f, 8n), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +gi: Ar.Areas.fine(La.Ts(two, a)), +al: V.All(To.Words(k, o0, o1, wt, po), La.Ts(two, a), 0, bs), +hst: S.Control.is(bs, G.Reg.start(), sa), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +hx: {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, +run: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Rest(), 0, L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), ds) : Maybe<&2, Me.St>}, +n: Nr.Near(kk, Rs(two), 0, Lo.End.words(e), bs, ds), +cs1: Gc.And(Lw.Wrote(Lw.Start.places(), two, a, bs, ds), Gc.And(Lo.Common(two, bs, ds, Lo.End.mode(e, m)), Lo.End.says(e, 0, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)), two, bs, ds, m, t2, u0, fl, fh))), +rv0: L.Room(vs), +hr: Bt.Vars.has(vs, Ma.Run(), 1), +hm: Bt.Vars.has(vs, G.Mode(), m), +hpc: Bt.Vars.has(vs, G.Piece(), Pt.Piece.of(cl)), +hwi: Bt.Vars.has(vs, G.Wish(), wi), +hstay: L.Has.all(Stay(two, b, f, k, lt, fx, rp, sp), vs), +hz: Bt.Slot.is(bs, two, 0n, 47n, ep), +hb: Og.Board(vs, bs, two, b, ep, xs, f, wb), s: Sigma<&2, &2, Mm.Buffers, u => Sw.View.of(ds, 0n, two, u)>) -> Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match s:
    case (+u, +uw):
      +rv = D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)
      +us = {[L.Known{G.Ready(), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)}, L.Known{G.Aged(), U32.from_nat(k)}, L.Known{G.Allowed(), fr}, L.Known{G.Stage(), 0}] : L.Sets()}
      +me = De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))
      +rm = {L.room.puts(us, vs, rv0) : L.Room(De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)))}
      +no = {met(vs, two, b, f, k, lt, fx, rp, sp, rv, fr, rv0, hstay) : Now(two, b, f, k, lt, fx, rp, sp, rv, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)))}
      +n1 = {K.p2.fst(L.Has.all(Stay(two, b, f, k, lt, fx, rp, sp), me), L.Has.all(Seen(k, rv), me), no) : L.Has.all(Stay(two, b, f, k, lt, fx, rp, sp), me)}
      +n2 = {K.p2.snd(L.Has.all(Stay(two, b, f, k, lt, fx, rp, sp), me), L.Has.all(Seen(k, rv), me), no) : L.Has.all(Seen(k, rv), me)}
      +hm2 = {Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), G.Mode(), 0), Me.At(U32, vs, G.Mode(), 0), Some{m}, L.look(us, vs, G.Mode(), rv0, {==}), hm) : Bt.Vars.has(me, G.Mode(), m)}
      +hr2 = {Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), Ma.Run(), 0), Me.At(U32, vs, Ma.Run(), 0), Some{1}, L.look(us, vs, Ma.Run(), rv0, {==}), hr) : Bt.Vars.has(me, Ma.Run(), 1)}
      end.work(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, e, kk, ds, sm, fit, hf, hk, gi, al, hst, hs, hx, run, n, cs1, u, uw, work(L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), ds, two, b, ep, f, xs, wb, Known(e, two, m, b, k, lt, fx, rp, sp, rv, Pt.Piece.of(cl), fr, wi), u, sm, uw, hf,
        Ow.place(e, kk, me, bs, ds, two, b, ep, f, sm, fit, n, Ow.clear(e, two, b), place.at(me, bs, two, b, ep, f, k, lt, fx, rp, sp, rm, hz, n1)),
        known(e, two, m, b, k, lt, fx, rp, sp, rv, Pt.Piece.of(cl), fr, wi, f, L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), (Ow.vars(Stay(two, b, f, k, lt, fx, rp, sp), e, two, me, rm, n1, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))), Ow.vars(Seen(k, rv), e, two, me, rm, n2, ({==}, ({==}, ({==}, Unit{}))))), Ow.runs(e, two, me, m, rm, hr2, hm2),
          Ow.others(e, two, me, Pt.Piece.of(cl), fr, wi, rm, Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), G.Piece(), 0), Me.At(U32, vs, G.Piece(), 0), Some{Pt.Piece.of(cl)}, L.look(us, vs, G.Piece(), rv0, {==}), hpc), L.look(us, vs, G.Allowed(), rv0, {==}), Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, vs), G.Wish(), 0), Me.At(U32, vs, G.Wish(), 0), Some{wi}, L.look(us, vs, G.Wish(), rv0, {==}), hwi))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))),
        Ow.board(e, kk, me, bs, ds, two, b, ep, f, xs, wb, sm, fit, rm, n, Ow.clear(e, two, b), board.at(vs, us, bs, two, b, ep, xs, f, wb, rv0, {==}, {==}, hb))))

def end.pass(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +sm: Sw.Small(two), +fit: Fa.Fit(two), +hf: Li.Le(f, 8n), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +gi: Ar.Areas.fine(La.Ts(two, a)), +al: V.All(To.Words(k, o0, o1, wt, po), La.Ts(two, a), 0, bs), +hst: S.Control.is(bs, G.Reg.start(), sa), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +hx: {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, +rv0: L.Room(vs), +hr: Bt.Vars.has(vs, Ma.Run(), 1), +hm: Bt.Vars.has(vs, G.Mode(), m), +hpc: Bt.Vars.has(vs, G.Piece(), Pt.Piece.of(cl)), +hwi: Bt.Vars.has(vs, G.Wish(), wi), +hstay: L.Has.all(Stay(two, b, f, k, lt, fx, rp, sp), vs), +hz: Bt.Slot.is(bs, two, 0n, 47n, ep), +hb: Og.Board(vs, bs, two, b, ep, xs, f, wb), +vw: S.View.of(bs, 0n, two, v), +ak: N.Asks.now(bs, two), h: Po.Goal(0, vs, two, bs, m, t2, u0, fl, fh, w, b, Gr.U(f), rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, U32.from_nat(k), fr)) -> Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match h:
    case (+e, (+kk, (+ds, (+run, ((+ru, +n), +cs1))))):
      end.start(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, e, kk, ds, sm, fit, hf, hk, gi, al, hst, hs, hx, run, n, (starting(two, a, b, f, k, lt, fx, rp, sp, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)), bs, L.Puts(Ow.Sets(e, two), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), ds, ak, ru, K.p2.fst(L.Has.all(Stay(two, b, f, k, lt, fx, rp, sp), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), L.Has.all(Seen(k, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)), De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd))), met(vs, two, b, f, k, lt, fx, rp, sp, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), fr, rv0, hstay))), cs1), rv0, hr, hm, hpc, hwi, hstay, hz, hb, Sw.view.move(0n, two, v, bs, ds, sm, vw, size.near(two, e, kk, bs, ds, sm, n)))

def done.pass(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +fit: Fa.Fit(two), +hf: Li.Le(f, 8n), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +gi: Ar.Areas.fine(La.Ts(two, a)), +al: V.All(To.Words(k, o0, o1, wt, po), La.Ts(two, a), 0, bs), +hst: S.Control.is(bs, G.Reg.start(), sa), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +hx: {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, +hr: Bt.Vars.has(vs, Ma.Run(), 1), +ht: Bt.Vars.has(vs, Ma.Two(), Gr.U(two)), +ha: Bt.Vars.has(vs, G.Aside(), 0), +hx1: Bt.Vars.has(vs, G.Flat(), fx), +hrp: Bt.Vars.has(vs, G.Ripe(), rp), +hsp: Bt.Vars.has(vs, G.Spec(), sp), +hwi: Bt.Vars.has(vs, G.Wish(), wi), +hz: Bt.Slot.is(bs, two, 0n, 47n, ep), +hb: Og.Board(vs, bs, two, b, ep, xs, f, wb), +po0: Po.Premises(0, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, b, Gr.U(f), rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, U32.from_nat(k), fr), h: Po.Premises(0, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, b, Gr.U(f), rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, U32.from_nat(k), fr)) -> Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match h:
    case ((_, ((+z0, (+z1, (+hpc, (+z3, (+z4, (+z5, (+z6, (_, (+z8, _))))))))), _)), (_, (+sm, (+r, ((_, (_, (_, (+hm, _)))), (+vw, (_, (_, (_, (+ak, _)))))))))):
      end.pass(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, sm, fit, hf, hk, gi, al, hst, hs, hx, r, hr, hm, hpc, hwi, (z1, (hx1, (z3, (z4, (z5, (z8, (z0, (hrp, (hsp, (ht, (ha, (z6, Unit{})))))))))))), hz, hb, vw, ak, Po.decides.of(0, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, b, Gr.U(f), rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, U32.from_nat(k), fr, po0))

def done.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, h: Premises(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi)) -> Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match h:
    case (+po0, ((+hr, (+ht, (+ha, (+hx1, (+hrp, (+hsp, (+hwi, _))))))), ((+hz, +hb), ((+fit, (+hf, +hk)), ((+gi, +al), (+hst, (+hs, +hx))))))):
      done.pass(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, fit, hf, hk, gi, al, hst, hs, hx, hr, ht, ha, hx1, hrp, hsp, hwi, hz, hb, po0, po0)

def done() -> Law():
  +vs => +bs => +v => +two => +m => +cl => +t2 => +u0 => +fl => +fh => +w => +b => +f => +k => +rd => +lt => +r0 => +p0 => +r1 => +p1 => +r2 => +p2 => +r3 => +p3 => +r4 => +p4 => +r5 => +p5 => +r6 => +p6 => +r7 => +p7 => +v0 => +v1 => +v2 => +v3 => +v4 => +v5 => +v6 => +v7 => +fr => +fx => +rp => +sp => +ep => +xs => +wb => +a => +o0 => +o1 => +wt => +po => +sa => +x => +wi => h => done.of(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, h)
