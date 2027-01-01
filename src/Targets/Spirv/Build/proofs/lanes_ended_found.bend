# What a lane reads whose own work nobody needs any more, and what its pass leaves
# ================================================================================
#
# As ./lanes_gone_pass.bend, for a lane that works for an offer: LEMMA `passes` of ./lanes_ended_pass.bend with the variables that the state after it speaks of. LEMMAS `link`, `marked.word`, `mine`, `words`: what the marks of its offers leave.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_over_text.bend as Po
import ../../Machine/proofs/work_whole_text.bend as X2
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_decide_left.bend as Dl
import ./lanes_ended_now.bend as Nw
import ./lanes_ended_pass.bend as Ep
import ./lanes_ended_way.bend as Wy
import ./lanes_ended_writes.bend as Ew
import ./lanes_gone_pass.bend as Gp
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_facts.bend as Fa
import ./lanes_left_pass.bend as Lp
import ./lanes_links.bend as Ln
import ./lanes_marks_shown.bend as Mk
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns
import ./lanes_takes_on.bend as Tk

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

def Kn(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +x: U32, +own: Nat, +rv: U32, +vs: Xs()) -> L.Sets():
  Con{L.Known{G.Vars(), Ns.D(vs, G.Vars())}, Ep.Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.works{x}, Ep.At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own))}

def Some.end(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +fc: Nat, +gv: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, rv => Hp.Ex(Xs(), ys => Gc.And({Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ys, Ep.Five(two, l, cs)}} : Out()}, Gc.And(L.Has.all(Gp.Stay(l, two, tn, b, p, Nat.add(fc, gv), rv, vs), ys), Gc.And(Bt.Vars.has(ys, Ma.Run(), 0), Bt.Vars.has(ys, G.Fail(), 1))))))

def vars(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +fc: Nat, +gv: Nat, +rv: U32, +vs: Xs(), +ws: Xs(), +r: L.Room(ws), +h: L.Has.all(Gp.Stay(l, two, tn, b, p, Nat.add(fc, gv), rv, vs), ws)) -> Gc.And(L.Has.all(Gp.Stay(l, two, tn, b, p, Nat.add(fc, gv), rv, vs), Ep.Idle(ws)), Gc.And(Bt.Vars.has(Ep.Idle(ws), Ma.Run(), 0), Bt.Vars.has(Ep.Idle(ws), G.Fail(), 1))):
  +us = {[L.Known{Ma.Run(), 0}, L.Known{G.Fail(), 1}] : L.Sets()}
  (L.keep(Gp.Stay(l, two, tn, b, p, Nat.add(fc, gv), rv, vs), us, [Ma.Run(), G.Fail()], ws, r, {==}, {==}, h, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))),
    (L.knows(us, ws, Ma.Run(), 0, r, {==}, {==}), L.knows(us, ws, G.Fail(), 1, r, {==}, {==})))

def last(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +x: U32, +own: Nat, +sa: U32, +fc: Nat, +gv: Nat, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +vz: Xs(), +ws: Xs(), +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Out()}, +e1: {T.Code(X.First(), Gr.U(l), vz, bs) == Some{Me.St{ws, cs}} : Out()}, +r: L.Room(ws), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)),
    +hx: {U32.is_ne(x, 0) == True{} : Bool}, +al: V.All(X2.Words(X2.Does.works{x}, b), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), Ep.At(l, two), cs), +reg: {Me.Read(cs, 0, U32.add(Ep.At(l, two), G.Reg.start())) == Some{sa} : Mu()}, +hf: Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(fc, gv))), h: L.Has.all(Kn(two, l, tn, b, p, m, jo, se, rp, x, own, rv, vs), ws)) -> Some.end(two, l, tn, b, p, fc, gv, vs, bs, cs):
  match h:
    case Tuple{+va, Tuple{_, Tuple{+st, Tuple{+lo, Tuple{+rd1, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ht, Tuple{+h2, Tuple{+on, Tuple{+md, Tuple{+pc, Tuple{+me, Tuple{+re, Tuple{+ba, Tuple{+bk, Tuple{+as, +more}}}}}}}}}}}}}}}}}}}:
      +s = {(me, (ba, (ht, (h2, ((%Fs.rel(two) : Bt.Vars.has(ws, G.Rel(), _); re), (on, (bk, (md, (as, (pc, (lo, (rd1, (hf, (va, Unit{})))))))))))))) : L.Has.all(Gp.Stay(l, two, tn, b, p, Nat.add(fc, gv), rv, vs), ws)}
      (rv, (Ep.Idle(ws), (Ep.exact(two, l, vs, bs, vz, ws, cs, b, x, own, sa, one, e1, r, ne, fi, fa, hx, al, reg, st, me, (re, (ba, (bk, (as, more))))), vars(two, l, tn, b, p, fc, gv, rv, vs, ws, r, s))))

def after(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +w: U32, +x: U32, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +gv: Nat, +cs: Mm.Buffers, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs) : Out()}, +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)),
    +hx: {U32.is_ne(x, 0) == True{} : Bool}, +al: V.All(X2.Words(X2.Does.works{x}, b), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), Ep.At(l, two), cs), +reg: {Me.Read(cs, 0, U32.add(Ep.At(l, two), G.Reg.start())) == Some{sa} : Mu()}, q: Ep.Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, cs, Kn(two, l, tn, b, p, m, jo, se, rp, x, own, rv, vs), Gr.U(Nat.add(fc, gv)))) -> Some.end(two, l, tn, b, p, fc, gv, vs, bs, cs):
  match q:
    case Tuple{+ws, Tuple{+e1, Tuple{+n, Tuple{+hf, +hk}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      last(two, l, tn, b, p, m, jo, se, rp, x, own, sa, fc, gv, rv, vs, bs, cs, vz, ws, one, e1, Lp.many(vs, ws, en, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), n, Lp.length(us, vs))), ne, fi, fa, hx, al, reg, hf, hk)

# LEMMA
def passes(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +w: U32, +x: U32, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +gv: Nat, +cs: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), h: Ep.Found(Ep.W{two, l, tn, b, p, m, jo, se, rd, fc, rp, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, w, x, own, bw, e, xs, sa, gv, cs}, vs, bs)) -> Some.end(two, l, tn, b, p, fc, gv, vs, bs, cs):
  match h:
    case Tuple{Tuple{+en, Tuple{+sl, +ne}}, Tuple{+ha, Tuple{Tuple{+fi, +fa}, Tuple{+tl, Tuple{+bo, Tuple{_, Tuple{+hx, Tuple{+al, +reg}}}}}}}}:
      +r = Le.room(vs, en)
      +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
      +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +kn = Kn(two, l, tn, b, p, m, jo, se, rp, x, own, rv, vs)
      +one = Equal.trans(Out(), Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Dl.nine(Gr.U(l), vs, bs, r, Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
        (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Out()}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, Lp.nz(Gr.U(l), ne), fi, r, tl)))
      after(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, w, x, own, bw, e, xs, sa, gv, cs, rv, vs, bs, one, en, ne, fi, fa, hx, al, reg, Ep.first(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, w, x, own, bw, e, xs, sa, gv, cs, rv, vs, bs, kn, r, sl, L.looks(kn, us, vs, r, {==}, (hv, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))), bo))

# What the marks leave
# --------------------

def link(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +q: Nat, +x: U32, +sm: Sw.Small(two), +sq: Se.Small(q), +hq: Gc.Le(1n+q, 128n), +o: Mk.Off(n, f, q), +h8: Gc.Le(Nat.add(n, f), 8n), +mk: Mk.Marks(n, f, bs, m1, two, 1n+k), +tw: Sv.Twin(cs, bs), +v: Mm.Buffers, +vw: S.View.of(cs, 1n+k, two, v), +h: S.Link.is(v, two, Gr.U(q), x), +u: Mm.Buffers, +vu: S.View.of(m1, 1n+k, two, u)) -> S.Link.is(u, two, Gr.U(q), x):
  +l = {1n+k : Nat}
  +a = {Mk.link.of(bs, l, two, v, q, Gr.U(q), x, sm, Sv.view(l, two, cs, bs, v, tw, vw), {==}, h) : Bt.Slot.is(bs, two, l, q, x)}
  Mk.of.link(m1, l, two, u, q, Gr.U(q), x, sm, vu, hq, {==}, Equal.trans(Mu(), Bt.Slot(m1, two, l, q), Bt.Slot(bs, two, l, q), Some{x}, Mk.other(n, f, q, bs, m1, two, l, h8, sq, o, mk), a))

def view(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +cs: Mm.Buffers, +bs: Mm.Buffers, +m1: Mm.Buffers, +sm: Sw.Small(two), +mk: Mk.Marks(n, f, bs, m1, two, 1n+k), +tw: Sv.Twin(cs, bs), +v: Mm.Buffers, +vw: S.View.of(cs, 1n+k, two, v)) -> Hp.Ex(Mm.Buffers, u => S.View.of(m1, 1n+k, two, u)):
  Sw.view.move(1n+k, two, v, bs, m1, sm, Sv.view(1n+k, two, cs, bs, v, tw, vw), K.p2.fst({W.Size(m1, 0) == W.Size(bs, 0) : Mu()}, Sc.Shared.same(m1, bs), Ew.marks.bufs(n, f, two, 1n+k, bs, m1, mk)))

# a word up to the links of the lane
def raw(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +bs: Mm.Buffers, +m1: Mm.Buffers, +m: Nat, +p: Nat, +x: U32, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +b: Ew.Below(two, 1n+k, m, p), +h8: Gc.Le(Nat.add(n, f), 8n), +mk: Mk.Marks(n, f, bs, m1, two, 1n+k), +h: {Me.Read(bs, 0, Ew.Ow(two, m, p)) == Some{x} : Mu()}) -> {Me.Read(m1, 0, Ew.Ow(two, m, p)) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(m1, 0, Ew.Ow(two, m, p)), Me.Read(bs, 0, Ew.Ow(two, m, p)), Some{x}, Ew.marks.word(n, f, two, 1n+k, m, p, bs, m1, h8, hl, ro, b, mk), h)

def first.link(+n: Nat, +f: Nat, +two: Nat, +k: Nat, +bs: Mm.Buffers, +m1: Mm.Buffers, +q: Nat, +x: U32, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +hq: Gc.Le(1n+q, 128n), +h8: Gc.Le(Nat.add(n, f), 8n), +mk: Mk.Marks(n, f, bs, m1, two, 1n+k), +h: S.Link.is(bs, two, Gr.U(q), x)) -> S.Link.is(m1, two, Gr.U(q), x):
  +z = Sl.Slice.links(two)
  +p = {Nat.add(z, q) : Nat}
  +e = {Gr.nat(0n, p) : {Gr.U(p) == Ew.Ow(two, 0n, p) : U32}}
  %Gr.nat(z, q) : {Me.Read(m1, 0, _) == Some{x} : Mu()}
  %Equal.sym(U32, Gr.U(p), Ew.Ow(two, 0n, p), e) : {Me.Read(m1, 0, _) == Some{x} : Mu()}
  raw(n, f, two, k, bs, m1, 0n, p, x, hl, ro, Nw.first.below(two, k, p, Sl.link.word(two, q, hq)), h8, mk, (%e : {Me.Read(bs, 0, _) == Some{x} : Mu()}; (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : {Me.Read(bs, 0, _) == Some{x} : Mu()}; h)))

# LEMMA
def width(b: Bool, +n: Nat, +f: Nat, +two: Nat, +k: Nat, +bs: Mm.Buffers, +m1: Mm.Buffers, +x: U32, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(two), +h8: Gc.Le(Nat.add(n, f), 8n), +mk: Mk.Marks(n, f, bs, m1, two, 1n+k), +h: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), x)) -> S.Link.is(m1, two, U32.add(G.At.width(), Me.Bit(b)), x):
  match b:
    case True{}:
      first.link(n, f, two, k, bs, m1, 1n+U32.to_nat(G.At.width()), x, hl, ro, {==}, h8, mk, h)
    case False{}:
      first.link(n, f, two, k, bs, m1, U32.to_nat(G.At.width()), x, hl, ro, {==}, h8, mk, h)

# The own record
# --------------

def fine.of(+two: Nat, +own: Nat, h: A.Areas.fine(Ln.Areas(Ln.Halves(two))), +f: A.Area.fits(A.Area{False{}, own, 12})) -> A.Areas.fine(Po.Areas(Y.Halves(two), own)):
  (a, ((c, _), (d, _))) = h
  (a, ((c, ({==}, Unit{})), (d, (({==}, Unit{}), (f, (Unit{}, Unit{}))))))

def fine(+two: Nat, +own: Nat, +sm: Sw.Small(two), +f: A.Area.fits(A.Area{False{}, own, 12})) -> A.Areas.fine(Po.Areas(Y.Halves(two), own)):
  +h = {Ln.fine(two, sm) : A.Areas.fine(Ln.Areas(Ln.Halves(two)))}
  fine.of(two, own, h, f)

def own.link(+two: Nat, +l: Nat, +own: Nat, +cs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +h: S.Link.is(v, two, 102, S.Bytes(own))) -> V.Holds(1n, 102, A.Real(A.Ptr{2n, 0}, Po.Areas(Y.Halves(two), own)), Po.Areas(Y.Halves(two), own), Ep.At(l, two), cs):
  %Equal.sym(U32, A.Real(A.Ptr{2n, 0}, Po.Areas(Y.Halves(two), own)), S.Bytes(own), Gr.zero(S.Bytes(own))) : V.Holds(1n, 102, _, Po.Areas(Y.Halves(two), own), Ep.At(l, two), cs)
  Tk.at(cs, two, l, v, 102n, 102, S.Bytes(own), sm, vw, {==}, h, {==})

def note(+two: Nat, +l: Nat, +own: Nat, +cs: Mm.Buffers, b: Bool, +x: U32, h: S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x)) -> V.Holds(2n, U32.add(9, Me.Bit(b)), x, Po.Areas(Y.Halves(two), own), Ep.At(l, two), cs):
  match b h:
    case True{} h:
      ((%Ls.at.u(own) : {Me.Read(cs, 1, U32.add(_, 10)) == Some{x} : Mu()}; h), {==})
    case False{} h:
      ((%Ls.at.u(own) : {Me.Read(cs, 1, U32.add(_, 9)) == Some{x} : Mu()}; h), {==})

# LEMMA
def words(+two: Nat, +l: Nat, +own: Nat, +b: Bool, +x: U32, +cs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(cs, l, two, v), +h17: S.Link.is(v, two, 17, 1), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x)) -> V.All(X2.Words(X2.Does.works{x}, b), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), Ep.At(l, two), cs):
  (Tk.at(cs, two, l, v, 17n, 17, 1, sm, vw, {==}, h17, {==}), (own.link(two, l, own, cs, v, sm, vw, ho), (note(two, l, own, cs, b, x, hx), Unit{})))

def Two(+own: Nat, +b: Bool, +x: U32) -> V.Cells():
  [V.Cell{1n, 102, A.Ptr{2n, 0}}, V.Cell{2n, U32.add(9, Me.Bit(b)), A.Num{x}}]

def mine.of(b: Bool, +two: Nat, +own: Nat, +x: U32, +s: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +fi: A.Areas.fine(Po.Areas(Y.Halves(two), own)), ha: L.Has.all(V.Un(Ln.Told.facts(s, b), Ln.Areas(Ln.Halves(two))), vs), +al: V.All(Two(own, b, x), Po.Areas(Y.Halves(two), own), s, bs)) -> {V.Num(Wy.Mine.exp(), n, vs, bs) == Some{x} : Mu()}:
  match b ha al:
    case True{} +ha +al:
      +rs = Po.Areas(Y.Halves(two), own)
      +fs = Ln.Told.facts(s, True{})
      +su = {(ha, ({==}, (V.known(fs, vs, G.Base(), A.Num{s}, rs, ha, {==}), al))) : R.Sure(Nil{}, vs, fs, Two(own, True{}, x), bs, rs, s)}
      R.value(Wy.Mine.exp(), n, Nil{}, vs, fs, Two(own, True{}, x), bs, rs, s, A.Num{x}, r, fi, su, {==})
    case False{} +ha +al:
      +rs = Po.Areas(Y.Halves(two), own)
      +fs = Ln.Told.facts(s, False{})
      +su = {(ha, ({==}, (V.known(fs, vs, G.Base(), A.Num{s}, rs, ha, {==}), al))) : R.Sure(Nil{}, vs, fs, Two(own, False{}, x), bs, rs, s)}
      R.value(Wy.Mine.exp(), n, Nil{}, vs, fs, Two(own, False{}, x), bs, rs, s, A.Num{x}, r, fi, su, {==})

# LEMMA. What the lane reads in its own record
def mine(+k: Nat, +two: Nat, +tn: U32, +own: Nat, +b: Bool, +x: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +r: L.Room(vs), +sm: Sw.Small(two), +fi: A.Areas.fine(Po.Areas(Y.Halves(two), own)), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), +wh: L.Has.all(Lv.Where(1n+k, two, tn), vs), +vw: S.View.of(bs, 1n+k, two, v), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x)) -> {V.Num(Wy.Mine.exp(), Gr.U(1n+k), vs, bs) == Some{x} : Mu()}:
  mine.of(b, two, own, x, Ln.Start(1n+k, two), Gr.U(1n+k), vs, bs, r, fi, Fa.told(k, two, tn, b, vs, bk, wh), (own.link(two, 1n+k, own, bs, v, sm, vw, ho), (note(two, 1n+k, own, bs, b, x, hx), Unit{})))
