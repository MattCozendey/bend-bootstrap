import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/work_over_text.bend as Po
import ../../Machine/proofs/work_whole.bend as Ww
import ../../Machine/proofs/work_over.bend as Wo
import ../../Machine/proofs/ones.bend as On
import ../../Machine/proofs/rows.bend as Ro
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/enter_ends.bend as Ee
import ./lanes_enter_drops.bend as Ed
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/takes_run.bend as Tr
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/work_start_text.bend as Wt
import ../../Machine/proofs/work_whole_text.bend as X2
import ./lanes_decide_left.bend as Dl
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_looks.bend as Lo
import ./lanes_lane_other.bend as Ot
import ./lanes_lane_reads.bend as Rd
import ./lanes_left_pass.bend as Lp
import ./lanes_left_quiet.bend as Lq
import ./lanes_links.bend as Ln
import ./lanes_steps.bend as Sp
import ./lanes_state.bend as S

# The whole pass of a lane whose work nobody needs any more
# =========================================================
#
# From the state in which it decides (stage 9) to the end of the pass. The lane is at the work of an offer, and the record of the offer says that nobody needs it. It may still give offers of its own away, which it showed before: these are
# marked first. Then the word 17 is 5, Run is 0, and Fail is 1: so the end of the dispatch says that the work failed (Fail.code of ./lanes_lane.bend). All that it reads is in Found; what it leaves is in Done.

def Xs() -> Data:
  List<&2, U32>

def At(+l: Nat, +two: Nat) -> U32:
  Gr.U(Nat.mul(l, Sl.Slice.size(two)))

# The numbers, as in ./lanes_left_pass.bend. own: the record of its work, and x: what it says of that, which is not 0. gv: how many offers others take from it now, and cs: the memory when they are marked
type Words is Data:
  W{two: Nat, l: Nat, tn: U32, b: Bool, p: U32, m: Nat, jo: U32, se: U32, rd: U32, fc: Nat, rp: U32, f: U32, r0: U32, p0: U32, r1: U32, p1: U32, r2: U32, p2: U32, r3: U32, p3: U32, r4: U32, p4: U32, r5: U32, p5: U32, r6: U32, p6: U32, r7: U32, p7: U32, v0: U32, v1: U32, v2: U32, v3: U32, v4: U32, v5: U32, v6: U32, v7: U32, w: U32, x: U32, own: Nat, bw: U32, e: U32, xs: Xs(), sa: U32, gv: Nat, cs: Mm.Buffers}

# the first part of Work.start: it did not read the boards, or it did, and it takes no offer
def Board(i: Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +x, +own, +bw, +e, +xs, +sa, +gv, +cs}:
      Gc.And(Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), bw), Gc.Alt(Gc.And({U32.and(bw, 29) == 0 : U32}, Gc.And({bs == cs : Mm.Buffers}, {0n == gv : Nat})), Gc.And(Gc.And(Gc.And(As.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), As.Yes(Nat.is_lt(l, 64n))), Gc.And(As.Yes(Nat.is_le(As.Open(Gr.Nth(l, xs)), 4n)), {As.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool})),
        Gc.And(Gc.And(Gc.And(Bt.Slot.is(bs, two, l, 47n, e), Bt.Board.read(vs, xs)), Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), {X.Goes(xs, l, 0) == False{} : Bool})), Gc.And({Bt.Marked(As.Gives(xs, l), fc, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}, {As.Gives(xs, l) == gv : Nat})))))

# what the lane has, and what it reads
def Found(i: Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +x, +own, +bw, +e, +xs, +sa, +gv, +cs}:
      Gc.And(Gc.And(Le.Enough(vs), Gc.And(Se.Small(l), {U32.is_eq(Gr.U(l), 0) == False{} : Bool})), Gc.And(L.Has.all(Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp), vs), Gc.And(Gc.And(A.Areas.fine(Y.Areas(two)), A.Areas.fine(X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own))),
        Gc.And(Dl.Told(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, bs), Gc.And(Board(W{two, l, tn, b, p, m, jo, se, rd, fc, rp, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, w, x, own, bw, e, xs, sa, gv, cs}, vs, bs), Gc.And(S.Link.is(cs, two, U32.add(G.At.width(), Me.Bit(b)), w), Gc.And({U32.is_ne(x, 0) == True{} : Bool},
          Gc.And(V.All(X2.Words(X2.Does.works{x}, b), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), At(l, two), cs), {Me.Read(cs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}))))))))

# the variables before the second part of Work.start: it changes none of these but those that the end names. rv: which results are there
def Then(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fs: V.Facts(), +rs: A.Areas()) -> L.Sets():
  Con{L.Known{G.Ent(), U32.from_nat(m)}, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, fs, rs)}

# the memory at the end: only the word 17 is new
def Five(+two: Nat, +l: Nat, +cs: Mm.Buffers) -> Mm.Buffers:
  St.After([St.Store{0, U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17)), 5}], cs)

# the variables at the end
def Idle(+ws: Xs()) -> Xs():
  L.Puts([L.Known{Ma.Run(), 0}, L.Known{G.Fail(), 1}], ws)

def Exact(+two: Nat, +l: Nat, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers) -> Data:
  {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{Idle(ws), Five(two, l, cs)}} : Maybe<&2, Me.St>}

# THE END, in the variables and the memory. ws: before the second part
def Done(i: Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +x, +own, +bw, +e, +xs, +sa, +gv, +cs}:
      Hp.Ex(Xs(), ws => K.P2(L.Has.all(Then(two, l, tn, b, p, m, jo, se, rp, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)), ws), K.P2(Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(fc, gv))), K.P2(L.Room(ws), K.P2(Exact(two, l, vs, bs, ws, cs), R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Po.After(b, x, True{}), ws, X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), cs, X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), At(l, two), 0, U32.add(At(l, two), G.Reg.start())))))))

# The first part
# --------------

def Ends(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +kn: L.Sets(), +f: U32) -> Data:
  Hp.Ex(Xs(), ws => Gc.And({T.Code(X.First(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, Gc.And(Rd.Len(vs, ws), Gc.And(Bt.Vars.has(ws, G.Fc(), f), L.Has.all(kn, ws)))))

# how many it gives, and that it takes none
def Gives(+xs: Xs(), +l: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(As.Yes(Nat.is_le(As.Open(Gr.Nth(l, xs)), 4n)), {As.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool}), Gc.And({X.Goes(xs, l, 0) == False{} : Bool}, {Bt.Marked(As.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}))

def works(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +w: U32, g: Gives(xs, l, f, bs, two, cs), h: Lq.Read(vs, bs, two, l, b, e, xs, f, 0, w)) -> X.Stays(vs, bs, cs, l, f, xs):
  match g h:
    case Tuple{Tuple{+o4, +fr}, Tuple{+q0, +mk}} Tuple{Tuple{+h64, +hl}, Tuple{Tuple{+hk, +hb}, Tuple{Tuple{+hf, +hp}, Tuple{+hs, +hw}}}}:
      %q0 : X.Outcome(_, vs, bs, cs, two, l, b, f, xs)
      Tr.works()(vs)(bs)(cs)(two)(l)(b)(e)(xs)(f)(0)(w)(h64)(hl)(o4)(fr)(hk)(hb)(hf)(hp)(hs)(hw)(mk)

def one(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +xs: Xs(), +l: Nat, +f: Nat, +ws: Xs(), +i: U32, +x: U32, +run: {T.Code(X.First(), Gr.U(l), vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +h: Bt.Vars.has(vs, i, x), +no: {Bt.Numbers.has(X.First.vars(), i) == False{} : Bool}, p: X.Stays(vs, bs, cs, l, f, xs)) -> Bt.Vars.has(ws, i, x):
  match p:
    case (+us, (go, (_, but))):
      %Rd.same(T.Code(X.First(), Gr.U(l), vs, bs), us, ws, cs, go, run) : Bt.Vars.has(_, i, x)
      L.keep.one(X.First.vars(), vs, us, i, x, but, h, no)

def keeps(kn: L.Sets(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +w: U32, +ws: Xs(), +q: Gives(xs, l, f, bs, two, cs), +g: Lq.Read(vs, bs, two, l, b, e, xs, f, 0, w), +run: {T.Code(X.First(), Gr.U(l), vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>},
    h: L.Has.all(kn, vs), n: L.Sets.not(kn, X.First.vars())) -> L.Has.all(kn, ws):
  match kn h n:
    case Nil{} _ _:
      Unit{}
    case Con{L.Known{+i, +x}, +rest} Tuple{h0, h1} Tuple{n0, n1}:
      (one(vs, bs, cs, xs, l, f, ws, i, x, run, h0, n0, works(vs, bs, cs, two, l, b, e, xs, f, w, q, g)), keeps(rest, vs, bs, cs, two, l, b, e, xs, f, w, ws, q, g, run, h1, n1))

def ends(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +w: U32, +kn: L.Sets(), +q: Gives(xs, l, f, bs, two, cs), +g: Lq.Read(vs, bs, two, l, b, e, xs, f, 0, w), +h: L.Has.all(kn, vs), +n: L.Sets.not(kn, X.First.vars()), s: X.Stays(vs, bs, cs, l, f, xs)) -> Ends(Gr.U(l), vs, bs, cs, kn, Gr.U(Nat.add(f, As.Gives(xs, l)))):
  match s:
    case (+ws, (+run, (+hf, _))):
      (ws, (run, (Le.lens(X.First(), {==})(Gr.U(l))(vs)(bs)(ws)(cs)(run), (hf, keeps(kn, vs, bs, cs, two, l, b, e, xs, f, w, ws, q, g, run, h, n)))))

# LEMMA. kn speaks of no variable of this part
def reads(+vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +e: U32, +xs: Xs(), +f: Nat, +w: U32, +kn: L.Sets(), +q: Gives(xs, l, f, bs, two, cs), +g: Lq.Read(vs, bs, two, l, b, e, xs, f, 0, w), +h: L.Has.all(kn, vs), +n: L.Sets.not(kn, X.First.vars())) -> Ends(Gr.U(l), vs, bs, cs, kn, Gr.U(Nat.add(f, As.Gives(xs, l)))):
  ends(vs, bs, cs, two, l, b, e, xs, f, w, kn, q, g, h, n, works(vs, bs, cs, two, l, b, e, xs, f, w, q, g))

# it did not read the boards
def silent(+n: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +kn: L.Sets(), +f: Nat, +gv: Nat, e1: {bs == cs : Mm.Buffers}, e2: {0n == gv : Nat}, h: Lq.Ends(n, vs, bs, kn, Gr.U(f))) -> Ends(n, vs, bs, cs, kn, Gr.U(Nat.add(f, gv))):
  %e1 : Ends(n, vs, bs, _, kn, Gr.U(Nat.add(f, gv)))
  %e2 : Ends(n, vs, bs, bs, kn, Gr.U(Nat.add(f, _)))
  %Equal.sym(Nat, Nat.add(f, 0n), f, Lq.zero(f)) : Ends(n, vs, bs, bs, kn, Gr.U(_))
  h

def first(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +w: U32, +x: U32, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +gv: Nat, +cs: Mm.Buffers, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +kn: L.Sets(), +r: L.Room(vs), +sl: Se.Small(l), +h: L.Has.all(kn, L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs)), +no: L.Sets.not(kn, X.First.vars()), g: Board(W{two, l, tn, b, p, m, jo, se, rd, fc, rp, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, w, x, own, bw, e, xs, sa, gv, cs}, vs, bs)) -> Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, cs, kn, Gr.U(Nat.add(fc, gv))):
  match g:
    case Tuple{+hw, Inl{Tuple{+z, Tuple{+e1, +e2}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +rz = L.room.puts(us, vs, r)
      +ow = Lp.own(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, r)
      +hf = L.knows(us, vs, G.Fc(), Gr.U(fc), r, {==}, {==})
      silent(Gr.U(l), vz, bs, cs, kn, fc, gv, e1, e2, Lq.silent(Gr.U(l), vz, bs, kn, Gr.U(fc), bw, Ot.board(vz, bs, l, two, b, bw, sl, rz, ow, hw), z, hf, h))
    case Tuple{+hw, Inr{Tuple{Tuple{+n, +o}, Tuple{Tuple{Tuple{+s47, +br}, Tuple{+sh, +q}}, Tuple{+mk, +eg}}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +rz = L.room.puts(us, vs, r)
      +ow = Lp.own(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, r)
      +hf = L.knows(us, vs, G.Fc(), Gr.U(fc), r, {==}, {==})
      +ha = L.knows(us, vs, G.Aside(), 0, r, {==}, {==})
      %eg : Ends(Gr.U(l), vz, bs, cs, kn, Gr.U(Nat.add(fc, _)))
      reads(vz, bs, cs, two, l, b, e, xs, fc, bw, kn, (o, (q, mk)), (n, ((Lp.knows(vz, bs, two, l, b, e, rz, s47, ow), Lp.boards(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, rv, vs, xs, r, br)), ((hf, ha), (sh, hw)))), h, no)

# The second part
# ---------------

# the lane has no turn then
def over(+b: Bool, +x: U32, +vs: Xs(), +rs: A.Areas(), +r: L.Room(vs), +hs: Bt.Vars.has(vs, G.Stage(), 0)) -> Lr.Rested(Po.After(b, x, True{}), vs, rs):
  +us = {[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Fail(), A.Num{1}}] : V.Facts()}
  (L.knows(V.Un(us, rs), vs, G.Stage(), 0, r, {==}, hs), L.knows(V.Un(us, rs), vs, Ma.Run(), 0, r, {==}, {==}))

def off(b: Bool, +x: U32) -> Lr.Off(Po.Words(b, x, 1)):
  ({==}, ({==}, ({==}, Unit{})))

# Work.start and the end, from ws. v0, b0: before the first part
def ends.two(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +own: Nat, +s: U32, +l: U32, +b: Bool, +me: U32, +w: U32, +x: U32, +sa: U32, +e: {T.Code(X.First(), l, v0, b0) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +hz: {Wt.Is.lent(me, 0) == True{} : Bool}, +hx: {U32.is_ne(x, 0) == True{} : Bool}, +hw: {V.Num(Lt.Lanes(), l, ws, cs) == Some{w} : Maybe<&2, U32>},
    +fi: A.Areas.fine(X2.Areas(X2.Does.works{x}, links, 0n, own)), +r: L.Room(ws), +hs: Bt.Vars.has(ws, G.Stage(), 0), +ha: L.Has.all(V.Un(X2.Facts(X2.Does.works{x}, s, b, me, 0, 0, 0), X2.Areas(X2.Does.works{x}, links, 0n, own)), ws), +al: V.All(X2.Words(X2.Does.works{x}, b), X2.Areas(X2.Does.works{x}, links, 0n, own), s, cs), +reg: {Me.Read(cs, 0, U32.add(s, G.Reg.start())) == Some{sa} : Maybe<&2, U32>}) ->
      R.Ends(T.Code(Dt.Rest(), l, v0, b0), Po.After(b, x, True{}), ws, X2.Facts(X2.Does.works{x}, s, b, me, 0, 0, 0), cs, X2.Areas(X2.Does.works{x}, links, 0n, own), s, 0, U32.add(s, G.Reg.start())):
  +k = {X2.Does.works{x} : X2.Does}
  +rs = X2.Areas(X2.Does.works{x}, links, 0n, own)
  +fs = X2.Facts(X2.Does.works{x}, s, b, me, 0, 0, 0)
  +j = U32.add(s, G.Reg.start())
  +mi = {Lr.missed(X2.Words(X2.Does.works{x}, b), rs, s, cs, fi, {==}, al, off(b, x)) : R.Miss(X2.Words(X2.Does.works{x}, b), rs, s, 0, j)}
  +u = Ww.whole()(v0)(b0)(ws)(cs)(links)(0n)(own)(s)(l)(b)(me)(0)(0)(0)(w)(X2.Does.works{x})(0)(j)(Ws.goes()(v0)(b0)(ws)(cs)(l)(e))(hz)(Unit{})(hw)(fi)(r)(ha)(al)(mi)
  +t = {(%hx : T.Until(T.Code(G.Work.start(), l, v0, b0), Ma.End(), Po.After(b, x, _), l, ws, fs, cs, rs, s, 0, j); %Ww.helper.look()(X2.Does.works{x})(0)(0) : T.Until(T.Code(G.Work.start(), l, v0, b0), _, Po.After(b, x, U32.is_ne(x, 0)), l, ws, fs, cs, rs, s, 0, j); u) : T.Until(T.Code(G.Work.start(), l, v0, b0), Ma.End(), Po.After(b, x, True{}), l, ws, fs, cs, rs, s, 0, j)}
  Lr.ends(Po.After(b, x, True{}), l, v0, b0, ws, fs, cs, rs, s, sa, 0, j, r, reg, over(b, x, ws, rs, r, hs), t, t)

def drop(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fs: V.Facts(), +rs: A.Areas(), +ws: Xs(), h: L.Has.all(Then(two, l, tn, b, p, m, jo, se, rp, rv, fs, rs), ws)) -> K.P2(Bt.Vars.has(ws, G.Stage(), 0), L.Has.all(V.Un(fs, rs), ws)):
  match h:
    case Tuple{_, h}:
      Lp.drop(two, l, tn, b, p, m, jo, se, rp, rv, fs, rs, ws, h)

# The memory, exactly
# -------------------

def May() -> Data:
  Maybe<&2, Me.St>

def Fails(+ws: Xs()) -> Xs():
  L.Puts([L.Known{G.Fail(), 1}], ws)

def rel(+two: Nat, +ws: Xs(), h: Bt.Vars.has(ws, G.Rel(), U32.add(Gr.U(Nat.double(Y.Halves(two))), 0))) -> Bt.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))):
  %Ln.halves(two) : Bt.Vars.has(ws, G.Rel(), Gr.U(_))
  %Gr.zero(Gr.U(Nat.double(Y.Halves(two)))) : Bt.Vars.has(ws, G.Rel(), _)
  h

def gone(+two: Nat, +l: Nat, +ws: Xs(), +cs: Mm.Buffers, +r: L.Room(ws), +hr: Bt.Vars.has(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +hb: Bt.Vars.has(ws, G.Base(), At(l, two)), +i: W.In(cs, 0, U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17)))) -> {T.Code(Wo.Gone(), Gr.U(l), ws, cs) == Some{Me.St{Fails(ws), Five(two, l, cs)}} : May()}:
  +us = {[L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{G.Base(), At(l, two)}] : L.Sets()}
  +e = {L.selfs(us, ws, (hr, (hb, Unit{}))) : {L.Puts(us, ws) == ws : Xs()}}
  %e : {T.Code(Wo.Gone(), Gr.U(l), _, cs) == Some{Me.St{Fails(_), Five(two, l, cs)}} : May()}
  Ro.row(G.Group.slice(Wo.Gone()), Gr.U(l), us, ws, Nil{}, cs, Ro.Env{Con{L.Known{G.Fail(), 1}, us}, [St.Store{0, U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17)), 5}]}, r, {==}, {==}, (i, Unit{}), {==})

# the word 17 as the list says it
def seventeen(+two: Nat, +l: Nat, +cs: Mm.Buffers, h: {Me.Read(cs, 0, U32.add(At(l, two), U32.add(Gr.U(Nat.double(Y.Halves(two))), 17))) == Some{1} : Maybe<&2, U32>}) -> W.In(cs, 0, U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17))):
  %Ln.halves(two) : W.In(cs, 0, U32.add(At(l, two), U32.add(Gr.U(_), 17)))
  Sp.in.read(cs, 0, U32.add(At(l, two), U32.add(Gr.U(Nat.double(Y.Halves(two))), 17)), 1, h)

def failed(+two: Nat, +l: Nat, +b: Bool, +own: Nat, +ws: Xs(), +r: L.Room(ws), h: L.Has.all(V.Un(Po.Facts(At(l, two), b, 0, 0, 0), Po.Areas(Y.Halves(two), own)), ws)) -> L.Has.all(V.Un(Po.Facts(At(l, two), b, 0, 1, 0), Po.Areas(Y.Halves(two), own)), Fails(ws)):
  match h:
    case (a, (c, (d, (e, (_, (f, _)))))):
      +us = {[L.Known{G.Fail(), 1}] : L.Sets()}
      (L.knows(us, ws, G.Rel(), A.Real(A.Wrd{1n, 0}, Po.Areas(Y.Halves(two), own)), r, {==}, a), (L.knows(us, ws, G.Base(), At(l, two), r, {==}, c), (L.knows(us, ws, G.Bank(), Me.Bit(b), r, {==}, d), (L.knows(us, ws, G.Aside(), 0, r, {==}, e), (L.knows(us, ws, G.Fail(), 1, r, {==}, {==}), (L.knows(us, ws, G.Wish(), 0, r, {==}, f), Unit{}))))))

def start(+two: Nat, +l: Nat, +b: Bool, +own: Nat, +ws: Xs(), +a0: Bt.Vars.has(ws, G.Me(), Gr.U(l)), h: L.Has.all(V.Un(Po.Facts(At(l, two), b, 0, 0, 0), Po.Areas(Y.Halves(two), own)), ws)) -> L.Has.all(V.Un(Wt.Facts(At(l, two), Gr.U(l), 0), Wt.Areas(Y.Halves(two))), ws):
  match h:
    case (a, (c, (_, (e, _)))):
      (a, (c, (a0, (e, Unit{}))))

def no.of(q: Bool, h: {Bool.or(Bool.not(True{}), Bool.not(q)) == True{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case True{}:
      K.ff(({True{} == False{} : Bool}), h)
    case False{}:
      {==}

def far.at(+two: Nat, +l: Nat, +fi: A.Areas.fine(Y.Areas(two))) -> {W.Apart(0, U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17)), 0, U32.add(At(l, two), G.Reg.start())) == True{} : Bool}:
  +j = U32.add(At(l, two), G.Reg.start())
  %Ln.halves(two) : {W.Apart(0, U32.add(At(l, two), U32.add(Gr.U(_), 17)), 0, j) == True{} : Bool}
  R.apart(Y.Areas(two), At(l, two), 1n, 17, 0n, G.Reg.start(), fi, {==}, {==}, {==})

def far(+two: Nat, +l: Nat, +fi: A.Areas.fine(Y.Areas(two))) -> {U32.is_eq(U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17)), U32.add(At(l, two), G.Reg.start())) == False{} : Bool}:
  Q.eq.sym(U32.add(At(l, two), G.Reg.start()), U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17)), False{}, no.of(U32.is_eq(U32.add(At(l, two), G.Reg.start()), U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17))), far.at(two, l, fi)))

# the word 40 of the machine is no link
def regs(+two: Nat, +l: Nat, +cs: Mm.Buffers, +sa: U32, +fi: A.Areas.fine(Y.Areas(two)), +i: W.In(cs, 0, U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17))), +h: {Me.Read(cs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}) -> {Me.Read(Five(two, l, cs), 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}:
  +j = U32.add(At(l, two), G.Reg.start())
  Equal.trans(Maybe<&2, U32>, Me.Read(Five(two, l, cs), 0, j), Me.Read(cs, 0, j), Some{sa}, St.kept([St.Store{0, U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17)), 5}], cs, 0, j, (i, Unit{}),
    (%Equal.sym(Bool, U32.is_eq(U32.add(At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17)), j), False{}, far(two, l, fi)) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}; {==})), h)

def exact(+two: Nat, +l: Nat, +vs: Xs(), +bs: Mm.Buffers, +vz: Xs(), +ws: Xs(), +cs: Mm.Buffers, +b: Bool, +x: U32, +own: Nat, +sa: U32, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : May()}, +e1: {T.Code(X.First(), Gr.U(l), vz, bs) == Some{Me.St{ws, cs}} : May()}, +r: L.Room(ws), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)),
    +hx: {U32.is_ne(x, 0) == True{} : Bool}, +al: V.All(X2.Words(X2.Does.works{x}, b), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), At(l, two), cs), +reg: {Me.Read(cs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +st: Bt.Vars.has(ws, G.Stage(), 0), +a0: Bt.Vars.has(ws, G.Me(), Gr.U(l)), +ha: L.Has.all(V.Un(Po.Facts(At(l, two), b, 0, 0, 0), Po.Areas(Y.Halves(two), own)), ws)) -> Exact(two, l, vs, bs, ws, cs):
  +n = Gr.U(l)
  +s = At(l, two)
  +h = Y.Halves(two)
  +rs = Po.Areas(Y.Halves(two), own)
  +ds = Five(two, l, cs)
  +fw = Fails(ws)
  +iw = Idle(ws)
  +rf = L.room.puts([L.Known{G.Fail(), 1}], ws, r)
  +hb = V.known(Po.Facts(s, b, 0, 0, 0), ws, G.Base(), A.Num{s}, rs, ha, {==})
  +hr = rel(two, ws, V.known(Po.Facts(s, b, 0, 0, 0), ws, G.Rel(), A.Wrd{1n, 0}, rs, ha, {==}))
  +a17 = K.p2.fst(V.Holds(1n, 17, 1, rs, s, cs), V.All([V.Cell{1n, G.At.own(), A.Ptr{2n, 0}}, V.Cell{2n, U32.add(9, Me.Bit(b)), A.Num{x}}], rs, s, cs), al)
  +w17 = {K.p2.fst({Me.Read(cs, 0, U32.add(s, U32.add(Gr.U(Nat.double(h)), 17))) == Some{1} : Maybe<&2, U32>}, {A.Has(rs, 1n, 17) == True{} : Bool}, a17) : {Me.Read(cs, 0, U32.add(s, U32.add(Gr.U(Nat.double(h)), 17))) == Some{1} : Maybe<&2, U32>}}
  +g = {gone(two, l, ws, cs, r, hr, hb, seventeen(two, l, cs, w17)) : {T.Code(Wo.Gone(), n, ws, cs) == Some{Me.St{fw, ds}} : May()}}
  +su = {(ha, ({==}, (hb, al))) : R.Sure(Nil{}, ws, Po.Facts(s, b, 0, 0, 0), Po.Words(b, x, 1), cs, rs, s)}
  +al5 = {On.found(Wo.Gone(), n, Nil{}, Wo.Mid(True{}), ws, Po.Facts(s, b, 0, 0, 0), Po.Words(b, x, 1), Po.Words(b, x, 5), cs, rs, s, ds, r, fa, su, Wo.arm(True{}, b, s, h, own, x, 0, 0, 0), g) : V.All(Po.Words(b, x, 5), rs, s, ds)}
  +d = {Ma.Let(Ma.Run(), Ee.Does(), Ee.Look()) : Sh.Code}
  +ov = {Ed.asks(ws, cs, ds, h, own, s, n, b, x, hx, fa, r, su, g) : {T.Code(Po.Over(), n, ws, cs) == Some{Me.St{fw, ds}} : May()}}
  +hf = {failed(two, l, b, own, ws, r, ha) : L.Has.all(V.Un(Po.Facts(s, b, 0, 1, 0), rs), fw)}
  +sp = {Ed.stops(fw, ds, h, own, s, n, b, x, fa, rf, hf, al5) : {T.Code(d, n, fw, ds) == Some{Me.St{iw, ds}} : May()}}
  +three = {Equal.trans(May(), T.Code(Wt.Part(), n, ws, cs), T.Code(d, n, fw, ds), Some{Me.St{iw, ds}}, Equal.cong(May(), May(), m => T.Goes(m, d, n), T.Code(Po.Over(), n, ws, cs), Some{Me.St{fw, ds}}, ov), sp) : {T.Code(Wt.Part(), n, ws, cs) == Some{Me.St{iw, ds}} : May()}}
  +two2 = Ws.stays.of(ws, cs, h, s, n, n, 0, 1, Lp.lent(n, ne), {==}, Ww.fine.pf(h, own, fa), r, start(two, l, b, own, ws, a0, ha), (a17, Unit{}))
  +work = {Equal.trans(May(), T.Code(G.Work.start(), n, vz, bs), T.Code(Wt.Second(), n, ws, cs), Some{Me.St{iw, ds}}, Ws.goes()(vz)(bs)(ws)(cs)(n)(e1), Equal.trans(May(), T.Code(Wt.Second(), n, ws, cs), T.Code(Wt.Part(), n, ws, cs), Some{Me.St{iw, ds}}, two2, three)) : {T.Code(G.Work.start(), n, vz, bs) == Some{Me.St{iw, ds}} : May()}}
  +us = {[L.Known{Ma.Run(), 0}, L.Known{G.Fail(), 1}] : L.Sets()}
  +ov2 = Lr.over(n, iw, ds, s, sa, L.knows(us, ws, G.Stage(), 0, r, {==}, st), L.knows(us, ws, Ma.Run(), 0, r, {==}, {==}), L.knows(us, ws, G.Base(), s, r, {==}, hb), regs(two, l, cs, sa, fi, seventeen(two, l, cs, w17), reg))
  Equal.trans(May(), Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), T.Code(Dt.Rest(), n, vz, bs), Some{Me.St{iw, ds}}, one, Equal.trans(May(), T.Code(Dt.Rest(), n, vz, bs), T.Code(Dt.Last(), n, iw, ds), Some{Me.St{iw, ds}}, Equal.cong(May(), May(), m => T.Goes(m, Dt.Last(), n), T.Code(G.Work.start(), n, vz, bs), Some{Me.St{iw, ds}}, work), ov2))

def rest(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +w: U32, +x: U32, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +gv: Nat, +cs: Mm.Buffers, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +vz: Xs(), +ws: Xs(), +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Maybe<&2, Me.St>}, +e1: {T.Code(X.First(), Gr.U(l), vz, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +rw: L.Room(ws), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)),
    +hw: S.Link.is(cs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hx: {U32.is_ne(x, 0) == True{} : Bool}, +al: V.All(X2.Words(X2.Does.works{x}, b), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), At(l, two), cs), +reg: {Me.Read(cs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, +hf: Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(fc, gv))), +hk: L.Has.all(Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)), ws), g: K.P2(Bt.Vars.has(ws, G.Stage(), 0), L.Has.all(V.Un(X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)), ws))) ->
      Hp.Ex(Xs(), ws => K.P2(L.Has.all(Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)), ws), K.P2(Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(fc, gv))), K.P2(L.Room(ws), K.P2(Exact(two, l, vs, bs, ws, cs), R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Po.After(b, x, True{}), ws, X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), cs, X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), At(l, two), 0, U32.add(At(l, two), G.Reg.start()))))))):
  match g:
    case Tuple{+st, Tuple{+a0, Tuple{+a1, Tuple{+a2, Tuple{+a3, +more}}}}}:
      +fs = X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0)
      +ar = X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)
      +hw2 = Lp.told(fs, ws, cs, two, l, b, w, fi, rw, a1, a2, a3, hw)
      (ws, (hk, (hf, (rw, (exact(two, l, vs, bs, vz, ws, cs, b, x, own, sa, one, e1, rw, ne, fi, fa, hx, al, reg, st, a0, (a1, (a2, (a3, more)))), R.ends.from(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Po.After(b, x, True{}), ws, fs, cs, cs, ar, At(l, two), 0, U32.add(At(l, two), G.Reg.start()), one, ({==}, {==}),
        ends.two(vz, bs, ws, cs, Y.Halves(two), own, At(l, two), Gr.U(l), b, Gr.U(l), w, x, sa, e1, Lp.lent(Gr.U(l), ne), hx, hw2, fa, rw, st, (a0, (a1, (a2, (a3, more)))), al, reg)))))))

def after(+two: Nat, +l: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rd: U32, +fc: Nat, +rp: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +w: U32, +x: U32, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +gv: Nat, +cs: Mm.Buffers, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +one: {Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == T.Code(Dt.Rest(), Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs) : Maybe<&2, Me.St>}, +en: Le.Enough(vs), +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +fi: A.Areas.fine(Y.Areas(two)), +fa: A.Areas.fine(X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)),
    +hw: S.Link.is(cs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hx: {U32.is_ne(x, 0) == True{} : Bool}, +al: V.All(X2.Words(X2.Does.works{x}, b), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), At(l, two), cs), +reg: {Me.Read(cs, 0, U32.add(At(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}, q: Ends(Gr.U(l), L.Puts(Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv), vs), bs, cs, Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)), Gr.U(Nat.add(fc, gv)))) ->
      Hp.Ex(Xs(), ws => K.P2(L.Has.all(Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own)), ws), K.P2(Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(fc, gv))), K.P2(L.Room(ws), K.P2(Exact(two, l, vs, bs, ws, cs), R.Ends(Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Po.After(b, x, True{}), ws, X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), cs, X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), At(l, two), 0, U32.add(At(l, two), G.Reg.start()))))))):
  match q:
    case Tuple{+ws, Tuple{+e1, Tuple{+n, Tuple{+hf, +hk}}}}:
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      rest(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, w, x, own, bw, e, xs, sa, gv, cs, rv, vs, bs, vz, ws, one, e1, Lp.many(vs, ws, en, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vz), List.length(&2, U32, vs), n, Lp.length(us, vs))), ne, fi, fa, hw, hx, al, reg, hf, hk, drop(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), ws, hk))

# LEMMA. The pass, whole
def passes(i: Words, +vs: Xs(), +bs: Mm.Buffers, h: Found(i, vs, bs)) -> Done(i, vs, bs):
  match i h:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +x, +own, +bw, +e, +xs, +sa, +gv, +cs} Tuple{Tuple{+en, Tuple{+sl, +ne}}, Tuple{+ha, Tuple{Tuple{+fi, +fa}, Tuple{+tl, Tuple{+bo, Tuple{+hw, Tuple{+hx, Tuple{+al, +reg}}}}}}}}:
      +r = Le.room(vs, en)
      +kk = Dl.Sets(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp)
      +rv = Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7)
      +us = Dl.Met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, rv)
      +vz = L.Puts(us, vs)
      +kn = Then(two, l, tn, b, p, m, jo, se, rp, rv, X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own))
      +one = Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs), Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, vs, bs), T.Code(Dt.Rest(), Gr.U(l), vz, bs), Dl.nine(Gr.U(l), vs, bs, r, Lp.nine.has(vs, two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, ha)),
        (%L.selfs(kk, vs, ha) : {Me.Code.run(G.Group.slice(G.Group.decide()), Gr.U(l), 0, 0, _, bs) == T.Code(Dt.Rest(), Gr.U(l), vz, bs) : Maybe<&2, Me.St>}; Dl.met(two, l, tn, b, p, m, jo, se, rd, Gr.U(fc), rp, f, bw, w, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, vs, bs, Lp.nz(Gr.U(l), ne), fi, r, tl)))
      after(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, w, x, own, bw, e, xs, sa, gv, cs, rv, vs, bs, one, en, ne, fi, fa, hw, hx, al, reg, first(two, l, tn, b, p, m, jo, se, rd, fc, rp, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, w, x, own, bw, e, xs, sa, gv, cs, rv, vs, bs, kn, r, sl, L.looks(kn, us, vs, r, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))), bo))

# It rests
# --------

# whatever the pass gives has Run 0, Stage 0 and Fail 1. c: its memory is that of the first part but for the word 17 (R.Ends)
def Rests(+n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, ds => K.P2({Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{ys, ds}} : Maybe<&2, Me.St>}, K.P2(Bt.Vars.has(ys, G.Stage(), 0), K.P2(Bt.Vars.has(ys, Ma.Run(), 0), Bt.Vars.has(ys, G.Fail(), 1))))))

def rests.from(+b: Bool, +x: U32, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Xs(), +fs: V.Facts(), +rs: A.Areas(), +s: U32, +i: U32, +j: U32, +r: L.Room(ws), +hs: Bt.Vars.has(ws, G.Stage(), 0), h: R.Ends(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Po.After(b, x, True{}), ws, fs, cs, rs, s, i, j)) -> Rests(n, vs, bs):
  match h:
    case Tuple{+ds, Tuple{+go, _}}:
      +us = {[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Fail(), A.Num{1}}] : V.Facts()}
      (L.Puts(V.Un(us, rs), ws), (ds, (go, (L.knows(V.Un(us, rs), ws, G.Stage(), 0, r, {==}, hs), (L.knows(V.Un(us, rs), ws, Ma.Run(), 0, r, {==}, {==}), L.knows(V.Un(us, rs), ws, G.Fail(), 1, r, {==}, {==}))))))

def Lane(i: Words) -> Nat:
  match i:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +x, +own, +bw, +e, +xs, +sa, +gv, +cs}:
      l

def rests.of(i: Words, +vs: Xs(), +bs: Mm.Buffers, d: Done(i, vs, bs)) -> Rests(Gr.U(Lane(i)), vs, bs):
  match i d:
    case W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +x, +own, +bw, +e, +xs, +sa, +gv, +cs} Tuple{+ws, Tuple{Tuple{_, Tuple{+hs, _}}, Tuple{_, Tuple{+r, Tuple{_, +en}}}}}:
      rests.from(b, x, Gr.U(l), vs, bs, cs, ws, X2.Facts(X2.Does.works{x}, At(l, two), b, Gr.U(l), 0, 0, 0), X2.Areas(X2.Does.works{x}, Y.Halves(two), 0n, own), At(l, two), 0, U32.add(At(l, two), G.Reg.start()), r, hs, en)

# LEMMA
def rests(+i: Words, +vs: Xs(), +bs: Mm.Buffers, +h: Found(i, vs, bs)) -> Rests(Gr.U(Lane(i)), vs, bs):
  rests.of(i, vs, bs, passes(i, vs, bs, h))
