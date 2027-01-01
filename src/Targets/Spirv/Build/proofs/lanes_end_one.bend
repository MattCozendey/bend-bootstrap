# The board of the lane 1 + i after its end
# =========================================
#
# yb: the words that the lane saved. cs: after Report and the seven words. z: after the last code, which leaves the five words of the board (./lanes_end_board.bend). Here is what ./lanes_still_end.bend asks of the board, for each
# lane but the first one: with the state between the two halves of the end, the board of the lane in z is one of the state after 2 + i lanes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/banks.bend as Bk
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_report.bend as Lr
import ../../Machine/proofs/report_text.bend as Y
import ./lanes_still_end.bend as E
import ./lanes_end_board.bend as Bd
import ./lanes_end_code.bend as Cc
import ./lanes_end_ids.bend as Id
import ./lanes_end_lanes.bend as La
import ./lanes_end_lead.bend as Le
import ./lanes_end_offers.bend as Of
import ./lanes_end_other.bend as Ot
import ./lanes_end_pages.bend as Pg
import ./lanes_end_report.bend as Er
import ./lanes_end_says.bend as Sa
import ./lanes_end_shown.bend as Sh
import ./lanes_end_tasks.bend as Ta

# What it needs of N.Others.now
# -----------------------------

def Parts(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +a: S.All, +us: Sh.Tasks(), +ks: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(N.Cells.real(N.Prog.layout(g), yb, ks), Gc.And(Ta.Roots(N.All.tasks(a)), Gc.And(N.Tasks.now(us, t, o, S.Said.ids(N.All.said(a)), ks, yb), N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), t, g, e, o, N.All.tasks(a), S.Said.ids(N.All.said(a)), ks, yb, p, k, c))))

def roots.all(a: S.All, h: S.All.once(a)) -> Ta.Roots(N.All.tasks(a)):
  match a h:
    case S.All{+ts, _, _} Tuple{x, Tuple{y, _}}:
      Ta.roots(ts, x, y)

def parts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +a: S.All, +us: Sh.Tasks(), +ks: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Others.now(N.Turn{g, q, s, r, e, w}, o, a, us, ks, yb, p, k, c)) -> Parts(N.Turn{g, q, s, r, e, w}, g, e, o, a, us, ks, yb, p, k, c):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{re, _}}, Tuple{_, on}}, Tuple{ta, Tuple{_, Tuple{_, Tuple{_, la}}}}}:
      (re, (roots.all(a, on), (ta, la)))

# From yb to z
# ------------

def Moves(+l: Nat, +two: Nat, +c: Bool, +cs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And({W.Size(z, 0) == W.Size(cs, 0) : Maybe<&2, U32>}, Gc.And(Cc.Five(5n, l, two, c, cs, z), Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>))

# what is known without the state. b: the bank that the lane read
def Known(+r: Er.Rep, +en: U32, +jo: U32, +rd: U32, +i: Nat, +two: Nat, +b: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sw.Small(two), Gc.And(Gc.Le(2n+i, 64n), Gc.And(M.Whole(yb, 1), {Er.Rep.bank(r) == b : Bool}))), Gc.And(Ot.Reads(r, en, jo, rd, i, two, yb), Gc.And(Sa.After(r, 1n+i, two, cs), Moves(1n+i, two, Bool.not(b), cs, z))))

def move.head(+r: Er.Rep, +l: Nat, +two: Nat, +c: Bool, +fb: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +sm: Sw.Small(two), +sz: {W.Size(z, 0) == W.Size(cs, 0) : Maybe<&2, U32>}, +fv: Cc.Five(5n, l, two, c, cs, z), h: Sa.Headed(r, l, two, cs, c, fb)) -> Sa.Headed(r, l, two, z, c, fb):
  match h:
    case (+n, (a, (d, x))):
      (n, (a, (d, Bd.first(l, two, c, Sa.Word.of(r, fb, n), cs, z, sm, sz, fv, x))))

# the first word of the board in z
def head(+r: Er.Rep, +l: Nat, +two: Nat, +b: Bool, +fb: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +sm: Sw.Small(two), +eb: {Er.Rep.bank(r) == b : Bool}, +hf: {Sa.Rep.full(r) == Me.Bit(fb) : U32}, +hq: Gc.Le(U32.to_nat(Sa.Rep.pages(r)), 64n), +al: Sa.After(r, l, two, cs), m: Moves(l, two, Bool.not(b), cs, z)) -> Sa.Headed(r, l, two, z, Bool.not(b), fb):
  match m:
    case (+sz, (+fv, +vs)):
      move.head(r, l, two, Bool.not(b), fb, cs, z, sm, sz, fv, (%eb : Sa.Headed(r, l, two, cs, Bool.not(_), fb); Sa.headed(r, l, two, cs, fb, sm, hf, hq, al, vs)))

# the whole board in z
def board(+r: Er.Rep, +l: Nat, +two: Nat, +b: Bool, +fb: Bool, +ts: Sh.Tasks(), +cs: Mm.Buffers, +z: Mm.Buffers, +sm: Sw.Small(two), +eb: {Er.Rep.bank(r) == b : Bool}, +hf: {Sa.Rep.full(r) == Me.Bit(fb) : U32}, +hq: Gc.Le(U32.to_nat(Sa.Rep.pages(r)), 64n), t: Sh.Tells(Sh.Rep.sees(r), ts, l), +al: Sa.After(r, l, two, cs), m: Moves(l, two, Bool.not(b), cs, z)) -> N.Board.now(z, two, Me.Bit(Bool.not(b)), Sa.Rep.epoch(r), ts, l):
  match m:
    case (+sz, (+fv, +vs)):
      Bd.board(l, two, Bool.not(b), Sa.Rep.epoch(r), ts, cs, z, sm, sz, fv, (%eb : N.Board.now(cs, two, Me.Bit(Bool.not(_)), Sa.Rep.epoch(r), ts, l); Sa.board(r, l, two, cs, ts, fb, sm, hf, hq, t, al, vs)))

# The offers of a lane from 1 on
# ------------------------------

def idle.tells(+z: Sh.Sees, +ts: Sh.Tasks(), +l: Nat, +v: Mm.Buffers, +two: Nat, +n: {S.Nats.has(S.Tasks.lanes(ts), l) == False{} : Bool}, +no: N.Offers.none(two, v), h: Gc.And(Sh.Has(v, two, z), Sh.Place(l, v, two, z))) -> Sh.Tells(z, ts, l):
  match h:
    case (a, _):
      Ta.rest.tells(z, ts, l, v, two, n, a, no)

def tells.if(b: Bool, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +r: Er.Rep, +i: Nat, +ts: Sh.Tasks(), +said: Le.Ids(), +ks: S.Cells, +yb: Mm.Buffers, +eb: {S.Nats.has(S.Tasks.lanes(ts), 1n+i) == b : Bool}, +so: Id.Notes.some(N.Cells.notes(ks)), see: Sh.All.see(1n+i, N.Prog.two(g), yb, Sh.Rep.sees(r)), ro: Ta.Roots(ts), a: N.Tasks.now(ts, N.Turn{g, q, s, r0, e, w}, 2n+i, said, ks, yb), h: Ot.Lane.idle(r, i, N.Prog.two(g), yb, ts)) ->
    Sh.Tells(Sh.Rep.sees(r), ts, 1n+i):
  match b h:
    case True{} _:
      Ta.lead.tells(Sh.Rep.sees(r), ts, 1n+i, Ta.tasks(ts, g, q, s, r0, e, w, 1n+i, said, ks, yb, Sh.Rep.sees(r), so, see, ro, a, eb))
    case False{} Tuple{_, Tuple{_, Inl{h}}}:
      K.ft(Sh.Tells(Sh.Rep.sees(r), ts, 1n+i), Equal.trans(Bool, True{}, S.Nats.has(S.Tasks.lanes(ts), 1n+i), False{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), 1n+i), True{}, h), eb))
    case False{} Tuple{+v, Tuple{vw, Inr{Tuple{+no, _}}}}:
      idle.tells(Sh.Rep.sees(r), ts, 1n+i, v, N.Prog.two(g), eb, no, see(v)(vw))

# a lane that offers nothing
def nothing.of(r: Er.Rep, +v: Mm.Buffers, +two: Nat, h: Sh.Has(v, two, Sh.Rep.sees(r)), no: N.Offers.none(two, v)) -> {Sa.Rep.offers(r) == 0 : U32}:
  match r h:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{Tuple{+hk, _}, Tuple{_, Tuple{_, Tuple{+a, Tuple{+d, _}}}}}:
      K.p2.fst({Sa.Rep.offers(Er.Rep{b, me, as, rp, k, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}) == 0 : U32}, Gc.And(Lr.Records.are(Nil{}, w, Y.Skip(w, k, rp)), Gc.Le(0n, 4n)), Of.none(w, Y.Skip(w, k, rp), rp, sp, v, two, hk, a, d, no))

def nothing.at(+r: Er.Rep, +v: Mm.Buffers, +two: Nat, +l: Nat, no: N.Offers.none(two, v), h: Gc.And(Sh.Has(v, two, Sh.Rep.sees(r)), Sh.Place(l, v, two, Sh.Rep.sees(r)))) -> {Sa.Rep.offers(r) == 0 : U32}:
  match h:
    case (a, _):
      nothing.of(r, v, two, a, no)

def nothing(+r: Er.Rep, +i: Nat, +two: Nat, +yb: Mm.Buffers, +ts: Sh.Tasks(), see: Sh.All.see(1n+i, two, yb, Sh.Rep.sees(r)), +n: {S.Nats.has(S.Tasks.lanes(ts), 1n+i) == False{} : Bool}, h: Ot.Lane.idle(r, i, two, yb, ts)) -> {Sa.Rep.offers(r) == 0 : U32}:
  match h:
    case Tuple{_, Tuple{_, Inl{h}}}:
      K.ft({Sa.Rep.offers(r) == 0 : U32}, Equal.trans(Bool, True{}, S.Nats.has(S.Tasks.lanes(ts), 1n+i), False{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), 1n+i), True{}, h), n))
    case Tuple{+v, Tuple{vw, Inr{Tuple{no, _}}}}:
      nothing.at(r, v, two, 1n+i, no, see(v)(vw))

# The program is alone
# --------------------

# then no other lane has a task
def alone(ts: Sh.Tasks(), +i: Nat, h: S.Tasks.are_one(ts), z: S.Yes(S.Nats.has(S.Tasks.lanes(ts), 0n))) -> {S.Nats.has(S.Tasks.lanes(ts), 1n+i) == False{} : Bool}:
  match ts h z:
    case Con{S.Task{None{}, S.Hand.runs{0n}, _, Nil{}}, Nil{}} _ _:
      {==}
    case Con{S.Task{None{}, S.Hand.leaves{0n}, _, Nil{}}, Nil{}} _ _:
      {==}
    case Con{S.Task{None{}, S.Hand.runs{1n+(+j)}, _, Nil{}}, Nil{}} _ z:
      K.ff({S.Nats.has([1n+j], 1n+i) == False{} : Bool}, z)
    case Con{S.Task{None{}, S.Hand.leaves{1n+(+j)}, _, Nil{}}, Nil{}} _ z:
      K.ff({S.Nats.has([1n+j], 1n+i) == False{} : Bool}, z)
    case Con{S.Task{None{}, S.Hand.parks{}, _, Nil{}}, Nil{}} _ z:
      {==}
    case Con{S.Task{None{}, S.Hand.left{}, _, Nil{}}, Nil{}} _ z:
      {==}
    case Nil{} h _:
      Empty.absurd({S.Nats.has(Nil{}, 1n+i) == False{} : Bool}, h)
    case Con{S.Task{Some{+o}, +x, +p, +es}, +rest} h _:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Con{S.Task{Some{o}, x, p, es}, rest}), 1n+i) == False{} : Bool}, h)
    case Con{S.Task{None{}, +x, +p, Con{+f, +es}}, +rest} h _:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Con{S.Task{None{}, x, p, Con{f, es}}, rest}), 1n+i) == False{} : Bool}, h)
    case Con{S.Task{None{}, +x, +p, Nil{}}, Con{+u, +rest}} h _:
      Empty.absurd({S.Nats.has(S.Tasks.lanes(Con{S.Task{None{}, x, p, Nil{}}, Con{u, rest}}), 1n+i) == False{} : Bool}, h)

def no.piece(+r: Er.Rep, +i: Nat, +k: U32, +e: {k == 0 : U32}, h: La.Placed(r, i, k)) -> {Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}:
  match h:
    case Inl{a}:
      K.ff({Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}, (%e : Gc.Le(1n+i, U32.to_nat(_)); a))
    case Inr{Tuple{a, _}}:
      a

def Many(+m: U32) -> Data:
  {m == G.Mode.many() : U32}

# with one lane at work the board is quiet
def quiet.on(+r: Er.Rep, +i: Nat, +two: Nat, +r0: U32, +c: Bool, +fb: Bool, +yb: Mm.Buffers, +z: Mm.Buffers, +ts: Sh.Tasks(), +e: U32, +m: U32, +p: U32, +k: U32, +cl: U32, +l: Nat, +ks: S.Cells, see: Sh.All.see(1n+i, two, yb, Sh.Rep.sees(r)), fr: La.Placed(r, i, k), id: Ot.Lane.idle(r, i, two, yb, ts), hd: Sa.Headed(r, 1n+i, two, z, c, fb), mo: N.Mode.now(yb, two, r0, e, ts, l, m), pi: N.Pieces.are(yb, two, m, p, k, cl, ks)) -> Gc.Alt(Many(m), N.Board.quiet(z, two, Me.Bit(c), Sa.Rep.epoch(r), 1n+i)):
  match mo pi:
    case Inl{a} _:
      Inl{a}
    case _ Inl{Tuple{a, _}}:
      Inl{a}
    case Inr{Tuple{Tuple{a, d}, _}} Inr{Tuple{_, Tuple{+k0, _}}}:
      Inr{Sa.quiet(r, 1n+i, two, z, c, fb, no.piece(r, i, k, k0, fr), nothing(r, i, two, yb, ts, see, alone(ts, i, a, d), id), hd)}
