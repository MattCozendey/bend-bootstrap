# The task of a lane that gives its work up
# =========================================
#
# The lane wrote already in the one bank that it leaves (Task.leaves of ./lanes_now.bend), and writes it now in the other one too. LEMMA left: so nobody has the task (Task.left), in both banks. The record of the offer that it waits for changes
# in this one half, and what the lane left in its note stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_gives_pass.bend as Gp
import ./lanes_gives_right.bend as Gr2
import ./lanes_gives_step.bend as St
import ./lanes_gives_two.bend as Gt
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_left.bend as Lf
import ./lanes_rest_notes.bend as No2
import ./lanes_rest_off_but.bend as Ob
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_waits.bend as Wa
import ./lanes_rest_walk.bend as Wk
import ./lanes_rests_first.bend as F
import ./lanes_state.bend as S
import ./lanes_still_lane.bend as Sl2
import ./lanes_turned.bend as T

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The offers that it made are others
# ----------------------------------

def no.left.if(a: Bool, b: Bool, h: No(Bool.or(a, b))) -> No(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def no.right(a: Bool, b: Bool, h: No(Bool.or(a, b))) -> No(b):
  match a h:
    case True{} h:
      K.ft(No(b), h)
    case False{} h:
      h

def no.left(xs: T.Ns(), +ys: T.Ns(), +i: Nat, +h: No(S.Nats.has(Gr2.On(xs, ys), i))) -> No(S.Nats.has(xs, i)):
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +r} +h:
      %Equal.sym(Bool, Nat.is_eq(i, x), False{}, no.left.if(Nat.is_eq(i, x), S.Nats.has(Gr2.On(r, ys), i), h)) : No(Bool.or(_, S.Nats.has(r, i)))
      no.left(r, ys, i, no.right(Nat.is_eq(i, x), S.Nats.has(Gr2.On(r, ys), i), h))

def alone(ts: T.Ts(), +own: Maybe<&2, S.Own>, +l: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +on: S.Yes(S.Nats.once(S.Tasks.wants(ts))), h: N.Task.in(ts, Gr2.Waits(own, l, id, o, r, fs, es))) -> No(S.Nats.has(S.Entries.ids(es), id)):
  match ts on h:
    case Nil{} _ h:
      Empty.absurd(No(S.Nats.has(S.Entries.ids(es), id)), h)
    case Con{+u, +rest} +on Inl{+e}:
      +ys = {Gr2.On(S.Entries.ids(es), S.Tasks.wants(rest)) : T.Ns()}
      +oo = {(%e : S.Yes(S.Nats.once(S.Tasks.wants(Con{_, rest}))); on) : S.Yes(S.Nats.once(Con{id, ys}))}
      no.left(S.Entries.ids(es), S.Tasks.wants(rest), id, K.not.t(S.Nats.has(ys, id), T.and.left(Bool.not(S.Nats.has(ys, id)), S.Nats.once(ys), oo)))
    case Con{S.Task{+ow, +x, +p, +ds}, +rest} +on Inr{+h}:
      alone(rest, own, l, id, o, r, fs, es, Gr2.once.right(S.Entries.ids(ds), S.Tasks.wants(rest), Gr2.once.right(S.Point.ids(p), Gr2.On(S.Entries.ids(ds), S.Tasks.wants(rest)), on)), h)

# The words of the record
# -----------------------

# a half that the lane does not write
def half(+id: Nat, +b: Bool, +j: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +ne: {U32.is_eq(j, Gp.Later(b)) == False{} : Bool}, +a: Gt.First(id, b, bs, ds), +r: St.Rest(ds, w), tw: Sv.Twin(u, bs)) -> {Me.Read(u, 1, U32.add(Ls.At(id), j)) == Me.Read(w, 1, U32.add(Ls.At(id), j)) : Mu()}:
  match tw:
    case Tuple{_, Tuple{+e, _}}:
      +p = U32.add(Ls.At(id), j)
      K.trans3(Mu(), Me.Read(u, 1, p), Me.Read(bs, 1, p), Me.Read(ds, 1, p), Me.Read(w, 1, p), F.read(bs, u, 1, p, e),
        Equal.sym(Mu(), Me.Read(ds, 1, p), Me.Read(bs, 1, p), W.other(bs, 1, U32.add(Ls.At(id), Gp.Later(b)), 1, ds, 1, p, a, (%Equal.sym(Bool, U32.is_eq(p, U32.add(Ls.At(id), Gp.Later(b))), False{}, Sc.add.ne(Ls.At(id), j, Gp.Later(b), ne)) : {Bool.or(False{}, Bool.not(_)) == True{} : Bool}; {==}))),
        Equal.sym(Mu(), Me.Read(w, 1, p), Me.Read(ds, 1, p), F.read(ds, w, 1, p, r)))

def far(b: Bool, +a: Nat) -> Pl.Far(a, 1n, Nat.add(U32.to_nat(U32.shrn(Gp.Later(b), 1n)), a), 1n):
  match b:
    case True{}:
      No2.above(a, 3n, {==})
    case False{}:
      No2.above(a, 3n, {==})

# the word of the frame
def frame(+g: N.Prog, +l: Nat, +id: Nat, +b: Bool, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: No2.World(g, l, Gt.Rc(id, b), ls, Nil{}, cs, cs2, u, w), +j: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) -> {Nt.Mem.get(S.Cells.mem(cs2), id) == Nt.Mem.get(S.Cells.mem(cs), id) : Nt.Wd}:
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+r, Tuple{_, Tuple{+had, +wr}}}}}}, Tuple{Tuple{Tuple{+are, +ap}, _}, Tuple{_, Tuple{_, Tuple{+z, _}}}}}:
      +y = N.Prog.layout(g)
      +ss = N.Cells.lanes(cs)
      +rs = Gt.Rc(id, b)
      Kp.words.first(1n, S.Cells.mem(cs), S.Cells.mem(cs2), id, {==}, Pl.wrote.words(S.Cells.mem(cs), S.Cells.mem(cs2), Pl.Wrote.at(y, l, ss, rs, Nil{}), id, 1n, P.apart.join(Re.Own.spans(ss, l, y), Re.Rec.spots(rs), id, 1n,
        No2.one.word(Re.Own.spans(ss, l, y), id, Cl.own(ss, l, y, id, 6n, Cl.apart.at(N.Cells.notes(cs), S.Spaces.spans(ss, y), id, 6n, ap, j))), (far(b, id), Unit{})), wr))

# The task
# --------

# r: the bank that says it already
def Now(+g: N.Prog, +id: Nat, +b: Bool, +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Ta.Setting(g, l, Gt.Rc(id, b), ls, Nil{}, m, shown, ns, ss, k, shown, ns, ss, u, w)

def note.at(+c: S.Cells, +v: Mm.Buffers, +r: U32, +r2: U32, +w: S.Own, +hd: S.Hand, +id: Nat, +o: S.Offer, +be: Nc.Beside, +fs: S.Frames(), +es: Es(), +x: S.Note.is(v, id, U32.add(6, r2), 1), h: N.Left.at(c, v, r, S.Task{Some{w}, hd, S.Point.waits{id, o, be, fs}, es})) -> N.Left.at(c, v, r2, S.Task{Some{w}, hd, S.Point.waits{id, o, be, fs}, es}):
  match c w h:
    case S.Cells{+m, +shown, +notes, +ss} S.Own{+own, S.Offer{_, +ob}, +ofs} Tuple{+a, Tuple{+h1, Tuple{_, +h3}}}:
      (a, (h1, (x, h3)))

# what the two banks need
def Words(+id: Nat, +r: U32, +r2: U32, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Lf.Halves(u, w, id, r), S.Note.is(w, id, U32.add(6, r2), 1))

def joined(+g: N.Prog, +id: Nat, +b: Bool, +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +r2: U32, +own: Nat, +oi: Fl.Frame, +ob: Nc.Beside, +ofs: S.Frames(), +hd: S.Hand, +o: S.Offer, +be: Nc.Beside, +fs: S.Frames(), +es: Es(), +st: Now(g, id, b, ls, m, shown, ns, ss, k, l, u, w), +no: No(S.Nats.has(S.Entries.ids(es), id)),
  +rc: S.Record.at(S.Cells{m, shown, ns, ss}, id, S.Offer.frame(o), fs), +rs: S.Records.at(es, S.Cells{m, shown, ns, ss}), +few: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), +op: {S.Entries.open(es) == Nil{} : List<&2, Nat>}, +la: N.Left.at(S.Cells{k, shown, ns, ss}, w, r, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, hd, S.Point.waits{id, o, be, fs}, es}), +x: S.Note.is(w, id, U32.add(6, r2), 1)) ->
    Gc.And(N.Task.left(r2, S.Cells{k, shown, ns, ss}, w, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, S.Hand.left{}, S.Point.waits{id, o, be, fs}, es}), N.Task.left(r, S.Cells{k, shown, ns, ss}, w, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, S.Hand.left{}, S.Point.waits{id, o, be, fs}, es})):
  match rc:
    case Tuple{+j, +t}:
      +c1 = {S.Cells{m, shown, ns, ss} : S.Cells}
      +c2 = {S.Cells{k, shown, ns, ss} : S.Cells}
      +rcs = Gt.Rc(id, b)
      +wo = {Ta.world(g, l, rcs, ls, Nil{}, m, shown, ns, ss, k, shown, ns, ss, u, w, st) : No2.World(g, l, rcs, ls, Nil{}, c1, c2, u, w)}
      +r1 = {(j, No2.tree(g, l, rcs, ls, Nil{}, c1, c2, u, w, Rl.Frames.tree(Con{S.Offer.frame(o), fs}), id, wo, frame(g, l, id, b, ls, c1, c2, u, w, wo, j), t)) : S.Record.at(c2, id, S.Offer.frame(o), fs)}
      +q = {(Ta.records(es, g, l, rcs, ls, Nil{}, m, shown, ns, ss, k, shown, ns, ss, u, w, S.Entries.ids(es), (Inl{no}, Unit{}), st, Wk.in.all(S.Entries.ids(es)), rs), (few, op)) : Gc.And(S.Records.at(es, c2), Gc.And(Gc.Le(1n+List.length(&2, S.Entry, es), 8n), {S.Entries.open(es) == Nil{} : List<&2, Nat>}))}
      ((r1, (q, note.at(c2, w, r, r2, S.Own{own, S.Offer{oi, ob}, ofs}, S.Hand.left{}, id, o, be, fs, es, x, la))), (r1, (q, la)))

# it remembers what it waits for
def waits(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.leaves(g, l, own, es, r, fs, id, cs, s, v)) -> Gc.And(Gc.Le(1n+Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)), 8n), {S.Entries.open(es) == Nil{} : List<&2, Nat>}):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{x, _}, _}}}}}}}}}}}}:
      x

def shown.of(+g: N.Prog, +l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: S.View.of(u, l, N.Prog.two(g), v)) -> Sl2.Memory.same(v, u):
  match h:
    case Tuple{_, Tuple{_, Tuple{+e, _}}}:
      Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), e)

# LEMMA
def left(+g: N.Prog, +id: Nat, +b: Bool, +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +r: U32, +r2: U32, +e: U32, +said: List<&2, Nat>, own: Maybe<&2, S.Own>, +o: S.Offer, +be: Nc.Beside, +fs: S.Frames(), +es: Es(), +st: Now(g, id, b, ls, m, shown, ns, ss, k, l, u, w), +no: No(S.Nats.has(S.Entries.ids(es), id)), wd: Words(id, r, r2, u, w),
  h: N.Task.leaves(g, r, e, said, S.Cells{m, shown, ns, ss}, u, Gr2.Waits(own, l, id, o, be, fs, es))) -> Gc.And(N.Task.left(r2, S.Cells{k, shown, ns, ss}, w, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, be, fs}, es}), N.Task.left(r, S.Cells{k, shown, ns, ss}, w, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, be, fs}, es})):
  match own wd h:
    case None{} _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{bad, _}, _}}}}}}:
      match bad:
    case Some{S.Own{+oid, S.Offer{+oi, +ob}, +ofs}} Tuple{+ha, +x} Tuple{Tuple{+a1, _}, Tuple{+a2, Tuple{+v, Tuple{+y, Tuple{_, Tuple{Tuple{+a5, _}, Tuple{+t, Tuple{_, +a7}}}}}}}}:
      +c1 = {S.Cells{m, shown, ns, ss} : S.Cells}
      +c2 = {S.Cells{k, shown, ns, ss} : S.Cells}
      +hd = {S.Hand.leaves{l} : S.Hand}
      +len = List.length(&2, S.Entry, es)
      +mw = {waits(g, l, Some{S.Own{oid, S.Offer{oi, ob}, ofs}}, es, be, fs, id, c1, t, v, a7) : Gc.And(Gc.Le(2n+len, 8n), {S.Entries.open(es) == Nil{} : List<&2, Nat>})}
      +few = {K.le.trans(1n+len, 2n+len, 8n, K.le.succ(1n+len, 1n+len, K.le.refl(1n+len)), K.p2.fst(Gc.Le(2n+len, 8n), {S.Entries.open(es) == Nil{} : List<&2, Nat>}, mw)) : Gc.Le(1n+len, 8n)}
      +wo = {Ta.world(g, l, Gt.Rc(id, b), ls, Nil{}, m, shown, ns, ss, k, shown, ns, ss, u, w, st) : No2.World(g, l, Gt.Rc(id, b), ls, Nil{}, c1, c2, u, w)}
      +la = {Sl2.left.at(c1, v, u, r, S.Task{Some{S.Own{oid, S.Offer{oi, ob}, ofs}}, hd, S.Point.waits{id, o, be, fs}, es}, shown.of(g, l, u, v, y), a5) : N.Left.at(c1, u, r, S.Task{Some{S.Own{oid, S.Offer{oi, ob}, ofs}}, hd, S.Point.waits{id, o, be, fs}, es})}
      joined(g, id, b, ls, m, shown, ns, ss, k, l, u, w, r, r2, oid, oi, ob, ofs, hd, o, be, fs, es, st, no, a1, a2, few, K.p2.snd(Gc.Le(2n+len, 8n), {S.Entries.open(es) == Nil{} : List<&2, Nat>}, mw),
        Lf.left(oid, oi, ob, ofs, hd, id, o, be, fs, es, m, k, shown, shown, ns, ns, ss, ss, u, w, r, few, Wa.around(g, l, Gt.Rc(id, b), ls, Nil{}, m, shown, ns, ss, k, shown, ns, ss, u, w, wo), ha,
          +q => +g0 => (Wa.note24(g, l, Gt.Rc(id, b), ls, Nil{}, m, shown, ns, ss, k, shown, ns, ss, u, w, q, wo, g0), Lf.same(g, l, Gt.Rc(id, b), ls, Nil{}, c1, c2, u, w, u, w, q, {==}, {==}, wo, g0)), la), x)
