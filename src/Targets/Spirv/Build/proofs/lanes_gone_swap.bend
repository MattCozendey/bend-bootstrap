# The state with the task that runs in place of the one that waits
# ================================================================
#
# As ./lanes_gone_lists.bend says it, but for the clauses on the state between two turns: what is not of the lane l = 1 + j holds with the list Fake when it holds with the list Real. Only the flags need more: the offer i1 is no offer that a task has or offers (./lanes_gone_owner.bend). LEMMA off: the clauses
# when the first lane has begun the next epoch. LEMMA on: the clauses when it has not. LEMMA lane: the lane l itself.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ./lanes_all.bend as Ta
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_gone_lists.bend as Gl
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_whole.bend as Wh
import ./lanes_state.bend as S


def same(+a: Re.Nats(), +b: Re.Nats(), e: {a == b : Re.Nats()}) -> Fw.Fewer(b, a):
  %e : Fw.Fewer(_, a)
  Fw.self(a)

def few(+t0: S.Task, +xs: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +j: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks()) -> Fw.Few(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)):
  (same(S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), S.Tasks.owns(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), Gl.owns(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), (same(S.Tasks.wants(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), S.Tasks.wants(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), Gl.wants(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), same(N.Tasks.open(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), Gl.open(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))))

def numbers(+t0: S.Task, +xs: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +j: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> {N.Numbers(S.All{Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}) == N.Numbers(S.All{Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}) : Re.Nats()}:
  %Gl.owns(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys) : {N.Numbers(S.All{Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}) == List.append(&2, Nat, _, List.append(&2, Nat, S.Tasks.wants(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), S.Said.ids(ss))) : Re.Nats()}
  %Gl.wants(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys) : {N.Numbers(S.All{Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}) == List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), List.append(&2, Nat, _, S.Said.ids(ss))) : Re.Nats()}
  {==}

# The records
# -----------

def records(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +cs: S.Cells, +bs: Mm.Buffers, +t0: S.Task, +xs: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +j: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +no: {S.Nats.has(List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))), i1) == False{} : Bool},
  h: Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), S.Said.ids(ss), bs), N.Noted(N.Numbers(S.All{Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Turn{g, q, s, r, e, wd}, 2n+j, List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), S.Said.ids(ss)), bs), Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))), N.Tasks.lefts(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), bs), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))), N.Turn{g, q, s, r, e, wd}, 2n+j, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), bs))))) ->
  Gc.And(Gc.And(N.Records.quiet(S.Tasks.wants(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), S.Said.ids(ss), bs), N.Noted(N.Numbers(S.All{Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}), N.Cells.notes(cs))), Gc.And(N.Opens.now(N.Tasks.open(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Turn{g, q, s, r, e, wd}, 2n+j, List.append(&2, Nat, S.Tasks.owns(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), S.Said.ids(ss)), bs), Gc.And(N.Flags.now(List.append(&2, Nat, S.Tasks.owns(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))), N.Tasks.lefts(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), bs), N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))), N.Turn{g, q, s, r, e, wd}, 2n+j, S.Tasks.owns(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), bs)))):
  match h:
    case Tuple{Tuple{+a, +b}, Tuple{+c, Tuple{+d, +fr}}}:
      +eo = {Gl.owns(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys) : {S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)) == S.Tasks.owns(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)) : Re.Nats()}}
      +ep = {Gl.open(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys) : {N.Tasks.open(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)) == N.Tasks.open(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)) : Re.Nats()}}
      (((%Gl.wants(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys) : N.Records.quiet(_, S.Said.ids(ss), bs); a), (%numbers(t0, xs, id, o, fs, j, i1, o1, r1, f1, cx, es, ys, ss, ck) : N.Noted(_, N.Cells.notes(cs)); b)),
        ((%eo : N.Opens.now(N.Tasks.open(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Turn{g, q, s, r, e, wd}, 2n+j, List.append(&2, Nat, _, S.Said.ids(ss)), bs); %ep : N.Opens.now(_, N.Turn{g, q, s, r, e, wd}, 2n+j, List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), S.Said.ids(ss)), bs); c),
          ((%eo : N.Flags.now(List.append(&2, Nat, _, N.Tasks.open(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))), N.Tasks.lefts(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), bs); %ep : N.Flags.now(List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), _), N.Tasks.lefts(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), bs); Gl.flags(List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))), Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys, bs, no, d)),
            (%eo : N.Fresh.now(List.append(&2, Nat, _, N.Tasks.open(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))), N.Turn{g, q, s, r, e, wd}, 2n+j, _, bs); %ep : N.Fresh.now(List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), _), N.Turn{g, q, s, r, e, wd}, 2n+j, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), bs); fr))))

# The lane itself
# ---------------

# LEMMA
def lane(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o9: Nat, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +t0: S.Task, +xs: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +j: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks(), +said: Re.Nats(), h: Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o9, Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), said, cs, bs, p, k, c, j)) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, o9, Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), said, cs, bs, p, k, c, j):
  match h:
    case Tuple{+v, Tuple{+a, Inl{+b}}}:
      (v, (a, Inl{b}))
    case Tuple{+v, Tuple{+a, Inr{Tuple{+b, +d}}}}:
      (v, (a, Inr{(b, Fw.lane(N.Turn{g, q, s, r, e, wd}, g, e, o9, Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), said, cs, bs, v, p, k, c, j, few(t0, xs, id, o, fs, j, i1, o1, r1, f1, cx, es, ys), Equal.cong(Re.Nats(), Bool, z => S.Nats.has(z, 1n+j), S.Tasks.lanes(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), S.Tasks.lanes(Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), Gl.lanes(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), d))}))

def others(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +t0: S.Task, +xs: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +j: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: Fs.Lanes.but(N.Turn{g, q, s, r, e, wd}, 1n+j, S.All{Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}, cs, bs, p, k, c)) -> Fs.Lanes.but(N.Turn{g, q, s, r, e, wd}, 1n+j, S.All{Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}, cs, bs, p, k, c):
  match h:
    case Tuple{a, b}:
      (Fs.echo.old(1n+j, Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), few(t0, xs, id, o, fs, j, i1, o1, r1, f1, cx, es, ys), N.Turn{g, q, s, r, e, wd}, N.Prog.two(g), bs, N.Cells.notes(cs), S.Said.ids(ss), a), Fs.lanes(Nat.sub(N.Lanes.most(), 1n), Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), 1n+j, Gl.but(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), few(t0, xs, id, o, fs, j, i1, o1, r1, f1, cx, es, ys), N.Turn{g, q, s, r, e, wd}, g, e, 2n+j, S.Said.ids(ss), cs, bs, p, k, c, b))

# When the first lane has begun an epoch
# --------------------------------------

# LEMMA
def off(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +t0: S.Task, +xs: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +j: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +no: {S.Nats.has(List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))), i1) == False{} : Bool}, h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}, cs, bs, p, k, c)) -> Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}, cs, bs, p, k, c):
  match h:
    case Tuple{c1, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{la, Tuple{Tuple{Tuple{x1, Tuple{x2, x3}}, z}, pr}}}}}:
      (c1, ((%Gl.but(xs, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys) : N.Tasks.now.far(None{}, _, N.Turn{g, q, s, r, e, wd}, 2n+j, S.Said.ids(ss), cs, bs); ta), ((sa, records(g, q, s, r, e, wd, cs, bs, t0, xs, id, o, fs, j, i1, o1, r1, f1, cx, es, ys, ss, ck, no, re)), (others(g, q, s, r, e, wd, cs, bs, p, k, c, t0, xs, id, o, fs, j, i1, o1, r1, f1, cx, es, ys, ss, ck, la),
        (((Fs.read(g, q, s, r, e, wd, 1n+j, w0, Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), bs, Gl.but(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), x1), (Wh.deal(g, q, s, r, e, wd, 1n+j, w0, Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), cs, bs, Gl.but(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), x2), x3)), z), Fs.program(i, g, q, r, e, t0, Gl.Real(xs, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(xs, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck, cs, bs, pr))))))

# When it has not
# ---------------

def not.one(t0: S.Task, xs: Re.Tasks(), +w: S.Task, +ys: Re.Tasks(), h: S.Tasks.are_one(Con{t0, Ta.Tasks.at(xs, w, ys)})) -> Empty:
  match t0 xs h:
    case S.Task{None{}, _, _, Nil{}} Nil{} h:
      h
    case S.Task{None{}, _, _, Nil{}} Con{_, _} h:
      h
    case S.Task{None{}, _, _, Con{_, _}} _ h:
      h
    case S.Task{Some{_}, _, _, _} _ h:
      h

# LEMMA. There are two tasks, so there are many lanes
def many(+l: Nat, +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, +l2: Nat, +m: U32, +t0: S.Task, +xs: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +j: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks(), h: N.Mode.but(l, bs, two, r, e, Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), l2, m)) -> {m == G.Mode.many() : U32}:
  match h:
    case Inl{a}:
      a
    case Inr{Tuple{Tuple{a, _}, _}}:
      Empty.absurd({m == G.Mode.many() : U32}, not.one(t0, xs, Gl.Waits(id, o, fs, 1n+j, i1, o1, r1, f1, es), ys, a))

def reads(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +t0: S.Task, +xs: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +j: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: Al.Reads(N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}, cs, bs, m, p, k, c)) -> Al.Reads(N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}, cs, bs, m, p, k, c):
  match h:
    case Tuple{Tuple{x1, Tuple{x2, x3}}, z}:
      ((Fs.read(g, q, s, r, e, wd, 1n+j, w0, Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), bs, Gl.but(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), x1), (Wh.deal(g, q, s, r, e, wd, 1n+j, w0, Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), cs, bs, Gl.but(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), x2), x3)), z)

# LEMMA
def on(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +t0: S.Task, +xs: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +j: Nat, +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +no: {S.Nats.has(List.append(&2, Nat, S.Tasks.owns(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys)), N.Tasks.open(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys))), i1) == False{} : Bool}, h: Al.Body.but(i, N.Turn{g, q, s, r, e, wd}, 1n+j, S.All{Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}, cs, bs, m, p, k, c)) -> Al.Body.but(i, N.Turn{g, q, s, r, e, wd}, 1n+j, S.All{Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), ss, ck}, cs, bs, m, p, k, c):
  match h:
    case Tuple{Tuple{Tuple{c1, Tuple{c2, on1}}, Tuple{ta, Tuple{sa, Tuple{re, la}}}}, Tuple{Tuple{Tuple{b1, b2}, b3}, Tuple{Tuple{md, Tuple{dm, as}}, Tuple{me, Tuple{Tuple{ep, Tuple{id0, ef}}, z}}}}}:
      (((c1, (c2, Gl.once(t0, xs, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys, ss, ck, on1))), ((%Gl.but(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys) : N.Tasks.now.far(i, _, N.Turn{g, q, s, r, e, wd}, 2n+j, S.Said.ids(ss), cs, bs); ta), (sa, (records(g, q, s, r, e, wd, cs, bs, t0, xs, id, o, fs, j, i1, o1, r1, f1, cx, es, ys, ss, ck, no, re), others(g, q, s, r, e, wd, cs, bs, p, k, c, t0, xs, id, o, fs, j, i1, o1, r1, f1, cx, es, ys, ss, ck, la))))),
        (((Wh.boards(1n+j, Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), 1n+j, K.le.refl(1n+j), Gl.but(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), bs, N.Prog.two(g), r, e, b1), b2), b3), ((Inl{many(1n+j, bs, N.Prog.two(g), r, e, 1n+j, m, t0, xs, id, o, fs, j, i1, o1, r1, f1, cx, es, ys, md)}, (dm, as)), (me, ((ep, (Fs.idle.old(Gl.Real(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), Gl.Fake(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), 1n+j, g, cs, bs, Gl.but(Con{t0, xs}, id, o, fs, 1n+j, i1, o1, r1, f1, cx, es, ys), id0), ef)), z)))))
