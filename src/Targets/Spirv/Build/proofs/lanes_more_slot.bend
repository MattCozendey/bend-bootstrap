# What the lane says of itself when it has more offers
# ====================================================
#
# Slot.own of ./lanes_fewer_state.bend: what the state says of the slice of the lane l. It was so with the tasks ts and the notes of before. It is so with the tasks us, where the task of l has the offers ds too, and with the new notes ns.
#
#   slot   LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_rest.bend as Re
import ./lanes_rest_half.bend as Ha
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_more_state.bend as Mo
import ./lanes_more_tasks.bend as Mt

def Notes(+ns: Re.Spots(), +notes: Re.Spots()) -> Re.Spots():
  List.append(&2, Gc.Spot, ns, notes)

def echo.notes(+t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ns: Re.Spots(), +notes: Re.Spots(), +ts: Re.Tasks(), +said: Re.Nats(), h: N.Echo.now(t, o, two, v, bs, notes, ts, said)) -> N.Echo.now(t, o, two, v, bs, Notes(ns, notes), ts, said):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}}}}}:
      Inr{(id, (i, (x, (a, (b, (c, (Ha.has.right(ns, notes, id, S.Record.words(), d), e)))))))}

# the echo with all three changes
def echo(+t: N.Turn, +o: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ns: Re.Spots(), +notes: Re.Spots(), +l: Nat, +ds: Mo.Es(), +ts: Re.Tasks(), +us: Re.Tasks(), +said: Re.Nats(), +od: Mo.Olds(ds, notes), +f: Fw.Few(Mo.Fake(l, ds, ts), us), h: N.Echo.now(t, o, two, v, bs, notes, ts, said)) -> N.Echo.now(t, o, two, v, bs, Notes(ns, notes), us, said):
  echo.notes(t, o, two, v, bs, ns, notes, us, said, Fw.echo(t, o, two, v, bs, notes, Mo.Fake(l, ds, ts), us, said, f, Mo.echo(l, ds, ts, t, o, two, v, bs, notes, said, od, h)))

def have(ns: Re.Spots(), +notes: Re.Spots(), +a: Gc.Spot, h: N.Notes.have(notes, a)) -> N.Notes.have(Notes(ns, notes), a):
  match ns:
    case Nil{}:
      h
    case Con{_, +rest}:
      Inr{have(rest, notes, a, h)}

def free(+j: Nat, +m: H.Mem(), +m2: H.Mem(), +shown: Re.Spots(), +sh2: Re.Spots(), +ns: Re.Spots(), +notes: Re.Spots(), +ss: List<&2, S.Lane>, +p: U32, +k: U32, +c: U32, h: N.Piece.free(j, S.Cells{m, shown, notes, ss}, p, k, c)) -> N.Piece.free(j, S.Cells{m2, sh2, Notes(ns, notes), ss}, p, k, c):
  match h:
    case Tuple{a, Inl{b}}:
      (a, Inl{b})
    case Tuple{a, Inr{b}}:
      (a, Inr{have(ns, notes, N.Piece.spot(j, p, c), b)})

def piece(+g: N.Prog, +e: U32, +j: Nat, +m: H.Mem(), +shown: Re.Spots(), +sh2: Re.Spots(), +ns: Re.Spots(), +notes: Re.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +b: Bool, +b2: Bool, +y: S.Yes(b2), h: N.Piece.now(g, e, j, S.Cells{m, shown, notes, ss}, bs, v, p, k, c, b)) -> N.Piece.now(g, e, j, S.Cells{m, sh2, Notes(ns, notes), ss}, bs, v, p, k, c, b2):
  match h:
    case Inl{Tuple{a, Tuple{+s, Tuple{b0, Tuple{d, Tuple{f, _}}}}}}:
      Inl{(a, (s, (b0, (d, (f, Inl{y})))))}
    case Inr{Tuple{a, Tuple{d, Inl{x}}}}:
      Inr{(a, (d, Inl{x}))}
    case Inr{Tuple{a, Tuple{d, Inr{x}}}}:
      Inr{(a, (d, Inr{have(ns, notes, N.Piece.spot(j, p, c), x)}))}

def lane(+t: N.Turn, +g: N.Prog, +e: U32, +j: Nat, +m: H.Mem(), +shown: Re.Spots(), +sh2: Re.Spots(), +ns: Re.Spots(), +notes: Re.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +l: Nat, +ds: Mo.Es(), +ts: Re.Tasks(), +us: Re.Tasks(), +said: Re.Nats(), +od: Mo.Olds(ds, notes), +f: Fw.Few(Mo.Fake(l, ds, ts), us), +bu: S.Yes(S.Nats.has(S.Tasks.lanes(us), 1n+j)),
  h: Re.Own.lane(t, g, e, 2n+j, ts, said, S.Cells{m, shown, notes, ss}, bs, p, k, c, j)) -> Re.Own.lane(t, g, e, 2n+j, us, said, S.Cells{m, sh2, Notes(ns, notes), ss}, bs, p, k, c, j):
  match h:
    case Tuple{+v, Tuple{a, Inl{Tuple{b, Tuple{d, x}}}}}:
      (v, (a, Inl{(b, (d, free(j, m, m, shown, sh2, ns, notes, ss, p, k, c, x)))}))
    case Tuple{+v, Tuple{a, Inr{Tuple{b, Tuple{d, Tuple{ec, Tuple{_, pc}}}}}}}:
      (v, (a, Inr{(b, (d, (echo(t, 2n+j, N.Prog.two(g), v, bs, ns, notes, l, ds, ts, us, said, od, f, ec), (Inl{bu}, piece(g, e, j, m, shown, sh2, ns, notes, ss, bs, v, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+j), S.Nats.has(S.Tasks.lanes(us), 1n+j), bu, pc)))))}))

# LEMMA
def slot(l: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +m: H.Mem(), +shown: Re.Spots(), +sh2: Re.Spots(), +ns: Re.Spots(), +notes: Re.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ds: Mo.Es(), +ts: Re.Tasks(), +us: Re.Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +od: Mo.Olds(ds, notes), +f: Fw.Few(Mo.Fake(l, ds, ts), us), +bu: S.Yes(S.Nats.has(S.Tasks.lanes(us), l)),
  h: Fs.Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{ts, sd, ck}, S.Cells{m, shown, notes, ss}, bs, p, k, c)) -> Fs.Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{us, sd, ck}, S.Cells{m, sh2, Notes(ns, notes), ss}, bs, p, k, c):
  match l f bu h:
    case 0n +f +bu Tuple{ec, Tuple{_, fi}}:
      (echo(N.Turn{g, q, s, r, e, wd}, 1n, N.Prog.two(g), bs, bs, ns, notes, 0n, ds, ts, us, S.Said.ids(sd), od, f, ec), (Inl{bu}, fi))
    case 1n++j +f +bu h:
      lane(N.Turn{g, q, s, r, e, wd}, g, e, j, m, shown, sh2, ns, notes, ss, bs, p, k, c, 1n+j, ds, ts, us, S.Said.ids(sd), od, f, bu, h)
