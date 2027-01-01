# What the state says of a lane that works for an offer
# =====================================================
#
# From the clause of its task (Hit of ./lanes_room_task.bend): what the lane sees, its own record, the records that it offers, and how many of them come before the first one that is free.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../Machine/proofs/passes_count.bend as Pc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_still_task.bend as Sk
import ./lanes_apart.bend as Ap
import ./lanes_room_task.bend as Rt

def Es() -> Data:
  List<&2, S.Entry>

# the words of its task that the lane still finds when it fails
def Finds(+two: Nat, +own: S.Own, +es: Es(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Own.at(Some{own}, v, two), S.Offers.at(es, v, two, Gr.U(66n))), Gc.And(Gc.Le(1n+List.length(&2, S.Entry, es), 8n), Gc.And(Hp.Ex(U32, f => Gc.And(S.Link.is(v, two, 44, f), Gc.Le(U32.to_nat(f), 1n+List.length(&2, S.Entry, es)))), S.Link.is(v, two, G.At.echo(), 0))))

def Mine(+ix: Rt.Far(), +g: N.Prog, +l: Nat, +own: S.Own, +c: Ss.Call, +es: Es(), +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Hp.Ex(S.Space, s => Gc.And(S.View.of(bs, l, N.Prog.two(g), v), Gc.And(Finds(N.Prog.two(g), own, es, v), Gc.And(Ap.Of(N.Cells.lanes(cs), l, s), N.Lane.goes.far(ix, g, l, Some{own}, c, es, cs, s, v))))))

def long(as: Es(), +cs: Es()) -> {List.length(&2, S.Entry, List.append(&2, S.Entry, as, cs)) == Nat.add(List.length(&2, S.Entry, as), List.length(&2, S.Entry, cs)) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Entry, List.append(&2, S.Entry, rest, cs)), Nat.add(List.length(&2, S.Entry, rest), List.length(&2, S.Entry, cs)), long(rest, cs))

def of.eq(+a: Nat, +b: Nat, +m: Nat, +e: {a == b : Nat}, h: Gc.Le(b, m)) -> Gc.Le(a, m):
  %Equal.sym(Nat, a, b, e) : Gc.Le(_, m)
  h

def first(+n: Nat, +m: Nat, +le: Gc.Le(n, m), +h: Gc.Le(m, 8n)) -> Gc.Le(U32.to_nat(Gr.U(n)), m):
  of.eq(U32.to_nat(Gr.U(n)), n, m, Pc.to.u(n, Nu.fits.le(Nm.n32(), n, 8n, K.le.trans(n, m, 8n, le, h), {==})), le)

def count(+v: Mm.Buffers, +two: Nat, +es: Es(), h: N.Entries.count(v, two, 1n, es)) -> Gc.And(Gc.Le(1n+List.length(&2, S.Entry, es), 8n), Hp.Ex(U32, f => Gc.And(S.Link.is(v, two, 44, f), Gc.Le(U32.to_nat(f), 1n+List.length(&2, S.Entry, es))))):
  match h:
    case (+ds, (+os, (+e, (_, (_, (+le, (lk, _))))))):
      +n = List.length(&2, S.Entry, ds)
      (le, (Gr.U(1n+n), (lk, first(1n+n, 1n+List.length(&2, S.Entry, es), (%Equal.sym(Es(), es, List.append(&2, S.Entry, ds, os), e) : Gc.Le(n, List.length(&2, S.Entry, _)); %Equal.sym(Nat, List.length(&2, S.Entry, List.append(&2, S.Entry, ds, os)), Nat.add(n, List.length(&2, S.Entry, os)), long(ds, os)) : Gc.Le(n, _); K.le.add(n, List.length(&2, S.Entry, os))), le))))

def words(cs: S.Cells, +c: Ss.Call, +w: Nt.Wd, +own: S.Own, +es: Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +v: Mm.Buffers, +two: Nat, +s: S.Space, +ec: S.Link.is(v, two, G.At.echo(), 0), h: N.Task.words(Some{own}, c, w, es, xs, ys, v, two, cs, s)) -> Finds(two, own, es, v):
  match cs h:
    case S.Cells{_, _, _, _} Tuple{+a, Tuple{_, Tuple{o, Tuple{f, _}}}}:
      ((o, f), (K.p2.fst(Gc.Le(1n+List.length(&2, S.Entry, es), 8n), Hp.Ex(U32, f => Gc.And(S.Link.is(v, two, 44, f), Gc.Le(U32.to_nat(f), 1n+List.length(&2, S.Entry, es)))), count(v, two, es, a)), (K.p2.snd(Gc.Le(1n+List.length(&2, S.Entry, es), 8n), Hp.Ex(U32, f => Gc.And(S.Link.is(v, two, 44, f), Gc.Le(U32.to_nat(f), 1n+List.length(&2, S.Entry, es)))), count(v, two, es, a)), ec)))

def strip(-X: Data, i: Rt.Far(), l: Nat, +f: N.Far, h: N.Asked(i, l, f, X)) -> X:
  match i l h:
    case None{} _ h:
      h
    case Some{_} 0n Tuple{_, h}:
      h
    case Some{_} 1n+_ h:
      h

def inner(+bs: S.Blocks(), +n: Lr.Nums, +y: Rl.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: S.Own, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: List<&2, Gc.Spot>, +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +v: Mm.Buffers, +ec: S.Link.is(v, two, G.At.echo(), 0), h: Sk.Goes(bs, n, y, top, two, ms, l, Some{own}, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, v)) -> Finds(two, own, es, v):
  match h:
    case (_, (_, (_, (+xs, (+ys, (_, (_, (_, (_, (_, a)))))))))):
      words(Se.Cells.seen(cs, m, ks), c, k, own, es, xs, ys, v, two, s, ec, a)

def finds(+ix: Rt.Far(), g: N.Prog, +l: Nat, +own: S.Own, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +ec: S.Link.is(v, N.Prog.two(g), G.At.echo(), 0), h: N.Lane.goes.far(ix, g, l, Some{own}, c, es, cs, s, v)) -> Finds(N.Prog.two(g), own, es, v):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, a}}}}}}}}}}}:
      inner(bs, n, y, top, two, ms, l, own, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, v, ec, K.p2.snd(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, s), Sk.Goes(bs, n, y, top, two, ms, l, Some{own}, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, v), strip(Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, s), Sk.Goes(bs, n, y, top, two, ms, l, Some{own}, c, es, cs, s, x, z, u, w, m, ks, j, hs, k, last, v)), ix, l, N.Far.on{ag, j, last}, a)))

# LEMMA
def mine(+ix: Rt.Far(), +g: N.Prog, +e: U32, +l: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +own: S.Own, +c: Ss.Call, +es: Es(), h: N.Task.goes.far(ix, g, e, said, cs, bs, Rt.Work(own, l, c, es))) -> Mine(ix, g, l, own, c, es, cs, bs):
  match h:
    case (_, (+v, (vw, (_, ((_, (+ec, _)), (+s, (of, a))))))):
      +b = {Rt.far(ix, g, l, own, c, es, cs, s, v, a) : N.Lane.goes.far(ix, g, l, Some{own}, c, es, cs, s, v)}
      (v, (s, (vw, (finds(ix, g, l, own, c, es, cs, s, v, ec, b), (of, b)))))
