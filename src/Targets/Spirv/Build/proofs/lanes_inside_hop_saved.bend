# What the turn to the next known call must leave of the words
# ============================================================
#
# As ./lanes_behind_saved.bend, for a pass that is the turn of the machine alone: no word of Before, so the words that the task reads are those of the slice before the turn (Ls of ./lanes_inside_same.bend). LEMMA saved

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ./lanes_next_notes.bend as No
import ./lanes_next_start.bend as St
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_next_done.bend as Dn
import ./lanes_behind_still.bend as Sl
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../Machine/group.bend as G
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_inside_clause.bend as Cl
import ./lanes_behind_next.bend as Bn
import ./lanes_inside_same.bend as Lks
import ./lanes_behind_saved.bend as Sv0

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# What the turn must leave
# ------------------------

# vs, v: the lane before the turn. qs, w: behind it. The words that the task reads are as they were, but those of the machine
def Behind(+two: Nat, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +ns: Dn.Notes(), +ys: N.Halfs(), +z: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(So.Sized(two, w), Bn.Final(two, v2, w)), Gc.And(Gc.And(S.Vars.cpu(qs, z), S.Placed(z)), Gc.And(Lks.Ls(two, So.Out(two, vs, v), So.Out(two, qs, w)), St.Counts(own, es, ns, ys, So.Out(two, vs, v), two))))

def counts(+two: Nat, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +ns: Dn.Notes(), +ys: N.Halfs(), +u: Mm.Buffers, +o: Mm.Buffers, +ls: Lks.Ls(two, u, o), h: St.Counts(own, es, ns, ys, u, two)) -> St.Counts(own, es, ns, ys, o, two):
  (+a, (b, (c, d))) = h
  (Lks.count(two, u, o, S.Own.count(own), es, ls, a), (Lks.link(20, Gu.U(Nat.add(N.Task.count(own, es, ns), No.Halfs.len(ys))), two, u, o, ls, {==}, b), (Lks.own.at(own, two, u, o, ls, c), Lks.offers(es, Nat.sub(8n, S.Own.count(own)), two, u, o, Gu.U(Nat.add(64n, Nat.double(S.Own.count(own)))), Lks.rest.le(own, List.length(&2, S.Entry, es), Lks.most(u, two, S.Own.count(own), es, a)), Lks.eight(own, two, u, o, ls), d))))

def mode(l: Nat, +two: Nat, +u: Mm.Buffers, +o: Mm.Buffers, +ls: Lks.Ls(two, u, o)) -> Se.Mode.goes(l, u, o, two):
  match l:
    case 0n:
      +m => h => Lks.link(G.At.mode(), m, two, u, o, ls, {==}, h)
    case 1n+_:
      Unit{}

def cap(+l: Nat, +s: S.Space, +s2: S.Space, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +sz: So.Sized(two, v), +sw: So.Sized(two, w), +e: Sl.Same(v, w, 1), +a: {Se.Cap.at(s2) == Se.Cap.at(s) : U32}, md: Se.Mode.goes(l, So.Out(two, vs, v), So.Out(two, qs, w), two), h: Se.Cap.now(l, s, So.Out(two, vs, v), two)) -> Se.Cap.now(l, s2, So.Out(two, qs, w), two):
  +a1 = {Ns.sees.one(two, v, So.Out(two, vs, v), Ns.sees(two, vs, v, sz)) : {Mm.Buffers.at(v, 1) == Mm.Buffers.at(So.Out(two, vs, v), 1) : Mb()}}
  +a2 = {Ns.sees.one(two, w, So.Out(two, qs, w), Ns.sees(two, qs, w, sw)) : {Mm.Buffers.at(w, 1) == Mm.Buffers.at(So.Out(two, qs, w), 1) : Mb()}}
  Sv0.space.cap(l, s, s2, So.Out(two, qs, w), two, a, Se.cap.same(l, s, So.Out(two, vs, v), So.Out(two, qs, w), two,
    Equal.trans(Mb(), Mm.Buffers.at(So.Out(two, vs, v), 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(So.Out(two, qs, w), 1), Equal.sym(Mb(), Mm.Buffers.at(v, 1), Mm.Buffers.at(So.Out(two, vs, v), 1), a1), Equal.trans(Mb(), Mm.Buffers.at(v, 1), Mm.Buffers.at(w, 1), Mm.Buffers.at(So.Out(two, qs, w), 1), Equal.sym(Mb(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), e), a2)),
    md, h))

# LEMMA
def saved(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +es: Dn.Es(), +olds: Dn.Notes(), +ys: N.Halfs(), +s: S.Space, +s2: S.Space, +cs2: S.Cells, +z: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, b: Sv0.Before(g, ep, said, l, own, es, s, vs, v), h: Behind(N.Prog.two(g), own, es, olds, ys, z, v2, vs, v, qs, w),
  vw: S.View.of(ds, l, N.Prog.two(g), So.Out(N.Prog.two(g), qs, w)), +e: Sl.Same(v, w, 1), +lk: Tu.Space.like(s, s2), +rc: S.Records.at(es, cs2)) ->
  Gc.And(Bn.Final(N.Prog.two(g), v2, So.Out(N.Prog.two(g), qs, w)), Bn.Saved(g, ep, said, ds, l, own, es, olds, ys, z, s2, cs2, So.Out(N.Prog.two(g), qs, w))):
  (+sz, (told, +ca)) = b
  ((+sw, fi), (cz, (+ls, ha))) = h
  +two = N.Prog.two(g)
  +u = {So.Out(two, vs, v) : Mm.Buffers}
  +o = {So.Out(two, qs, w) : Mm.Buffers}
  (Sv0.final(two, v2, qs, w, sw, fi), ((rc, (vw, Cl.told(g, ep, said, l, own, es, u, o, ls, told))), (Ns.machine.on(z, two, qs, w, sw, cz), (counts(two, own, es, olds, ys, u, o, ls, ha), cap(l, s, s2, two, vs, v, qs, w, sz, sw, e, Sv0.cap.at(s, s2, lk), mode(l, two, u, o, ls), ca)))))

