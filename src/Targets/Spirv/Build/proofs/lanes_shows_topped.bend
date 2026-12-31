# lanes: what a lane without cells of its own holds after Top
# ===========================================================
#
# After Show a lane has no cell of its own: all are shown. LAW topped: Top writes its two numbers, and then the lane is at the same call, watches the same frames, and the records of its entries are there. b: the word before its list; k: its memory.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_note_law.bend as Nl
import ./lanes_topped.bend as Td2
import ./lanes_atop.bend as At
import ./lanes_shows_holds.bend as Ho
import ./lanes_shows_watched.bend as Wt
import ./lanes_shows_records.bend as Re
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_lists.bend as Ls
import ./lanes_shows_top.bend as Tp

def Space(+st: Nat, +lm: Nat, +b: Nat, +o: Nat, +r: Gc.Regs) -> S.Space:
  S.Space{st, lm, Nat.add(960n, b), o, r, S.Lay{Nil{}, Nil{}}}

# no word of the list is written
def same(j: Nat, +k: H.Mem(), +vs: List<&2, S.Put>, +a: Nat, h: Wa.Misses(j, vs, a)) -> Wt.Same.words(j, k, S.Puts.on(vs, k), a):
  match j h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{x, t}:
      (Wa.get.other(vs, k, a, x), same(p, k, vs, 1n+a, t))

# the watched words are the lane's own
def cover(+y: Rt.Layout, +st: Nat, +lm: Nat, +b: Nat, +o: Nat, +r: Gc.Regs, +lay: S.Lay) -> P.Cover(Wa.Area(S.Space{st, lm, Nat.add(960n, b), o, r, lay}), S.Space.spans(y, S.Space{st, lm, Nat.add(960n, b), o, r, lay})):
  (Sh.in.first(Nat.sub(Nat.add(960n, b), S.Watch.words()), S.Watch.words(), [Gc.Spot{st, Nat.sub(Nat.add(Rt.Layout.spare(y), lm), st)}, Gc.Spot{o, Nat.sub(Gc.Regs.end(r), o)}]), Unit{})

def count.of(+k: H.Mem(), +b: Nat, +n: Nat, h: Counts(k, b, n)) -> {Nt.Mem.get(k, b) == Nt.Wd.num{n} : Nt.Wd}:
  (a, _) = h
  a

# the two numbers of the list, at their places
def Counts(+m: H.Mem(), +b: Nat, +c: Nat) -> Data:
  Gc.And({Nt.Mem.get(m, b) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n)))))

def now(+m: H.Mem(), +st: Nat, +lm: Nat, +b: Nat, +o: Nat, +r: Gc.Regs, +c: Nat, h: Counts(m, b, c)) -> N.Room.now(m, Space(st, lm, b, o, r), c):
  %Equal.sym(Nat, Nat.sub(Nl.Spot(b, 0n), 1n), b, At.spot.count(b)) : Gc.And({Nt.Mem.get(m, _) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Nl.Spot(b, 958n)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n)))))
  %Equal.sym(Nat, Nl.Spot(b, 958n), Td2.Late(b), At.spot.late(b)) : Gc.And({Nt.Mem.get(m, b) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, _) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n)))))
  h

def counts(+m: H.Mem(), +st: Nat, +lm: Nat, +b: Nat, +o: Nat, +r: Gc.Regs, +c: Nat, h: N.Room.now(m, Space(st, lm, b, o, r), c)) -> Counts(m, b, c):
  %At.spot.count(b) : Gc.And({Nt.Mem.get(m, _) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n)))))
  %At.spot.late(b) : Gc.And({Nt.Mem.get(m, Nat.sub(Nl.Spot(b, 0n), 1n)) == Nt.Wd.num{c} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, _) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c, 24n)))))
  h

def After(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, +cpu: S.Cpu, +v: Mm.Buffers, +k2: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +fs: Ls.Frs(), +cn: Nat, +es: Ta.Entries()) -> Data:
  K.P2(K.P2(N.Call.at(n, ms, top, l, c, w, cpu, v, S.Cells{k2, shown, notes, ss}, s), S.Records.at(es, S.Cells{k2, shown, notes, ss})), K.P2(N.Room.now(k2, s, cn), N.Watched.at(fs, k2, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c)))))

def topped.of(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, +cpu: S.Cpu, +v: Mm.Buffers, +k: H.Mem(), +y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +st: Nat, +lm: Nat, +b: Nat, +o: Nat, +r: Gc.Regs, +j: Nat, +q: Nat, +x: Nat, +fs: Ls.Frs(), +cn: Nat, +es: Ta.Entries(),
  +et: {two == Nat.double(top) : Nat}, +ej: {Nat.double(Ln.Halves(two)) == Nat.add(64n, j) : Nat}, +j2: Gc.Le(2n, j), +wide: Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top), +fine: S.Cells.fine(y, S.Cells{k, shown, notes, ss}), +of: A.Of(ss, l, Space(st, lm, b, o, r)), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b),
  +hk: Gc.Le(cn, 24n), +hx: Gc.Le(x, 24n), +ln: {List.length(&2, S.Frames(), fs) == cn : Nat}, +none: H.Flat.none(k), +hw: S.Holds(k, Ho.none(), shown, Rf.Frames.tree(S.Call.frames(c)), w), +call: N.Call.at(n, ms, top, l, c, w, cpu, v, S.Cells{k, shown, notes, ss}, Space(st, lm, b, o, r)), recs: S.Records.at(es, S.Cells{k, shown, notes, ss}),
  +watch: N.Watched.at(fs, k, Ho.none(), shown, S.Space.watch(Space(st, lm, b, o, r), 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))), h: Counts(k, b, cn)) ->
  After(n, ms, top, l, c, w, cpu, St.After(Td2.Cs(b, cn, x), v), Td2.Mem(k, b, cn, x), shown, notes, ss, Space(st, lm, b, o, r), fs, cn, es):
  (+e0, (+x0, (+f0, _))) = h
  +s = Space(st, lm, b, o, r)
  +lay = Ho.none()
  +vs = Td2.Puts(b, cn, x)
  +k2 = Td2.Mem(k, b, cn, x)
  +ga = At.in.area(st, lm, b, o, r, lay, cn, x)
  +kp = Wa.keeps(y, k, shown, notes, ss, l, s, of, fine, vs, ga)
  +g = At.grows(k, b, cn, x, hb)
  +b2 = {K.le.trans(2n, 64n, b, {==}, hb) : Gc.Le(2n, b)}
  +ef = {Wa.get.other(vs, k, Nt.Flat.at(), (Wa.ne.above(Nt.Flat.at(), b, b2), (Wa.ne.above(Nt.Flat.at(), Td2.Late(b), K.le.trans(2n, b, Td2.Late(b), b2, K.le.right(959n, b))), Unit{}))) : {Nt.Mem.get(k2, Nt.Flat.at()) == Nt.Mem.get(k, Nt.Flat.at()) : Nt.Wd}}
  +fd = Td2.found(k, b, cn, x)
  +mi = {At.misses(cn, b, cn, x, Nl.Spot(b, 0n), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Unit{}, {==}),
    Li.le([b, cn], [Li.Two{Li.E.v{1n}, Li.E.k{24n}}], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, (hk, Unit{}), {==})) : Wa.Misses(cn, vs, Nl.Spot(b, 0n))}
  ((Tp.call(n, ms, top, two, l, c, w, cpu, v, k, y, shown, notes, ss, st, lm, b, o, r, lay, j, q, cn, x, cn, x0, et, ej, j2, wide, fine, of, fq, pg, le, hb, hk, hx, none, e0, f0, call),
      Re.old(es, k, k2, shown, shown, Nil{}, notes, ss, ss, kp, g, Re.notes.same(y, k, shown, notes, ss, l, s, of, fine, Wa.Area(s), cover(y, st, lm, b, o, r, lay), vs, ga), recs)),
    (now(k2, st, lm, b, o, r, cn, (L.fst({Nt.Mem.get(k2, b) == Nt.Wd.num{cn} : Nt.Wd}, {Nt.Mem.get(k2, Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, fd), (x, (L.snd({Nt.Mem.get(k2, b) == Nt.Wd.num{cn} : Nt.Wd}, {Nt.Mem.get(k2, Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, fd), (hx, hk))))),
      Wt.watched(fs, S.Call.frames(c), k, k2, lay, shown, Nl.Spot(b, 0n), w, kp, g, none, Ho.flat.none(k, k2, ef, none), hw, (%Equal.sym(Nat, List.length(&2, S.Frames(), fs), cn, ln) : Wt.Same.words(_, k, k2, Nl.Spot(b, 0n)); same(cn, k, vs, Nl.Spot(b, 0n), mi)), watch)))

# LAW. x: how many words a collection may keep; cn: how many frames fs the lane watches
def topped(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, +cpu: S.Cpu, +v: Mm.Buffers, +k: H.Mem(), +y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +st: Nat, +lm: Nat, +b: Nat, +o: Nat, +r: Gc.Regs, +j: Nat, +q: Nat, +x: Nat, +fs: Ls.Frs(), +cn: Nat, +es: Ta.Entries(),
  +et: {two == Nat.double(top) : Nat}, +ej: {Nat.double(Ln.Halves(two)) == Nat.add(64n, j) : Nat}, +j2: Gc.Le(2n, j), +wide: Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top), +fine: S.Cells.fine(y, S.Cells{k, shown, notes, ss}), +of: A.Of(ss, l, Space(st, lm, b, o, r)), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b),
  +hk: Gc.Le(cn, 24n), +hx: Gc.Le(x, 24n), +ln: {List.length(&2, S.Frames(), fs) == cn : Nat}, +none: H.Flat.none(k), +hw: S.Holds(k, Ho.none(), shown, Rf.Frames.tree(S.Call.frames(c)), w), +call: N.Call.at(n, ms, top, l, c, w, cpu, v, S.Cells{k, shown, notes, ss}, Space(st, lm, b, o, r)), recs: S.Records.at(es, S.Cells{k, shown, notes, ss}),
  +watch: N.Watched.at(fs, k, Ho.none(), shown, S.Space.watch(Space(st, lm, b, o, r), 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))), room: N.Room.now(k, Space(st, lm, b, o, r), cn)) ->
  After(n, ms, top, l, c, w, cpu, St.After(Td2.Cs(b, cn, x), v), Td2.Mem(k, b, cn, x), shown, notes, ss, Space(st, lm, b, o, r), fs, cn, es):
  topped.of(n, ms, top, two, l, c, w, cpu, v, k, y, shown, notes, ss, st, lm, b, o, r, j, q, x, fs, cn, es, et, ej, j2, wide, fine, of, fq, pg, le, hb, hk, hx, ln, none, hw, call, recs, watch, counts(k, st, lm, b, o, r, cn, room))
