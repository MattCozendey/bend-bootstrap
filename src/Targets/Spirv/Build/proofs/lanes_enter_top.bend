# Top after a lane has entered
# ============================
#
# The proof of Enter.top of ./lanes_enter.bend: there is one entry, the own work. Top counts it for the collector, and reads its frame and its phase again.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Code/impl.bend as Cd
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tune
import ./lanes_apart.bend as A
import ./lanes_frame.bend as Fr
import ./lanes_holds.bend as H
import ./lanes_jumps.bend as J
import ./lanes_note_run.bend as Nr
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_words.bend as Lw
import ../../Machine/impl.bend as Ma
import ../../../../Compiler/Native/calls.bend as Nc
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_note_law.bend as Nl
import ./lanes_enter.bend as E
import ./lanes_now.bend as Nw
import ./lanes_atop.bend as At
import ./lanes_topped.bend as Td2

# The task
# --------

def Goal(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Top(), vs, v, ws, u) & J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, ws, u, n, ms, two, S.Cells.with(c, m), s) & Nw.Room.now(m, s, 1n) & S.Wrote(S.Cells.mem(c), m, [J.Watch.spot(s)]) &
      J.Sets(vs, ws, J.Top.vars()) & J.Writes(v, u, Nil{}, J.Top.words(s))>>>

# from the run
def made(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +c0: Nat, +x0: Nat, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hb: Gc.Le(64n, b),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(vs, G.Ent(), 1), +hj: S.Vars.has(vs, G.Join(), 1),
  +how: S.Own.at(Some{S.Own{id, S.Offer{f, be}, fs}}, v, two), +wa: S.Watched.at([Con{f, fs}], m, y, shown, Nl.Spot(b, 0n)), +sp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +wo: Lw.Words(m, n, ms, v, 1, 0n),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, h: At.Run(vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, 1n, 1n, At.Cs(vs, b, 1n))) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+us, (+run, (+ok, (+so, (+fc, +last))))) = h
  +x = At.Keep(vs)
  +ds = {At.Cs(vs, b, 1n) : St.Stores()}
  +u = St.After(ds, v)
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +t = At.slots(v, vs, b, 1n, q, fq, pg, le)
  +e = Wa.same0(ds, v, t, {==})
  +m1 = {At.Mem(vs, m, b, 1n) : H.Mem()}
  +fd = Td2.found(m, b, 1n, x)
  (Le.Puts(us, vs), (u, (m1, (run,
    (((At.stays(us, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, ok, so, {==}, hr), (At.stays(us, vs, G.On(), 1, room, ok, so, {==}, ho), (At.stays(us, vs, G.Ent(), 1, room, ok, so, {==}, he), (fc, At.stays(us, vs, G.Join(), 1, room, ok, so, {==}, hj))))),
      (last, (Wa.own0(Some{S.Own{id, S.Offer{f, be}, fs}}, v, u, e, two, how), (Unit{},
        (Wa.stay([Con{f, fs}], m, y, shown, Td2.Puts(b, 1n, x), Nl.Spot(b, 0n), Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, s, of, fine, Td2.Puts(b, 1n, x), At.in.area(start, lim, b, old, r, y, 1n, x)), At.grows(m, b, 1n, x, hb),
            At.misses(1n, b, 1n, x, Nl.Spot(b, 0n), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Unit{}, {==}),
              Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Unit{}, {==})), wa),
          (Wa.space0(n, v, u, e, s, sp),
            (%Equal.sym(St.Stores(), At.Cs(vs, b, 1n), Td2.Cs(b, 1n, x), At.cs(vs, b, 1n)) : Lw.Words(m1, n, ms, St.After(_, v), 1, 0n);
              Td2.words(m, b, 1n, x, c0, x0, n, ms, v, q, fq, pg, At.long(b, q, le), {==}, Td2.small(x, Td2.keep.few(Td2.Alone(T.D(vs, G.Me()), T.D(vs, G.Mode())))), e0, f0, wo)))))))),
    (At.now(m1, start, lim, b, old, r, y, 1n, (Wa.fst({Nt.Mem.get(m1, b) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(m1, Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, fd), (x, (Wa.snd({Nt.Mem.get(m1, b) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(m1, Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd}, fd), Td2.keep.few(Td2.Alone(T.D(vs, G.Me()), T.D(vs, G.Mode()))))))),
    (At.wrote(m, vs, b, 1n, Nil{}), ((us, ({==}, (ok, so))), At.writes(v, vs, b, 1n, t)))))))))

def opened(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +k: Nat, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hb: Gc.Le(64n, b),
  st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), wk: E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), rn: At.Counts(m, b, k)) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+fine, (+of, (+q, (+fq, (+pg, +le))))) = st
  ((+hr, (+he, (+hf, +hj))), (+how, (+wa, (+sp, +wo)))) = wk
  (+e0, (+x0, (+f0, _))) = rn
  made(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, q, k, x0, room, ho, hb, fine, of, fq, pg, le, hr, he, hj, how, wa, sp, wo, e0, f0,
    At.top(1n, 1n, 1n, vs, v, n, two, start, lim, b, old, r, y, q, room, {==}, Inl{({==}, {==})}, fq, pg, le, he, hf, hr, sp, At.ends(1n, Some{S.Own{id, S.Offer{f, be}, fs}}, Nil{}, v, two, how, Unit{})))

def Under(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +k: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Nw.Room.now(m, S.Space{start, lim, base, old, r, y}, k) -> Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y})

def moved(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +k: Nat, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +le: Gc.Le(U32.to_nat(1024), base)) -> Under(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, base, old, r, y, k):
  +b = Nat.sub(base, 960n)
  +eb = {K.le.sub(960n, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, le)) : {Nat.add(960n, b) == base : Nat}}
  +hb = {(%Equal.sym(Nat, Nat.add(960n, b), base, eb) : Gc.Le(U32.to_nat(1024), _); le) : Gc.Le(64n, b)}
  %eb : Under(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, _, old, r, y, k)
  st => wk => rn => opened(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, k, room, ho, hb, st, wk, At.counts(m, start, lim, b, old, r, y, k, rn))

def all(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, c: S.Cells, s: S.Space, +k: Nat, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), st: J.Stands(lane, c, s, v), wk: E.Works(id, o, fs, vs, v, n, ms, two, c, s), rn: Nw.Room.now(S.Cells.mem(c), s, k)) -> Goal(n, ms, two, id, o, fs, vs, v, c, s):
  match o c s st wk rn:
    case S.Offer{+f, +be} S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +st0 wk0 rn0:
      moved(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, base, old, r, y, k, room, ho, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0))(st0)(wk0)(rn0)

# LEMMA
def enter.top.law() -> E.Enter.top.law():
  +n => +ms => +two => +lane => +id => +o => +fs => +vs => +v => +c => +s => +k => +long => +st => +ho => +wk => +rn => all(n, ms, two, lane, id, o, fs, vs, v, c, s, k, T.room(vs, long), ho, st, wk, rn)
