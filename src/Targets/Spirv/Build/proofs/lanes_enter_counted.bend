# Top after a lane has entered, and the two words that count
# ==========================================================
#
# Enter.top.law of ./lanes_enter.bend gives the counts when the last word was a small number before. A lane that gets its memory only knows that the two words are numbers (./lanes_enter_first.bend): Top writes their low halves, so
# this is enough. The proof is that of ./lanes_enter_top.bend.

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
import ./lanes_atop.bend as At
import ./lanes_top.bend as Tp
import ./lanes_topped.bend as Td2
import ./lanes_told.bend as Td
import ./lanes_now.bend as Nw
import ./lanes_enter_top.bend as Et
import ./lanes_stands.bend as Sd
import ./lanes_clean.bend as Cl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp

# The two words that count
# ------------------------

# they are numbers, whatever they count
def Numbers(+m: H.Mem(), +s: S.Space) -> Data:
  Hp.Ex(Nat, k => Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Nat.sub(S.Space.watch(s, 0n), 1n)) == Nt.Wd.num{k} : Nt.Wd}, {Nt.Mem.get(m, S.Space.watch(s, 958n)) == Nt.Wd.num{x} : Nt.Wd})))

def Nums(+m: H.Mem(), +b: Nat) -> Data:
  Hp.Ex(Nat, k => Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, b) == Nt.Wd.num{k} : Nt.Wd}, {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd})))

def nums(+m: H.Mem(), +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, h: Numbers(m, S.Space{start, lim, Nat.add(960n, b), old, r, y})) -> Nums(m, b):
  %At.spot.count(b) : Hp.Ex(Nat, k => Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, _) == Nt.Wd.num{k} : Nt.Wd}, {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x} : Nt.Wd})))
  %At.spot.late(b) : Hp.Ex(Nat, k => Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Nat.sub(Nl.Spot(b, 0n), 1n)) == Nt.Wd.num{k} : Nt.Wd}, {Nt.Mem.get(m, _) == Nt.Wd.num{x} : Nt.Wd})))
  h

def numbers(+m: H.Mem(), +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, h: Nums(m, b)) -> Numbers(m, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  %Equal.sym(Nat, Nat.sub(Nl.Spot(b, 0n), 1n), b, At.spot.count(b)) : Hp.Ex(Nat, k => Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, _) == Nt.Wd.num{k} : Nt.Wd}, {Nt.Mem.get(m, Nl.Spot(b, 958n)) == Nt.Wd.num{x} : Nt.Wd})))
  %Equal.sym(Nat, Nl.Spot(b, 958n), Td2.Late(b), At.spot.late(b)) : Hp.Ex(Nat, k => Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, b) == Nt.Wd.num{k} : Nt.Wd}, {Nt.Mem.get(m, _) == Nt.Wd.num{x} : Nt.Wd})))
  h

# LEMMA: a lane whose room says how many frames there are has them
def room(+m: H.Mem(), +s: S.Space, +c: Nat, h: Nw.Room.now(m, s, c)) -> Numbers(m, s):
  (e, (+x, (f, _))) = h
  (c, (x, (e, f)))

# Top
# ---

# as Goal of ./lanes_enter_top.bend, but it says how many frames the lane watches, and not only when it was a small number before
def Goal(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Top(), vs, v, ws, u) & J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, ws, u, n, ms, two, S.Cells.with(c, m), s) & Nw.Room.now(m, s, 1n) & S.Wrote(S.Cells.mem(c), m, [J.Watch.spot(s)]) &
      J.Sets(vs, ws, J.Top.vars()) & J.Writes(v, u, Nil{}, J.Top.words(s))>>>

def made(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hrp: S.Vars.has(vs, G.Ripe(), 1), +hb: Gc.Le(64n, b),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(vs, G.Ent(), 1), +hj: S.Vars.has(vs, G.Join(), 1),
  +l64: S.Link.is(v, two, 64, S.Bytes(id)), +l65: S.Link.is(v, two, 65, 3), +l102: S.Link.is(v, two, G.At.own(), S.Bytes(id)), wa: S.Watched.at([Con{f, fs}], m, y, shown, Nl.Spot(b, 0n)), +sp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +wo0: Lw.Words(m, n, ms, v, 1, 0n),
  +nu: Nums(m, b), h: At.Run(vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, 1n, 1n, At.Cs(vs, b, 1n))) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+c0, (+x0, (+e0, +f0))) = nu
  (+us, (+run, (+ok, (+so, (+fc, (+rp, +last)))))) = h
  +z = At.Keep(vs)
  +w1 = {Nt.Wd.num{1n} : Nt.Wd}
  +w2 = {Nt.Wd.num{z} : Nt.Wd}
  +hz = {Td2.keep.few(Td2.Alone(T.D(vs, G.Me()), T.D(vs, G.Mode()))) : Gc.Le(z, 24n)}
  +fd = Td2.found(m, b, 1n, z)
  +wo = {(%Equal.sym(St.Stores(), At.Cs(vs, b, 1n), Td2.Cs(b, 1n, z), At.cs(vs, b, 1n)) : Lw.Words(Td2.Mem(m, b, 1n, z), n, ms, St.After(_, v), 1, 0n); Td2.words(m, b, 1n, z, c0, x0, n, ms, v, q, fq, pg, At.long(b, q, le), {==}, Td2.small(z, hz), e0, f0, wo0)) : Lw.Words(Td2.Mem(m, b, 1n, z), n, ms, St.After(At.Cs(vs, b, 1n), v), 1, 0n)}
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +own = {Some{S.Own{id, S.Offer{f, be}, fs}} : Maybe<&2, S.Own>}
  +ds = {At.Cs(vs, b, 1n) : St.Stores()}
  +u = St.After(ds, v)
  +t = At.slots(v, vs, b, 1n, q, fq, pg, le)
  +e0 = Wa.same0(ds, v, t, {==})
  +kp = Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, s, of, fine, Et.Puts(b, w1, w2), Et.area(start, lim, b, old, r, y, w1, w2))
  (Le.Puts(us, vs), (u, (Et.Mem(m, b, w1, w2), (run,
    ((1n, ((At.stays(us, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, ok, so, {==}, hr), (At.stays(us, vs, G.On(), 1, room, ok, so, {==}, ho), (At.stays(us, vs, G.Ent(), 1, room, ok, so, {==}, he), (((Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, {==}))))), (fc, (1n, ((%At.held.is(vs, G.Ripe(), 1, hrp) : S.Vars.has(Le.Puts(us, vs), G.Ripe(), Tp.Min(Gr.U(1n), _)); rp), Inl{{==}})))), At.stays(us, vs, G.Join(), 1, room, ok, so, {==}, hj))))),
      (last, (Wa.own0(own, v, u, e0, two, (l64, (l65, l102))), (Unit{},
      (Wa.stay([Con{f, fs}], m, y, shown, Et.Puts(b, w1, w2), Nl.Spot(b, 0n), kp, Et.grows(m, b, w1, w2, hb), Et.misses(b, w1, w2), wa),
      (Wa.space0(n, v, u, e0, s, sp), wo))))))),
    (At.now(Td2.Mem(m, b, 1n, z), start, lim, b, old, r, y, 1n, (Wa.fst({Nt.Mem.get(Td2.Mem(m, b, 1n, z), b) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(Td2.Mem(m, b, 1n, z), Td2.Late(b)) == Nt.Wd.num{z} : Nt.Wd}, fd), (z, (Wa.snd({Nt.Mem.get(Td2.Mem(m, b, 1n, z), b) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(Td2.Mem(m, b, 1n, z), Td2.Late(b)) == Nt.Wd.num{z} : Nt.Wd}, fd), (hz, {==}))))),
    (Et.wrote(m, b, w1, w2), ((us, ({==}, (ok, so))), At.writes(v, vs, b, 1n, t)))))))))

def read(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hrp: S.Vars.has(vs, G.Ripe(), 1), +hb: Gc.Le(64n, b),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +nu: Nums(m, b), wk: E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  ((+hr, (+he, (+hf, +hj))), ((+l64, (+l65, +l102)), (+wa, (+sp, +wo)))) = wk
  made(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, q, room, ho, hrp, hb, fine, of, fq, pg, le, hr, he, hj, l64, l65, l102, wa, sp, wo, nu,
    At.top(1n, 1n, 1n, vs, v, n, two, start, lim, b, old, r, y, q, room, {==}, Inl{({==}, {==})}, fq, pg, le, he, hf, hr, sp, Inl{({==}, (3, l65))}))

def Under(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> Numbers(m, S.Space{start, lim, base, old, r, y}) -> E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y})

def opened(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hrp: S.Vars.has(vs, G.Ripe(), 1), +hb: Gc.Le(64n, b),
  st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), nu: Numbers(m, S.Space{start, lim, Nat.add(960n, b), old, r, y}), wk: E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+fine, (+of, (+q, (+fq, (+pg, +le))))) = st
  read(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, q, room, ho, hrp, hb, fine, of, fq, pg, le, nums(m, start, lim, b, old, r, y, nu), wk)

def moved(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hrp: S.Vars.has(vs, G.Ripe(), 1), +le: Gc.Le(U32.to_nat(1024), base)) ->
  Under(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, base, old, r, y):
  +b = Nat.sub(base, 960n)
  +eb = {K.le.sub(960n, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, le)) : {Nat.add(960n, b) == base : Nat}}
  +hb = {(%Equal.sym(Nat, Nat.add(960n, b), base, eb) : Gc.Le(U32.to_nat(1024), _); le) : Gc.Le(64n, b)}
  %eb : Under(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, _, old, r, y)
  st => nu => wk => opened(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, room, ho, hrp, hb, st, nu, wk)

# LEMMA
def all(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, c: S.Cells, s: S.Space, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hrp: S.Vars.has(vs, G.Ripe(), 1), st: J.Stands(lane, c, s, v), nu: Numbers(S.Cells.mem(c), s), wk: E.Works(id, o, fs, vs, v, n, ms, two, c, s)) -> Goal(n, ms, two, id, o, fs, vs, v, c, s):
  match o c s st nu wk:
    case S.Offer{+f, +be} S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +st0 nu0 wk0:
      moved(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, base, old, r, y, room, ho, hrp, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0))(st0)(nu0)(wk0)

# Enter writes neither of the two words
# -------------------------------------

def before(a: Nat, h: Gc.Le(1n, a)) -> Gc.Le(1n+Nat.sub(a, 1n), a):
  match a:
    case 0n:
      K.ff(Gc.Le(1n+Nat.sub(0n, 1n), 0n), h)
    case 1n+(+p):
      %Equal.sym(Nat, Nat.sub(p, 0n), p, Nl.sub.none(p)) : Gc.Le(1n+_, 1n+p)
      K.le.refl(p)

def head.of(ws: H.Mem()) -> Nt.Wd:
  match ws:
    case Nil{}:
      Nt.Wd.raw{Nil{}}
    case Con{w, _}:
      w

def get.kept(+m: H.Mem(), +k: H.Mem(), +ls: H.Spots(), +a: Nat, +o: Hp.Spots.apart(ls, a, 1n), h: S.Wrote(m, k, ls)) -> {Nt.Mem.get(k, a) == Nt.Mem.get(m, a) : Nt.Wd}:
  (+vs, (e, g)) = h
  %Equal.sym(H.Mem(), k, S.Puts.on(vs, m), e) : {Nt.Mem.get(_, a) == Nt.Mem.get(m, a) : Nt.Wd}
  Equal.cong(H.Mem(), Nt.Wd, x => head.of(x), Hp.Mem.words(1n, S.Puts.on(vs, m), a), Hp.Mem.words(1n, m, a), A.puts.same(vs, m, ls, a, 1n, o, g))

def kept.of(+m: H.Mem(), +k: H.Mem(), +w: Nat, +p: Gc.Le(1n, w), +h: S.Wrote(m, k, [Gc.Spot{Nat.add(w, 0n), 1n}]), nu: Hp.Ex(Nat, i => Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Nat.sub(Nat.add(w, 0n), 1n)) == Nt.Wd.num{i} : Nt.Wd}, {Nt.Mem.get(m, Nat.add(w, 958n)) == Nt.Wd.num{x} : Nt.Wd})))) ->
  Hp.Ex(Nat, i => Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(k, Nat.sub(Nat.add(w, 0n), 1n)) == Nt.Wd.num{i} : Nt.Wd}, {Nt.Mem.get(k, Nat.add(w, 958n)) == Nt.Wd.num{x} : Nt.Wd}))):
  (+i, (+x, (e, f))) = nu
  +ls = {[Gc.Spot{Nat.add(w, 0n), 1n}] : H.Spots()}
  +a = Nat.sub(Nat.add(w, 0n), 1n)
  +c = Nat.add(w, 958n)
  +p0 = {(%Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : Gc.Le(1n, _); p) : Gc.Le(1n, Nat.add(w, 0n))}
  (i, (x, (Equal.trans(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(m, a), Nt.Wd.num{i}, get.kept(m, k, ls, a, (Inl{before(Nat.add(w, 0n), p0)}, Unit{}), h), e),
    Equal.trans(Nt.Wd, Nt.Mem.get(k, c), Nt.Mem.get(m, c), Nt.Wd.num{x}, get.kept(m, k, ls, c, (Inr{Li.le([w], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}, Unit{}, {==})}, Unit{}), h), f))))

# LEMMA
def kept(+m: H.Mem(), +k: H.Mem(), s: S.Space, lo: Gc.Le(960n, Sd.Base(s)), h: S.Wrote(m, k, [Gc.Spot{S.Space.watch(s, 0n), 1n}]), nu: Numbers(m, s)) -> Numbers(k, s):
  match s lo h nu:
    case S.Space{_, _, +base, _, _, _} +le +w nu0:
      kept.of(m, k, Nat.sub(base, 959n), Cl.le.cancel(959n, 1n, base, le), w, nu0)
