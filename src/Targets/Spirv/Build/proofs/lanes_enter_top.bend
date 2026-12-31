# Top after a lane has entered
# ============================
#
# The proof of Enter.top of ./lanes_enter.bend: there is one entry, the own work. Top counts it for the collector, says how many words a collection may keep, and reads its frame
# and its phase again. The run is that of ./lanes_atop.bend.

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
import Base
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
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp

# The memory
# ----------
# w1, w2: what the two words are for the cells

def Puts(+b: Nat, +w1: Nt.Wd, +w2: Nt.Wd) -> List<&2, S.Put>:
  [S.Put{b, w1}, S.Put{Td2.Late(b), w2}]

def Mem(+m: H.Mem(), +b: Nat, +w1: Nt.Wd, +w2: Nt.Wd) -> H.Mem():
  Nt.Wds.set(Nt.Wds.set(m, b, w1), Td2.Late(b), w2)

def late.in(+b: Nat) -> Gc.Le(1n+b, 960n+b):
  Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==})

def area(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +w1: Nt.Wd, +w2: Nt.Wd) -> S.Puts.in(Puts(b, w1, w2), Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y})):
  %Equal.sym(Nat, Nat.sub(b, 0n), b, Nl.sub.none(b)) : S.Puts.in(Puts(b, w1, w2), [Gc.Spot{_, S.Watch.words()}])
  (Inl{(K.le.refl(b), late.in(b))}, (Inl{(K.le.right(959n, b), K.le.refl(960n+b))}, Unit{}))

def grows(+m: H.Mem(), +b: Nat, +w1: Nt.Wd, +w2: Nt.Wd, +hb: Gc.Le(64n, b)) -> Ah.Grows(m, Mem(m, b, w1, w2)):
  +two = {K.le.trans(2n, 64n, b, {==}, hb) : Gc.Le(2n, b)}
  Inl{Wa.get.other(Puts(b, w1, w2), m, Nt.Flat.at(), (Wa.ne.above(Nt.Flat.at(), b, two), (Wa.ne.above(Nt.Flat.at(), Td2.Late(b), K.le.trans(2n, b, Td2.Late(b), two, K.le.right(959n, b))), Unit{})))}

def wrote(+m: H.Mem(), +b: Nat, +w1: Nt.Wd, +w2: Nt.Wd) -> S.Wrote(m, Mem(m, b, w1, w2), [Gc.Spot{Nat.sub(Nl.Spot(b, 0n), 1n), 960n}]):
  %Equal.sym(Nat, Nat.sub(Nl.Spot(b, 0n), 1n), b, At.spot.count(b)) : S.Wrote(m, Mem(m, b, w1, w2), [Gc.Spot{_, 960n}])
  (Puts(b, w1, w2), ({==}, (Inl{(K.le.refl(b), late.in(b))}, (Inl{(K.le.right(959n, b), K.le.refl(960n+b))}, Unit{}))))

def misses(+b: Nat, +w1: Nt.Wd, +w2: Nt.Wd) -> Wa.Misses(1n, Puts(b, w1, w2), Nl.Spot(b, 0n)):
  ((K.lt.ne(b, Nl.Spot(b, 0n), K.le.lt(b, Nl.Spot(b, 0n), Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Unit{}, {==}))),
    (Wa.ne.above(Nl.Spot(b, 0n), Td2.Late(b), Li.le([b], [], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Unit{}, {==})), Unit{})), Unit{})

def Counts.of(+m: H.Mem(), +b: Nat, +w1: Nt.Wd, +w2: Nt.Wd) -> Type:
  @+k: Nat -> At.Counts(m, b, k) -> At.Counts(Mem(m, b, w1, w2), b, 1n)

# the words behind the two writes, as numbers or as no value at all
def After(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>, +v: Mm.Buffers, +b: Nat, +w1: Nt.Wd, +w2: Nt.Wd) -> Data:
  Lw.Words(Mem(m, b, w1, w2), n, ms, St.After(At.Cs(vs, b, 1n), v), 1, 0n)

def Way(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>, +v: Mm.Buffers, +b: Nat) -> Type:
  Sigma<Nt.Wd, w1 => Sigma<Nt.Wd, w2 => After(m, n, ms, vs, v, b, w1, w2) & Counts.of(m, b, w1, w2)>>

def is.num(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.num{_}:
      True{}
    case _:
      False{}

def Split(+g: Nt.Wd) -> Data:
  Gc.Alt(Hp.Ex(Nat, x => {g == Nt.Wd.num{x} : Nt.Wd}), {is.num(g) == False{} : Bool})

def split(w: Nt.Wd) -> Split(w):
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      Inr{{==}}
    case Nt.Wd.ctor{_}:
      Inr{{==}}
    case Nt.Wd.odd{_}:
      Inr{{==}}
    case Nt.Wd.lab{_}:
      Inr{{==}}
    case Nt.Wd.rfl{}:
      Inr{{==}}
    case Nt.Wd.opq{}:
      Inr{{==}}
    case Nt.Wd.nil{}:
      Inr{{==}}
    case Nt.Wd.nat{_}:
      Inr{{==}}
    case Nt.Wd.word{_, _}:
      Inr{{==}}
    case Nt.Wd.u32{_}:
      Inr{{==}}
    case Nt.Wd.fun{_}:
      Inr{{==}}
    case Nt.Wd.exp{_}:
      Inr{{==}}
    case Nt.Wd.none{}:
      Inr{{==}}
    case Nt.Wd.hdr{_, _}:
      Inr{{==}}
    case Nt.Wd.fwd{_}:
      Inr{{==}}
    case Nt.Wd.adr{_}:
      Inr{{==}}
    case Nt.Wd.num{+x}:
      Inl{(x, {==})}
    case Nt.Wd.arr{_, _, _, _}:
      Inr{{==}}
    case Nt.Wd.flat{_, _}:
      Inr{{==}}
    case Nt.Wd.slot{_, _}:
      Inr{{==}}
    case Nt.Wd.raw{_}:
      Inr{{==}}

def not.num(+g: Nt.Wd, +x: Nat, -A: Type, h: {is.num(g) == False{} : Bool}, e: {g == Nt.Wd.num{x} : Nt.Wd}) -> A:
  K.ft(A, Equal.trans(Bool, True{}, is.num(g), False{}, Equal.sym(Bool, is.num(g), True{}, Equal.cong(Nt.Wd, Bool, z => is.num(z), g, Nt.Wd.num{x}, e)), h))

def raws(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>, +v: Mm.Buffers, +b: Nat, +q: Nat, +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), x: Lw.Words(m, n, ms, v, 1, 0n)) -> After(m, n, ms, vs, v, b, Nt.Wd.raw{Nil{}}, Nt.Wd.raw{Nil{}}):
  +w = {Nt.Wd.raw{Nil{}} : Nt.Wd}
  +c1 = {Tp.One(Gr.U(1n), Ls.At(b)) : St.Stores()}
  +t1 = {(Td2.slot(v, b, q, fq, pg, Nl.long.low(b, q, le)), Unit{}) : St.There(c1, v)}
  +v1 = St.After(c1, v)
  +p1 = {Td.pages(c1, v, q, t1, pg) : Wa.Pages(v1, q)}
  +c2 = {[St.Store{1, Ls.At(Td2.Late(b)), Tp.Cap(T.D(vs, G.Me()), T.D(vs, G.Mode()))}] : St.Stores()}
  +t2 = {(Td2.slot(v1, Td2.Late(b), q, fq, p1, At.long(b, q, le)), Unit{}) : St.There(c2, v1)}
  Wa.put(Nt.Wds.set(m, b, w), Td2.Late(b), n, ms, c2, v1, q, w, t2, fq, p1, (({==}, Inl{{==}}), Unit{}), At.long(b, q, le), Wa.blank(n, ms, St.After(c2, v1), q, Td2.Late(b), fq, Td.pages(c2, v1, q, t2, p1), At.long(b, q, le)),
    Wa.put(m, b, n, ms, c1, v, q, w, t1, fq, pg, (({==}, Inl{{==}}), Unit{}), Nl.long.low(b, q, le), Wa.blank(n, ms, v1, q, b, fq, p1, Nl.long.low(b, q, le)), x))

def way.raw(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>, +v: Mm.Buffers, +b: Nat, +q: Nat, +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), x: Lw.Words(m, n, ms, v, 1, 0n), no: Counts.of(m, b, Nt.Wd.raw{Nil{}}, Nt.Wd.raw{Nil{}})) -> Way(m, n, ms, vs, v, b):
  (Nt.Wd.raw{Nil{}}, (Nt.Wd.raw{Nil{}}, (raws(m, n, ms, vs, v, b, q, le, fq, pg, x), no)))

def no.first(+m: H.Mem(), +b: Nat, +k: Nat, -A: Type, +a: {is.num(Nt.Mem.get(m, b)) == False{} : Bool}, h: At.Counts(m, b, k)) -> A:
  (e, _) = h
  not.num(Nt.Mem.get(m, b), k, A, a, e)

def no.last(+m: H.Mem(), +b: Nat, +k: Nat, -A: Type, +a: {is.num(Nt.Mem.get(m, Td2.Late(b))) == False{} : Bool}, h: At.Counts(m, b, k)) -> A:
  (_, (+x, (e, _))) = h
  not.num(Nt.Mem.get(m, Td2.Late(b)), x, A, a, e)

def way.num(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>, +v: Mm.Buffers, +b: Nat, +q: Nat, +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +c0: Nat, +x0: Nat, +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, x: Lw.Words(m, n, ms, v, 1, 0n)) -> Way(m, n, ms, vs, v, b):
  +z = At.Keep(vs)
  +hz = {Td2.keep.few(Td2.Alone(T.D(vs, G.Me()), T.D(vs, G.Mode()))) : Gc.Le(z, 24n)}
  +m1 = {Td2.Mem(m, b, 1n, z) : H.Mem()}
  +fd = Td2.found(m, b, 1n, z)
  (Nt.Wd.num{1n}, (Nt.Wd.num{z}, ((%Equal.sym(St.Stores(), At.Cs(vs, b, 1n), Td2.Cs(b, 1n, z), At.cs(vs, b, 1n)) : Lw.Words(m1, n, ms, St.After(_, v), 1, 0n);
      Td2.words(m, b, 1n, z, c0, x0, n, ms, v, q, fq, pg, At.long(b, q, le), {==}, Td2.small(z, hz), e0, f0, x)),
    k => h => (Wa.fst({Nt.Mem.get(m1, b) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(m1, Td2.Late(b)) == Nt.Wd.num{z} : Nt.Wd}, fd), (z, (Wa.snd({Nt.Mem.get(m1, b) == Nt.Wd.num{1n} : Nt.Wd}, {Nt.Mem.get(m1, Td2.Late(b)) == Nt.Wd.num{z} : Nt.Wd}, fd), (hz, {==})))))))

def way.of(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>, +v: Mm.Buffers, +b: Nat, +q: Nat, +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), x: Lw.Words(m, n, ms, v, 1, 0n), a1: Split(Nt.Mem.get(m, b)), a2: Split(Nt.Mem.get(m, Td2.Late(b)))) -> Way(m, n, ms, vs, v, b):
  match a1 a2:
    case Inl{Tuple{+c0, +e0}} Inl{Tuple{+x0, +f0}}:
      way.num(m, n, ms, vs, v, b, q, le, fq, pg, c0, x0, e0, f0, x)
    case Inl{_} Inr{+a}:
      way.raw(m, n, ms, vs, v, b, q, le, fq, pg, x, k => h => no.last(m, b, k, At.Counts(Mem(m, b, Nt.Wd.raw{Nil{}}, Nt.Wd.raw{Nil{}}), b, 1n), a, h))
    case Inr{+a} _:
      way.raw(m, n, ms, vs, v, b, q, le, fq, pg, x, k => h => no.first(m, b, k, At.Counts(Mem(m, b, Nt.Wd.raw{Nil{}}, Nt.Wd.raw{Nil{}}), b, 1n), a, h))

def way(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +vs: List<&2, U32>, +v: Mm.Buffers, +b: Nat, +q: Nat, +le: Nl.Long(b, q), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), x: Lw.Words(m, n, ms, v, 1, 0n)) -> Way(m, n, ms, vs, v, b):
  way.of(m, n, ms, vs, v, b, q, le, fq, pg, x, split(Nt.Mem.get(m, b)), split(Nt.Mem.get(m, Td2.Late(b))))

# The law
# -------

def Goal(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +c: S.Cells, +s: S.Space) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Mm.Buffers, u => Sigma<List<&2, Nt.Wd>, m =>
    J.Runs(G.Top(), vs, v, ws, u) & J.Tracks(Some{S.Own{id, o, fs}}, Nil{}, Nil{}, True{}, True{}, ws, u, n, ms, two, S.Cells.with(c, m), s) & E.Counted(S.Cells.mem(c), m, s) & S.Wrote(S.Cells.mem(c), m, [J.Watch.spot(s)]) &
      J.Sets(vs, ws, J.Top.vars()) & J.Writes(v, u, Nil{}, J.Top.words(s))>>>

def made(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hrp: S.Vars.has(vs, G.Ripe(), 1), +hb: Gc.Le(64n, b),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(vs, G.Ent(), 1), +hj: S.Vars.has(vs, G.Join(), 1),
  +l64: S.Link.is(v, two, 64, S.Bytes(id)), +l65: S.Link.is(v, two, 65, 3), +l102: S.Link.is(v, two, G.At.own(), S.Bytes(id)), wa: S.Watched.at([Con{f, fs}], m, y, shown, Nl.Spot(b, 0n)), +sp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}),
  hw: Way(m, n, ms, vs, v, b), h: At.Run(vs, v, two, S.Space{start, lim, Nat.add(960n, b), old, r, y}, 1n, 1n, At.Cs(vs, b, 1n))) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+w1, (+w2, (+wo, no))) = hw
  (+us, (+run, (+ok, (+so, (+fc, (+rp, +last)))))) = h
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +own = {Some{S.Own{id, S.Offer{f, be}, fs}} : Maybe<&2, S.Own>}
  +ds = {At.Cs(vs, b, 1n) : St.Stores()}
  +u = St.After(ds, v)
  +t = At.slots(v, vs, b, 1n, q, fq, pg, le)
  +e0 = Wa.same0(ds, v, t, {==})
  +kp = Wa.keeps(Tune.layout(), m, shown, notes, ss, lane, s, of, fine, Puts(b, w1, w2), area(start, lim, b, old, r, y, w1, w2))
  (Le.Puts(us, vs), (u, (Mem(m, b, w1, w2), (run,
    ((1n, ((At.stays(us, vs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, ok, so, {==}, hr), (At.stays(us, vs, G.On(), 1, room, ok, so, {==}, ho), (At.stays(us, vs, G.Ent(), 1, room, ok, so, {==}, he), (((Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, {==}))))), (fc, (1n, ((%At.held.is(vs, G.Ripe(), 1, hrp) : S.Vars.has(Le.Puts(us, vs), G.Ripe(), Tp.Min(Gr.U(1n), _)); rp), Inl{{==}})))), At.stays(us, vs, G.Join(), 1, room, ok, so, {==}, hj))))),
      (last, (Wa.own0(own, v, u, e0, two, (l64, (l65, l102))), (Unit{},
      (Wa.stay([Con{f, fs}], m, y, shown, Puts(b, w1, w2), Nl.Spot(b, 0n), kp, grows(m, b, w1, w2, hb), misses(b, w1, w2), wa),
      (Wa.space0(n, v, u, e0, s, sp), wo))))))),
    (k => h1 => At.now(Mem(m, b, w1, w2), start, lim, b, old, r, y, 1n, no(k)(At.counts(m, start, lim, b, old, r, y, k, h1))),
    (wrote(m, b, w1, w2), ((us, ({==}, (ok, so))), At.writes(v, vs, b, 1n, t)))))))))

def read(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +q: Nat, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hrp: S.Vars.has(vs, G.Ripe(), 1), +hb: Gc.Le(64n, b),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), wk: E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  ((+hr, (+he, (+hf, +hj))), ((+l64, (+l65, +l102)), (+wa, (+sp, +wo)))) = wk
  made(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, q, room, ho, hrp, hb, fine, of, fq, pg, le, hr, he, hj, l64, l65, l102, wa, sp, way(m, n, ms, vs, v, b, q, le, fq, pg, wo),
    At.top(1n, 1n, 1n, vs, v, n, two, start, lim, b, old, r, y, q, room, {==}, Inl{({==}, {==})}, fq, pg, le, he, hf, hr, sp, Inl{({==}, (3, l65))}))

def Under(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y})

def opened(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hrp: S.Vars.has(vs, G.Ripe(), 1), +hb: Gc.Le(64n, b),
  st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), wk: E.Works(id, S.Offer{f, be}, fs, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y})) ->
  Goal(n, ms, two, id, S.Offer{f, be}, fs, vs, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}):
  (+fine, (+of, (+q, (+fq, (+pg, +le))))) = st
  read(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, q, room, ho, hrp, hb, fine, of, fq, pg, le, wk)

def moved(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, +f: Fl.Frame, +be: Nc.Beside, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hrp: S.Vars.has(vs, G.Ripe(), 1), +le: Gc.Le(U32.to_nat(1024), base)) ->
  Under(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, base, old, r, y):
  +b = Nat.sub(base, 960n)
  +eb = {K.le.sub(960n, base, K.le.trans(960n, U32.to_nat(1024), base, {==}, le)) : {Nat.add(960n, b) == base : Nat}}
  +hb = {(%Equal.sym(Nat, Nat.add(960n, b), base, eb) : Gc.Le(U32.to_nat(1024), _); le) : Gc.Le(64n, b)}
  %eb : Under(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, _, old, r, y)
  st => wk => opened(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, b, old, r, y, room, ho, hrp, hb, st, wk)

def all(+n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +lane: Nat, +id: Nat, o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, c: S.Cells, s: S.Space, +room: Le.Room(vs), +ho: S.Vars.has(vs, G.On(), 1), +hrp: S.Vars.has(vs, G.Ripe(), 1), st: J.Stands(lane, c, s, v), wk: E.Works(id, o, fs, vs, v, n, ms, two, c, s)) -> Goal(n, ms, two, id, o, fs, vs, v, c, s):
  match o c s st wk:
    case S.Offer{+f, +be} S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +st0 wk0:
      moved(n, ms, two, lane, id, f, be, fs, vs, v, m, shown, notes, ss, start, lim, base, old, r, y, room, ho, hrp, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0))(st0)(wk0)

# LEMMA
def enter.top.law() -> E.Enter.top.law():
  +n => +ms => +two => +lane => +id => +o => +fs => +vs => +v => +c => +s => +long => +st => +ho => +hrp => +wk => all(n, ms, two, lane, id, o, fs, vs, v, c, s, T.room(vs, long), ho, hrp, st, wk)
