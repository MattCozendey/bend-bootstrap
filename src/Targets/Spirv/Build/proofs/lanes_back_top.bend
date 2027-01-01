# The first lane is back: the end of the last pass
# =================================================
#
# Top behind Clean (lanes_back_clean.bend). LEMMA ended: the run of the whole last pass, with the watched frame and its phase. So the state Waiting (lanes_waiting.bend) can be read from it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_away.bend as Aw
import ../../Machine/proofs/park_back.bend as Bk
import ../../Machine/proofs/park_home.bend as Ho
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/park_regs.bend as Re
import ../../Machine/proofs/park_round.bend as Ro
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/park_show.bend as Sw
import ../../Machine/proofs/park_top.bend as Tq
import ../../Machine/proofs/park_turn.bend as Tu
import ../../Machine/proofs/park_twin.bend as Tw
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/passes_step.bend as Ps
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_watch.bend as Wa
import ./lanes_note_law.bend as Nl
import ./lanes_stack.bend as Sk
import ./lanes_clean_code.bend as Cc
import ./lanes_atop.bend as At
import ./lanes_back_last.bend as La
import ./lanes_back_clean.bend as Cn
import ./lanes_back_place.bend as Bp
import ./lanes_enter_control.bend as Ec
import ./lanes_top.bend as Tp
import ./lanes_steps.bend as T

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

# The buffers
# -----------

# before Clean, and behind it
def Placed(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  La.Placed(p, two, a, Sk.Slots(b), v)

def Cleaned(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Cn.Cleaned(two, start, lim, old, Placed(p, two, a, b, v))

# the memory of the lane then
def Space(+k0: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +end: Nat, +next: Nt.Wd) -> S.Space:
  Shw.Space.empty(k0, start, lim, Nat.add(960n, b), old, end, next)

# the lane before Clean
def slice(+two: Nat, +vm: Vals(), +g: Mm.Buffers, +rv: Le.Room(vm), +hr: S.Vars.has(vm, G.Rel(), Cn.Rel(two)), +sl: Po.Slice(two, g), +h4: {Me.Read(g, 3, 4) == Some{Gr.U(two)} : MU()}) -> Sw.Slice(two, vm, g):
  (({==}, rv), ((Unit{}, (hr, Unit{})), (sl, h4)))

def returned.ents(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +m: Mm.Buffers, h: Ho.Returned(two, a, r, xs, u, m)) -> Am.Both(16n, m, 1, Pr.Note1(two, a), u, 0, Pr.Ent0(two)):
  ((_, x), _) = h
  x

# the entries behind Clean are those that the lane had when it parked
def entries(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +v: Mm.Buffers, +gd: Ho.Ground(two, a, Nat.add(960n, b), Sk.Slots(b), v), +pl: Aw.Place(two, a, Sk.Slots(b), Pk.Eight(k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc), u, v), +en: Ro.Ends(p, two), +vm: Vals(), +ws: Vals(), +c: Mm.Buffers, +hs: Sw.Slice(two, vm, Placed(p, two, a, b, v)),
  +e: {Me.Code.run(G.Clean(), 0, 0, 0, vm, Placed(p, two, a, b, v)) == Some{Me.St{ws, c}} : Maybe<&2, Me.St>}) -> Am.Both(16n, c, 0, Pr.Ent0(two), u, 0, Pr.Ent0(two)):
  +r = Sk.Slots(b)
  +hm = {Ho.ground.memory(two, a, Nat.add(960n, b), r, v, gd) : Pk.Memory(two, a, r, v)}
  +m = La.Framed(p, two, a, v)
  +mm = {La.framed.memory(p, two, a, r, v, hm) : Pk.Memory(two, a, r, m)}
  +g = Placed(p, two, a, b, v)
  +xs = {Pk.Eight(k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc) : Le.Sets()}
  +rt = {Ho.returned(p, two, a, r, xs, u, v, m, Pk.eight.fill(k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc), La.rooms(two, a, r, v, hm), La.size.of(two, a, r, v, hm), en, pl, Am.near.refl(two, a, m)) : Ho.Returned(two, a, r, xs, u, m)}
  Am.both.trans(16n, c, 0, Pr.Ent0(two), g, 0, Pr.Ent0(two), u, 0, Pr.Ent0(two), Ho.cleaned.ents(16n, 0, two, vm, g, ws, c, e, hs, {==}, {==}),
    Am.both.trans(16n, g, 0, Pr.Ent0(two), m, 1, Pr.Note1(two, a), u, 0, Pr.Ent0(two), Ho.again.ents(16n, two, a, r, m, mm, Ho.away.of(two, a, Nat.add(960n, b), r, Ho.ground.note(two, a, Nat.add(960n, b), r, v, gd)), {==}), returned.ents(two, a, r, xs, u, m, rt)))

# Top
# ---

# the phase of the last entry, 1 + j entries in all
def phase(+two: Nat, +j: Nat, +u: Mm.Buffers, +c: Mm.Buffers, +lj: Gc.Le(1n+j, 8n), en: Am.Both(16n, c, 0, Pr.Ent0(two), u, 0, Pr.Ent0(two)), +h: S.Link.is(u, two, Gr.U(Nat.add(65n, Nat.double(j))), 5)) -> S.Link.is(c, two, Gr.U(Nat.add(65n, Nat.double(j))), 5):
  +i = Nat.add(65n, Nat.double(j))
  +ei = {Li.lineq([two, j], Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{64n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{65n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, {==}) : {Nat.add(Pr.Ent0(two), 1n+Nat.mul(2n, j)) == Po.L(two, Nat.add(65n, Nat.mul(2n, j))) : Nat}}
  +es = {(%Equal.sym(Nat, Nat.double(j), Nat.mul(2n, j), Bp.twice(j)) : {Nat.add(Pr.Ent0(two), 1n+Nat.mul(2n, j)) == Po.L(two, Nat.add(65n, _)) : Nat}; ei) : {Nat.add(Pr.Ent0(two), 1n+Nat.mul(2n, j)) == Po.L(two, i) : Nat}}
  +x = {(%es : {Me.Read(c, 0, Gr.U(_)) == Me.Read(u, 0, Gr.U(_)) : MU()}; Am.both.at(16n, 1n+Nat.mul(2n, j), c, 0, Pr.Ent0(two), u, 0, Pr.Ent0(two), en, Li.lin([j], [Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.k{2n}, Li.Ex.mul{2n, Li.Ex.v{0n}}}, Li.Ex.k{16n}, {==}, (lj, {==})))) : {Me.Read(c, 0, Gr.U(Po.L(two, i))) == Me.Read(u, 0, Gr.U(Po.L(two, i))) : MU()}}
  %Equal.sym(U32, U32.add(Cn.Rel(two), Gr.U(i)), Gr.U(Po.L(two, i)), Cn.link(two, i)) : {Me.Read(c, 0, _) == Some{5} : MU()}
  Equal.trans(MU(), Me.Read(c, 0, Gr.U(Po.L(two, i))), Me.Read(u, 0, Gr.U(Po.L(two, i))), Some{5}, x, (%Cn.link(two, i) : {Me.Read(u, 0, _) == Some{5} : MU()}; h))

def size1(+v: Mm.Buffers, +m: Mm.Buffers, h: Am.Kin(v, m)) -> {W.Size(m, 1) == W.Size(v, 1) : MU()}:
  (_, (x, _)) = h
  x

def pages(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +q: Nat, +hm: Pk.Memory(two, a, Sk.Slots(b), v), +sl: Po.Slice(two, Placed(p, two, a, b, v)), +pg: Wa.Pages(v, q)) -> Wa.Pages(Cleaned(p, two, a, b, start, lim, old, v), q):
  +m = La.Framed(p, two, a, v)
  +g = Placed(p, two, a, b, v)
  Ec.pages(Cn.Stores(two, start, lim, old), g, q, Cn.there(two, start, lim, old, g, sl),
    Equal.trans(MU(), W.Size(g, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Ho.again.size(two, a, Sk.Slots(b), m, La.framed.memory(p, two, a, Sk.Slots(b), v, hm), 1), Equal.trans(MU(), W.Size(m, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, size1(v, m, La.kin(p, two, a, Sk.Slots(b), v, hm)), pg)))

def room0(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, Sk.Slots(b), v)) -> Po.Slice(two, Placed(p, two, a, b, v)):
  +m = La.Framed(p, two, a, v)
  +mm = {La.framed.memory(p, two, a, Sk.Slots(b), v, hm) : Pk.Memory(two, a, Sk.Slots(b), m)}
  Am.room.kin(m, Placed(p, two, a, b, v), 0, Sl.Slice.size(two), Ho.again.size(two, a, Sk.Slots(b), m, mm, 0), Pk.slice.of(two, a, Sk.Slots(b), m, mm))

def table(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +v: Mm.Buffers, +gd: Ho.Ground(two, a, Nat.add(960n, b), Sk.Slots(b), v)) -> {Me.Read(Placed(p, two, a, b, v), 3, 4) == Some{Gr.U(two)} : MU()}:
  +m = La.Framed(p, two, a, v)
  +hm = {Ho.ground.memory(two, a, Nat.add(960n, b), Sk.Slots(b), v, gd) : Pk.Memory(two, a, Sk.Slots(b), v)}
  +gm = {La.ground(p, two, a, Nat.add(960n, b), Sk.Slots(b), v, gd) : Ho.Ground(two, a, Nat.add(960n, b), Sk.Slots(b), m)}
  Equal.trans(MU(), Me.Read(Placed(p, two, a, b, v), 3, 4), Me.Read(m, 3, 4), Some{Gr.U(two)}, Ho.again.table(two, a, Sk.Slots(b), m, La.framed.memory(p, two, a, Sk.Slots(b), v, hm)),
    K.p2.snd(Tq.Tops(two, Nat.add(960n, b), Sk.Slots(b), m), {Me.Read(m, 3, 4) == Some{Gr.U(two)} : MU()}, Ho.ground.tops(two, a, Nat.add(960n, b), Sk.Slots(b), m, gm)))

# the variables behind Clean: ws are those that the last pass found
def Vars(+p: Nat, +two: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +old: Nat, +ws: Vals()) -> Vals():
  Cn.Vars(two, old, La.Vars(p, two, k, rs, fp, al, ac, pc, ws))

# WHAT THE LAST PASS COMES TO. zs: the variables, us: those that Top sets
def Ended(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +j: Nat, +start: Nat, +lim: Nat, +old: Nat, +s: S.Space, +n: Lr.Nums, +v: Mm.Buffers, +ws: Vals(), +w: Mm.Buffers, +xs: Vals()) -> Data:
  +c = Cleaned(p, two, a, b, start, lim, old, v)
  +ds = {At.Cs(xs, b, 1n+j) : St.Stores()}
  Hp.Ex(Le.Sets(), us => Gc.And({Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w) == Some{Me.St{Le.Puts(us, xs), St.After(ds, c)}} : Maybe<&2, Me.St>}, Gc.And(Gc.And(Le.Yes(Le.Sets.ok(us)), Le.Yes(Le.Sets.of(us, J.Top.vars()))),
    Gc.And(Gc.And(Gc.And(S.Vars.has(Le.Puts(us, xs), G.Fc(), Gr.U(1n+j)), S.Vars.has(Le.Puts(us, xs), G.Ripe(), Tp.Min(Gr.U(1n+j), T.D(xs, G.Ripe())))), J.Last(1n+j, 1n+j, Le.Puts(us, xs), St.After(ds, c), two, s)), S.Space.at(n, c, s)))))

def ended.of(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +j: Nat, +start: Nat, +lim: Nat, +old: Nat, +s: S.Space, +n: Lr.Nums, +v: Mm.Buffers, +ws: Vals(), +w: Mm.Buffers, +vm: Vals(), +xs: Vals(), +run: {Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w) == Me.Code.run(Bk.Last(), 0, 0, 0, vm, Placed(p, two, a, b, v)) : Maybe<&2, Me.St>},
  +cl: {Me.Code.run(G.Clean(), 0, 0, 0, vm, Placed(p, two, a, b, v)) == Some{Me.St{xs, Cleaned(p, two, a, b, start, lim, old, v)}} : Maybe<&2, Me.St>}, +sp: S.Space.at(n, Cleaned(p, two, a, b, start, lim, old, v), s), h: At.Run(xs, Cleaned(p, two, a, b, start, lim, old, v), two, s, 1n+j, 1n+j, At.Cs(xs, b, 1n+j))) -> Ended(p, two, a, b, j, start, lim, old, s, n, v, ws, w, xs):
  (+us, (+top, (ok, (of, (fc, (rp, last)))))) = h
  +c = Cleaned(p, two, a, b, start, lim, old, v)
  +g = Placed(p, two, a, b, v)
  +e = {Some{Me.St{Le.Puts(us, xs), St.After(At.Cs(xs, b, 1n+j), c)}} : Maybe<&2, Me.St>}
  (us, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w), Me.Code.run(Bk.Last(), 0, 0, 0, vm, g), e, run, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Bk.Last(), 0, 0, 0, vm, g), Me.Code.run(G.Top(), 0, 0, 0, xs, c), e, Le.seq(G.Clean(), G.Top(), 0, vm, g, xs, c, cl), top)),
    ((ok, of), (((fc, rp), last), sp))))

# the last pass begins with ws and w: t and ew say how it was reached (Am.passes, lanes_park_slice.bend)
def Begins(+p: Nat, +two: Nat, +a: Nat, +us: Le.Sets(), +v: Mm.Buffers, +c1: Nat, +ws: Vals(), +w: Mm.Buffers) -> Data:
  K.P2(Am.At(p, False{}, two, a, us, 0n, v, v, c1, ws, w), K.P2({w == Pp.Moved(Ro.Words(p), False{}, two, a, 0n, v) : Mm.Buffers}, K.P2(Le.Has.all(Ho.Turning(two), ws), Le.Room(ws))))

def Fresh(+k0: Nat, +start: Nat, +lim: Nat, +old: Nat, +end: Nat, +next: Nt.Wd) -> Gc.Regs:
  Shw.Regs.slack(Nat.add(k0, old), start, lim, old, end, next)

def topped(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +j: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +v: Mm.Buffers, +ws: Vals(), +w: Mm.Buffers, +vm: Vals(), +k0: Nat, +start: Nat, +lim: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +n: Lr.Nums, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +lj: Gc.Le(1n+j, 8n),
  +gd: Ho.Ground(two, a, Nat.add(960n, b), Sk.Slots(b), v), +pl: Aw.Place(two, a, Sk.Slots(b), Pk.Eight(1n+j, Gr.U(1n+j), Gr.U(1n+j), rs, fp, al, ac, pc), u, v), +en: Ro.Ends(p, two), +hl: S.Link.is(u, two, Gr.U(Nat.add(65n, Nat.double(j))), 5), +rv: Le.Room(vm), +hr: S.Vars.has(vm, G.Rel(), Cn.Rel(two)), +he: S.Vars.has(vm, G.Ent(), Gr.U(1n+j)), +hf: S.Vars.has(vm, G.Fc(), Gr.U(1n+j)),
  +run: {Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w) == Me.Code.run(Bk.Last(), 0, 0, 0, vm, Placed(p, two, a, b, v)) : Maybe<&2, Me.St>}, h: K.P2({Me.Code.run(G.Clean(), 0, 0, 0, vm, Placed(p, two, a, b, v)) == Some{Me.St{Cn.Vars(two, old, vm), Cleaned(p, two, a, b, start, lim, old, v)}} : Maybe<&2, Me.St>}, S.Space.at(n, Cleaned(p, two, a, b, start, lim, old, v), Space(k0, start, lim, b, old, end, next)))) ->
  Ended(p, two, a, b, j, start, lim, old, Space(k0, start, lim, b, old, end, next), n, v, ws, w, Cn.Vars(two, old, vm)):
  (+cl, +sp) = h
  +hm = {Ho.ground.memory(two, a, Nat.add(960n, b), Sk.Slots(b), v, gd) : Pk.Memory(two, a, Sk.Slots(b), v)}
  +g = Placed(p, two, a, b, v)
  +c = Cleaned(p, two, a, b, start, lim, old, v)
  +xs = Cn.Vars(two, old, vm)
  +zs = {Cc.Frozen.vars(Cd.Low8(old), Cc.Known(Cn.Rel(two))) : Le.Sets()}
  +sl = {room0(p, two, a, b, v, hm) : Po.Slice(two, g)}
  +hs = {slice(two, vm, g, rv, hr, sl, table(p, two, a, b, v, gd)) : Sw.Slice(two, vm, g)}
  +es = {entries(p, two, a, b, 1n+j, rs, fp, al, ac, pc, u, v, gd, pl, en, vm, xs, c, hs, cl) : Am.Both(16n, c, 0, Pr.Ent0(two), u, 0, Pr.Ent0(two))}
  ended.of(p, two, a, b, j, start, lim, old, Space(k0, start, lim, b, old, end, next), n, v, ws, w, vm, xs, run, cl, sp,
    At.top(1n+j, 1n+j, 1n+j, xs, c, n, two, start, lim, b, old, Fresh(k0, start, lim, old, end, next), S.Lay{Nil{}, Nil{}}, q, Le.room.puts(zs, vm, rv), K.le.trans(1n+j, 8n, 24n, lj, {==}), Inl{({==}, K.le.refl(1n+j))}, fq, pages(p, two, a, b, start, lim, old, v, q, hm, sl, pg), le,
      Le.knows(zs, vm, G.Ent(), Gr.U(1n+j), rv, {==}, he), Le.knows(zs, vm, G.Fc(), Gr.U(1n+j), rv, {==}, hf), Le.knows(zs, vm, G.Rel(), Cn.Rel(two), rv, {==}, {==}), sp, Inl{(K.eq.refl(1n+j), (5, phase(two, j, u, c, lj, es, hl)))}))

def ents.of(+j: Nat, +rs: U32, +vm: Vals(), h: Le.Has.all(Tq.Four(Gr.U(1n+j), Gr.U(1n+j), Gr.U(1n+j), rs), vm)) -> S.Vars.has(vm, G.Ent(), Gr.U(1n+j)):
  (x, _) = h
  x

def fcs.of(+j: Nat, +rs: U32, +vm: Vals(), h: Le.Has.all(Tq.Four(Gr.U(1n+j), Gr.U(1n+j), Gr.U(1n+j), rs), vm)) -> S.Vars.has(vm, G.Fc(), Gr.U(1n+j)):
  (_, (x, _)) = h
  x

# LEMMA ended. 1 + j: how many entries the lane has, with the last one; k0: as in Cn.clean
def ended(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +j: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +us: Le.Sets(), +c1: Nat, +ws: Vals(), +w: Mm.Buffers, +k0: Nat, +start: Nat, +lim: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +n: Lr.Nums, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +lj: Gc.Le(1n+j, 8n),
  +h: La.Back(p, two, a, Nat.add(960n, b), Sk.Slots(b), 1n+j, rs, fp, al, ac, pc, u, vs, v), t: Begins(p, two, a, us, v, c1, ws, w), +hl: S.Link.is(u, two, Gr.U(Nat.add(65n, Nat.double(j))), 5), +ek: {Cd.Low8(k0) == Cc.Slack8() : U32}, +ls: Cc.Lows(k0, start, lim, Nat.add(960n, b), old, end), +id: Cc.Idle(n, v, start, lim, Nat.add(960n, b), old, end, next)) ->
  Ended(p, two, a, b, j, start, lim, old, Space(k0, start, lim, b, old, end, next), n, v, ws, w, Vars(p, two, 1n+j, rs, fp, al, ac, pc, old, ws)):
  (_, ((+pl, _), (+gd, (_, +en)))) = h
  (+at, (+ew, (+hu, +rw))) = t
  +hm = {Ho.ground.memory(two, a, Nat.add(960n, b), Sk.Slots(b), v, gd) : Pk.Memory(two, a, Sk.Slots(b), v)}
  +vm = La.Vars(p, two, 1n+j, rs, fp, al, ac, pc, ws)
  +hv = {Ho.home.vars(two, Ro.Words(p), 1n+j, Gr.U(1n+j), Gr.U(1n+j), rs, fp, al, ac, pc, ws, rw, hu) : K.P2(Le.Room(vm), K.P2(Le.Has.all(Tq.Four(Gr.U(1n+j), Gr.U(1n+j), Gr.U(1n+j), rs), vm), Le.Has.all(Ho.Back.vars(two, 1n+j, Gr.U(1n+j), Gr.U(1n+j), rs, fp, al, ac, pc), vm)))}
  +h2 = {K.p2.snd(Le.Room(vm), K.P2(Le.Has.all(Tq.Four(Gr.U(1n+j), Gr.U(1n+j), Gr.U(1n+j), rs), vm), Le.Has.all(Ho.Back.vars(two, 1n+j, Gr.U(1n+j), Gr.U(1n+j), rs, fp, al, ac, pc), vm)), hv) : K.P2(Le.Has.all(Tq.Four(Gr.U(1n+j), Gr.U(1n+j), Gr.U(1n+j), rs), vm), Le.Has.all(Ho.Back.vars(two, 1n+j, Gr.U(1n+j), Gr.U(1n+j), rs, fp, al, ac, pc), vm))}
  +rv = {K.p2.fst(Le.Room(vm), K.P2(Le.Has.all(Tq.Four(Gr.U(1n+j), Gr.U(1n+j), Gr.U(1n+j), rs), vm), Le.Has.all(Ho.Back.vars(two, 1n+j, Gr.U(1n+j), Gr.U(1n+j), rs, fp, al, ac, pc), vm)), hv) : Le.Room(vm)}
  +hr = {Ho.rel.back(two, 1n+j, Gr.U(1n+j), Gr.U(1n+j), rs, fp, al, ac, pc, vm, K.p2.snd(Le.Has.all(Tq.Four(Gr.U(1n+j), Gr.U(1n+j), Gr.U(1n+j), rs), vm), Le.Has.all(Ho.Back.vars(two, 1n+j, Gr.U(1n+j), Gr.U(1n+j), rs, fp, al, ac, pc), vm), h2)) : S.Vars.has(vm, G.Rel(), Cn.Rel(two))}
  +h4 = {K.p2.fst(Le.Has.all(Tq.Four(Gr.U(1n+j), Gr.U(1n+j), Gr.U(1n+j), rs), vm), Le.Has.all(Ho.Back.vars(two, 1n+j, Gr.U(1n+j), Gr.U(1n+j), rs, fp, al, ac, pc), vm), h2) : Le.Has.all(Tq.Four(Gr.U(1n+j), Gr.U(1n+j), Gr.U(1n+j), rs), vm)}
  topped(p, two, a, b, j, rs, fp, al, ac, pc, u, v, ws, w, vm, k0, start, lim, old, end, next, n, q, fq, pg, le, lj, gd, pl, en, hl, rv, hr, ents.of(j, rs, vm, h4), fcs.of(j, rs, vm, h4), La.run(p, two, a, Nat.add(960n, b), Sk.Slots(b), 1n+j, rs, fp, al, ac, pc, u, vs, v, us, c1, ws, w, h, at, ew, hu),
    Cn.clean(n, two, k0, vm, Placed(p, two, a, b, v), start, lim, Nat.add(960n, b), old, end, next, rv, hr, room0(p, two, a, b, v, hm), ek, ls, Cn.idle(p, two, a, Sk.Slots(b), v, hm, n, start, lim, Nat.add(960n, b), old, end, next, id)))
