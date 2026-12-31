# The end of the walk, as the task of the lane
# ============================================
#
# Learn.end of ../../Machine/group.bend says how many entries there are, that the lane does its turns again, and that the forks are known; then Top looks at the last entry. LEMMA end: when the list of the lane already points to
# the frames of xs, it tracks its task with them from then on.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_turn.bend as Tu
import ../../Machine/proofs/learn_end.bend as En
import ../../Link/proofs/rel.bend as Lr
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_note_law.bend as Nl
import ./lanes_atop.bend as At
import ./lanes_top.bend as Tp
import ./lanes_topped.bend as Td2
import ./lanes_told.bend as Td
import ./lanes_now.bend as Nw
import ./lanes_enter_control.bend as Ec

def Vals() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# the variables and the words of the lane at the end of the walk, when it has not offered yet
def Ready(+vs: Vals(), +v: Mm.Buffers, +two: Nat) -> Data:
  K.P2(K.P2(S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), S.Vars.has(vs, G.On(), 1)), K.P2(K.P2(S.Vars.has(vs, G.Join(), 0), K.P2(S.Vars.has(vs, G.Fc(), 0), S.Vars.has(vs, G.Ripe(), 0))), K.P2(W.In(v, 0, Gr.U(Po.L(two, 49n))), {N.fits(Nu.n32(), Po.L(two, 49n)) == True{} : Bool})))

def Vars.of() -> Vals():
  List.append(&2, U32, [G.Ent(), G.Stage(), G.Mode()], J.Top.vars())

# STATEMENT
def Ended(+x: Sh.Exp, +xs: List<&2, S.Noted>, +vs: Vals(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> Data:
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  Hp.Ex(Vals(), ws => Hp.Ex(Mm.Buffers, u => Hp.Ex(H.Mem(), k => Gc.And(J.Runs(G.Learn.end(x), vs, v, ws, u), Gc.And(J.Tracks(None{}, Nil{}, xs, False{}, False{}, ws, u, n, ms, two, S.Cells{k, shown, notes, ss}, s),
    Gc.And(Nw.Room.now(k, s, J.Count(None{}, Nil{}, xs)), Gc.And(S.Wrote(m, k, [J.Watch.spot(s)]), Gc.And(J.Sets(vs, ws, Vars.of()), Gc.And(Gc.And(S.Vars.has(ws, G.Stage(), 0), S.Vars.has(ws, G.Mode(), G.Mode.none())), J.Writes(v, u, [Gr.U(Po.L(two, 49n))], J.Top.words(s)))))))))))

# the code comes to Top
def comes(+x: Sh.Exp, +e: Nat, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +hx: {Me.Exp.eval(x, 0, vs, v) == Some{Gr.U(e)} : Maybe<&2, U32>}, +hr: S.Vars.has(En.Stopped(e, vs), G.Rel(), Gr.U(Sl.Slice.links(two))), +hi: W.In(v, 0, Gr.U(Po.L(two, 49n)))) ->
  {Me.Code.run(G.Learn.end(x), 0, 0, 0, vs, v) == Me.Code.run(G.Top(), 0, 0, 0, En.Stopped(e, vs), En.Moded(two, v)) : End()}:
  +ws = En.Stopped(e, vs)
  +y = Po.L(two, 49n)
  Equal.trans(End(), Me.Code.run(G.Learn.end(x), 0, 0, 0, vs, v), Me.Code.run(En.Held.code(), 0, 0, 0, ws, v), Me.Code.run(G.Top(), 0, 0, 0, ws, En.Moded(two, v)), En.run.sets(0, x, e, vs, v, hx),
    Tu.put.of(0, Ma.Add(G.V(G.Rel()), G.K(G.At.mode())), G.K(G.Mode.none()), G.Top(), 0, ws, v, Gr.U(y), G.Mode.none(), Pw.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(49), 0, ws, v, Gr.U(Sl.Slice.links(two)), 49, Gr.U(y), hr, {==}, Pw.sum(Sl.Slice.links(two), 49n)), {==}, hi))

# the write of the mode, as a list of writes
def Mode.write(+two: Nat) -> St.Stores():
  [St.Store{0, Gr.U(Po.L(two, 49n)), G.Mode.none()}]

def mode.out(+two: Nat, +f: {N.fits(Nu.n32(), Po.L(two, 49n)) == True{} : Bool}) -> Ec.Out(Mode.write(two), 0n, 64n):
  (({==}, (Po.L(two, 49n), ({==}, (f, Inl{Li.lin([two], [], Li.Ex.k{64n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.k{49n}}, {==}, {==})})))), Unit{})

def end.of(+x: Sh.Exp, +xs: List<&2, S.Noted>, +vs: Vals(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay,
  +run: {Me.Code.run(G.Learn.end(x), 0, 0, 0, vs, v) == Me.Code.run(G.Top(), 0, 0, 0, Le.Puts(En.Sets(J.Count(None{}, Nil{}, xs)), vs), St.After(Mode.write(two), v)) : End()}, +room: Le.Room(vs), +t: St.There(Mode.write(two), v), +t2: St.There(At.Cs(Le.Puts(En.Sets(J.Count(None{}, Nil{}, xs)), vs), b, J.Count(None{}, Nil{}, xs)), St.After(Mode.write(two), v)),
  h: At.Tops(None{}, Nil{}, xs, Le.Puts(En.Sets(J.Count(None{}, Nil{}, xs)), vs), St.After(Mode.write(two), v), n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y)) -> Ended(x, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  (+us, (+top, (+ok, (+so, (tr, now))))) = h
  +c = J.Count(None{}, Nil{}, xs)
  +zs = {En.Sets(c) : Le.Sets()}
  +ws = {Le.Puts(zs, vs) : Vals()}
  +u = St.After(Mode.write(two), v)
  +r2 = Le.room.puts(zs, vs, room)
  (Le.Puts(us, ws), (St.After(At.Cs(ws, b, c), u), (At.Mem(ws, m, b, c), (Equal.trans(End(), Me.Code.run(G.Learn.end(x), 0, 0, 0, vs, v), Me.Code.run(G.Top(), 0, 0, 0, ws, u), Some{Me.St{Le.Puts(us, ws), St.After(At.Cs(ws, b, c), u)}}, run, top), (tr, (now, (At.wrote(m, ws, b, c, Nil{}),
    (T.sets.then(vs, ws, Le.Puts(us, ws), [G.Ent(), G.Stage(), G.Mode()], J.Top.vars(), (zs, ({==}, ({==}, {==}))), (us, ({==}, (ok, so)))),
      ((At.stays(us, ws, G.Stage(), 0, r2, ok, so, {==}, Le.knows(zs, vs, G.Stage(), 0, room, {==}, {==})), At.stays(us, ws, G.Mode(), G.Mode.none(), r2, ok, so, {==}, Le.knows(zs, vs, G.Mode(), G.Mode.none(), room, {==}, {==}))),
        T.writes.then(v, u, St.After(At.Cs(ws, b, c), u), [Gr.U(Po.L(two, 49n))], Nil{}, Nil{}, J.Top.words(S.Space{start, lim, Nat.add(960n, b), old, r, y}), (Mode.write(two), ({==}, (t, (Inl{({==}, Inl{{==}})}, Unit{})))), At.writes(u, ws, b, c, t2)))))))))))

# LEMMA
def end(+x: Sh.Exp, +xs: List<&2, S.Noted>, +vs: Vals(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +q: Nat, +c0: Nat, +x0: Nat, +room: Le.Room(vs), +hc: Gc.Le(1n+J.Count(None{}, Nil{}, xs), 25n), +hx: {Me.Exp.eval(x, 0, vs, v) == Some{Gr.U(J.Count(None{}, Nil{}, xs))} : Maybe<&2, U32>}, +rd: Ready(vs, v, two),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss}), +of: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +hwa: S.Watched.at(Nl.Watched(None{}, Nil{}, xs), m, y, shown, Nl.Spot(b, 0n)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hwo: Lw.Words(m, n, ms, v, 1, 0n),
  +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{c0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}) -> Ended(x, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y):
  ((+hr, +ho), ((+hj, (+hf, +hi0)), (+hi, +fl))) = rd
  +c = J.Count(None{}, Nil{}, xs)
  +rl = Gr.U(Sl.Slice.links(two))
  +zs = {En.Sets(c) : Le.Sets()}
  +ws = {Le.Puts(zs, vs) : Vals()}
  +cs = {Mode.write(two) : St.Stores()}
  +u = St.After(cs, v)
  +t = {(hi, Unit{}) : St.There(cs, v)}
  +o = {mode.out(two, fl) : Ec.Out(cs, 0n, 64n)}
  +r2 = Le.room.puts(zs, vs, room)
  +hr1 = {Le.knows(zs, vs, G.Rel(), rl, room, {==}, hr) : S.Vars.has(ws, G.Rel(), rl)}
  +hf1 = {Le.knows(zs, vs, G.Fc(), 0, room, {==}, hf) : S.Vars.has(ws, G.Fc(), 0)}
  +hp1 = {Le.knows(zs, vs, G.Ripe(), 0, room, {==}, hi0) : S.Vars.has(ws, G.Ripe(), 0)}
  +he1 = {Le.knows(zs, vs, G.Ent(), Gr.U(c), room, {==}, {==}) : S.Vars.has(ws, G.Ent(), Gr.U(c))}
  +pg1 = {Ec.pages(cs, v, q, t, pg) : Wa.Pages(u, q)}
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  +hsp1 = {Ec.space(n, s, cs, v, o, t, hsp) : S.Space.at(n, u, s)}
  +dr = {K.some.inj(U32, T.D(ws, G.Ripe()), 0, Equal.trans(Maybe<&2, U32>, Some{T.D(ws, G.Ripe())}, Me.At(U32, ws, G.Ripe(), 0), Some{0}, Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Ripe(), 0), Some{T.D(ws, G.Ripe())}, T.held(ws, G.Ripe(), r2, {==})), hp1)) : {T.D(ws, G.Ripe()) == 0 : U32}}
  +mn = {At.ripe.more(c, 0n, 0n, 0n, T.D(ws, G.Ripe()), hc, K.le.of_zero(c), {==}, dr, Inl{{==}}) : Gc.And({Tp.Min(Gr.U(c), T.D(ws, G.Ripe())) == Gr.U(0n) : U32}, J.Ripe.is(0n, c, 0n))}
  +run = {comes(x, c, vs, v, two, hx, hr1, hi) : {Me.Code.run(G.Learn.end(x), 0, 0, 0, vs, v) == Me.Code.run(G.Top(), 0, 0, 0, ws, u) : End()}}
  end.of(x, xs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, run, room, t, At.slots(u, ws, b, c, q, fq, pg1, le),
    At.tops.of(None{}, Nil{}, xs, ws, u, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, lane, q, c0, x0, 0n, 0n, r2, hc, fine, of, fq, pg1, le, hb, hr1, Le.knows(zs, vs, G.On(), 1, room, {==}, ho), he1, Le.knows(zs, vs, G.Join(), 0, room, {==}, hj),
      (Nil{}, (Nil{}, ({==}, ({==}, (Unit{}, {==}))))), Wa.fst({Tp.Min(Gr.U(c), T.D(ws, G.Ripe())) == Gr.U(0n) : U32}, J.Ripe.is(0n, c, 0n), mn), Wa.snd({Tp.Min(Gr.U(c), T.D(ws, G.Ripe())) == Gr.U(0n) : U32}, J.Ripe.is(0n, c, 0n), mn),
      Unit{}, Unit{}, hwa, hsp1, Ec.cells(m, n, ms, cs, v, 0n, 64n, 0n, o, t, hwo), e0, f0, At.top(c, 0n, 0n, ws, u, n, two, start, lim, b, old, r, y, q, r2, hc, Inl{({==}, K.le.of_zero(c))}, fq, pg1, le, he1, hf1, hr1, hsp1, At.ends(c, None{}, Nil{}, 0n, u, two, {==}, K.le.of_zero(c), Unit{}, Unit{}))))
