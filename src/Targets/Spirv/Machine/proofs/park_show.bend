# The first lane parks its place: the end of Park
# ===============================================
#
# Fin of ./park_out.bend: Show, and then the variables of a lane that parks. LEMMA fin: it runs, and then the passes can begin (Goes of ./park_round.bend). LEMMAS mem, frame, wait: it leaves the memory, the frames, and the
# words of the links that say where the place is and which record the lane waits for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ./park_pass.bend as Pp
import ./passes_code.bend as P
import ./park_kept.bend as Pt
import ./park_turn.bend as Tu
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_regs.bend as Re
import ./park_out.bend as Po
import ./park_whole.bend as Pk
import ./park_back.bend as Bk
import ./park_round.bend as Ro
import ./sure.bend as Su

def Vals() -> Data:
  List<&2, U32>

# What Park knows
# ---------------

def E0() -> Su.Env:
  Su.Env{True{}, Nil{}, True{}}

def Stay() -> Vals():
  [Ma.Two(), Ma.Pc()]

def Slice(+two: Nat, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Su.Here(E0(), 0n, two, vs, v)

def Shown(+w: Su.Mode, +n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Su.Runs(G.Show(), n, E0(), 0n, two, w, Stay(), vs, v)

def Bufs(s: Me.St) -> Mm.Buffers:
  match s:
    case Me.St{_, bs}:
      bs

# the same run has one end
def same.end(+m: Maybe<&2, Me.St>, +ws: Vals(), +ds: Mm.Buffers, +us: Vals(), +es: Mm.Buffers, e: {m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, f: {m == Some{Me.St{us, es}} : Maybe<&2, Me.St>}) -> {es == ds : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, s => Bufs(s), Me.St{us, es}, Me.St{ws, ds}, K.some.inj(Me.St, Me.St{us, es}, Me.St{ws, ds}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{us, es}}, m, Some{Me.St{ws, ds}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{us, es}}, f), e)))

def shown.leaves(+w: Su.Mode, +n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(G.Show(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, r: Shown(w, n, two, vs, v)) -> Su.Wrote(w, two, v, ds):
  (+us, (+es, (+f, (_, (_, wr))))) = r
  %same.end(Me.Code.run(G.Show(), n, 0, 0, vs, v), ws, ds, us, es, e, f) : Su.Wrote(w, two, v, _)
  wr

# The variables after Show
# ------------------------

def Sets() -> Sh.Code:
  P.Rest(1n, Po.Fin())

def fin.is() -> {Po.Fin() == Sh.Code.if{Sh.Exp.k{1}, G.Show(), Ma.End(), Sets()} : Sh.Code}:
  {==}

def sets.is() -> {Sets() == Ma.Let(G.Aside(), G.M(G.K(119)), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Join(), G.K(0), Ma.Let(G.Stage(), G.K(10), Ma.Let(G.CH(), G.K(0), Ma.Let(Ma.Next(), G.V(Ma.Pc()), Ma.Let(Ma.Many.var(), G.K(0), Ma.Let(G.Taken(), G.K(1), Ma.Let(G.Again(), G.K(1), Ma.End()))))))))) : Sh.Code}:
  {==}

def Ended(+vs: Vals(), +a: Nat, +pc: U32) -> Vals():
  +v1 = Me.With(U32, Me.With(U32, Me.With(U32, Me.With(U32, vs, G.Aside(), 0, Gr.U(Nat.mul(8n, a))), G.Ent(), 0, 0), G.Join(), 0, 0), G.Stage(), 0, 10)
  Me.With(U32, Me.With(U32, Me.With(U32, Me.With(U32, Me.With(U32, v1, G.CH(), 0, 0), Ma.Next(), 0, pc), Ma.Many.var(), 0, 0), G.Taken(), 0, 1), G.Again(), 0, 1)

def sets.run(+n: U32, +vs: Vals(), +v: Mm.Buffers, +two: Nat, +a: Nat, +pc: U32, +hr: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +hp: Ps.Held(vs, Ma.Pc(), pc), +hm: {Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}) ->
  {Me.Code.run(Sets(), n, 0, 0, vs, v) == Some{Me.St{Ended(vs, a, pc), v}} : Maybe<&2, Me.St>}:
  +x = Gr.U(Nat.mul(8n, a))
  +v1 = Me.With(U32, vs, G.Aside(), 0, x)
  +v2 = Me.With(U32, v1, G.Ent(), 0, 0)
  +v3 = Me.With(U32, v2, G.Join(), 0, 0)
  +v4 = Me.With(U32, v3, G.Stage(), 0, 10)
  +v5 = Me.With(U32, v4, G.CH(), 0, 0)
  +d7 = Ma.Let(Ma.Many.var(), G.K(0), Ma.Let(G.Taken(), G.K(1), Ma.Let(G.Again(), G.K(1), Ma.End())))
  +d6 = Ma.Let(Ma.Next(), G.V(Ma.Pc()), d7)
  +d2 = Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Join(), G.K(0), Ma.Let(G.Stage(), G.K(10), Ma.Let(G.CH(), G.K(0), d6))))
  +end = {Some{Me.St{Ended(vs, a, pc), v}} : Maybe<&2, Me.St>}
  +h5 = {Ps.held.other(v4, G.CH(), Ma.Pc(), pc, 0, {==}, Ps.held.other(v3, G.Stage(), Ma.Pc(), pc, 10, {==}, Ps.held.other(v2, G.Join(), Ma.Pc(), pc, 0, {==}, Ps.held.other(v1, G.Ent(), Ma.Pc(), pc, 0, {==}, Ps.held.other(vs, G.Aside(), Ma.Pc(), pc, x, {==}, hp))))) : Ps.Held(v5, Ma.Pc(), pc)}
  Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sets(), n, 0, 0, vs, v), Me.Code.run(d2, n, 0, 0, v1, v), end,
    Tu.set.of(G.Aside(), G.M(G.K(119)), d2, n, vs, v, x, Pr.word(Ma.Add(G.V(G.Rel()), G.K(119)), n, vs, v, 0, Gr.U(Po.L(two, 119n)), x, Pr.link(vs, v, n, two, 119n, hr), hm)),
    Equal.trans(Maybe<&2, Me.St>, Me.Code.run(d2, n, 0, 0, v1, v), Me.Code.run(d6, n, 0, 0, v5, v), end, {==}, Tu.set.of(Ma.Next(), G.V(Ma.Pc()), d7, n, v5, v, pc, h5)))

# a variable that none of them sets
def Clear(+i: U32) -> Data:
  K.P2(K.P2({U32.is_eq(G.Aside(), i) == False{} : Bool}, K.P2({U32.is_eq(G.Ent(), i) == False{} : Bool}, K.P2({U32.is_eq(G.Join(), i) == False{} : Bool}, {U32.is_eq(G.Stage(), i) == False{} : Bool}))),
    K.P2({U32.is_eq(G.CH(), i) == False{} : Bool}, K.P2({U32.is_eq(Ma.Next(), i) == False{} : Bool}, K.P2({U32.is_eq(Ma.Many.var(), i) == False{} : Bool}, K.P2({U32.is_eq(G.Taken(), i) == False{} : Bool}, {U32.is_eq(G.Again(), i) == False{} : Bool})))))

def ended.held(+vs: Vals(), +a: Nat, +pc: U32, +i: U32, +x: U32, h: Ps.Held(vs, i, x), c: Clear(i)) -> Ps.Held(Ended(vs, a, pc), i, x):
  ((c1, (c2, (c3, c4))), (c5, (c6, (c7, (c8, c9))))) = c
  +v1 = Me.With(U32, vs, G.Aside(), 0, Gr.U(Nat.mul(8n, a)))
  +v2 = Me.With(U32, v1, G.Ent(), 0, 0)
  +v3 = Me.With(U32, v2, G.Join(), 0, 0)
  +v4 = Me.With(U32, v3, G.Stage(), 0, 10)
  +v5 = Me.With(U32, v4, G.CH(), 0, 0)
  +v6 = Me.With(U32, v5, Ma.Next(), 0, pc)
  +v7 = Me.With(U32, v6, Ma.Many.var(), 0, 0)
  +v8 = Me.With(U32, v7, G.Taken(), 0, 1)
  Ps.held.other(v8, G.Again(), i, x, 1, c9, Ps.held.other(v7, G.Taken(), i, x, 1, c8, Ps.held.other(v6, Ma.Many.var(), i, x, 0, c7, Ps.held.other(v5, Ma.Next(), i, x, pc, c6, Ps.held.other(v4, G.CH(), i, x, 0, c5,
    Ps.held.other(v3, G.Stage(), i, x, 10, c4, Ps.held.other(v2, G.Join(), i, x, 0, c3, Ps.held.other(v1, G.Ent(), i, x, 0, c2, Ps.held.other(vs, G.Aside(), i, x, Gr.U(Nat.mul(8n, a)), c1, h)))))))))

# the room of the variables stays
def there.set(+vs: Vals(), +i: U32, +x: U32, h: Le.Room(vs)) -> Le.Room(Me.With(U32, vs, i, 0, x)):
  Le.room.puts([Le.Known{i, x}], vs, h)

def ended.stage(+vs: Vals(), +a: Nat, +pc: U32, +r: Le.Room(vs)) -> Ps.Held(Ended(vs, a, pc), G.Stage(), 10):
  +v1 = Me.With(U32, vs, G.Aside(), 0, Gr.U(Nat.mul(8n, a)))
  +v2 = Me.With(U32, v1, G.Ent(), 0, 0)
  +v3 = Me.With(U32, v2, G.Join(), 0, 0)
  +v4 = Me.With(U32, v3, G.Stage(), 0, 10)
  +v5 = Me.With(U32, v4, G.CH(), 0, 0)
  +v6 = Me.With(U32, v5, Ma.Next(), 0, pc)
  +v7 = Me.With(U32, v6, Ma.Many.var(), 0, 0)
  +v8 = Me.With(U32, v7, G.Taken(), 0, 1)
  +i = G.Stage()
  Ps.held.other(v8, G.Again(), i, 10, 1, {==}, Ps.held.other(v7, G.Taken(), i, 10, 1, {==}, Ps.held.other(v6, Ma.Many.var(), i, 10, 0, {==}, Ps.held.other(v5, Ma.Next(), i, 10, pc, {==}, Ps.held.other(v4, G.CH(), i, 10, 0, {==},
    Le.with.same(v3, i, 0, 10, Le.there(v3, i, there.set(v2, G.Join(), 0, there.set(v1, G.Ent(), 0, there.set(vs, G.Aside(), Gr.U(Nat.mul(8n, a)), r))), {==})))))))

def ended.ch(+vs: Vals(), +a: Nat, +pc: U32, +r: Le.Room(vs)) -> Ps.Held(Ended(vs, a, pc), G.CH(), 0):
  +v1 = Me.With(U32, vs, G.Aside(), 0, Gr.U(Nat.mul(8n, a)))
  +v2 = Me.With(U32, v1, G.Ent(), 0, 0)
  +v3 = Me.With(U32, v2, G.Join(), 0, 0)
  +v4 = Me.With(U32, v3, G.Stage(), 0, 10)
  +v5 = Me.With(U32, v4, G.CH(), 0, 0)
  +v6 = Me.With(U32, v5, Ma.Next(), 0, pc)
  +v7 = Me.With(U32, v6, Ma.Many.var(), 0, 0)
  +v8 = Me.With(U32, v7, G.Taken(), 0, 1)
  +i = G.CH()
  Ps.held.other(v8, G.Again(), i, 0, 1, {==}, Ps.held.other(v7, G.Taken(), i, 0, 1, {==}, Ps.held.other(v6, Ma.Many.var(), i, 0, 0, {==}, Ps.held.other(v5, Ma.Next(), i, 0, pc, {==},
    Le.with.same(v4, i, 0, 0, Le.there(v4, i, there.set(v3, G.Stage(), 10, there.set(v2, G.Join(), 0, there.set(v1, G.Ent(), 0, there.set(vs, G.Aside(), Gr.U(Nat.mul(8n, a)), r)))), {==}))))))

# The end of Park
# ---------------

def Fined(+n: U32, +two: Nat, +a: Nat, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), ws => Sigma<&2, &2, Mm.Buffers, ds => K.P2({Me.Code.run(G.Show(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, Sigma<&2, &2, U32, pc => K.P2({Me.Code.run(Po.Fin(), n, 0, 0, vs, v) == Some{Me.St{Ended(ws, a, pc), ds}} : Maybe<&2, Me.St>}, Ro.Goes(True{}, Ended(ws, a, pc), two, a, 0n, ds))>)>>

def room.move(+v: Mm.Buffers, +ds: Mm.Buffers, +b: U32, +top: Nat, e: {W.Size(ds, b) == W.Size(v, b) : Maybe<&2, U32>}, r: Pw.Room(v, b, top)) -> Pw.Room(ds, b, top):
  (+k, (+f, t)) = r
  (k, (Equal.trans(Maybe<&2, U32>, W.Size(ds, b), W.Size(v, b), Some{k}, e, f), t))

def fin.end(+n: U32, +two: Nat, +a: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, +pc: U32, +e: {Me.Code.run(G.Show(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +hp: Ps.Held(ws, Ma.Pc(), pc), +ht: Ps.Held(ws, Ma.Two(), Gr.U(two)), h: Slice(two, ws, ds), +hm: {Me.Read(ds, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}, r1: Pw.Room(ds, 1, Pp.NoteEnd(two, a))) -> Fined(n, two, a, vs, v):
  ((_, +rv), ((_, (+hr, _)), (r0, _))) = h
  +zs = Ended(ws, a, pc)
  +l = Gr.U(Sl.Slice.links(two))
  (ws, (ds, (e, (pc, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Po.Fin(), n, 0, 0, vs, v), Me.Code.run(Sets(), n, 0, 0, ws, ds), Some{Me.St{zs, ds}}, Le.seq(G.Show(), Sets(), n, vs, v, ws, ds, e), sets.run(n, ws, ds, two, a, pc, hr, hp, hm)),
    ((10, (ended.stage(ws, a, pc, rv), {==})), ((r0, r1), ((ended.held(ws, a, pc, Ma.Two(), Gr.U(two), ht, (({==}, ({==}, ({==}, {==}))), ({==}, ({==}, ({==}, ({==}, {==})))))), ended.held(ws, a, pc, G.Rel(), l, hr, (({==}, ({==}, ({==}, {==}))), ({==}, ({==}, ({==}, ({==}, {==}))))))), (ended.ch(ws, a, pc, rv), hm)))))))))

def fin.of(+n: U32, +two: Nat, +a: Nat, +vs: Vals(), +v: Mm.Buffers, +pc: U32, +hp: Ps.Held(vs, Ma.Pc(), pc), +ht: Ps.Held(vs, Ma.Two(), Gr.U(two)), +h: Slice(two, vs, v), +hm: {Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}, +r1: Pw.Room(v, 1, Pp.NoteEnd(two, a)), r: Shown(Su.Link{119n}, n, two, vs, v)) -> Fined(n, two, a, vs, v):
  (+ws, (+ds, (+e, (+hw, ((+s1, (+s2, _)), +wr))))) = r
  fin.end(n, two, a, vs, v, ws, ds, pc, e, Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, Ma.Pc(), 0), Me.At(U32, vs, Ma.Pc(), 0), Some{pc}, s2, hp), Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, Ma.Two(), 0), Me.At(U32, vs, Ma.Two(), 0), Some{Gr.U(two)}, s1, ht), hw,
    Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(Po.L(two, 119n))), Me.Read(v, 0, Gr.U(Po.L(two, 119n))), Some{Gr.U(Nat.mul(8n, a))}, wr, hm),
    room.move(v, ds, 1, Pp.NoteEnd(two, a), shown.leaves(Su.Sized{1}, n, two, vs, v, ws, ds, e, Su.calm(G.Show(), n, E0(), 0n, two, Su.Sized{1}, Stay(), vs, v, h, Unit{}, {==})), r1))

# LEMMA: Park runs to its end, and then the passes can begin
def fin(+n: U32, +two: Nat, +a: Nat, +vs: Vals(), +v: Mm.Buffers, +pc: U32, +hp: Ps.Held(vs, Ma.Pc(), pc), +ht: Ps.Held(vs, Ma.Two(), Gr.U(two)), +h: Slice(two, vs, v), +hm: {Me.Read(v, 0, Gr.U(Po.L(two, 119n))) == Some{Gr.U(Nat.mul(8n, a))} : Maybe<&2, U32>}, +r1: Pw.Room(v, 1, Pp.NoteEnd(two, a))) -> Fined(n, two, a, vs, v):
  fin.of(n, two, a, vs, v, pc, hp, ht, h, hm, r1, Su.calm(G.Show(), n, E0(), 0n, two, Su.Link{119n}, Stay(), vs, v, h, {==}, {==}))

# LEMMA: Show leaves the memory
def mem(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(G.Show(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +h: Slice(two, vs, v), +i: U32) -> {Me.Read(ds, 1, i) == Me.Read(v, 1, i) : Maybe<&2, U32>}:
  shown.leaves(Su.Mem{i}, n, two, vs, v, ws, ds, e, Su.calm(G.Show(), n, E0(), 0n, two, Su.Mem{i}, Stay(), vs, v, h, Unit{}, {==}))

# LEMMA: and the word y of the slice, of its frames
def frame(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(G.Show(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +h: Slice(two, vs, v), +y: Nat, +l1: Li.Le(128n, y), +l2: Li.Le(1n+y, Sl.Slice.links(two))) -> {Me.Read(ds, 0, Gr.U(y)) == Me.Read(v, 0, Gr.U(y)) : Maybe<&2, U32>}:
  shown.leaves(Su.Frame{y}, n, two, vs, v, ws, ds, e, Su.calm(G.Show(), n, E0(), 0n, two, Su.Frame{y}, Stay(), vs, v, h, (l1, l2), {==}))

# LEMMA: and the record that the lane waits for
def wait(+n: U32, +two: Nat, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +ds: Mm.Buffers, e: {Me.Code.run(G.Show(), n, 0, 0, vs, v) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +h: Slice(two, vs, v)) -> {Me.Read(ds, 0, Gr.U(Po.L(two, 120n))) == Me.Read(v, 0, Gr.U(Po.L(two, 120n))) : Maybe<&2, U32>}:
  shown.leaves(Su.Link{120n}, n, two, vs, v, ws, ds, e, Su.calm(G.Show(), n, E0(), 0n, two, Su.Link{120n}, Stay(), vs, v, h, {==}, {==}))
