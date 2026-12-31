# The first lane walks down its stack: the end of the walk
# ========================================================
#
# Learn.end of ../group.bend. LEMMA ended: with e entries (at most 24) and no offers it runs. Then the turns come (stage 0), the mode says that the forks are known, and Top has looked at the last entry.

import Base
import ../../../../Shared/proofs/u32.bend as Us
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
import ./park_twin.bend as Tw
import ./park_rows.bend as Pr
import ./park_out.bend as Po
import ./park_back.bend as Bk
import ./park_round.bend as Ro
import ./sure.bend as Su
import ./park_show.bend as Sw
import ./park_turn.bend as Tu
import ./park_among.bend as Am
import ./learn_step.bend as Ls
import ./learn_walk.bend as Lw
import ./park_top.bend as Tq
import ./touched.bend as To
import ./learn_pass.bend as Lp

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

def Held.code() -> Sh.Code:
  G.Hold(G.K(G.At.mode()), G.K(G.Mode.none()), G.Top())

def Rest(+x: Sh.Exp) -> Sh.Code:
  Ma.Let(G.Ent(), x, Ma.Let(G.Stage(), G.K(0), Ma.Let(G.Mode(), G.K(G.Mode.none()), Held.code())))

def end.is(+x: Sh.Exp) -> {G.Learn.end(x) == Rest(x) : Sh.Code}:
  {==}

# the word of the mode is written
def Moded(+two: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Po.D(v, Po.L(two, 49n), G.Mode.none())

def Stopped(+e: Nat, +vs: Vals()) -> Vals():
  Me.With(U32, Me.With(U32, Me.With(U32, vs, G.Ent(), 0, Gr.U(e)), G.Stage(), 0, 0), G.Mode(), 0, G.Mode.none())

# the variables us that the end leaves
def Left.alone(+us: Le.Sets()) -> Data:
  K.P2(K.P2(Ls.Apart(us, G.Ent()), K.P2(Ls.Apart(us, G.Stage()), Ls.Apart(us, G.Mode()))), {To.Code.leaves(G.Top(), Tq.Set.names(us)) == True{} : Bool})

# STATEMENT. e: the entries. The offers and their bits (fc, rp, rd) are cut to them
def Ended(+n: U32, +two: Nat, +b: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +us: Le.Sets(), +x: Sh.Exp, +vs: Vals(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vals(), zs => Sigma<&2, &2, U32, k => K.P2({Me.Code.run(G.Learn.end(x), n, 0, 0, vs, v) == Some{Me.St{zs, Tq.Topped(b, e, k, Moded(two, v))}} : Maybe<&2, Me.St>},
    K.P2(Le.Has.all(Tq.Four(Gr.U(e), fc, rp, U32.and(rd, Tq.Mask(Gr.U(e)))), zs), Le.Has.all(Con{Le.Known{G.Stage(), 0}, Con{Le.Known{G.Mode(), G.Mode.none()}, us}}, zs)))>>

def three(+vs: Vals(), +e: Nat, +us: Le.Sets(), +rv: Le.Room(vs), o: K.P2(Ls.Apart(us, G.Ent()), K.P2(Ls.Apart(us, G.Stage()), Ls.Apart(us, G.Mode()))), h: Le.Has.all(us, vs)) -> K.P2(Le.Has.all(us, Stopped(e, vs)), Le.Room(Stopped(e, vs))):
  (o1, (o2, o3)) = o
  +v1 = Me.With(U32, vs, G.Ent(), 0, Gr.U(e))
  +v2 = Me.With(U32, v1, G.Stage(), 0, 0)
  Ls.now.set(v2, G.Mode(), G.Mode.none(), us, o3, Ls.now.set(v1, G.Stage(), 0, us, o2, Ls.now.set(vs, G.Ent(), Gr.U(e), us, o1, (h, rv))))

def run.sets(+n: U32, +x: Sh.Exp, +e: Nat, +vs: Vals(), +v: Mm.Buffers, +hx: {Me.Exp.eval(x, n, vs, v) == Some{Gr.U(e)} : MU()}) -> {Me.Code.run(G.Learn.end(x), n, 0, 0, vs, v) == Me.Code.run(Held.code(), n, 0, 0, Stopped(e, vs), v) : Maybe<&2, Me.St>}:
  Tu.set.of(G.Ent(), x, Ma.Let(G.Stage(), G.K(0), Ma.Let(G.Mode(), G.K(G.Mode.none()), Held.code())), n, vs, v, Gr.U(e), hx)

def rel.of(+two: Nat, +vs: Vals(), +v: Mm.Buffers, h: Sw.Slice(two, vs, v)) -> K.P2(K.P2(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Le.Room(vs)), K.P2(Po.Slice(two, v), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()})):
  ((_, r), ((_, (hr, _)), (r0, t))) = h
  ((hr, r), (r0, t))

def rel.stops(+two: Nat, +e: Nat, +vs: Vals(), +h: Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))) -> Ps.Held(Stopped(e, vs), G.Rel(), Gr.U(Sl.Slice.links(two))):
  +v1 = Me.With(U32, vs, G.Ent(), 0, Gr.U(e))
  +v2 = Me.With(U32, v1, G.Stage(), 0, 0)
  +l = Gr.U(Sl.Slice.links(two))
  Ps.held.other(v2, G.Mode(), G.Rel(), l, G.Mode.none(), {==}, Ps.held.other(v1, G.Stage(), G.Rel(), l, 0, {==}, Ps.held.other(vs, G.Ent(), G.Rel(), l, Gr.U(e), {==}, h)))

def Sets(+e: Nat) -> Le.Sets():
  [Le.Known{G.Mode(), G.Mode.none()}, Le.Known{G.Stage(), 0}, Le.Known{G.Ent(), Gr.U(e)}]

def four.of(+e: Nat, +fc: U32, +rp: U32, +rd: U32, +vs: Vals(), +rv: Le.Room(vs), h: Le.Has.all([Le.Known{G.Fc(), fc}, Le.Known{G.Ripe(), rp}, Le.Known{G.Ready(), rd}], vs)) -> Le.Has.all(Tq.Four(Gr.U(e), fc, rp, rd), Stopped(e, vs)):
  (h1, (h2, (h3, _))) = h
  Le.looks(Tq.Four(Gr.U(e), fc, rp, rd), Sets(e), vs, rv, {==}, ({==}, (h1, (h2, (h3, Unit{})))))

def stage.first(+us: Le.Sets(), +ws: Vals(), h: Le.Has.all([Le.Known{G.Stage(), 0}, Le.Known{G.Mode(), G.Mode.none()}], ws), g: Le.Has.all(us, ws)) -> Le.Has.all(Con{Le.Known{G.Stage(), 0}, Con{Le.Known{G.Mode(), G.Mode.none()}, us}}, ws):
  (a, (b, _)) = h
  (a, (b, g))

def kept.join(+ks: Vals(), +ws: Vals(), +zs: Vals(), h: To.Kept([G.Stage(), G.Mode()], ws, zs), g: To.Kept(ks, ws, zs)) -> To.Kept(Con{G.Stage(), Con{G.Mode(), ks}}, ws, zs):
  (a, (b, _)) = h
  (a, (b, g))

def low.moded(+two: Nat, +v: Mm.Buffers, +hi: W.In(v, 0, Gr.U(Po.L(two, 49n))), +lk: {St.Same(0, Gr.U(Po.L(two, 49n)), 0, 54) == False{} : Bool}) -> {Me.Read(Moded(two, v), 0, 54) == Me.Read(v, 0, 54) : MU()}:
  Pp.stays(v, 0, Gr.U(Po.L(two, 49n)), G.Mode.none(), 0, 54, hi, lk)

def stage.of(+e: Nat, +us: Le.Sets(), +vs: Vals(), +rv: Le.Room(vs), +h: Le.Has.all(us, Stopped(e, vs))) -> Le.Has.all(Con{Le.Known{G.Stage(), 0}, Con{Le.Known{G.Mode(), G.Mode.none()}, us}}, Stopped(e, vs)):
  stage.first(us, Stopped(e, vs), Le.looks([Le.Known{G.Stage(), 0}, Le.Known{G.Mode(), G.Mode.none()}], Sets(e), vs, rv, {==}, ({==}, ({==}, Unit{}))), h)

def moded.size(+two: Nat, +v: Mm.Buffers, +hi: W.In(v, 0, Gr.U(Po.L(two, 49n))), +c: U32) -> {W.Size(Moded(two, v), c) == W.Size(v, c) : MU()}:
  St.do.size(v, 0, Gr.U(Po.L(two, 49n)), G.Mode.none(), c, hi)

def tops.moded(+two: Nat, +b: Nat, +r: Nat, +v: Mm.Buffers, +hi: W.In(v, 0, Gr.U(Po.L(two, 49n))), +lk: {St.Same(0, Gr.U(Po.L(two, 49n)), 0, 54) == False{} : Bool}, h: Tq.Tops(two, b, r, v)) -> Tq.Tops(two, b, r, Moded(two, v)):
  Tq.tops.move(two, b, r, v, Moded(two, v), h, moded.size(two, v, hi, 1), low.moded(two, v, hi, lk))

# some of the code Top leaves the stage and the mode too
def two.more(+n: U32, +us: Le.Sets(), +ws: Vals(), +v: Mm.Buffers, +zs: Vals(), +d: Mm.Buffers, +f: {Me.Code.run(G.Top(), n, 0, 0, ws, v) == Some{Me.St{zs, d}} : Maybe<&2, Me.St>}, +lv: {To.Code.leaves(G.Top(), Tq.Set.names(us)) == True{} : Bool}) -> To.Kept(Con{G.Stage(), Con{G.Mode(), Tq.Set.names(us)}}, ws, zs):
  +a = {To.kept(G.Top(), n, 0, 0, [G.Stage(), G.Mode()], ws, ws, v, Me.St{zs, d}, f, {==}, To.kept.all([G.Stage(), G.Mode()], ws)) : To.Kept([G.Stage(), G.Mode()], ws, zs)}
  kept.join(Tq.Set.names(us), ws, zs, a, To.kept(G.Top(), n, 0, 0, Tq.Set.names(us), ws, ws, v, Me.St{zs, d}, f, lv, To.kept.all(Tq.Set.names(us), ws)))

def slice.moded(+two: Nat, +vs: Vals(), +ws: Vals(), +v: Mm.Buffers, +hi: W.In(v, 0, Gr.U(Po.L(two, 49n))), +hr: Ps.Held(ws, G.Rel(), Gr.U(Sl.Slice.links(two))), +rw: Le.Room(ws), h: Sw.Slice(two, vs, v)) -> Sw.Slice(two, ws, Moded(two, v)):
  ((a, _), ((c, (_, d)), (r0, t))) = h
  ((a, rw), ((c, (hr, d)), (Pw.room.do(v, 0, Gr.U(Po.L(two, 49n)), G.Mode.none(), 0, Sl.Slice.size(two), r0, hi), Equal.trans(MU(), Me.Read(Moded(two, v), 3, 4), Me.Read(v, 3, 4), Some{Gr.U(two)}, Pp.stays(v, 0, Gr.U(Po.L(two, 49n)), G.Mode.none(), 3, 4, hi, {==}), t))))

def ended.of(+n: U32, +two: Nat, +b: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +us: Le.Sets(), +x: Sh.Exp, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +run: {Me.Code.run(G.Learn.end(x), n, 0, 0, vs, v) == Me.Code.run(G.Top(), n, 0, 0, ws, Moded(two, v)) : Maybe<&2, Me.St>}, +hu: Le.Has.all(Con{Le.Known{G.Stage(), 0}, Con{Le.Known{G.Mode(), G.Mode.none()}, us}}, ws), +lv: {To.Code.leaves(G.Top(), Tq.Set.names(us)) == True{} : Bool},
  t: Tq.Topped.of(n, b, e, Tq.Four(Gr.U(e), fc, rp, U32.and(rd, Tq.Mask(Gr.U(e)))), ws, Moded(two, v))) -> Ended(n, two, b, e, fc, rp, rd, us, x, vs, v):
  (+zs, (+k, (+f, h4))) = t
  +d = Tq.Topped(b, e, k, Moded(two, v))
  +ks = {Con{G.Stage(), Con{G.Mode(), Tq.Set.names(us)}} : Vals()}
  (zs, (k, (Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Learn.end(x), n, 0, 0, vs, v), Me.Code.run(G.Top(), n, 0, 0, ws, Moded(two, v)), Some{Me.St{zs, d}}, run, f),
    (h4, Tq.has.same(Con{Le.Known{G.Stage(), 0}, Con{Le.Known{G.Mode(), G.Mode.none()}, us}}, ws, zs, hu, Tq.kept.same(ks, ws, zs, two.more(n, us, ws, Moded(two, v), zs, d, f, lv)))))))

# LEMMA: the end of the walk
def ended(+n: U32, +two: Nat, +b: Nat, +r: Nat, +e: Nat, +fc: U32, +rp: U32, +rd: U32, +us: Le.Sets(), +x: Sh.Exp, +vs: Vals(), +v: Mm.Buffers, +le: Li.Le(e, 24n), +hx: {Me.Exp.eval(x, n, vs, v) == Some{Gr.U(e)} : MU()}, +hs: Sw.Slice(two, vs, v), +h3: Le.Has.all([Le.Known{G.Fc(), fc}, Le.Known{G.Ripe(), rp}, Le.Known{G.Ready(), rd}], vs), +hu: Le.Has.all(us, vs), +t: Tq.Tops(two, b, r, v), +fw: Tq.Few(e, fc, rp), al: Left.alone(us)) ->
  Ended(n, two, b, e, fc, rp, rd, us, x, vs, v):
  (+o, +lv) = al
  +ws = Stopped(e, vs)
  +rl = {rel.of(two, vs, v, hs) : K.P2(K.P2(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Le.Room(vs)), K.P2(Po.Slice(two, v), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()}))}
  +r1 = {K.p2.fst(K.P2(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Le.Room(vs)), K.P2(Po.Slice(two, v), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()}), rl) : K.P2(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Le.Room(vs))}
  +rv = {K.p2.snd(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Le.Room(vs), r1) : Le.Room(vs)}
  +s0 = {K.p2.fst(Po.Slice(two, v), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()}, K.p2.snd(K.P2(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Le.Room(vs)), K.P2(Po.Slice(two, v), {Me.Read(v, 3, 4) == Some{Gr.U(two)} : MU()}), rl)) : Po.Slice(two, v)}
  +y = Po.L(two, 49n)
  +hi = {Po.slice.in(two, v, s0, y, Po.link.lt(two, 49n, {==})) : W.In(v, 0, Gr.U(y))}
  +w3 = {three(vs, e, us, rv, o, hu) : K.P2(Le.Has.all(us, ws), Le.Room(ws))}
  +rw = {K.p2.snd(Le.Has.all(us, ws), Le.Room(ws), w3) : Le.Room(ws)}
  +hr = {rel.stops(two, e, vs, K.p2.fst(Ps.Held(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Le.Room(vs), r1)) : Ps.Held(ws, G.Rel(), Gr.U(Sl.Slice.links(two)))}
  +hf = {four.of(e, fc, rp, rd, vs, rv, h3) : Le.Has.all(Tq.Four(Gr.U(e), fc, rp, rd), ws)}
  ended.of(n, two, b, e, fc, rp, rd, us, x, vs, v, ws, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(G.Learn.end(x), n, 0, 0, vs, v), Me.Code.run(Held.code(), n, 0, 0, ws, v), Me.Code.run(G.Top(), n, 0, 0, ws, Moded(two, v)), run.sets(n, x, e, vs, v, hx),
      Tu.put.of(0, Ma.Add(G.V(G.Rel()), G.K(G.At.mode())), G.K(G.Mode.none()), G.Top(), n, ws, v, Gr.U(y), G.Mode.none(), Pw.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(49), n, ws, v, Gr.U(Sl.Slice.links(two)), 49, Gr.U(y), hr, {==}, Pw.sum(Sl.Slice.links(two), 49n)), {==}, hi)),
    stage.of(e, us, vs, rv, K.p2.fst(Le.Has.all(us, ws), Le.Room(ws), w3)), lv,
    Tq.top(n, two, b, r, e, fc, rp, rd, ws, Moded(two, v), le, (slice.moded(two, vs, ws, v, hi, hr, rw, hs), hf), tops.moded(two, b, r, v, hi, Pt.word.no(True{}, U32.is_eq(Gr.U(y), 54), Pp.other.word(y, 54n, Po.fits(two, Po.slice.fits(two, v, s0), y, Po.link.lt(two, 49n, {==})), {==}, Po.low.off(two, 49n, 54n, {==}))), t), fw))
