# What a jump counts, and what it leaves of the buffers
# =====================================================
#
# u, w: the buffers that the lane saves before the jump and behind it (Stays of ./lanes_joins_lane.bend). LEMMAS grown, went: the lane did some steps of its own task, with any more offers and with those that it has. LEMMAS fits, sizes: the buffers are still those of this program

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_slots.bend as Sx
import ./lanes_went_still.bend as Ws
import ./lanes_joins_keeps.bend as Jk
import ./lanes_went.bend as We
import ./lanes_lane.bend as L
import ./lanes_went_next.bend as Wn
import ./lanes_next_call.bend as Nx
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_joins_lane.bend as Jl
import ./lanes_told_rise.bend as Tr
import ./lanes_went_ends.bend as En
import ./lanes_room.bend as Ro
import ../../Machine/proofs/writes.bend as W
import ./lanes_grown.bend as Gw
import ./lanes_grown_next.bend as Gn
import ./lanes_joins_count.bend as Jc
import ./lanes_rest_real.bend as Rr
import ./lanes_behind_rest.bend as Br
import ./lanes_gives_host.bend as Gh
import ./lanes_boots.bend as Bo
import ./lanes_went_steps.bend as Wt
import ./lanes_main.bend as M

def Es() -> Data:
  List<&2, S.Entry>

def Mu() -> Data:
  Maybe<&2, U32>

# With no more offers
# -------------------

def more.nil(+xs: We.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +o: Gn.Once(xs, l, own, e, es, ys)) ->
  {Gw.All.more(Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), l, Nil{}) == Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck) : S.All}:
  Equal.cong(We.Tasks(), S.All, q => S.All{q, ss, ck}, Gw.Tasks.more(Wn.At(xs, Wn.Runs(l, own, e, es), ys), l, Nil{}), Wn.At(xs, Wn.Runs(l, own, e, es), ys),
    (%K.app.nil(S.Entry, es) : {Gw.Tasks.more(Wn.At(xs, Wn.Runs(l, own, e, es), ys), l, Nil{}) == Wn.At(xs, Wn.Runs(l, own, e, _), ys) : We.Tasks()}; Gn.more.at(xs, l, own, e, es, Nil{}, ys, o)))

def fit.at(xs: We.Tasks(), +bl: S.Blocks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +fs: Es(), +ys: We.Tasks(), +o: Gn.Once(xs, l, own, e, fs, ys), h: Gw.Task.fits(bl, Wn.Runs(l, own, e, fs))) -> Gw.Tasks.fit(Wn.At(xs, Wn.Runs(l, own, e, fs), ys), bl, l):
  match xs:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : Bool.pick(Data, _, Gw.Task.fits(bl, Wn.Runs(l, own, e, fs)), Gw.Tasks.fit(ys, bl, l))
      h
    case Con{+t, +rest}:
      +ts = {Wn.At(rest, Wn.Runs(l, own, e, fs), ys) : We.Tasks()}
      %Equal.sym(Bool, Gw.Task.runs(t, l), False{}, Gn.other.task(t, l, ts, Gn.has(rest, l, own, e, fs, ys), o)) : Bool.pick(Data, _, Gw.Task.fits(bl, t), Gw.Tasks.fit(ts, bl, l))
      fit.at(rest, bl, l, own, e, fs, ys, Wn.lanes.rest(t, ts, o), h)

def kept(+two: Nat, +b: S.All, +u: Mm.Buffers) -> Gw.Kept(two, b, u, u):
  ((({==}, ({==}, {==})), (({==}, ({==}, {==})), (({==}, {==}), ({==}, {==})))), Ws.grown.all(We.Lost(b, u)))

# What the lane did
# -----------------

def moved(l: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, +c: S.All, +i: Nat, +v: Mm.Buffers, h: L.Went.now(False{}, t, l, a, r, bs, b, q, u), k: Gw.Grown(t, l, b, q, u, c, i, v)) -> Gw.Grown(t, l, a, r, bs, c, i, v):
  match l h:
    case 0n Inl{h}:
      Gn.behind(True{}, 0n, t, a, r, bs, b, q, u, c, i, v, Inl{{==}}, h, k)
    case 0n Inr{h}:
      Gn.behind(False{}, 0n, t, a, r, bs, b, q, u, c, i, v, Inl{{==}}, h, k)
    case 1n+(+p) Inl{h}:
      Gn.behind(False{}, 1n+p, t, a, r, bs, b, q, u, c, i, v, Inr{{==}}, h, k)
    case 1n+(+p) Inr{h}:
      Gn.behind(False{}, 1n+p, t, a, r, bs, b, q, u, c, i, v, Inr{{==}}, h, k)

# what was so at the last call, where the lane saves u, and the steps from there
def Counted(+g: N.Prog, +l: Nat, +cs: S.Cells, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +n: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g))), Gc.And(Gn.Stepped(N.Prog.blocks(g), own, c, e, n), Gc.And(Jl.Stays(g, l, Nil{}, cs, u, w), Ro.First.has(l, Wn.Stands(N.Prog.two(g), ck, u)))))

# the way back to the checkpoint is open, or there is none
def grown.on(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +l: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +xs: We.Tasks(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +most: Nat, +i: N.Far, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +r: Nat, +bs: Mm.Buffers,
  +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +st: Gn.Stepped(N.Prog.blocks(g), own, c, e, n), +k: Jl.Stays(g, l, Nil{}, cs, u, w), +sd: Wn.Stands(N.Prog.two(g), ck, u), b: L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(xs, Wn.Runs(l, own, c, es), ys, ss, ck), u), We.Left(most, i), u)) ->
  Gw.Grown(N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), We.Left(most, Nx.Far.next(l, i)), w):
  +old = {Wn.All(xs, Wn.Runs(l, own, c, es), ys, ss, ck) : S.All}
  moved(l, N.Turn{g, x, s, r0, e0, wd}, a, r, bs, old, We.Left(most, i), u, Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), We.Left(most, Nx.Far.next(l, i)), w,
    (%Wn.seen(N.Prog.two(g), Wn.At(xs, Wn.Runs(l, own, c, es), ys), ss, ck, u, sd) : L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, _, We.Left(most, i), u); b),
    Gn.next(g, x, s, r0, e0, wd, l, n, own, c, e, es, xs, ys, ss, ck, We.Left(most, i), We.Left(most, Nx.Far.next(l, i)), u, w, st, Jc.left(l, most, i), Jc.same(g, l, cs, u, w, hl, ro, k), Jc.link(l, g, cs, u, w, G.At.short(), hl, ro, {==}, k), sd))

# the first lane went back to the checkpoint c: what the others do counts no more
def helper(+p: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +u: Mm.Buffers, h: L.Went.now(False{}, t, 1n+p, a, r, bs, b, q, u)) -> We.Went(t, 1n+p, a, r, bs, b, q, u):
  match h:
    case Inl{h}:
      h
    case Inr{h}:
      h

def counts(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +k: Jl.Stays(g, l, Nil{}, cs, u, w)) -> Gw.Counts(N.Prog.two(g), u, w):
  Tr.whole(N.Prog.two(g), u, w, Tr.part(N.Prog.two(g), u, w, Jc.same(g, l, cs, u, w, hl, ro, k)), Ws.num(N.Prog.two(g), u, w, G.At.short(), Jc.link(l, g, cs, u, w, G.At.short(), hl, ro, {==}, k)))

def grown.gone(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +p: Nat, +old: S.All, +ts: We.Tasks(), +ss: List<&2, S.Said>, +ck: Ss.Call, +q: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +r: Nat, +bs: Mm.Buffers,
  +k: Gw.Counts(N.Prog.two(g), u, w), +gd: {We.At.is(N.Prog.two(g), u, G.At.ground(), 0) == True{} : Bool}, +eo: {S.All.back(old) == N.Alone(ck, None{}) : S.All}, b: L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, 1n+p, a, r, bs, We.Seen(N.Prog.two(g), old, u), q, u)) ->
  Gw.Grown(N.Turn{g, x, s, r0, e0, wd}, 1n+p, a, r, bs, S.All{ts, ss, Some{ck}}, q, w):
  Gn.gone(g, x, s, r0, e0, wd, 1n+p, a, r, bs, ts, ss, ck, q, w, (%Gn.counts.ground(N.Prog.two(g), u, w, k) : {Nat.is_eq(_, U32.to_nat(0)) == True{} : Bool}; gd),
    Ws.then.quiet(1n+p, N.Turn{g, x, s, r0, e0, wd}, a, r, bs, N.Alone(ck, None{}), q, u, w,
      (%Equal.trans(S.All, We.Seen(N.Prog.two(g), old, u), S.All.back(old), N.Alone(ck, None{}), En.back(N.Prog.two(g), old, u, gd), eo) : We.Went(N.Turn{g, x, s, r0, e0, wd}, 1n+p, a, r, bs, _, q, u); helper(p, N.Turn{g, x, s, r0, e0, wd}, a, r, bs, We.Seen(N.Prog.two(g), old, u), q, u, b)),
      Gn.gone.step(g, x, s, r0, e0, wd, ck, q, u, w, k)))

def grown.more(z: Bool, ck: Maybe<&2, Ss.Call>, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +p: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +xs: We.Tasks(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +most: Nat, +i: N.Far, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +r: Nat, +bs: Mm.Buffers,
  +hl: Gc.Le(2n+p, 64n), +ro: Re.Room(N.Prog.two(g)), +st: Gn.Stepped(N.Prog.blocks(g), own, c, e, n), +k: Jl.Stays(g, 1n+p, Nil{}, cs, u, w), +ez: {We.At.is(N.Prog.two(g), u, G.At.ground(), 0) == z : Bool}, b: L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, 1n+p, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(xs, Wn.Runs(1n+p, own, c, es), ys, ss, ck), u), We.Left(most, i), u)) ->
  Gw.Grown(N.Turn{g, x, s, r0, e0, wd}, 1n+p, a, r, bs, Wn.All(xs, Wn.Runs(1n+p, own, e, es), ys, ss, ck), We.Left(most, i), w):
  match z ck:
    case False{} +ck:
      grown.on(g, x, s, r0, e0, wd, 1n+p, n, own, c, e, es, xs, ys, ss, ck, most, i, cs, u, w, a, r, bs, hl, ro, st, k, Inl{ez}, b)
    case True{} None{}:
      grown.on(g, x, s, r0, e0, wd, 1n+p, n, own, c, e, es, xs, ys, ss, None{}, most, i, cs, u, w, a, r, bs, hl, ro, st, k, Inr{{==}}, b)
    case True{} Some{+f}:
      grown.gone(g, x, s, r0, e0, wd, p, Wn.All(xs, Wn.Runs(1n+p, own, c, es), ys, ss, Some{f}), Wn.At(xs, Wn.Runs(1n+p, own, e, es), ys), ss, f, We.Left(most, i), u, w, a, r, bs, counts(g, 1n+p, cs, u, w, hl, ro, k), ez, {==}, b)

def grown.of(l: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +xs: We.Tasks(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +most: Nat, +i: N.Far, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +r: Nat, +bs: Mm.Buffers,
  +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +st: Gn.Stepped(N.Prog.blocks(g), own, c, e, n), +k: Jl.Stays(g, l, Nil{}, cs, u, w), sd: Ro.First.has(l, Wn.Stands(N.Prog.two(g), ck, u)), b: L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(xs, Wn.Runs(l, own, c, es), ys, ss, ck), u), We.Left(most, i), u)) ->
  Gw.Grown(N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), We.Left(most, Nx.Far.next(l, i)), w):
  match l:
    case 0n:
      grown.on(g, x, s, r0, e0, wd, 0n, n, own, c, e, es, xs, ys, ss, ck, most, i, cs, u, w, a, r, bs, hl, ro, st, k, sd, b)
    case 1n+(+p):
      grown.more(We.At.is(N.Prog.two(g), u, G.At.ground(), 0), ck, g, x, s, r0, e0, wd, p, n, own, c, e, es, xs, ys, ss, most, i, cs, u, w, a, r, bs, hl, ro, st, k, {==}, b)

# LEMMA. a, r, bs: where the lane began, with j turns left
def grown(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +l: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +xs: We.Tasks(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +most: Nat, +i: N.Far, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +r: Nat, +bs: Mm.Buffers,
  h: Counted(g, l, cs, ck, own, c, e, n, u, w), b: L.Went.now(False{}, N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(xs, Wn.Runs(l, own, c, es), ys, ss, ck), u), We.Left(most, i), u)) ->
  Gw.Grown(N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), We.Left(most, Nx.Far.next(l, i)), w):
  match h:
    case Tuple{Tuple{+hl, +ro}, Tuple{+st, Tuple{+k, sd}}}:
      grown.of(l, g, x, s, r0, e0, wd, n, own, c, e, es, xs, ys, ss, ck, most, i, cs, u, w, a, r, bs, hl, ro, st, k, sd, b)

def went.of(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +l: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +w: Mm.Buffers, +e: {Gw.All.more(b, l, Nil{}) == b : S.All}, h: Gw.Grown(N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, b, q, w), +f: Gw.Tasks.fit(N.All.tasks(b), N.Prog.blocks(g), l), +o: S.All.once(b)) ->
  We.Went(N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), b, w), q, w):
  (%e : We.Went(N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), _, w), q, w);
    h(Nil{})(w)((%Equal.sym(S.All, Gw.All.more(b, l, Nil{}), b, e) : Gw.Tasks.fit(N.All.tasks(_), N.Prog.blocks(g), l); f))((%Equal.sym(S.All, Gw.All.more(b, l, Nil{}), b, e) : S.All.once(_); o))(kept(N.Prog.two(g), b, w)))

def once.of(+xs: We.Tasks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, o: S.All.once(Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck))) -> Gn.Once(xs, l, own, e, es, ys):
  Wn.lanes.of(Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), o)

# LEMMA
def went(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e0: U32, +wd: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: Es(), +xs: We.Tasks(), +ys: We.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +q: Nat, +w: Mm.Buffers, +a: S.All, +r: Nat, +bs: Mm.Buffers,
  h: Gw.Grown(N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), q, w), +o: S.All.once(Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck)), +f: Gw.Task.fits(N.Prog.blocks(g), Wn.Runs(l, own, e, es))) ->
  L.Went.now(True{}, N.Turn{g, x, s, r0, e0, wd}, l, a, r, bs, We.Seen(N.Prog.two(g), Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), w), q, w):
  +on = {once.of(xs, l, own, e, es, ys, ss, ck, o) : Gn.Once(xs, l, own, e, es, ys)}
  went.of(g, x, s, r0, e0, wd, l, a, r, bs, Wn.All(xs, Wn.Runs(l, own, e, es), ys, ss, ck), q, w, more.nil(xs, l, own, e, es, ys, ss, ck, on), h, fit.at(xs, N.Prog.blocks(g), l, own, e, es, ys, on, f), o)

# LEMMA
def near(+most: Nat, l: Nat, +i: N.Far, +h: We.Near(most, i)) -> Gc.And(We.Near(most, Nx.Far.next(l, i)), L.Walked(True{}, l, Nx.Far.next(l, i))):
  match l:
    case 0n:
      (Jc.near(0n, most, i, h), {==})
    case 1n+(+p):
      (Jc.near(1n+p, most, i, h), Unit{})

# The buffers
# -----------

def size(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +kn: {Sc.Buffer.is_known(b) == True{} : Bool}, k: Jl.Stays(g, l, Nil{}, cs, u, w)) -> {W.Size(w, b) == W.Size(u, b) : Mu()}:
  (_, z) = k
  Rr.size.keeps(Re.Zones(g, l, cs, Nil{}, Nil{}, Nil{}), u, w, b, z, kn)

# LEMMA
def sizes(+g: N.Prog, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +k: Jl.Stays(g, l, Nil{}, cs, u, w), h: Bo.Sizes(bs, u)) -> Bo.Sizes(bs, w):
  Nx.sizes(bs, u, w, h, (size(g, l, cs, u, w, 0, {==}, k), (size(g, l, cs, u, w, 1, {==}, k), (size(g, l, cs, u, w, 2, {==}, k), size(g, l, cs, u, w, 3, {==}, k)))))

def code(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +k: Jl.Stays(g, l, Nil{}, cs, u, w)) -> Sc.Buffer.same(u, w, 3):
  Jc.whole(g, l, cs, u, w, 3, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))), {==}, k)

# LEMMA
def fits(d: M.Disp, +g: N.Prog, +wd: Nat, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +k: Jl.Stays(g, l, Nil{}, cs, u, w), h: M.Fits(d, N.Prog.two(g), wd, u)) -> M.Fits(d, N.Prog.two(g), wd, w):
  match d h:
    case M.Disp{+n, +sz, +kk} Tuple{+a, Tuple{+b, Tuple{Tuple{+c, +c2}, Tuple{+f, Tuple{+r, Tuple{+t, Tuple{+w1, +w2}}}}}}}:
      +two = N.Prog.two(g)
      (a, (b, ((Equal.trans(Mu(), W.Size(w, 0), W.Size(u, 0), Some{sz}, size(g, l, cs, u, w, 0, {==}, k), c), c2), (f, (Equal.trans(Mu(), Me.Read(w, 3, 4), Me.Read(u, 3, 4), Some{Gr.U(two)}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), x => W.Read.at(x, 4), Mm.Buffers.at(w, 3), Mm.Buffers.at(u, 3), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 3), Mm.Buffers.at(w, 3), code(g, l, cs, u, w, k))), r),
        (Gh.turns(two, kk, u, w, Br.raw(l, g, cs, u, w, 2n, {==}, {==}, ro, k), t), (Gh.whole(u, w, 1, size(g, l, cs, u, w, 1, {==}, k), w1), Gh.whole(u, w, 2, size(g, l, cs, u, w, 2, {==}, k), w2))))))))
