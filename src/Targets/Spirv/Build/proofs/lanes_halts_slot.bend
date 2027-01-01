# The frames of the lane behind a stop
# ====================================
#
# Halt writes control and links, the save too, and Top the memory: so between them, where the frames are, the lane that stops leaves the words that the pass without a stop leaves, but for the frame of the collection.
#
#   LEMMA halt, save    a word of the frames is as it was
#   LEMMA same          so at the end

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_boots_act.bend as Ba
import ./lanes_boots_words.bend as Bw
import ./lanes_halt_run.bend as Hr
import ./lanes_halts_end.bend as He
import ./lanes_halts_heap.bend as Hp
import ./lanes_halts_same.bend as Sa
import ./lanes_halts_twin.bend as Tw
import ./lanes_links.bend as Ln
import ./lanes_save_sees.bend as Sv
import ./lanes_saves_on.bend as So
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_late.bend as La
import ./lanes_shows_quiet.bend as Sq
import ./lanes_shows_tail.bend as Ta
import ./lanes_steps.bend as T

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# Halt
# ----

# the cells are words of control below 64, or links
def Edge(ps: V.Cells()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{0n, +q, _}, rest}:
      Bool.and(U32.is_lt(q, 64), Edge(rest))
    case Con{V.Cell{1n+_, _, _}, rest}:
      Edge(rest)

def not.low(+j: Nat, +q: U32, +lo: Gc.Le(64n, j), +h: {U32.is_lt(q, 64) == True{} : Bool}) -> {Nat.is_eq(j, U32.to_nat(q)) == False{} : Bool}:
  %No.neq.sym(U32.to_nat(q), j) : {_ == False{} : Bool}
  K.lt.ne(U32.to_nat(q), j, K.le.lt(U32.to_nat(q), j, K.le.trans(1n+U32.to_nat(q), 64n, j, K.lt.le(U32.to_nat(q), 64n, No.lt.nat(q, 64, h)), lo)))

def nots(ps: V.Cells(), +two: Nat, +j: Nat, +lo: Gc.Le(64n, j), +hi: Gc.Le(1n+j, Ed.Lk(two)), +h: {Edge(ps) == True{} : Bool}) -> Bw.Nots(ps, two, j):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{0n, +q, _}, +rest}:
      (not.low(j, q, lo, K.and.l(U32.is_lt(q, 64), Edge(rest), h)), nots(rest, two, j, lo, hi, K.and.r(U32.is_lt(q, 64), Edge(rest), h)))
    case Con{V.Cell{1n+_, +q, _}, +rest}:
      (K.lt.ne(j, Nat.add(Ed.Lk(two), U32.to_nat(q)), K.le.lt(j, Nat.add(Ed.Lk(two), U32.to_nat(q)), K.le.trans(1n+j, Ed.Lk(two), Nat.add(Ed.Lk(two), U32.to_nat(q)), hi, K.le.add(Ed.Lk(two), U32.to_nat(q))))), nots(rest, two, j, lo, hi, h))

def size.hi(+two: Nat, +j: Nat, +hi: Gc.Le(1n+j, Ed.Lk(two))) -> Gc.Le(1n+j, Sl.Slice.size(two)):
  K.le.trans(1n+j, Ed.Lk(two), Sl.Slice.size(two), hi, Ba.link.all(two))

def fits(+two: Nat, +j: Nat, +sm: Sw.Small(two), +hi: Gc.Le(1n+j, Ed.Lk(two))) -> Bw.Fits(j):
  Nu.fits.le(Nm.n32(), j, Sl.Slice.size(two), K.le.trans(j, 1n+j, Sl.Slice.size(two), K.le.succ(j, j, K.le.refl(j)), size.hi(two, j, hi)), K.p2.fst(Bw.Fits(Sl.Slice.size(two)), {Nu.fits(Nm.n30(), Sl.Slice.size(two)) == True{} : Bool}, sm))

def miss(q: Hr.Vals, +two: Nat, +j: Nat, +sm: Sw.Small(two), +lo: Gc.Le(64n, j), +hi: Gc.Le(1n+j, Ed.Lk(two))) -> R.Miss(Hr.Before(q), Ln.Areas(Ln.Halves(two)), 0, 0, Gr.U(j)):
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      +q0 = {Hr.Vals{la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st} : Hr.Vals}
      Bw.misses(Hr.Before(q0), two, j, K.p2.fst(Bw.Fits(Sl.Slice.size(two)), {Nu.fits(Nm.n30(), Sl.Slice.size(two)) == True{} : Bool}, sm), fits(two, j, sm, hi), {==}, nots(Hr.Before(q0), two, j, lo, hi, {==}))

# LEMMA
def halt(+q: Hr.Vals, +vs: Vs(), +two: Nat, +m: U32, +pc: U32, +wi: U32, +v: Bs(), +c: Bs(), +j: Nat, +sm: Sw.Small(two), +lo: Gc.Le(64n, j), +hi: Gc.Le(1n+j, Ed.Lk(two)), h: Tw.One(q, vs, two, Gr.U(0n), m, pc, wi, v, c)) -> {Me.Read(c, 0, Gr.U(j)) == Me.Read(v, 0, Gr.U(j)) : Mu()}:
  (r, (d, _)) = h
  K.p2.fst({Me.Read(c, 0, Gr.U(j)) == Me.Read(v, 0, Gr.U(j)) : Mu()}, {W.Size(c, 0) == W.Size(v, 0) : Mu()}, Hr.kept(q, vs, v, two, Gr.U(0n), 0, m, pc, wi, c, 0, Gr.U(j), r, d, miss(q, two, j, sm, lo, hi)))

# The writes
# ----------

# LEMMA
def save(+two: Nat, +vs: Vs(), +v: Bs(), +j: Nat, +sz: So.Sized(two, v), +sm: Sw.Small(two), +lo: Gc.Le(64n, j), +hi: Gc.Le(1n+j, Ed.Lk(two))) -> {Me.Read(So.Out(two, vs, v), 0, Gr.U(j)) == Me.Read(v, 0, Gr.U(j)) : Mu()}:
  Equal.trans(Mu(), Me.Read(So.Out(two, vs, v), 0, Gr.U(j)), St.Get(So.Puts(two, vs, v), v, 0, Gr.U(j)), Me.Read(v, 0, Gr.U(j)), St.get(So.Puts(two, vs, v), v, 0, Gr.U(j), So.there(two, vs, v, sz)),
    Sv.stays(So.Lk(two), T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc()), T.D(vs, G.Ripe()), T.D(vs, G.Ent()), T.D(vs, G.Join()), T.D(vs, G.Spec()), So.Fc.on(two, vs, v), T.D(vs, G.Ready()), Nil{}, v, Gr.U(j), Sv.six.low(So.Lk(two), j, So.links.of(two, v, sz), hi),
      Sv.low.not(T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc()), j, K.le.trans(16n, 64n, j, {==}, lo), fits(two, j, sm, hi))))

def puts.not(p: La.Two, +t: U32, +x: U32) -> {St.Not(La.Puts(p, t), 0, x) == True{} : Bool}:
  match p:
    case La.Two.none{}:
      {==}
    case La.Two.both{_, _}:
      {==}

# the values of the jump go over either memory alike
def gives(g: Ta.Gave, +i: U32, +a: Bs(), +b: Bs(), +x: U32, +e: {Me.Read(a, 0, x) == Me.Read(b, 0, x) : Mu()}) -> {St.Get(Ta.Gives(g, i), a, 0, x) == St.Get(Ta.Gives(g, i), b, 0, x) : Mu()}:
  match g:
    case Ta.Gave.none{}:
      e
    case Ta.Gave.one{+lo, +hi}:
      %e : {St.Get(Ta.Gives(Ta.Gave.one{lo, hi}, i), a, 0, x) == Bool.pick(Mu(), St.Same(0, U32.add(i, 1), 0, x), Some{hi}, Bool.pick(Mu(), St.Same(0, i, 0, x), Some{lo}, _)) : Mu()}
      {==}
    case Ta.Gave.two{+lo, +hi, +yl, +yh}:
      %e : {St.Get(Ta.Gives(Ta.Gave.two{lo, hi, yl, yh}, i), a, 0, x) == Bool.pick(Mu(), St.Same(0, U32.add(i, 3), 0, x), Some{yh}, Bool.pick(Mu(), St.Same(0, U32.add(i, 2), 0, x), Some{yl}, Bool.pick(Mu(), St.Same(0, U32.add(i, 1), 0, x), Some{hi}, Bool.pick(Mu(), St.Same(0, i, 0, x), Some{lo}, _)))) : Mu()}
      {==}

def chain(+a: Mu(), +b: Mu(), +c: Mu(), +d: Mu(), +x: {a == b : Mu()}, +y: {b == c : Mu()}, +z: {c == d : Mu()}) -> {a == d : Mu()}:
  Equal.trans(Mu(), a, b, d, x, Equal.trans(Mu(), b, c, d, y, z))

def At(+v: Bs(), +j: Nat) -> Mu():
  Me.Read(v, 0, Gr.U(j))

def before(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +j: Nat, +hi: Gc.Le(1n+j, Ed.Lk(two)), h: Sa.Passed(two, v0, bs, bw, w0, p, g0, t, i0)) -> {At(v0, j) == At(bs, j) : Mu()}:
  ((+vw, _), _) = h
  Sa.seen(two, bs, v0, j, size.hi(two, j, hi), vw)

# what the lane sees behind Halt is what it saw before
def start(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +j: Nat, +lo: Gc.Le(64n, j), +hi: Gc.Le(1n+j, Ed.Lk(two)), h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v)) -> {At(v, j) == At(v0, j) : Mu()}:
  ((+sm, +pa), (_, (_, (_, (+o2, +vw))))) = h
  chain(At(v, j), At(c2, j), At(bs, j), At(v0, j), Sa.seen(two, c2, v, j, size.hi(two, j, hi), vw), halt(q, vs, two, m, pc, wi, bs, c2, j, sm, lo, hi, o2), Equal.sym(Mu(), At(v0, j), At(bs, j), before(two, v0, bs, bw, w0, p, g0, t, i0, j, hi, pa)))

# the pass without a stop
def quiet(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +j: Nat, +sm: Sw.Small(two), +lo: Gc.Le(64n, j), +hi: Gc.Le(1n+j, Ed.Lk(two)), h: Sa.Passed(two, v0, bs, bw, w0, p, g0, t, i0)) -> {At(bw, j) == St.Get(Ta.Gives(g0, Gr.U(i0)), v0, 0, Gr.U(j)) : Mu()}:
  ((_, +vw), ((+sz, _), (+tp, (+tg, _)))) = h
  +m1 = St.After(La.Puts(p, t), v0)
  +m2 = Ed.Last(p, g0, t, i0, v0)
  +z2 = {Sa.sized.last(two, p, g0, t, i0, v0, tp, tg, sz) : So.Sized(two, m2)}
  chain(At(bw, j), At(So.Out(two, w0, m2), j), At(m2, j), St.Get(Ta.Gives(g0, Gr.U(i0)), v0, 0, Gr.U(j)), Equal.sym(Mu(), At(So.Out(two, w0, m2), j), At(bw, j), Sa.seen(two, bw, So.Out(two, w0, m2), j, size.hi(two, j, hi), vw)), save(two, w0, m2, j, z2, sm, lo, hi),
    Equal.trans(Mu(), At(m2, j), St.Get(Ta.Gives(g0, Gr.U(i0)), m1, 0, Gr.U(j)), St.Get(Ta.Gives(g0, Gr.U(i0)), v0, 0, Gr.U(j)), St.get(Ta.Gives(g0, Gr.U(i0)), m1, 0, Gr.U(j), tg), gives(g0, Gr.U(i0), m1, v0, Gr.U(j), St.kept(La.Puts(p, t), v0, 0, Gr.U(j), tp, puts.not(p, t, Gr.U(j))))))

# LEMMA. no: the word is not one of the frame of the collection
def same(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +ia: Nat, +c: U32, +ws: Vs(), +j: Nat, +lo: Gc.Le(64n, j), +hi: Gc.Le(1n+j, Ed.Lk(two)), +no: {St.Not(Ta.Gives(He.Call(f), Gr.U(ia)), 0, Gr.U(j)) == True{} : Bool}, +h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), wr: He.Writes(two, f, ia, b, c, g0, i0, v)) -> {At(So.Out(two, ws, He.V3(f, ia, b, c, g0, i0, v)), j) == At(bw, j) : Mu()}:
  ((+sm, +pa), _) = h
  ((+sz, _), (_, (+t1, (+t2, +t3)))) = wr
  +v1 = He.V1(f, ia, v)
  +v2 = He.V2(f, ia, b, c, v)
  +v3 = He.V3(f, ia, b, c, g0, i0, v)
  +s3 = {Sq.sized.after(two, Ta.Gives(g0, Gr.U(i0)), v2, t3, Sq.sized.after(two, Hp.Cs(b, c), v1, t2, Sq.sized.after(two, Ta.Gives(He.Call(f), Gr.U(ia)), v, t1, sz))) : So.Sized(two, v3)}
  +ge = {St.Get(Ta.Gives(g0, Gr.U(i0)), v0, 0, Gr.U(j)) : Mu()}
  chain(At(So.Out(two, ws, v3), j), At(v3, j), ge, At(bw, j), save(two, ws, v3, j, s3, sm, lo, hi),
    Equal.trans(Mu(), At(v3, j), St.Get(Ta.Gives(g0, Gr.U(i0)), v2, 0, Gr.U(j)), ge, St.get(Ta.Gives(g0, Gr.U(i0)), v2, 0, Gr.U(j), t3),
      gives(g0, Gr.U(i0), v2, v0, Gr.U(j), chain(At(v2, j), At(v1, j), At(v, j), At(v0, j), St.kept(Hp.Cs(b, c), v1, 0, Gr.U(j), t2, {==}), St.kept(Ta.Gives(He.Call(f), Gr.U(ia)), v, 0, Gr.U(j), t1, no), start(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v, j, lo, hi, h)))),
    Equal.sym(Mu(), At(bw, j), ge, quiet(two, v0, bs, bw, w0, p, g0, t, i0, j, sm, lo, hi, pa)))

# LEMMA: the frame of the collection is there, when the values of the jump are not in it
def call(+two: Nat, +v0: Bs(), +bs: Bs(), +bw: Bs(), +w0: Vs(), +p: La.Two, +g0: Ta.Gave, +t: U32, +i0: Nat, +cap: Nat, +b: Nat, +q: Hr.Vals, +vs: Vs(), +m: U32, +pc: U32, +wi: U32, +c1: Bs(), +c2: Bs(), +v: Bs(), +f: U32, +ia: Nat, +c: U32, +ws: Vs(), +j: Nat, +x: U32, +lo: Gc.Le(64n, j), +hi: Gc.Le(1n+j, Ed.Lk(two)), +no: {St.Not(Ta.Gives(g0, Gr.U(i0)), 0, Gr.U(j)) == True{} : Bool}, +e: {St.Get(Ta.Gives(He.Call(f), Gr.U(ia)), v, 0, Gr.U(j)) == Some{x} : Mu()}, +h: He.Runs(two, v0, bs, bw, w0, p, g0, t, i0, cap, b, q, vs, m, pc, wi, c1, c2, v), wr: He.Writes(two, f, ia, b, c, g0, i0, v)) -> {At(So.Out(two, ws, He.V3(f, ia, b, c, g0, i0, v)), j) == Some{x} : Mu()}:
  ((+sm, _), _) = h
  ((+sz, _), (_, (+t1, (+t2, +t3)))) = wr
  +v1 = He.V1(f, ia, v)
  +v2 = He.V2(f, ia, b, c, v)
  +v3 = He.V3(f, ia, b, c, g0, i0, v)
  +s3 = {Sq.sized.after(two, Ta.Gives(g0, Gr.U(i0)), v2, t3, Sq.sized.after(two, Hp.Cs(b, c), v1, t2, Sq.sized.after(two, Ta.Gives(He.Call(f), Gr.U(ia)), v, t1, sz))) : So.Sized(two, v3)}
  chain(At(So.Out(two, ws, v3), j), At(v3, j), At(v2, j), Some{x}, save(two, ws, v3, j, s3, sm, lo, hi), St.kept(Ta.Gives(g0, Gr.U(i0)), v2, 0, Gr.U(j), t3, no),
    chain(At(v2, j), At(v1, j), St.Get(Ta.Gives(He.Call(f), Gr.U(ia)), v, 0, Gr.U(j)), Some{x}, St.kept(Hp.Cs(b, c), v1, 0, Gr.U(j), t2, {==}), St.get(Ta.Gives(He.Call(f), Gr.U(ia)), v, 0, Gr.U(j), t1), e))
