import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/frames.bend as Fr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_pass.bend as Ip
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/idle_start.bend as Is
import ../../Machine/proofs/idle_begin.bend as Ib
import ../../Machine/proofs/epoch.bend as Ep
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/park_pass.bend as Pp
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_idle_board.bend as Rb
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_apart.bend as Ap
import ./lanes_idle_words.bend as Wd
import ./lanes_first.bend as Fi
import ./lanes_idle_new.bend as Nw
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_shows.bend as Sh2
import ./lanes_idle_ready.bend as Rd
import ./lanes_idle_clock.bend as Ck
import ./lanes_idle_lane.bend as Lo2
import ./lanes_idle_all.bend as Al
import ./lanes_state.bend as S
import ./lanes_boots_act.bend as Act
import ./lanes_now.bend as N
import ./lanes_bridge.bend as Br
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/only_control.bend as Oc
import ../../Machine/proofs/group_control.bend as Gc2
import ./lanes_idle_prelude.bend as Pe
import ../../Machine/proofs/width_text.bend as Wt
import ../../Machine/proofs/rooms.bend as Ro
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_run.bend as Bu

# The words of the other lanes, after a lane without work
# =======================================================
#
# lanes_idle_all.bend says it of one word at a time. Here it is one fact of all of them, for one memory after the lane.

def Xs() -> Data:
  List<&2, U32>

def Same.word(+bs: Mm.Buffers, +ds: Mm.Buffers, +j: Nat) -> Data:
  {Me.Read(ds, 0, Gr.U(j)) == Me.Read(bs, 0, Gr.U(j)) : Maybe<&2, U32>}

# n words from the word a on
def Words.kept(n: Nat, +a: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      K.P2(Same.word(bs, ds, Nat.add(a, p)), Words.kept(p, a, bs, ds))

# the slices of the first k lanes, but that of the lane l
def Slices.kept(k: Nat, +l: Nat, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++q:
      K.P2(Either<&2, &2, {q == l : Nat}, Words.kept(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), bs, ds)>, Slices.kept(q, l, two, bs, ds))

# words of the slice from the word a on, by their numbers
def Some.kept(ps: List<&2, Nat>, +a: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      K.P2(Same.word(bs, ds, Nat.add(a, p)), Some.kept(rest, a, bs, ds))

# WHAT THE LANE l LEAVES. br: its board for the next dispatch
def After(+m: Maybe<&2, Me.St>, +two: Nat, +l: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +ds: Mm.Buffers, +br: U32, +fg: U32) -> Data:
  K.P2(Sh2.Shut(br, fg, e), K.P2(Sigma<&2, &2, Xs(), ws => {m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}>, K.P2(V.All(Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), ds), K.P2(Slices.kept(64n, l, two, bs, ds), K.P2({Wr.Size(ds, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}, K.P2(Oc.Stay(bs, ds), Some.kept(Act.Halves(), Nat.mul(l, Sl.Slice.size(two)), bs, ds)))))))

# One word
# --------

def word.of(+m: Maybe<&2, Me.St>, +two: Nat, +l: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +j: Nat, +run: {m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, h: Al.Slept(m, two, l, b, e, bs, Gr.U(j))) -> Same.word(bs, ds, j):
  match h:
    case Tuple{+br, Tuple{+fg, Tuple{+us, Tuple{+es, Tuple{_, Tuple{+go, Tuple{_, Tuple{Tuple{+a, _}, _}}}}}}}}:
      (%Ie.same.buffers(ws, us, ds, es, m, run, go) : {Me.Read(_, 0, Gr.U(j)) == Me.Read(bs, 0, Gr.U(j)) : Maybe<&2, U32>}; a)

def word(+k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +fn: Lo2.Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Lo2.Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +ws: Xs(), +ds: Mm.Buffers, +run: {Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +j: Nat, +o: Ap.Out(l, two, j), +hj: Li.Le(1n+j, Nat.mul(64n, Sl.Slice.size(two)))) -> Same.word(bs, ds, j):
  word.of(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), two, l, b, e, bs, ws, ds, j, run, Al.lane(k0, n, size, two, l, u, xs, b, e, tn, bs, j, fn, hw, hl, ht, hs, u64, l1, o, hj))

def words(c: Nat, +k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +fn: Lo2.Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Lo2.Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +ws: Xs(), +ds: Mm.Buffers, +run: {Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +q: Nat, +hq: Li.Le(1n+q, 64n), +nq: {Nat.is_eq(q, l) == False{} : Bool}, +hn: Li.Le(c, Sl.Slice.size(two))) -> Words.kept(c, Nat.mul(q, Sl.Slice.size(two)), bs, ds):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      (word(k0, n, size, two, l, u, xs, b, e, tn, bs, fn, hw, hl, ht, hs, u64, l1, ws, ds, run, Nat.add(Nat.mul(q, Sl.Slice.size(two)), p), Ap.past(l, two, Nat.add(Nat.mul(q, Sl.Slice.size(two)), p), Ap.other(Nat.is_lt(q, l), l, q, two, p, {==}, nq, hn)), Ls.inside(q, two, p, hq, hn)), words(p, k0, n, size, two, l, u, xs, b, e, tn, bs, fn, hw, hl, ht, hs, u64, l1, ws, ds, run, q, hq, nq, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn)))

def slice(z: Bool, +k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +fn: Lo2.Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Lo2.Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +ws: Xs(), +ds: Mm.Buffers, +run: {Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +q: Nat, +hq: Li.Le(1n+q, 64n), +nq: {Nat.is_eq(q, l) == z : Bool}) -> Either<&2, &2, {q == l : Nat}, Words.kept(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), bs, ds)>:
  match z:
    case True{}:
      Inl{K.eq.nat(q, l, nq)}
    case False{}:
      Inr{words(Sl.Slice.size(two), k0, n, size, two, l, u, xs, b, e, tn, bs, fn, hw, hl, ht, hs, u64, l1, ws, ds, run, q, hq, nq, K.le.refl(Sl.Slice.size(two)))}

def slices(k: Nat, +k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +fn: Lo2.Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Lo2.Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +ws: Xs(), +ds: Mm.Buffers, +run: {Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +hk: Li.Le(k, 64n)) -> Slices.kept(k, l, two, bs, ds):
  match k:
    case 0n:
      Unit{}
    case 1n++q:
      (slice(Nat.is_eq(q, l), k0, n, size, two, l, u, xs, b, e, tn, bs, fn, hw, hl, ht, hs, u64, l1, ws, ds, run, q, hk, {==}), slices(q, k0, n, size, two, l, u, xs, b, e, tn, bs, fn, hw, hl, ht, hs, u64, l1, ws, ds, run, K.le.trans(q, 1n+q, 64n, K.le.succ(q, q, K.le.refl(q)), hk)))

# the words of its own slice that it does not write
def Quiet.words(ps: List<&2, Nat>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{+p, rest}:
      (Nat.is_lt(p, 128n) && Bool.not(Ap.May(p))) && Quiet.words(rest)

def not.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b h:
    case True{} x:
      Equal.sym(Bool, False{}, True{}, x)
    case False{} _:
      {==}

def halves(ps: List<&2, Nat>, +k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +fn: Lo2.Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Lo2.Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +ws: Xs(), +ds: Mm.Buffers, +run: {Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, +lt: Li.Le(1n+l, 64n), +y: {Quiet.words(ps) == True{} : Bool}) -> Some.kept(ps, Nat.mul(l, Sl.Slice.size(two)), bs, ds):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      +m = Nat.mul(l, Sl.Slice.size(two))
      +z = Sl.Slice.size(two)
      +c = K.and.l(Nat.is_lt(p, 128n) && Bool.not(Ap.May(p)), Quiet.words(rest), y)
      +hp = K.le.trans(1n+p, 128n, z, K.lt.le(p, 128n, K.and.l(Nat.is_lt(p, 128n), Bool.not(Ap.May(p)), c)), {==})
      (word(k0, n, size, two, l, u, xs, b, e, tn, bs, fn, hw, hl, ht, hs, u64, l1, ws, ds, run, Nat.add(m, p), Inr{Inr{(p, ({==}, not.true(Ap.May(p), K.and.r(Nat.is_lt(p, 128n), Bool.not(Ap.May(p)), c))))}}, Ls.inside(l, two, p, lt, hp)), halves(rest, k0, n, size, two, l, u, xs, b, e, tn, bs, fn, hw, hl, ht, hs, u64, l1, ws, ds, run, lt, K.and.r(Nat.is_lt(p, 128n) && Bool.not(Ap.May(p)), Quiet.words(rest), y)))

def lane.of(+k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +fn: Lo2.Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Lo2.Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), h: Al.Slept(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), two, l, b, e, bs, 2)) -> Sigma<&2, &2, Mm.Buffers, ds => Sigma<&2, &2, U32, br => Sigma<&2, &2, U32, fg => After(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), two, l, b, e, bs, ds, br, fg)>>>:
  match h:
    case Tuple{+br, Tuple{+fg, Tuple{+ws, Tuple{+ds, Tuple{+qt, Tuple{+run, Tuple{+al, Tuple{Tuple{_, +sz}, +st}}}}}}}}:
      (ds, (br, (fg, (qt, ((ws, run), (al, (slices(64n, k0, n, size, two, l, u, xs, b, e, tn, bs, fn, hw, hl, ht, hs, u64, l1, ws, ds, run, {==}), (sz, (st, halves(Act.Halves(), k0, n, size, two, l, u, xs, b, e, tn, bs, fn, hw, hl, ht, hs, u64, l1, ws, ds, run, lt, {==}))))))))))

# LEMMA. The lane l comes to its end, and all this holds of the memory after it
def lane(+k0: Nat, +n: Nat, +size: U32, +two: Nat, +l: Nat, +u: Nat, +xs: Xs(), +b: Bool, +e: U32, +tn: U32, +bs: Mm.Buffers, +fn: Lo2.Host(n, size, two, bs), +hw: Li.Le(1n+l, Wt.Wide(n)), +hl: Li.Le(1n+l, n), +ht: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +hs: Lo2.Asleep(xs, bs, two, l, b, e, u, Wt.Wide(n), size), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n)) -> Sigma<&2, &2, Mm.Buffers, ds => Sigma<&2, &2, U32, br => Sigma<&2, &2, U32, fg => After(Pe.Shader(9n+k0, Gr.U(l), Wt.Vars(n, size), bs), two, l, b, e, bs, ds, br, fg)>>>:
  lane.of(k0, n, size, two, l, u, xs, b, e, tn, bs, fn, hw, hl, ht, hs, u64, l1, lt, Al.lane(k0, n, size, two, l, u, xs, b, e, tn, bs, 2n, fn, hw, hl, ht, hs, u64, l1, Wd.before(two, l, 2n, l1, {==}), K.le.trans(3n, Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), {==}, Wd.slice.most(two))))

# How it is read
# --------------

def words.at.if(z: Bool, +p: Nat, +i: Nat, +a: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +ez: {Nat.is_eq(i, p) == z : Bool}, x: Same.word(bs, ds, Nat.add(a, p)), h: Li.Le(1n+i, 1n+p), next: Li.Le(1n+i, p) -> Same.word(bs, ds, Nat.add(a, i))) -> Same.word(bs, ds, Nat.add(a, i)):
  match z:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, ez)) : Same.word(bs, ds, Nat.add(a, _))
      x
    case False{}:
      next(K.lt.le(i, p, K.lt.before(i, p, K.le.lt(i, 1n+p, h), ez)))

def words.at(n: Nat, +i: Nat, +a: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, w: Words.kept(n, a, bs, ds), h: Li.Le(1n+i, n)) -> Same.word(bs, ds, Nat.add(a, i)):
  match n w:
    case 0n _:
      K.ff(Same.word(bs, ds, Nat.add(a, i)), h)
    case 1n+(+p) Tuple{+x, +more}:
      words.at.if(Nat.is_eq(i, p), p, i, a, bs, ds, {==}, x, h, g => words.at(p, i, a, bs, ds, more, g))

def not.same(-T: Type, +q: Nat, +l: Nat, +ne: {Nat.is_eq(q, l) == False{} : Bool}, e: {q == l : Nat}) -> T:
  K.ft(T, Equal.trans(Bool, True{}, Nat.is_eq(q, l), False{}, Equal.sym(Bool, Nat.is_eq(q, l), True{}, (%e : {Nat.is_eq(q, _) == True{} : Bool}; K.eq.refl(q))), ne))

def slice.at.if(z: Bool, +p: Nat, +q: Nat, +l: Nat, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +ez: {Nat.is_eq(q, p) == z : Bool}, +ne: {Nat.is_eq(q, l) == False{} : Bool}, x: Either<&2, &2, {p == l : Nat}, Words.kept(Sl.Slice.size(two), Nat.mul(p, Sl.Slice.size(two)), bs, ds)>, h: Li.Le(1n+q, 1n+p),
    next: Li.Le(1n+q, p) -> Words.kept(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), bs, ds)) -> Words.kept(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), bs, ds):
  match z x:
    case True{} Inl{e}:
      not.same(Words.kept(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), bs, ds), q, l, ne, Equal.trans(Nat, q, p, l, K.eq.nat(q, p, ez), e))
    case True{} Inr{+w}:
      %Equal.sym(Nat, q, p, K.eq.nat(q, p, ez)) : Words.kept(Sl.Slice.size(two), Nat.mul(_, Sl.Slice.size(two)), bs, ds)
      w
    case False{} _:
      next(K.lt.le(q, p, K.lt.before(q, p, K.le.lt(q, 1n+p, h), ez)))

def slice.at(k: Nat, +q: Nat, +l: Nat, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +ne: {Nat.is_eq(q, l) == False{} : Bool}, s: Slices.kept(k, l, two, bs, ds), h: Li.Le(1n+q, k)) -> Words.kept(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), bs, ds):
  match k s:
    case 0n _:
      K.ff(Words.kept(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), bs, ds), h)
    case 1n+(+p) Tuple{+x, +more}:
      slice.at.if(Nat.is_eq(q, p), p, q, l, two, bs, ds, {==}, ne, x, h, g => slice.at(p, q, l, two, bs, ds, ne, more, g))

# another lane has the same view
def view.words(n: Nat, +q: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, w: Sc.Words.same(n, v, bs, Sw.At(q, two)), k: Words.kept(n, Nat.mul(q, Sl.Slice.size(two)), bs, ds)) -> Sc.Words.same(n, v, ds, Sw.At(q, two)):
  match n w k:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{+a, w1} Tuple{+c, k1}:
      +m = Nat.mul(q, Sl.Slice.size(two))
      ((%Gr.nat(m, p) : {Me.Read(v, 0, Gr.U(p)) == Me.Read(ds, 0, _) : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, Gr.U(Nat.add(m, p))), Me.Read(ds, 0, Gr.U(Nat.add(m, p))),
        (%Equal.sym(U32, Gr.U(Nat.add(m, p)), U32.add(Gr.U(m), Gr.U(p)), Gr.nat(m, p)) : {Me.Read(v, 0, Gr.U(p)) == Me.Read(bs, 0, _) : Maybe<&2, U32>}; a), Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(Nat.add(m, p))), Me.Read(bs, 0, Gr.U(Nat.add(m, p))), c))), view.words(p, q, two, v, bs, ds, w1, k1))

def into(+k: U32, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +a: Sc.Buffer.same(v, bs, k), +c: Oc.Same(bs, ds, k)) -> Sc.Buffer.same(v, ds, k):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, k), Mm.Buffers.at(bs, k), Mm.Buffers.at(ds, k), a, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, k), Mm.Buffers.at(bs, k), c))

def view(+q: Nat, +l: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +hq: Li.Le(1n+q, 64n), +ne: {Nat.is_eq(q, l) == False{} : Bool}, +s: Slices.kept(64n, l, two, bs, ds), st: Oc.Stay(bs, ds), h: S.View.of(bs, q, two, v)) -> S.View.of(ds, q, two, v):
  match st h:
    case Tuple{+s1, Tuple{+s2, +s3}} Tuple{w, Tuple{+z, Tuple{+a1, Tuple{+a2, +a3}}}}:
      (view.words(Sl.Slice.size(two), q, two, v, bs, ds, w, slice.at(64n, q, l, two, bs, ds, ne, s, hq)), (z, (into(1, v, bs, ds, a1, s1), (into(2, v, bs, ds, a2, s2), into(3, v, bs, ds, a3, s3)))))

# and the same slots
def slot(+q: Nat, +i: Nat, +l: Nat, +two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +hq: Li.Le(1n+q, 64n), +hi: Li.Le(1n+i, 128n), +ne: {Nat.is_eq(q, l) == False{} : Bool}, +s: Slices.kept(64n, l, two, bs, ds)) -> {Bt.Slot(ds, two, q, i) == Bt.Slot(bs, two, q, i) : Maybe<&2, U32>}:
  words.at(Sl.Slice.size(two), Nat.add(Sl.Slice.links(two), i), Nat.mul(q, Sl.Slice.size(two)), bs, ds, slice.at(64n, q, l, two, bs, ds, ne, s, hq), Wd.links.in(two, i, hi))
