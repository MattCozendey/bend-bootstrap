# A stop of the program in the memory of now
# ==========================================
#
# When the program stops, its walk starts from the buffers w, and the lane is at the same place. The lanes that stop write in the memory until they are out of the way, so the buffers v of the lane have the words of w only in the
# places ps that the stop needs (the second side of Halted.held in ./lanes_now.bend). LEMMA settled: the walk can start from the words of v: then the lane has the buffers of the walk (the first side), and from there on a turn of the
# lane is a turn of the walk, and the host can answer both. The memory of the walk is then that of ./lanes_halt_masked.bend.
#
#   memory    LEMMA: what the stop says of the memory it says of the new one
#   settled   LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Code/impl.bend as Cd
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ./lanes_holds.bend as Ho
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_words.bend as Lw
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Gf
import ../../../../Compiler/Runtime/proofs/arr_dir.bend as Ad
import ../../Link/proofs/cells.bend as Ce
import ./lanes_now.bend as N
import ./lanes_block.bend as Bo
import ./lane_cells.bend as Lc
import ./lanes_halt_trees.bend as Ht
import ./lanes_next_memory.bend as Nm
import ./lanes_next_moved.bend as Nx
import ./lanes_ground.bend as Gd
import ./lanes_rest_lines.bend as Lr0
import ./lane_frames.bend as Fm
import ./lanes_rest_room.bend as Rr
import ../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ./lanes_halt_masked.bend as Hm

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The places
# ----------

def app.left(xs: Spots(), +ys: Spots(), +m: Words(), +k: Words(), h: Hp.Spots.same(List.append(&2, Gc.Spot, xs, ys), m, k)) -> Hp.Spots.same(xs, m, k):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{a, more}:
      (a, app.left(rest, ys, m, k, more))

def app.right(xs: Spots(), +ys: Spots(), +m: Words(), +k: Words(), h: Hp.Spots.same(List.append(&2, Gc.Spot, xs, ys), m, k)) -> Hp.Spots.same(ys, m, k):
  match xs h:
    case Nil{} g:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{_, more}:
      app.right(rest, ys, m, k, more)

# k has the words of m in the places of the stop
def Parts(+y: Rt.Layout, +b: Nat, +shown: Spots(), +news: Spots(), +olds: Spots(), +base: Nat, +m: Words(), +k: Words()) -> Data:
  Gc.And({Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m, 2n) : Words()}, Gc.And({Hp.Mem.words(Nat.sub(b, Rt.Layout.old(y)), k, Rt.Layout.old(y)) == Hp.Mem.words(Nat.sub(b, Rt.Layout.old(y)), m, Rt.Layout.old(y)) : Words()},
    Gc.And({Hp.Mem.words(S.Watch.words(), k, Nat.sub(base, S.Watch.words())) == Hp.Mem.words(S.Watch.words(), m, Nat.sub(base, S.Watch.words())) : Words()}, Gc.And(Hp.Spots.same(shown, m, k), Gc.And(Hp.Spots.same(news, m, k), Hp.Spots.same(olds, m, k))))))

def parts(+y: Rt.Layout, +b: Nat, +shown: Spots(), +news: Spots(), +olds: Spots(), +base: Nat, +m: Words(), +k: Words(), h: Hp.Spots.same(N.Halted.spots(y, b, shown, news, olds, base), m, k)) -> Parts(y, b, shown, news, olds, base, m, k):
  (a, (d, (w, +r))) = h
  +t = {app.right(shown, List.append(&2, Gc.Spot, news, olds), m, k, r) : Hp.Spots.same(List.append(&2, Gc.Spot, news, olds), m, k)}
  (a, (d, (w, (app.left(shown, List.append(&2, Gc.Spot, news, olds), m, k, r), (app.left(news, olds, m, k, t), app.right(news, olds, m, k, t))))))

# The buffers
# -----------

# x has the buffer b of v
def read(+b: U32, +i: U32, +r: Mu(), +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, b), h: {Me.Read(v, b, i) == r : Mu()}) -> {Me.Read(x, b, i) == r : Mu()}:
  Equal.trans(Mu(), Me.Read(x, b, i), Me.Read(v, b, i), r, Equal.cong(MB(), Mu(), m => W.Read.at(m, i), Mm.Buffers.at(x, b), Mm.Buffers.at(v, b), e), h)

def holds(+b: U32, +i: U32, +lo: U32, +hi: U32, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, b), h: W.Holds(v, b, i, lo, hi)) -> W.Holds(x, b, i, lo, hi):
  (a, c) = h
  (read(b, i, Some{lo}, v, x, e, a), read(b, U32.add(i, 1), Some{hi}, v, x, e, c))

def has(+n: Lr.Nums, +w: Nt.Wd, +b: U32, +i: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, b), h: Ls.Has(n, w, v, b, i)) -> Ls.Has(n, w, x, b, i):
  (+lo, (+hi, (r, a))) = h
  (lo, (hi, (r, holds(b, Ls.At(i), lo, hi, v, x, e, a))))

def words(ws: Words(), +n: Lr.Nums, +b: U32, +i: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, b), h: Ls.Words(ws, n, v, b, i)) -> Ls.Words(ws, n, x, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, rest} Tuple{a, more}:
      (has(n, w, b, i, v, x, e, a), words(rest, n, b, 1n+i, v, x, e, more))

def counts(+w: Bool, +b: U32, +i: Nat, +p: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, 0), +z: {W.Size(x, b) == W.Size(v, b) : Mu()}, h: Ls.Counts(w, v, b, i, p)) -> Ls.Counts(w, x, b, i, p):
  (+q, (a, (d, (s, (c1, c2))))) = h
  (q, (a, (d, (Equal.trans(Mu(), W.Size(x, b), W.Size(v, b), Some{U32.mul(U32.from_nat(q), 16384)}, z, s), (holds(0, Ls.At(i), Ls.Shown(w, p), 0, v, x, e, c1), holds(0, Ls.At(1n+i), Ls.Shown(w, q), 0, v, x, e, c2))))))

def size(+b: U32, +v: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, v, b)) -> {W.Size(x, b) == W.Size(v, b) : Mu()}:
  Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(x, b), Mm.Buffers.at(v, b), e)

# what a stop has of the other buffers: control, the arrays and the code are as they were, and the memory is as long
def Like(+v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Gc.And(Sc.Buffer.same(x, v, 0), Gc.And(Sc.Buffer.same(x, v, 2), Gc.And(Sc.Buffer.same(x, v, 3), {W.Size(x, 1) == W.Size(v, 1) : Mu()})))

def link(+two: Nat, +i: U32, +r: U32, +v: Mm.Buffers, +x: Mm.Buffers, l: Like(v, x), h: S.Link.is(v, two, i, r)) -> S.Link.is(x, two, i, r):
  (+e, _) = l
  read(0, U32.add(Gr.U(Sl.Slice.links(two)), i), Some{r}, v, x, e, h)

# The arrays
# ----------

def arrays.of(+n: Lr.Nums, +w: Nt.Wd, +z: Nt.Wd, +v: Mm.Buffers, +x: Mm.Buffers, l: Like(v, x), s: Hm.Same(z, w), h: Gc.And(Ls.Arrays(w, n, v), S.Arrays.zero(v, w))) -> Gc.And(Ls.Arrays(z, n, x), S.Arrays.zero(x, z)):
  match l s h:
    case Tuple{+e0, Tuple{+e2, _}} Tuple{+ew, +ep} Tuple{Tuple{a, c}, zo}:
      %Equal.sym(Words(), Nt.Flat.ws(z), Nt.Flat.ws(w), ew) : Gc.And(K.P2(Ls.Words(_, n, x, 2, 0n), Ls.Counts(Lr.Nums.has_host(n), x, 2, Nms.n18(), Nt.Flat.pages(z))), Ce.FlatZero(x, List.length(&2, Nt.Wd, _)))
      %Equal.sym(Nat, Nt.Flat.pages(z), Nt.Flat.pages(w), ep) : Gc.And(K.P2(Ls.Words(Nt.Flat.ws(w), n, x, 2, 0n), Ls.Counts(Lr.Nums.has_host(n), x, 2, Nms.n18(), _)), Ce.FlatZero(x, List.length(&2, Nt.Wd, Nt.Flat.ws(w))))
      ((words(Nt.Flat.ws(w), n, 2, 0n, v, x, e2, a), counts(Lr.Nums.has_host(n), 2, Nms.n18(), Nt.Flat.pages(w), v, x, e0, size(2, v, x, e2), c)),
        (%Equal.sym(MB(), Mm.Buffers.at(x, 2), Mm.Buffers.at(v, 2), e2) : Ce.BufTreeZero(_, Nat.double(List.length(&2, Nt.Wd, Nt.Flat.ws(w)))); zo))

def arrays(+n: Lr.Nums, +m: Words(), +k: Words(), s: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +l: Like(v, x), +e: Hm.Same(Nt.Mem.get(k, 1n), Nt.Mem.get(m, 1n)), h: S.Arrays.at(0n, n, v, m, s)) -> S.Arrays.at(0n, n, x, k, s):
  match s l h:
    case S.Space{_, _, _, _, +r, _} Tuple{+e0, Tuple{+e2, Tuple{+e3, +es}}} Tuple{a, Tuple{+p, Tuple{d, c}}}:
      (arrays.of(n, Nt.Mem.get(m, 1n), Nt.Mem.get(k, 1n), v, x, (e0, (e2, (e3, es))), e, a), (p, (d, counts(True{}, 1, 16n, p, v, x, e0, es, c))))

def flats(+m: Words(), +k: Words(), +e: Hm.Same(Nt.Mem.get(k, 1n), Nt.Mem.get(m, 1n)), h: Ah.Flats(m, N.Pages.most())) -> Ah.Flats(k, N.Pages.most()):
  (+ds, f) = h
  (ds, Hm.flat.is(Nt.Mem.get(k, 1n), Nt.Mem.get(m, 1n), ds, N.Pages.most(), e, f))

def grows(+m: Words(), +k: Words(), +e: Hm.Same(Nt.Mem.get(k, 1n), Nt.Mem.get(m, 1n)), h: Ah.Flats(m, N.Pages.most())) -> Ah.Grows(m, k):
  (+ds, +f) = h
  +up = {Gf.upto.of(N.Pages.most(), Gc.Pages.most(), K.le.refl(N.Pages.most())) : Gc.Upto(N.Pages.most(), Gc.Pages.most())}
  Inr{(ds, (ds, ((N.Pages.most(), (up, f)), ((N.Pages.most(), (up, Hm.flat.is(Nt.Mem.get(k, 1n), Nt.Mem.get(m, 1n), ds, N.Pages.most(), e, f))), Ad.after.refl(ds)))))}

# The trees
# ---------

def keeps(+m: Words(), +k: Words(), +news: Spots(), +olds: Spots(), +shown: Spots(), +bo: {Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m, 2n) : Words()}, +s: Hp.Spots.same(shown, m, k), +n: Hp.Spots.same(news, m, k), +o: Hp.Spots.same(olds, m, k)) -> Ho.Keeps(m, S.Lay{news, olds}, shown, k, S.Lay{news, olds}, shown):
  Nm.keeps.of(S.Lay{news, olds}, shown, shown, m, k, (n, o), bo, s, Kp.more.refl(shown))

# the frames of a chain
# ---------------------

def first(n: Nat, +m: Words(), +w: Nt.Wd) -> {Nt.Mem.get(Bo.Downs(n, m, w), 0n) == w : Nt.Wd}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def heads(+p: Nat, +m: Words(), +k: Words(), +a: Nt.Wd, +b: Nt.Wd, +e: {Bo.Downs(p, k, a) == Bo.Downs(p, m, b) : Words()}) -> {a == b : Nt.Wd}:
  Equal.trans(Nt.Wd, a, Nt.Mem.get(Bo.Downs(p, k, a), 0n), b, Equal.sym(Nt.Wd, Nt.Mem.get(Bo.Downs(p, k, a), 0n), a, first(p, k, a)),
    Equal.trans(Nt.Wd, Nt.Mem.get(Bo.Downs(p, k, a), 0n), Nt.Mem.get(Bo.Downs(p, m, b), 0n), b, Equal.cong(Words(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), Bo.Downs(p, k, a), Bo.Downs(p, m, b), e), first(p, m, b)))

def tail(ws: Words()) -> Words():
  match ws:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def down(i: Nat, n: Nat, +m: Words(), +k: Words(), +w: Nt.Wd, le: Gc.Le(i, n), +h: {Bo.Downs(n, k, w) == Bo.Downs(n, m, w) : Words()}) -> {N.Frame.down(i, k, w) == N.Frame.down(i, m, w) : Nt.Wd}:
  match i n:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.ff({N.Frame.down(1n+p, k, w) == N.Frame.down(1n+p, m, w) : Nt.Wd}, le)
    case 1n+(+p) 1n+(+q):
      +t = {Equal.cong(Words(), Words(), ws => tail(ws), Bo.Downs(1n+q, k, w), Bo.Downs(1n+q, m, w), h) : {Bo.Downs(q, k, N.Frame.next(k, w)) == Bo.Downs(q, m, N.Frame.next(m, w)) : Words()}}
      +e = {heads(q, m, k, N.Frame.next(k, w), N.Frame.next(m, w), t) : {N.Frame.next(k, w) == N.Frame.next(m, w) : Nt.Wd}}
      %Equal.sym(Nt.Wd, N.Frame.next(k, w), N.Frame.next(m, w), e) : {N.Frame.down(p, k, _) == N.Frame.down(p, m, N.Frame.next(m, w)) : Nt.Wd}
      down(p, q, m, k, N.Frame.next(m, w), le, (%e : {Bo.Downs(q, k, _) == Bo.Downs(q, m, N.Frame.next(m, w)) : Words()}; t))

def lo(+z: Gc.Tree, +w: Nt.Wd, +m: Words(), +news: Spots(), +olds: Spots(), +shown: Spots(), h: S.Holds(m, S.Lay{news, olds}, shown, z, w)) -> Lo.Holds(z, m, news, olds, shown, w):
  Ah.stand.map(x => S.Holds.at(x, m, news, olds, shown, Gc.At.word{w}), x => Lo.Sees(x, m, news, olds, shown, w), m, m, z, Inl{{==}}, +x => p => Ht.sees(x, m, news, olds, shown, Gc.At.word{w}, p), h)

def lo.all(zs: Gc.Tree, ws: Words(), +m: Words(), +news: Spots(), +olds: Spots(), +shown: Spots(), h: S.Holds.all(m, S.Lay{news, olds}, shown, zs, ws)) -> Lo.Holds.all(zs, m, news, olds, shown, ws):
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, rest} Con{+w, more} Tuple{a, b}:
      (lo(x, w, m, news, olds, shown, a), lo.all(rest, more, m, news, olds, shown, b))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Con{_, _} e:
      match e:
    case Gc.Tree.cell{_, _, _} Nil{} e:
      match e:
    case Gc.Tree.cell{_, _, _} Con{_, _} e:
      match e:

def chain.of(+n: Nat, +m: Words(), +k: Words(), +news: Spots(), +olds: Spots(), +shown: Spots(), +w: Nt.Wd, +kp: Hp.Keeps(m, news, olds, k, news, olds), +s: Hp.Spots.same(shown, m, k), h: Lc.Chained(n, m, news, olds, shown, w)) -> {Bo.Downs(n, k, w) == Bo.Downs(n, m, w) : Words()}:
  (+y, (c, g)) = h
  Fm.kept(n, y, m, news, olds, shown, k, news, olds, kp, s, w, g, c)

# the chain of the frames of the call is as it was
def chain(+c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ws: Words(), +m: Words(), +k: Words(), +news: Spots(), +olds: Spots(), +shown: Spots(), +bo: {Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m, 2n) : Words()}, +s: Hp.Spots.same(shown, m, k), +n: Hp.Spots.same(news, m, k), +o: Hp.Spots.same(olds, m, k), h: S.Holds.all(m, S.Lay{news, olds}, shown, Ss.Call.trees(c), ws)) ->
  {Bo.Downs(List.length(&2, Fl.Frame, S.Call.frames(c)), k, N.Call.word(c, ws)) == Bo.Downs(List.length(&2, Fl.Frame, S.Call.frames(c)), m, N.Call.word(c, ws)) : Words()}:
  chain.of(List.length(&2, Fl.Frame, S.Call.frames(c)), m, k, news, olds, shown, N.Call.word(c, ws), (n, (o, ((Nil{}, {==}), ((Nil{}, {==}), bo)))), s, Lc.the.chain(c, good, m, news, olds, shown, ws, lo.all(Ss.Call.trees(c), ws, m, news, olds, shown, h)))

# The watched frames
# ------------------

def watch(xs: List<&2, S.Frames()>, +m: Words(), +k: Words(), +y: S.Lay, +shown: Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, +kp: Ho.Keeps(m, y, shown, k, y, shown), +g: Ah.Grows(m, k), +d: {Bo.Downs(n, k, w) == Bo.Downs(n, m, w) : Words()},
  +e: {Hp.Mem.words(List.length(&2, S.Frames(), xs), k, a) == Hp.Mem.words(List.length(&2, S.Frames(), xs), m, a) : Words()}, h: N.Watched.at(xs, m, y, shown, a, w, n)) -> N.Watched.at(xs, k, y, shown, a, w, n):
  match xs e h:
    case Nil{} _ _:
      Unit{}
    case Con{+fs, +rest} +e Tuple{Tuple{x, Tuple{+le, +i}}, more}:
      +p = List.length(&2, S.Frames(), rest)
      +j = Nat.sub(n, List.length(&2, Fl.Frame, fs))
      +f = {Kp.words.first(1n+p, m, k, a, K.le.of_zero(p), e) : {Nt.Mem.get(k, a) == Nt.Mem.get(m, a) : Nt.Wd}}
      (((%Equal.sym(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(m, a), f) : S.Holds(k, y, shown, Re.Frames.tree(fs), _); Ho.keep(m, y, shown, k, y, shown, Re.Frames.tree(fs), Nt.Mem.get(m, a), kp, g, x)),
        (le, Equal.trans(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(m, a), N.Frame.down(j, k, w), f, Equal.trans(Nt.Wd, Nt.Mem.get(m, a), N.Frame.down(j, m, w), N.Frame.down(j, k, w), i, Equal.sym(Nt.Wd, N.Frame.down(j, k, w), N.Frame.down(j, m, w), down(j, n, m, k, w, K.sub.le(n, List.length(&2, Fl.Frame, fs)), d)))))),
          watch(rest, m, k, y, shown, 1n+a, w, n, kp, g, d, Kp.words.rest(p, m, k, a, e), more))

def mono(+a: Nat, +b: Nat, +c: Nat, +h: Gc.Le(a, b)) -> Gc.Le(Nat.add(a, c), Nat.add(b, c)):
  %K.add.comm(c, a) : Gc.Le(_, Nat.add(b, c))
  %K.add.comm(c, b) : Gc.Le(Nat.add(c, a), _)
  K.le.mono(c, a, b, h)

# the room of the frames starts at base - 960
def Room(+base: Nat, +m: Words(), +k: Words()) -> Data:
  Gc.And(Gc.Le(960n, base), {Hp.Mem.words(960n, k, Nat.sub(base, 960n)) == Hp.Mem.words(960n, m, Nat.sub(base, 960n)) : Words()})

def room.at(+base: Nat, +h: Gc.Le(960n, base)) -> {Nat.sub(base, 959n) == 1n+Nat.sub(base, 960n) : Nat}:
  +q = Nat.sub(base, 960n)
  +e = {Equal.trans(Nat, Nat.add(959n, 1n+q), 1n+Nat.add(959n, q), base, K.add.succ(959n, q), K.le.sub(960n, base, h)) : {Nat.add(959n, 1n+q) == base : Nat}}
  %e : {Nat.sub(_, 959n) == 1n+q : Nat}
  K.sub.add(959n, 1n+q)

def room.word(+base: Nat, +m: Words(), +k: Words(), +j: Nat, +lt: Gc.Le(1n+j, 960n), r: Room(base, m, k)) -> {Nt.Mem.get(k, Nat.add(j, Nat.sub(base, 960n))) == Nt.Mem.get(m, Nat.add(j, Nat.sub(base, 960n))) : Nt.Wd}:
  (_, e) = r
  Gd.point(960n, m, k, Nat.sub(base, 960n), Nat.add(j, Nat.sub(base, 960n)), e, K.le.right(j, Nat.sub(base, 960n)), mono(1n+j, 960n, Nat.sub(base, 960n), lt))

# the first word, with the number of the frames
def room.first(+base: Nat, +m: Words(), +k: Words(), +r: Room(base, m, k)) -> {Nt.Mem.get(k, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)) == Nt.Mem.get(m, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)) : Nt.Wd}:
  %Rr.frame.at(base) : {Nt.Mem.get(k, _) == Nt.Mem.get(m, _) : Nt.Wd}
  room.word(base, m, k, 0n, {==}, r)

# the last one
def room.last(+base: Nat, +m: Words(), +k: Words(), +r: Room(base, m, k)) -> {Nt.Mem.get(k, Nat.add(Nat.sub(base, 959n), 958n)) == Nt.Mem.get(m, Nat.add(Nat.sub(base, 959n), 958n)) : Nt.Wd}:
  %Equal.sym(Nat, Nat.sub(base, 959n), 1n+Nat.sub(base, 960n), room.at(base, K.p2.fst(Gc.Le(960n, base), {Hp.Mem.words(960n, k, Nat.sub(base, 960n)) == Hp.Mem.words(960n, m, Nat.sub(base, 960n)) : Words()}, r))) : {Nt.Mem.get(k, Nat.add(_, 958n)) == Nt.Mem.get(m, Nat.add(_, 958n)) : Nt.Wd}
  %K.add.comm(958n, 1n+Nat.sub(base, 960n)) : {Nt.Mem.get(k, _) == Nt.Mem.get(m, _) : Nt.Wd}
  %Equal.sym(Nat, Nat.add(958n, 1n+Nat.sub(base, 960n)), Nat.add(959n, Nat.sub(base, 960n)), K.add.succ(958n, Nat.sub(base, 960n))) : {Nt.Mem.get(k, _) == Nt.Mem.get(m, _) : Nt.Wd}
  room.word(base, m, k, 959n, {==}, r)

# n words of the list
def room.list(+n: Nat, +base: Nat, +m: Words(), +k: Words(), +few: Gc.Le(n, 24n), r: Room(base, m, k)) -> {Hp.Mem.words(n, k, Nat.add(Nat.sub(base, 959n), 0n)) == Hp.Mem.words(n, m, Nat.add(Nat.sub(base, 959n), 0n)) : Words()}:
  (+b, e) = r
  +q = Nat.sub(base, 960n)
  %Equal.sym(Nat, Nat.add(Nat.sub(base, 959n), 0n), 1n+q, Equal.trans(Nat, Nat.add(Nat.sub(base, 959n), 0n), Nat.sub(base, 959n), 1n+q, K.add.zero(Nat.sub(base, 959n)), room.at(base, b))) : {Hp.Mem.words(n, k, _) == Hp.Mem.words(n, m, _) : Words()}
  Gd.part(n, 960n, m, k, q, 1n+q, e, K.le.right(1n, q), (%Equal.sym(Nat, Nat.add(n, 1n+q), 1n+Nat.add(n, q), K.add.succ(n, q)) : Gc.Le(_, Nat.add(960n, q)); mono(1n+n, 960n, q, K.le.trans(1n+n, 25n, 960n, few, {==}))))

def rooms(+base: Nat, +n: Nat, +m: Words(), +k: Words(), +r: Room(base, m, k), h: Gc.And({Nt.Mem.get(m, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)) == Nt.Wd.num{n} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Nat.add(Nat.sub(base, 959n), 958n)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(n, 24n)))))) ->
  Gc.And({Nt.Mem.get(k, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)) == Nt.Wd.num{n} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(k, Nat.add(Nat.sub(base, 959n), 958n)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(n, 24n))))):
  (a, (+x, (b, c))) = h
  (Equal.trans(Nt.Wd, Nt.Mem.get(k, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)), Nt.Mem.get(m, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)), Nt.Wd.num{n}, room.first(base, m, k, r), a),
    (x, (Equal.trans(Nt.Wd, Nt.Mem.get(k, Nat.add(Nat.sub(base, 959n), 958n)), Nt.Mem.get(m, Nat.add(Nat.sub(base, 959n), 958n)), Nt.Wd.num{x}, room.last(base, m, k, r), b), c)))

def noted(xs: List<&2, S.Noted>) -> {List.length(&2, S.Frames(), S.Watched.noted(xs)) == List.length(&2, S.Noted, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Noted{_, _}, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Frames(), S.Watched.noted(rest)), List.length(&2, S.Noted, rest), noted(rest))

def watched.at(+c: Ss.Call, +w: Nt.Wd, +xs: List<&2, S.Noted>, +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +r: Gc.Regs, +news: Spots(), +olds: Spots(), +shown: Spots(), +m: Words(), +k: Words(), +few: Gc.Le(List.length(&2, S.Noted, xs), 24n), +rm: Room(base, m, k), +kp: Ho.Keeps(m, S.Lay{news, olds}, shown, k, S.Lay{news, olds}, shown), +g: Ah.Grows(m, k),
  +d: {Bo.Downs(List.length(&2, Fl.Frame, S.Call.frames(c)), k, w) == Bo.Downs(List.length(&2, Fl.Frame, S.Call.frames(c)), m, w) : Words()}, h: N.Halted.watched(c, w, xs, m, shown, S.Space{start, lim, base, o, r, S.Lay{news, olds}})) -> N.Halted.watched(c, w, xs, k, shown, S.Space{start, lim, base, o, r, S.Lay{news, olds}}):
  (a, ((b, e), z)) = h
  (a, ((rooms(base, List.length(&2, S.Noted, xs), m, k, rm, b), Equal.trans(Nt.Wd, Nt.Mem.get(k, Nat.add(Nat.sub(base, 959n), 958n)), Nt.Mem.get(m, Nat.add(Nat.sub(base, 959n), 958n)), Nt.Wd.num{0n}, room.last(base, m, k, rm), e)),
    watch(S.Watched.noted(xs), m, k, S.Lay{news, olds}, shown, Nat.add(Nat.sub(base, 959n), 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c)), kp, g, d, room.list(List.length(&2, S.Frames(), S.Watched.noted(xs)), base, m, k, (%Equal.sym(Nat, List.length(&2, S.Frames(), S.Watched.noted(xs)), List.length(&2, S.Noted, xs), noted(xs)) : Gc.Le(_, 24n); few), rm), z)))

# The checkpoint
# --------------

def Old(+y: Rt.Layout, +b: Nat, +m: Words(), +k: Words()) -> Data:
  {Hp.Mem.words(Nat.sub(b, Rt.Layout.old(y)), k, Rt.Layout.old(y)) == Hp.Mem.words(Nat.sub(b, Rt.Layout.old(y)), m, Rt.Layout.old(y)) : Words()}

def old.part(+y: Rt.Layout, +b: Nat, +m: Words(), +k: Words(), +n: Nat, +a: Nat, +h: Old(y, b, m, k), +l: Gc.Le(Rt.Layout.old(y), a), +r: Gc.Le(Nat.add(n, a), b)) -> {Hp.Mem.words(n, k, a) == Hp.Mem.words(n, m, a) : Words()}:
  +o = Rt.Layout.old(y)
  +lb = {K.le.trans(o, a, b, l, K.le.trans(a, Nat.add(n, a), b, K.le.right(n, a), r)) : Gc.Le(o, b)}
  Gd.part(n, Nat.sub(b, o), m, k, o, a, h, l, (%K.add.comm(o, Nat.sub(b, o)) : Gc.Le(Nat.add(n, a), _); %Equal.sym(Nat, Nat.add(o, Nat.sub(b, o)), b, K.le.sub(o, b, lb)) : Gc.Le(Nat.add(n, a), _); r))

def old.top(+y: Rt.Layout, +b: Nat, +top: Nat, +m: Words(), +k: Words(), +z: Words(), +h: Old(y, b, m, k), +le: Gc.Le(top, b), +e: {Hp.Mem.words(Nat.sub(top, Rt.Layout.old(y)), m, Rt.Layout.old(y)) == Hp.Mem.words(Nat.sub(top, Rt.Layout.old(y)), z, Rt.Layout.old(y)) : Words()}) -> {Hp.Mem.words(Nat.sub(top, Rt.Layout.old(y)), k, Rt.Layout.old(y)) == Hp.Mem.words(Nat.sub(top, Rt.Layout.old(y)), z, Rt.Layout.old(y)) : Words()}:
  +o = Rt.Layout.old(y)
  Equal.trans(Words(), Hp.Mem.words(Nat.sub(top, o), k, o), Hp.Mem.words(Nat.sub(top, o), m, o), Hp.Mem.words(Nat.sub(top, o), z, o), Gd.part(Nat.sub(top, o), Nat.sub(b, o), m, k, o, o, h, K.le.refl(o), mono(Nat.sub(top, o), Nat.sub(b, o), o, Lr0.sub.mono(top, b, o, le))), e)

def ends(+end: Nat, +v: Mm.Buffers, +x: Mm.Buffers, l: Like(v, x), h: N.Check.ends(v, end)) -> N.Check.ends(x, end):
  (+e0, _) = l
  (+e, (a, r)) = h
  (e, (holds(0, Ls.At(14n), Cd.Low8(e), 0, v, x, e0, a), r))

def regs(+y: Rt.Layout, +two: Nat, h: Ss.Here, +v: Mm.Buffers, +x: Mm.Buffers, +m: Words(), +k: Words(), +b: Nat, +l: Like(v, x), +o: Old(y, b, m, k), g: N.Check.regs(y, two, h, v, m, b)) -> N.Check.regs(y, two, h, x, k, b):
  match h g:
    case Ss.Here{+z, Gc.Regs{_, _, +from, +to, +top, +full, +end, _}, _, _, _} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{+a4, Tuple{a5, Tuple{a6, Tuple{a7, Tuple{a8, Tuple{a9, a10}}}}}}}}}:
      (a1, (a2, (a3, (a4, (link(two, 60, S.Bytes(Gc.Wd.place(from)), v, x, l, a5), (link(two, 61, S.Bytes(Gc.Wd.place(to)), v, x, l, a6), (link(two, 62, S.Bytes(top), v, x, l, a7), (link(two, 63, S.Bytes(full), v, x, l, a8), (old.top(y, b, top, m, k, z, o, a4, a9), ends(end, v, x, l, a10))))))))))

# where the words of the call are
def sure.in(+y: Rt.Layout, +two: Nat, h: Ss.Here, +v: Mm.Buffers, +m: Words(), +b: Nat, +a: Nat, +n: Nat, g: N.Check.regs(y, two, h, v, m, b), s: N.Check.sure(y, h, m, a, n, b)) -> Gc.And(Gc.Le(Rt.Layout.old(y), a), Gc.Le(Nat.add(n, a), b)):
  match h g s:
    case Ss.Here{_, Gc.Regs{_, _, _, _, +top, _, _, _}, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+le, _}}}} Tuple{Tuple{lo, Tuple{hi, _}}, _}:
      (lo, K.le.trans(Nat.add(n, a), top, b, hi, le))

def sure(+y: Rt.Layout, h: Ss.Here, +m: Words(), +k: Words(), +a: Nat, +n: Nat, +b: Nat, +bo: {Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m, 2n) : Words()}, s: N.Check.sure(y, h, m, a, n, b)) -> N.Check.sure(y, h, k, a, n, b):
  match h s:
    case Ss.Here{+z, _, _, _, _} Tuple{p, Tuple{e, f}}:
      (p, (Equal.trans(Words(), Hp.Mem.words(2n, k, 2n), Hp.Mem.words(2n, m, 2n), Hp.Mem.words(2n, z, 2n), bo, e), f))

def call.words(+y: Rt.Layout, +b: Nat, +n: Nat, +a: Nat, +ws: Words(), +m: Words(), +k: Words(), +o: Old(y, b, m, k), i: Gc.And(Gc.Le(Rt.Layout.old(y), a), Gc.Le(Nat.add(n, a), b)), e: {ws == Hp.Mem.words(n, m, a) : Words()}) -> {ws == Hp.Mem.words(n, k, a) : Words()}:
  (+lo, +hi) = i
  Equal.trans(Words(), ws, Hp.Mem.words(n, m, a), Hp.Mem.words(n, k, a), e, Equal.sym(Words(), Hp.Mem.words(n, k, a), Hp.Mem.words(n, m, a), old.part(y, b, m, k, n, a, o, lo, hi)))

# LEMMA
def check(g: N.Prog, +q: Ss.Fix, +m: Words(), +k: Words(), +v: Mm.Buffers, +x: Mm.Buffers, ck: Maybe<&2, Ss.Call>, +b: Nat, +l: Like(v, x), +o: Old(N.Prog.layout(g), b, m, k), +bo: {Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m, 2n) : Words()}, h: N.Check.at(g, q, S.Cells{m, Nil{}, Nil{}, Nil{}}, v, ck, b)) -> N.Check.at(g, q, S.Cells{k, Nil{}, Nil{}, Nil{}}, x, ck, b):
  match g ck o h:
    case N.Prog{_, _, _, _, +two, _} None{} _ h:
      link(two, 124, 0, v, x, l, h)
    case N.Prog{_, _, +y, _, +two, _} Some{_} +o Tuple{+h, Tuple{+a, Tuple{+at, Tuple{+ws, Tuple{Tuple{a1, a2}, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, Tuple{a8, Tuple{a9, Tuple{+c1, +c2}}}}}}}}}}}}}:
      +n = List.length(&2, Nt.Wd, ws)
      (h, (a, (at, (ws, ((link(two, 124, S.Bytes(b), v, x, l, a1), a2), (link(two, 58, S.Bytes(a), v, x, l, a3), (link(two, 59, at, v, x, l, a4), (a5, (call.words(y, b, n, a, ws, m, k, o, sure.in(y, two, h, v, m, b, a, n, c1, c2), a6), (a7, (a8, (a9, (regs(y, two, h, v, x, m, k, b, l, o, c1), sure(y, h, m, k, a, n, b, bo, c2))))))))))))))

# What the stop says of the memory
# --------------------------------

def deep(+y: Rt.Layout, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, r: Gc.Regs, h: N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r)) -> Gc.Le(960n, base):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{Tuple{a, _}, _}}}:
      K.le.trans(960n, 964n, base, {==}, a)

def few(+m: Words(), +s: S.Space, +n: Nat, h: N.Room.now(m, s, n)) -> Gc.Le(n, 24n):
  (_, (_, (_, (_, l)))) = h
  l

def machine(+n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +v: Mm.Buffers, +x: Mm.Buffers, l: Like(v, x), h: N.Halted.regs(n, v, start, lim, base, o, z, gaps, r)) -> N.Halted.regs(n, x, start, lim, base, o, z, gaps, r):
  match l h:
    case Tuple{+e, _} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, a7}}}}}}:
      (words(Gc.Regs.words(r), n, 0, 8n, v, x, e, a1), (has(n, Nt.Wd.adr{start}, 0, 20n, v, x, e, a2), (has(n, Nt.Wd.adr{o}, 0, 21n, v, x, e, a3), (has(n, Nt.Wd.num{gaps}, 0, 22n, v, x, e, a4),
        (has(n, Nt.Wd.adr{lim}, 0, 25n, v, x, e, a5), (has(n, Nt.Wd.adr{base}, 0, 27n, v, x, e, a6), has(n, Nt.Wd.adr{z}, 0, 28n, v, x, e, a7)))))))

def room(ck: Maybe<&2, Ss.Call>, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +b: Nat, +y: U32, +z: Nat, +l: Like(v, x), h: N.Halted.room(ck, two, v, b, y, z)) -> N.Halted.room(ck, two, x, b, y, z):
  match ck h:
    case None{} _:
      Unit{}
    case Some{_} Inl{e}:
      Inl{e}
    case Some{_} Inr{Tuple{+c, Tuple{a, r}}}:
      Inr{(c, (link(two, 100, c, v, x, l, a), r))}

def shown.of(+ck: Maybe<&2, Ss.Call>, +y: Rt.Layout, +shown: Spots(), +m: Words(), +k: Words(), +s: Hp.Spots.same(shown, m, k), +bo: {Hp.Mem.words(2n, k, 2n) == Hp.Mem.words(2n, m, 2n) : Words()}, h: N.Halted.shown(ck, y, shown, m)) -> N.Halted.shown(ck, y, shown, k):
  ((a, c), r) = h
  ((a, Lh.closed.stay(shown, shown, m, k, (s, bo), s, c)), r)

def Rest(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +ws: Words(), +m: Words(), +v: Mm.Buffers, +ps: Spots(), +shown: Spots(), +news: Spots(), +olds: Spots(), +r: Gc.Regs, +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +xs: List<&2, S.Noted>, +b: Nat, +x: U32) -> Data:
  Gc.And(Gc.And(N.Halted.places(N.Prog.layout(g), shown, news, olds, start, lim, base, o, z, gaps, r), Gc.And(N.Halted.regs(N.Prog.nums(g), v, start, lim, base, o, z, gaps, r), Gc.And(S.Arrays.at(0n, N.Prog.nums(g), v, m, S.Space{start, lim, base, o, r, S.Lay{news, olds}}), Gc.And(Ah.Flats(m, N.Pages.most()), N.Spaces.pages([S.Lane{0n, S.Space{start, lim, base, o, r, S.Lay{news, olds}}}], N.Prog.layout(g)))))),
    Gc.And(Gc.And(S.Holds.all(m, S.Lay{news, olds}, shown, Ss.Call.trees(c), ws), N.Halted.watched(c, N.Call.word(c, ws), xs, m, shown, S.Space{start, lim, base, o, r, S.Lay{news, olds}})),
      Gc.And(N.Check.at(g, q, S.Cells{m, Nil{}, Nil{}, Nil{}}, v, ck, b), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.last(), x), Gc.And(N.Halted.from(ck, N.Prog.layout(g), b, x, shown, o, z), Gc.And(N.Halted.past(ck, b, start), Gc.And({base == Rt.Layout.start(N.Prog.layout(g)) : Nat}, Gc.And(N.Halted.room(ck, N.Prog.two(g), v, b, x, z), Gc.And(N.Halted.shown(ck, N.Prog.layout(g), shown, m), {ps == N.Halted.spots(N.Prog.layout(g), b, shown, news, olds, base) : List<&2, Gc.Spot>})))))))))

def rest(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, +ws: Words(), +m: Words(), +k: Words(), +v: Mm.Buffers, +u: Mm.Buffers, +ps: Spots(), +shown: Spots(), +news: Spots(), +olds: Spots(), +r: Gc.Regs, +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +xs: List<&2, S.Noted>, +b: Nat, +x: U32, +l: Like(v, u),
  +ar: Hm.Same(Nt.Mem.get(k, 1n), Nt.Mem.get(m, 1n)), p: Parts(N.Prog.layout(g), b, shown, news, olds, base, m, k), h: Rest(g, q, c, ck, ws, m, v, ps, shown, news, olds, r, start, lim, base, o, z, gaps, xs, b, x)) -> Rest(g, q, c, ck, ws, k, u, ps, shown, news, olds, r, start, lim, base, o, z, gaps, xs, b, x):
  match p h:
    case Tuple{+bo, Tuple{+od, Tuple{+wa, Tuple{+s, Tuple{+ne, +ol}}}}} Tuple{Tuple{+a1, Tuple{a2, Tuple{a3, Tuple{+a4, a5}}}}, Tuple{Tuple{+b1, Tuple{b2, Tuple{Tuple{+b3, b4}, b5}}}, Tuple{c1, Tuple{c2, Tuple{c3, Tuple{c4, Tuple{c5, Tuple{c6, Tuple{c7, c8}}}}}}}}}:
      +y = N.Prog.layout(g)
      +n = N.Prog.nums(g)
      +lay = {S.Lay{news, olds} : S.Lay}
      +sp = {S.Space{start, lim, base, o, r, S.Lay{news, olds}} : S.Space}
      ((a1, (machine(n, start, lim, base, o, z, gaps, r, v, u, l, a2), (arrays(n, m, k, sp, v, u, l, ar, a3), (flats(m, k, ar, a4), a5)))),
        ((Nx.holds.all(m, k, lay, shown, shown, Ss.Call.trees(c), ws, keeps(m, k, news, olds, shown, bo, s, ne, ol), grows(m, k, ar, a4), b1),
          watched.at(c, N.Call.word(c, ws), xs, start, lim, base, o, r, news, olds, shown, m, k, few(m, sp, List.length(&2, S.Noted, xs), b3), (deep(y, shown, news, olds, start, lim, base, o, z, gaps, r, a1), wa), keeps(m, k, news, olds, shown, bo, s, ne, ol), grows(m, k, ar, a4),
            chain(c, good, ws, m, k, news, olds, shown, bo, s, ne, ol, b1), (b2, ((b3, b4), b5)))),
          (check(g, q, m, k, v, u, ck, b, l, od, bo, c1), (link(N.Prog.two(g), G.At.last(), x, v, u, l, c2), (c3, (c4, (c5, (room(ck, N.Prog.two(g), v, u, b, x, z, l, c6), (shown.of(ck, y, shown, m, k, s, bo, c7), c8)))))))))

def memory.of(g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, +ws: Words(), +m: Words(), +v: Mm.Buffers, +u: Mm.Buffers, +ps: Spots(), +k: Words(), +l: Like(v, u), +ar: Hm.Same(Nt.Mem.get(k, 1n), Nt.Mem.get(m, 1n)), +sa: Hp.Spots.same(ps, m, k), h: N.Halted.memory(g, q, c, ck, ws, m, v, ps)) -> N.Halted.memory(g, q, c, ck, ws, k, u, ps):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+shown, Tuple{+news, Tuple{+olds, Tuple{+r, Tuple{+start, Tuple{+lim, Tuple{+base, Tuple{+o, Tuple{+z, Tuple{+gaps, Tuple{+xs, Tuple{+b, Tuple{+x, Tuple{a, Tuple{d, Tuple{e1, Tuple{e2, Tuple{e3, Tuple{e4, Tuple{e5, Tuple{e6, Tuple{e7, +ep}}}}}}}}}}}}}}}}}}}}}}:
      (shown, (news, (olds, (r, (start, (lim, (base, (o, (z, (gaps, (xs, (b, (x, rest(N.Prog{bs, n, y, top, two, ms}, q, c, good, ck, ws, m, k, v, u, ps, shown, news, olds, r, start, lim, base, o, z, gaps, xs, b, x, l, ar,
        parts(y, b, shown, news, olds, base, m, k, (%ep : Hp.Spots.same(_, m, k); sa)), (a, (d, (e1, (e2, (e3, (e4, (e5, (e6, (e7, ep)))))))))))))))))))))))

# LEMMA
def memory(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, +ws: Words(), +m: Words(), +v: Mm.Buffers, +u: Mm.Buffers, +ps: Spots(), +l: Like(v, u), h: N.Halted.memory(g, q, c, ck, ws, m, v, ps)) -> N.Halted.memory(g, q, c, ck, ws, Hm.Masked(m, ps, 0n), u, ps):
  memory.of(g, q, c, good, ck, ws, m, v, u, ps, Hm.Masked(m, ps, 0n), l, Hm.arrays(m, ps), Hm.spots(ps, m), h)

# The stop
# --------

def marked(ws: Words(), +n: Lr.Nums, +ms: Lw.Marks(), +ps: Spots(), +v: Mm.Buffers, +u: Mm.Buffers, +b: Se.Spots.both(ps, v, u), l: Like(v, u), h: Lw.Words(ws, n, ms, v, 1, 0n)) -> Lw.Words(Hm.Masked(ws, ps, 0n), n, ms, u, 1, 0n):
  (_, (_, (_, +es))) = l
  Hm.words(ws, Lw.Marked(n, ms), ps, v, u, 0n, b, es, h)

# LEMMA
def at(g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, x: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +ps: Spots(), +l: Like(v, u), +b: Se.Spots.both(ps, v, u), h: N.Halted.at(g, q, c, ck, x, v, ps)) -> N.Halted.at(g, q, c, ck, x, u, ps):
  match g x l h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+e0, Tuple{+e2, Tuple{+e3, +es}}} Tuple{+bank, Tuple{+at0, Tuple{+tb, Tuple{+i, Tuple{+ws, Tuple{+m, Tuple{a, Tuple{Tuple{ac, Tuple{k0, k5}}, Tuple{pl, Tuple{Tuple{r1, Tuple{r2, r3}}, Tuple{w, Tuple{h1, Tuple{h2, Tuple{mw, mm}}}}}}}}}}}}}}:
      +f = Fr.Fp(1n, top, bank)
      (bank, (at0, (tb, (i, (ws, (Hm.Masked(m, ps, 0n), (a, ((ac, (read(0, 0, Some{0}, v, u, e0, k0), read(0, 5, Some{0}, v, u, e0, k5))), (pl, ((read(3, 1, Some{tb}, v, u, e3, r1), (read(3, U32.add(tb, Gr.U(1n+List.length(&2, Nt.Wd, ws))), Some{i}, v, u, e3, r2), r3)),
        (words(ws, n, 0, f, v, u, e0, w), (holds(0, Ls.At(Nat.add(f, List.length(&2, Nt.Wd, ws))), 0, 0, v, u, e0, h1), (holds(0, Ls.At(Nat.add(f, 1n+List.length(&2, Nt.Wd, ws))), at0, 1920, v, u, e0, h2),
          (marked(m, n, ms, ps, v, u, b, (e0, (e2, (e3, es))), mw), memory(N.Prog{bs, n, y, top, two, ms}, q, c, good, ck, ws, m, v, u, ps, (e0, (e2, (e3, es))), mm)))))))))))))))

# the buffers of the lane with the control d
def Now(+v: Mm.Buffers, +d: Mm.Buffer) -> Mm.Buffers:
  Mm.Buffers.with(v, 0, d)

def shared(+v: Mm.Buffers, +d: Mm.Buffer) -> Sc.Shared.same(Now(v, d), v):
  (W.with.other(v, 0, d, 1, {==}), (W.with.other(v, 0, d, 2, {==}), W.with.other(v, 0, d, 3, {==})))

def like(+w: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +ed: {Mm.Buffers.at(w, 0) == Some{d} : MB()}, +z: {W.Size(v, 1) == W.Size(w, 1) : Mu()}, +e2: {Mm.Buffers.at(w, 2) == Mm.Buffers.at(v, 2) : MB()}, +e3: {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : MB()}) -> Like(w, Now(v, d)):
  (Equal.trans(MB(), Mm.Buffers.at(Now(v, d), 0), Some{d}, Mm.Buffers.at(w, 0), W.with.same(v, 0, d), Equal.sym(MB(), Mm.Buffers.at(w, 0), Some{d}, ed)), (Equal.trans(MB(), Mm.Buffers.at(Now(v, d), 2), Mm.Buffers.at(v, 2), Mm.Buffers.at(w, 2), W.with.other(v, 0, d, 2, {==}), Equal.sym(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), e2)),
    (Equal.trans(MB(), Mm.Buffers.at(Now(v, d), 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(w, 3), W.with.other(v, 0, d, 3, {==}), Equal.sym(MB(), Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), e3)),
      Equal.trans(Mu(), W.Size(Now(v, d), 1), W.Size(v, 1), W.Size(w, 1), size(1, v, Now(v, d), W.with.other(v, 0, d, 1, {==})), z))))

def control(+i: U32, +r: U32, +w: Mm.Buffers, +x: Mm.Buffers, +e: Sc.Buffer.same(x, w, 0), h: S.Control.is(w, i, r)) -> S.Control.is(x, i, r):
  read(0, i, Some{r}, w, x, e, h)

def status(+two: Nat, +w: Mm.Buffers, +x: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(x, w, 0), h: N.Status.first(two, w, v)) -> N.Status.first(two, x, v):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(control(0, 0, w, x, e, a), b)}
    case Inr{Tuple{a, Inl{Tuple{+q, Tuple{b, c}}}}}:
      Inr{(Nx.control(5n, 0n, x, w, v, e, a), Inl{(q, (control(0, q, w, x, e, b), c))})}
    case Inr{Tuple{a, Inr{b}}}:
      Inr{(Nx.control(5n, 0n, x, w, v, e, a), Inr{b})}

# the walk starts from the words of the lane: then the lane has the buffers of the walk
def Settled(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +j: Nat, +last: Bool, +ps: Spots()) -> Data:
  Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Gc.And(N.Halts.body(g, q, c, ck, v, x, z, u, w, j, last, ps), S.View.same(0n, w, v, N.Prog.two(g)))))

def there(m: MB(), +i: U32, +r: U32, h: {W.Read.at(m, i) == Some{r} : Mu()}) -> Hp.Ex(Mm.Buffer, d => {m == Some{d} : MB()}):
  match m h:
    case None{} e:
      K.none.some(U32, Hp.Ex(Mm.Buffer, d => {None{} == Some{d} : MB()}), r, e)
    case Some{+d} _:
      (d, {==})

def made(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +w: Mm.Buffers, +last: Bool, +ps: Spots(), t: Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(w, 0) == Some{d} : MB()}), +b: Se.Spots.both(ps, w, v), +sz: {W.Size(v, 1) == W.Size(w, 1) : Mu()}, +e2: {Mm.Buffers.at(w, 2) == Mm.Buffers.at(v, 2) : MB()}, +e3: {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : MB()},
  k: S.Words.both(Nat.sub(Sl.Slice.links(N.Prog.two(g)), 16n), w, 0, 16n, v, 0, 16n), vr: S.Vars.cpu(S.Cpu.vars(x, Gr.U(N.Prog.two(g))), z), +la: {last == False{} : Bool}, sn: N.Calls.in(w, N.Prog.two(g)), ha: N.Halted.at(g, q, c, ck, x, w, ps),
  cs: S.Cpu.stands(z, v), st: N.Status.first(N.Prog.two(g), w, v), li: Gc.And(S.Link.is(v, N.Prog.two(g), G.At.park(), 0), Gc.And(S.Link.is(v, N.Prog.two(g), 44, 0), Gc.And(S.Link.is(v, N.Prog.two(g), 45, 0), N.Epoch.stops(v, N.Prog.two(g))))), sc: N.Scan.same(w, v, N.Prog.two(g))) -> Settled(g, q, c, ck, v, x, z, 0n, last, ps):
  match t sn:
    case Tuple{+d, +ed} Tuple{Tuple{s1, s2}, sz0}:
      +two = {N.Prog.two(g) : Nat}
      +u = {Now(v, d) : Mm.Buffers}
      +l = {like(w, v, d, ed, sz, e2, e3) : Like(w, u)}
      +e0 = {K.p2.fst(Sc.Buffer.same(u, w, 0), Gc.And(Sc.Buffer.same(u, w, 2), Gc.And(Sc.Buffer.same(u, w, 3), {W.Size(u, 1) == W.Size(w, 1) : Mu()})), l) : Sc.Buffer.same(u, w, 0)}
      +bu = {Se.spots.moved(ps, w, v, u, Equal.sym(MB(), Mm.Buffers.at(Now(v, d), 1), Mm.Buffers.at(v, 1), W.with.other(v, 0, d, 1, {==})), b) : Se.Spots.both(ps, w, u)}
      +vs = {(shared(v, d), Nx.control(Nat.sub(Sl.Slice.links(two), 16n), 16n, u, w, v, e0, k)) : S.View.same(0n, u, v, two)}
      (u, (u, ((((((link(two, G.At.follow(), 0, w, u, l, s1), link(two, G.At.copy(), 0, w, u, l, s2)), Equal.trans(Mu(), W.Size(u, 0), W.Size(w, 0), Some{Gr.U(Sl.Slice.size(two))}, size(0, w, u, e0), sz0)), at(g, q, c, good, ck, x, w, u, ps, l, bu, ha)),
        (({==}, (vr, la)), ((cs, ((status(two, w, u, v, e0, st), Inl{la}), li)), (Inl{vs}, Nx.control(4n, Nat.add(Sl.Slice.links(two), 96n), u, w, v, e0, sc))))), vs))))

def open(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +last: Bool, +ps: Spots(), sn: N.Calls.in(u, N.Prog.two(g)), ha: N.Halted.at(g, q, c, ck, x, u, ps), so: N.Collects.on(0n, N.Prog.two(g), x, u, z, w, last),
  cs: S.Cpu.stands(z, v), st: N.Status.first(N.Prog.two(g), w, v), li: Gc.And(S.Link.is(v, N.Prog.two(g), G.At.park(), 0), Gc.And(S.Link.is(v, N.Prog.two(g), 44, 0), Gc.And(S.Link.is(v, N.Prog.two(g), 45, 0), N.Epoch.stops(v, N.Prog.two(g))))), sc: N.Scan.same(w, v, N.Prog.two(g)),
  ho: Gc.And(Se.Spots.both(ps, w, v), Gc.And({W.Size(v, 1) == W.Size(w, 1) : Mu()}, Gc.And(Sc.Buffer.same(w, v, 2), Gc.And(Sc.Buffer.same(w, v, 3), S.Words.both(Nat.sub(Sl.Slice.links(N.Prog.two(g)), 16n), w, 0, 16n, v, 0, 16n)))))) -> Settled(g, q, c, ck, v, x, z, 0n, last, ps):
  match so ho:
    case Tuple{+e, Tuple{vr, la}} Tuple{b, Tuple{sz, Tuple{e2, Tuple{e3, k}}}}:
      +sn2 = {(%Equal.sym(Mm.Buffers, w, u, e) : N.Calls.in(_, N.Prog.two(g)); sn) : N.Calls.in(w, N.Prog.two(g))}
      made(g, q, c, good, ck, v, x, z, w, last, ps, there(Mm.Buffers.at(w, 0), U32.add(Gr.U(Sl.Slice.links(N.Prog.two(g))), G.At.follow()), 0, K.p2.fst(S.Link.is(w, N.Prog.two(g), G.At.follow(), 0), S.Link.is(w, N.Prog.two(g), G.At.copy(), 0), K.p2.fst(N.Scan.none(w, N.Prog.two(g)), {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}, sn2))), b, sz, e2, e3, k, vr, la, sn2,
        (%Equal.sym(Mm.Buffers, w, u, e) : N.Halted.at(g, q, c, ck, x, _, ps); ha), cs, st, li, sc)

# LEMMA
def settled(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, +x: S.Cpu, +z: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +j: Nat, +last: Bool, +ps: Spots(), h: N.Halts.body(g, q, c, ck, v, x, z, u, w, j, last, ps)) -> Settled(g, q, c, ck, v, x, z, j, last, ps):
  match h:
    case Tuple{a, Tuple{b, Tuple{d, Tuple{Inl{+e}, f}}}}:
      (u, (w, ((a, (b, (d, (Inl{e}, f)))), e)))
    case Tuple{Tuple{sn, ha}, Tuple{so, Tuple{Tuple{cs, Tuple{Tuple{st, _}, li}}, Tuple{Inr{Tuple{+e, ho}}, sc}}}}:
      %Equal.sym(Nat, j, 0n, e) : Settled(g, q, c, ck, v, x, z, _, last, ps)
      open(g, q, c, good, ck, v, x, z, u, w, last, ps, sn, ha, (%e : N.Collects.on(_, N.Prog.two(g), x, u, z, w, last); so), cs, st, li, sc, ho)
