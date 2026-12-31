import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/refs.bend as Rf
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa

# A pointer is copied
# ===================
#
# A lane that goes on in place of another one (Adopt of ../../Machine/group.bend) reads pointers to frames from a place that everybody can read, and writes them where it watches its own frames. The words then hold the
# same trees for this lane.

def Froms() -> Data:
  List<&2, Nat>

# the word at each place of ps holds the frames of xs, for everybody
def Shown.at(xs: List<&2, S.Frames()>, ps: Froms(), +m: H.Mem(), +shown: H.Spots()) -> Data:
  match xs ps:
    case Nil{} Nil{}:
      Unit
    case Con{+fs, rest} Con{+p, more}:
      Gc.And(S.Holds.shown(m, shown, Re.Frames.tree(fs), p), Shown.at(rest, more, m, shown))
    case Nil{} Con{_, _}:
      Empty
    case Con{_, _} Nil{}:
      Empty

# the writes: these words, from the place b on
def Copies(ps: Froms(), +m: H.Mem(), +b: Nat) -> List<&2, S.Put>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Con{S.Put{b, Nt.Mem.get(m, p)}, Copies(rest, m, 1n+b)}

# n has them there
def Gets(ps: Froms(), +m: H.Mem(), +n: H.Mem(), +b: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And({Nt.Mem.get(n, b) == Nt.Mem.get(m, p) : Nt.Wd}, Gets(rest, m, n, 1n+b))

# no write is to a word before the first one
def misses(ps: Froms(), +m: H.Mem(), +b: Nat, +c: Nat, +h: Gc.Le(1n+c, b)) -> Wa.Miss(Copies(ps, m, b), c):
  match ps:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (Wa.ne.above(c, b, h), misses(rest, m, 1n+b, c, K.le.succ(1n+c, b, h)))

# LEMMA: each write stays
def gets(ps: Froms(), +m: H.Mem(), +m1: H.Mem(), +b: Nat) -> Gets(ps, m, S.Puts.on(Copies(ps, m, b), m1), b):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      +x = Nt.Mem.get(m, p)
      +m2 = {Nt.Wds.set(m1, b, x) : H.Mem()}
      (Equal.trans(Nt.Wd, Nt.Mem.get(S.Puts.on(Copies(rest, m, 1n+b), m2), b), Nt.Mem.get(m2, b), x, Wa.get.other(Copies(rest, m, 1n+b), m2, b, misses(rest, m, 1n+b, b, K.le.refl(1n+b))), M.get.same(m1, b, x)),
        gets(rest, m, m2, 1n+b))

# LAW: THE COPIES HOLD THE SAME TREES, in any memory that keeps what is shown
def copied(xs: List<&2, S.Frames()>, ps: Froms(), +m: H.Mem(), +n: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +b: Nat, +k: H.Keeps(m, S.Lay{Nil{}, Nil{}}, shown, n, S.Lay{new, old}, shown), g: Gets(ps, m, n, b), h: Shown.at(xs, ps, m, shown)) -> S.Watched.at(xs, n, S.Lay{new, old}, shown, b):
  match xs ps g h:
    case Nil{} Nil{} _ _:
      Unit{}
    case Con{+fs, +rest} Con{+p, +more} Tuple{+e, es} Tuple{(+no, +hp), hs}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, b), Nt.Mem.get(m, p), e) : S.Holds(n, S.Lay{new, old}, shown, Re.Frames.tree(fs), _);
        Inl{H.keep.plain(m, S.Lay{Nil{}, Nil{}}, shown, n, S.Lay{new, old}, shown, Re.Frames.tree(fs), Nt.Mem.get(m, p), k, H.shown.plain(m, shown, Re.Frames.tree(fs), Nt.Mem.get(m, p), no, hp))}),
        copied(rest, more, m, n, new, old, shown, 1n+b, k, es, hs))
    case Nil{} Con{_, _} _ x:
      Empty.absurd(S.Watched.at(Nil{}, n, S.Lay{new, old}, shown, b), x)
    case Con{+fs, +rest} Nil{} _ x:
      Empty.absurd(S.Watched.at(Con{fs, rest}, n, S.Lay{new, old}, shown, b), x)

def end.nil(ps: H.Spots()) -> {List.append(&2, Gc.Spot, ps, Nil{}) == ps : H.Spots()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(H.Spots(), H.Spots(), z => Con{x, z}, List.append(&2, Gc.Spot, rest, Nil{}), rest, end.nil(rest))

def nil.more(+ps: H.Spots()) -> Hp.Spots.more(Nil{}, ps):
  (ps, Equal.sym(H.Spots(), List.append(&2, Gc.Spot, ps, Nil{}), ps, end.nil(ps)))

# a memory that keeps what the lane has keeps what is shown
def bare(+m: H.Mem(), +n: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), k: H.Keeps(m, S.Lay{new, old}, shown, n, S.Lay{new, old}, shown)) -> H.Keeps(m, S.Lay{Nil{}, Nil{}}, shown, n, S.Lay{new, old}, shown):
  match k:
    case ((_, (_, (_, (_, +e)))), +more):
      ((Unit{}, (Unit{}, (nil.more(new), (nil.more(old), e)))), more)

# the writes are where the lane watches frames: b is the word before the first of them
def inside(ps: Froms(), +m: H.Mem(), +b: Nat, +i: Nat, +h: Gc.Le(Nat.add(List.length(&2, Nat, ps), i), 959n)) -> S.Puts.in(Copies(ps, m, 1n+Nat.add(i, b)), [Gc.Spot{b, 960n}]):
  match ps:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (Inl{(Li.le([b, i], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), Li.le([b, i, List.length(&2, Nat, rest)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}, Li.E.k{959n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (h, Unit{}), {==}))},
        inside(rest, m, b, 1n+i, (%Equal.sym(Nat, Nat.add(List.length(&2, Nat, rest), 1n+i), 1n+Nat.add(List.length(&2, Nat, rest), i), K.add.succ(List.length(&2, Nat, rest), i)) : Gc.Le(_, 959n); h)))

def sub.none(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def in.area(+ps: Froms(), +m: H.Mem(), +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +few: Gc.Le(List.length(&2, Nat, ps), 959n)) -> S.Puts.in(Copies(ps, m, 1n+b), Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y})):
  %Equal.sym(Nat, Nat.sub(b, 0n), b, sub.none(b)) : S.Puts.in(Copies(ps, m, 1n+b), [Gc.Spot{_, S.Watch.words()}])
  inside(ps, m, b, 0n, (%Equal.sym(Nat, Nat.add(List.length(&2, Nat, ps), 0n), List.length(&2, Nat, ps), K.add.zero(List.length(&2, Nat, ps))) : Gc.Le(_, 959n); few))

# LAW: a lane that copies the words from ps on to its watched words watches these frames. The base of its memory is the word 960 + b
def watches(+l: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +lane: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +new: H.Spots(), +olds: H.Spots(), +xs: List<&2, S.Frames()>, +ps: Froms(),
    +e: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{new, olds}}), +fine: S.Cells.fine(l, S.Cells{m, shown, notes, ss}), +few: Gc.Le(List.length(&2, Nat, ps), 959n), h: Shown.at(xs, ps, m, shown)) ->
    S.Watched.at(xs, S.Puts.on(Copies(ps, m, 1n+b), m), S.Lay{new, olds}, shown, 1n+b):
  +vs = {Copies(ps, m, 1n+b) : List<&2, S.Put>}
  copied(xs, ps, m, S.Puts.on(vs, m), new, olds, shown, 1n+b,
    bare(m, S.Puts.on(vs, m), new, olds, shown, Wa.keeps(l, m, shown, notes, ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{new, olds}}, e, fine, vs, in.area(ps, m, start, lim, b, old, r, S.Lay{new, olds}, few))),
    gets(ps, m, m, 1n+b), h)

# The words of the buffer
# -----------------------

# the two halves of the word j in u are those of the word p in v
def Half.same(+v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +j: Nat) -> Data:
  Gc.And({Me.Read(u, 1, Ls.At(j)) == Me.Read(v, 1, Ls.At(p)) : Maybe<&2, U32>}, {Me.Read(u, 1, U32.add(Ls.At(j), 1)) == Me.Read(v, 1, U32.add(Ls.At(p), 1)) : Maybe<&2, U32>})

# the words from b on were copied from ps, which are in the buffer; q: its pages
def Twos(ps: Froms(), +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +b: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And(Gc.And(Half.same(v, u, p, b), Gc.Le(1n+p, Q.times2(13n, q))), Twos(rest, v, u, q, 1n+b))

# each of the k words from i on is a copy, or stayed
def Off(k: Nat, +ps: Froms(), +m: H.Mem(), +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +b: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+j:
      Gc.And(Gc.Alt(Gc.And(Gc.Le(b, i), Gc.Le(1n+i, Nat.add(List.length(&2, Nat, ps), b))), Gc.And(Wa.Miss(Copies(ps, m, b), i), Half.same(v, u, i, i))), Off(j, ps, m, v, u, 1n+i, b))

def has.copy(+n: Lr.Nums, +ms: Lw.Marks(), +w: Nt.Wd, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +j: Nat, s: Half.same(v, u, p, j), h: Lw.Has(n, ms, w, v, 1, p)) -> Lw.Has(n, ms, w, u, 1, j):
  match s h:
    case Tuple{e1, e2} Tuple{+lo, (+hi, (+iw, (a, b)))}:
      (lo, (hi, (iw, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, Ls.At(j)), Me.Read(v, 1, Ls.At(p)), Some{lo}, e1, a), Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, U32.add(Ls.At(j), 1)), Me.Read(v, 1, U32.add(Ls.At(p), 1)), Some{hi}, e2, b)))))

# a word of the buffer is that of the memory, also after the end of the list
def any(ws: H.Mem(), k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +i: Nat, +fq: Wa.Fits16(q), +e: Wa.Pages(v, q), +le: Gc.Le(1n+Nat.add(k, i), Q.times2(13n, q)), h: Lw.Words(ws, n, ms, v, 1, i)) -> Lw.Has(n, ms, Nt.Mem.get(ws, k), v, 1, Nat.add(k, i)):
  match ws k h:
    case Nil{} 0n _:
      Wa.blank(n, ms, v, q, i, fq, e, le)
    case Nil{} 1n+(+j) _:
      Wa.blank(n, ms, v, q, 1n+Nat.add(j, i), fq, e, le)
    case Con{_, _} 0n Tuple{a, _}:
      a
    case Con{+x, +rest} 1n+(+j) Tuple{_, more}:
      %K.add.succ(j, i) : Lw.Has(n, ms, Nt.Mem.get(rest, j), v, 1, _)
      any(rest, j, n, ms, v, q, 1n+i, fq, e, Wa.up(z => Gc.Le(1n+z, Q.times2(13n, q)), j, i, le), more)

def word.at(+m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +p: Nat, +fq: Wa.Fits16(q), +e: Wa.Pages(v, q), +le: Gc.Le(1n+p, Q.times2(13n, q)), +h: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Has(n, ms, Nt.Mem.get(m, p), v, 1, p):
  %K.add.zero(p) : Lw.Has(n, ms, Nt.Mem.get(m, p), v, 1, _)
  any(m, p, n, ms, v, q, 0n, fq, e, Wa.at.zero(z => Gc.Le(1n+z, Q.times2(13n, q)), p, le), h)

def Here(+j: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +nw: H.Mem(), +u: Mm.Buffers) -> Data:
  Lw.Has(n, ms, Nt.Mem.get(nw, j), u, 1, j)

# one of the copies
def copy.if(z: Bool, +p: Nat, +b: Nat, +j: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +nw: H.Mem(), +v: Mm.Buffers, +u: Mm.Buffers, +hz: {Nat.is_eq(b, j) == z : Bool}, +g: {Nt.Mem.get(nw, b) == Nt.Mem.get(m, p) : Nt.Wd}, +s: Half.same(v, u, p, b), +x: Lw.Has(n, ms, Nt.Mem.get(m, p), v, 1, p), next: {Nat.is_eq(b, j) == False{} : Bool} -> Here(j, n, ms, nw, u)) -> Here(j, n, ms, nw, u):
  match z:
    case True{}:
      %K.eq.nat(b, j, hz) : Here(_, n, ms, nw, u)
      %Equal.sym(Nt.Wd, Nt.Mem.get(nw, b), Nt.Mem.get(m, p), g) : Lw.Has(n, ms, _, u, 1, b)
      has.copy(n, ms, Nt.Mem.get(m, p), v, u, p, b, s, x)
    case False{}:
      next(hz)

def self(j: Nat) -> {Nat.is_le(1n+j, j) == False{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+k:
      self(k)

def past(+b: Nat, +j: Nat, +h: Gc.Le(b, j), +ne: {Nat.is_eq(b, j) == False{} : Bool}) -> Gc.Le(1n+b, j):
  K.lt.le(b, j, K.lt.before(b, j, K.le.lt(b, 1n+j, h), ne))

def copy(ps: Froms(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +nw: H.Mem(), +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +b: Nat, +j: Nat, +fq: Wa.Fits16(q), +e: Wa.Pages(v, q), +h: Lw.Words(m, n, ms, v, 1, 0n), +l1: Gc.Le(b, j), +l2: Gc.Le(1n+j, Nat.add(List.length(&2, Nat, ps), b)), g: Gets(ps, m, nw, b), t: Twos(ps, v, u, q, b)) -> Here(j, n, ms, nw, u):
  match ps g t:
    case Nil{} _ _:
      K.ft(Here(j, n, ms, nw, u), Equal.trans(Bool, True{}, Nat.is_le(1n+j, j), False{}, Equal.sym(Bool, Nat.is_le(1n+j, j), True{}, K.le.trans(1n+j, b, j, l2, l1)), self(j)))
    case Con{+p, +rest} Tuple{+g1, gs} Tuple{(+t1, +lp), ts}:
      copy.if(Nat.is_eq(b, j), p, b, j, n, ms, m, nw, v, u, {==}, g1, t1, word.at(m, n, ms, v, q, p, fq, e, lp, h), +ne => copy(rest, n, ms, m, nw, v, u, q, 1n+b, j, fq, e, h, past(b, j, l1, ne), (%Equal.sym(Nat, Nat.add(List.length(&2, Nat, rest), 1n+b), 1n+Nat.add(List.length(&2, Nat, rest), b), K.add.succ(List.length(&2, Nat, rest), b)) : Gc.Le(1n+j, _); l2), gs, ts))

def Drop(i: Nat, m: H.Mem()) -> H.Mem():
  match i m:
    case 0n +ws:
      ws
    case 1n+_ Nil{}:
      Nil{}
    case 1n+j Con{_, rest}:
      Drop(j, rest)

def drop.head(i: Nat, m: H.Mem(), +w: Nt.Wd, +rest: H.Mem(), e: {Drop(i, m) == Con{w, rest} : H.Mem()}) -> {w == Nt.Mem.get(m, i) : Nt.Wd}:
  match i m:
    case 0n Nil{}:
      Equal.cong(H.Mem(), Nt.Wd, z => Nt.Mem.get(z, 0n), Con{w, rest}, Nil{}, Equal.sym(H.Mem(), Nil{}, Con{w, rest}, e))
    case 0n Con{+x, +xs}:
      Equal.cong(H.Mem(), Nt.Wd, z => Nt.Mem.get(z, 0n), Con{w, rest}, Con{x, xs}, Equal.sym(H.Mem(), Con{x, xs}, Con{w, rest}, e))
    case 1n+(+j) Nil{}:
      Equal.cong(H.Mem(), Nt.Wd, z => Nt.Mem.get(z, 0n), Con{w, rest}, Nil{}, Equal.sym(H.Mem(), Nil{}, Con{w, rest}, e))
    case 1n+(+j) Con{+x, +xs}:
      drop.head(j, xs, w, rest, e)

def Tail(m: H.Mem()) -> H.Mem():
  match m:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def drop.next(i: Nat, m: H.Mem()) -> {Drop(1n+i, m) == Tail(Drop(i, m)) : H.Mem()}:
  match i m:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+j Con{_, +rest}:
      drop.next(j, rest)

def next(+i: Nat, +ps: Froms(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +nw: H.Mem(), +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +b: Nat, +fq: Wa.Fits16(q), +e: Wa.Pages(v, q), +h: Lw.Words(m, n, ms, v, 1, 0n), +li: Gc.Le(1n+i, Q.times2(13n, q)), +en: {nw == S.Puts.on(Copies(ps, m, b), m) : H.Mem()}, +g: Gets(ps, m, nw, b), +t: Twos(ps, v, u, q, b),
    o: Gc.Alt(Gc.And(Gc.Le(b, i), Gc.Le(1n+i, Nat.add(List.length(&2, Nat, ps), b))), Gc.And(Wa.Miss(Copies(ps, m, b), i), Half.same(v, u, i, i)))) -> Here(i, n, ms, nw, u):
  match o:
    case Inl{(+l1, +l2)}:
      copy(ps, n, ms, m, nw, v, u, q, b, i, fq, e, h, l1, l2, g, t)
    case Inr{(mi, s)}:
      %Equal.sym(Nt.Wd, Nt.Mem.get(nw, i), Nt.Mem.get(m, i), (%Equal.sym(H.Mem(), nw, S.Puts.on(Copies(ps, m, b), m), en) : {Nt.Mem.get(_, i) == Nt.Mem.get(m, i) : Nt.Wd}; Wa.get.other(Copies(ps, m, b), m, i, mi))) : Lw.Has(n, ms, _, u, 1, i)
      has.copy(n, ms, Nt.Mem.get(m, i), v, u, i, i, s, word.at(m, n, ms, v, q, i, fq, e, li, h))

def fill(ws: H.Mem(), k: Nat, +i: Nat, +ps: Froms(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +nw: H.Mem(), +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +b: Nat, +fq: Wa.Fits16(q), +e: Wa.Pages(v, q), +h: Lw.Words(m, n, ms, v, 1, 0n), +en: {nw == S.Puts.on(Copies(ps, m, b), m) : H.Mem()}, +g: Gets(ps, m, nw, b), +t: Twos(ps, v, u, q, b),
    +d: {Drop(i, nw) == ws : H.Mem()}, +lk: Gc.Le(Nv.Wds.length(ws), k), +li: Gc.Le(Nat.add(k, i), Q.times2(13n, q)), o: Off(k, ps, m, v, u, i, b)) -> Lw.Words(ws, n, ms, u, 1, i):
  match ws k o:
    case Nil{} _ _:
      Unit{}
    case Con{+w, +rest} 0n _:
      K.ff(Lw.Words(Con{w, rest}, n, ms, u, 1, i), lk)
    case Con{+w, +rest} 1n+(+j) Tuple{a, more}:
      ((%Equal.sym(Nt.Wd, w, Nt.Mem.get(nw, i), drop.head(i, nw, w, rest, d)) : Lw.Has(n, ms, _, u, 1, i); next(i, ps, n, ms, m, nw, v, u, q, b, fq, e, h, Li.le([i, j, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (li, Unit{}), {==}), en, g, t, a)),
        fill(rest, j, 1n+i, ps, n, ms, m, nw, v, u, q, b, fq, e, h, en, g, t, Equal.trans(H.Mem(), Drop(1n+i, nw), Tail(Drop(i, nw)), rest, drop.next(i, nw), (%Equal.sym(H.Mem(), Drop(i, nw), Con{w, rest}, d) : {Tail(_) == rest : H.Mem()}; {==})), lk, Wa.up(z => Gc.Le(z, Q.times2(13n, q)), j, i, li), more))

# a write inside of the buffer makes the list no longer than it
def set.fits(ws: H.Mem(), k: Nat, +w: Nt.Wd, p: Nat, h: Gc.Le(Nv.Wds.length(ws), p), hk: Gc.Le(1n+k, p)) -> Gc.Le(Nv.Wds.length(Nt.Wds.set(ws, k, w)), p):
  match ws k p:
    case Nil{} +j 0n:
      K.ff(Gc.Le(Nv.Wds.length(Nt.Wds.set(Nil{}, j, w)), 0n), hk)
    case Con{+x, +rest} +j 0n:
      K.ff(Gc.Le(Nv.Wds.length(Nt.Wds.set(Con{x, rest}, j, w)), 0n), h)
    case Nil{} 0n 1n+(+r):
      K.le.of_zero(r)
    case Nil{} 1n+(+j) 1n+(+r):
      set.fits(Nil{}, j, w, r, K.le.of_zero(r), hk)
    case Con{_, +rest} 0n 1n+(+r):
      h
    case Con{_, +rest} 1n+(+j) 1n+(+r):
      set.fits(rest, j, w, r, h, hk)

def puts.fit(ps: Froms(), +m: H.Mem(), +m1: H.Mem(), +b: Nat, +p: Nat, h: Gc.Le(Nv.Wds.length(m1), p), +hb: Gc.Le(Nat.add(List.length(&2, Nat, ps), b), p)) -> Gc.Le(Nv.Wds.length(S.Puts.on(Copies(ps, m, b), m1)), p):
  match ps:
    case Nil{}:
      h
    case Con{+a, +rest}:
      puts.fit(rest, m, Nt.Wds.set(m1, b, Nt.Mem.get(m, a)), 1n+b, p, set.fits(m1, b, Nt.Mem.get(m, a), p, h, Li.le([List.length(&2, Nat, rest), b, p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (hb, Unit{}), {==})), Wa.up(z => Gc.Le(z, p), List.length(&2, Nat, rest), b, hb))

# LAW: THE BUFFER THEN HOLDS THE MEMORY WITH THE COPIES. v: the buffers before, u: after
def memory(+ps: Froms(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +b: Nat, +fq: Wa.Fits16(q), +e: Wa.Pages(v, q), +h: Lw.Words(m, n, ms, v, 1, 0n), +hb: Gc.Le(Nat.add(List.length(&2, Nat, ps), b), Q.times2(13n, q)), +t: Twos(ps, v, u, q, b), o: Off(Q.times2(13n, q), ps, m, v, u, 0n, b)) -> Lw.Words(S.Puts.on(Copies(ps, m, b), m), n, ms, u, 1, 0n):
  +nw = {S.Puts.on(Copies(ps, m, b), m) : H.Mem()}
  fill(nw, Q.times2(13n, q), 0n, ps, n, ms, m, nw, v, u, q, b, fq, e, h, {==}, gets(ps, m, m, b), t, {==}, puts.fit(ps, m, m, b, Q.times2(13n, q), Wa.long(m, n, ms, v, q, fq, e, h), hb), Wa.at.zero(z => Gc.Le(z, Q.times2(13n, q)), Q.times2(13n, q), K.le.refl(Q.times2(13n, q))), o)
