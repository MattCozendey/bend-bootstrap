# The forks that a lane noted, as words of the memory at the next call
# =====================================================================
#
# The walk of the state keeps the words of the watched frames as they were at the last call (N.Notes.kept): the slice has the pointers to the forks that were noted since, and how many there are now. LEMMA notes: these are words of the
# memory too, when the lane pushed the forks on its way to this call. The new memory differs from that of the walk in the list only.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_topped.bend as Td
import ./lanes_note_law.bend as Nl
import ./lanes_note_run.bend as Nr

def Mem() -> Data:
  List<&2, Nt.Wd>

def Noteds() -> Data:
  List<&2, S.Noted>

def Puts() -> Data:
  List<&2, S.Put>

def T(+q: Nat) -> Nat:
  Q.times2(13n, q)

def Halfs.len(ys: N.Halfs()) -> Nat:
  List.length(&2, N.Half, ys)

def Count(zs: Noteds()) -> Nat:
  List.length(&2, S.Noted, zs)

# The words of the forks
# ----------------------

# the word of the frame on the frames fs, among d that w has
def Ptr(+d: Nat, +m: Mem(), +w: Nt.Wd, +fs: S.Frames()) -> Nt.Wd:
  N.Frame.down(Nat.sub(d, 1n+List.length(&2, Fl.Frame, fs)), m, w)

# the halves ys are the words of zs
def Heads(ys: N.Halfs(), zs: Noteds(), +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd) -> Data:
  match ys zs:
    case Nil{} Nil{}:
      Unit
    case Con{N.Half{+lo, +hi}, rest} Con{S.Noted{_, +fs}, more}:
      Gc.And(Lw.Is(n, ms, Ptr(d, m, w, fs), lo, hi), Heads(rest, more, n, ms, d, m, w))
    case _ _:
      Empty

def Ptrs(zs: Noteds(), +a: Nat, +d: Nat, +m: Mem(), +w: Nt.Wd) -> Puts():
  match zs:
    case Nil{}:
      Nil{}
    case Con{S.Noted{_, +fs}, more}:
      Con{S.Put{a, Ptr(d, m, w, fs)}, Ptrs(more, 1n+a, d, m, w)}

# the words from a on in k are those of zs
def Listed(zs: Noteds(), +k: Mem(), +a: Nat, +d: Nat, +m: Mem(), +w: Nt.Wd) -> Data:
  match zs:
    case Nil{}:
      Unit
    case Con{S.Noted{_, +fs}, more}:
      Gc.And({Nt.Mem.get(k, a) == Ptr(d, m, w, fs) : Nt.Wd}, Listed(more, k, 1n+a, d, m, w))

# One word of two halves
# ----------------------

def Two(+a: Nat, +lo: U32, +hi: U32) -> St.Stores():
  Nr.Cs2(lo, hi, Ls.At(a))

def there(+v: Mm.Buffers, +a: Nat, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(1n+a, T(q)), +lo: U32, +hi: U32) -> St.There(Two(a, lo, hi), v):
  +one = Rf.buf.in.slot(v, 1, q, a, pg, fq, le)
  +p = {Ls.At(a) : U32}
  (K.p2.snd(W.In(v, 1, p), W.In(v, 1, U32.add(p, 1)), one), (K.p2.fst(W.In(v, 1, p), W.In(v, 1, U32.add(p, 1)), one), Unit{}))

def first.write(+v: Mm.Buffers, +a: Nat, +lo: U32, +hi: U32, h: W.In(v, 1, Ls.At(a))) -> {N.Note.put(a, 0, lo, v) == Some{St.After([St.Store{1, Ls.At(a), lo}], v)} : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(U32, U32.add(Ls.At(a), 0), Ls.At(a), Gr.zero(Ls.At(a))) : {Me.Write(v, 1, _, lo) == Some{St.After([St.Store{1, Ls.At(a), lo}], v)} : Maybe<&2, Mm.Buffers>}
  St.do.is(v, 1, Ls.At(a), lo, h)

def both.write(+v: Mm.Buffers, +a: Nat, +lo: U32, +hi: U32, +i0: W.In(v, 1, Ls.At(a)), +i1: W.In(v, 1, U32.add(Ls.At(a), 1))) -> {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, N.Note.put(a, 0, lo, v), w => N.Note.put(a, 1, hi, w)) == Some{St.After(Two(a, lo, hi), v)} : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(Maybe<&2, Mm.Buffers>, N.Note.put(a, 0, lo, v), Some{St.After([St.Store{1, Ls.At(a), lo}], v)}, first.write(v, a, lo, hi, i0)) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, w => N.Note.put(a, 1, hi, w)) == Some{St.After(Two(a, lo, hi), v)} : Maybe<&2, Mm.Buffers>}
  St.write([St.Store{1, Ls.At(a), lo}], v, 1, U32.add(Ls.At(a), 1), hi, (i0, Unit{}), i1)

def word(+m: Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +a: Nat, +q: Nat, +lo: U32, +hi: U32, +w: Nt.Wd, +le: Gc.Le(1n+a, T(q)), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +hw: Lw.Is(n, ms, w, lo, hi), +x: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Words(Nt.Wds.set(m, a, w), n, ms, St.After(Two(a, lo, hi), v), 1, 0n):
  +p = Ls.At(a)
  +cs = {Two(a, lo, hi) : St.Stores()}
  +t = {there(v, a, q, fq, pg, le, lo, hi) : St.There(cs, v)}
  +u = St.After(cs, v)
  +n2 = Q.eq.sym(p, U32.add(p, 1), False{}, Ls.at.ne.next(a, Wa.fits31(a, q, fq, Wa.before(a, T(q), le))))
  Wa.put(m, a, n, ms, cs, v, q, w, t, fq, pg, (({==}, Inr{{==}}), (({==}, Inl{{==}}), Unit{})), le,
    (lo, (hi, (hw, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, p), St.Get(cs, v, 1, p), Some{lo}, St.get(cs, v, 1, p, t), Nl.first(lo, hi, p, v, n2)), Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, U32.add(p, 1)), St.Get(cs, v, 1, U32.add(p, 1)), Some{hi}, St.get(cs, v, 1, U32.add(p, 1), t), Nl.second(lo, hi, p, v)))))), x)

def pages.after(+cs: St.Stores(), +v: Mm.Buffers, +q: Nat, t: St.There(cs, v), pg: Wa.Pages(v, q)) -> Wa.Pages(St.After(cs, v), q):
  Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, v), 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, St.after.size(cs, v, 1, t), pg)

# The slice v has the words of k, and q pages
def Real(+k: Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat) -> Data:
  Gc.And(Lw.Words(k, n, ms, v, 1, 0n), Wa.Pages(v, q))

def one.more(+k: Nat, +a: Nat, +t: Nat, h: Gc.Le(Nat.add(1n+k, a), t)) -> Gc.Le(1n+a, t):
  K.le.trans(1n+a, Nat.add(1n+k, a), t, Li.le([a, k], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), h)

def next.more(+k: Nat, +a: Nat, +t: Nat, h: Gc.Le(Nat.add(1n+k, a), t)) -> Gc.Le(Nat.add(k, 1n+a), t):
  %Equal.sym(Nat, Nat.add(k, 1n+a), 1n+Nat.add(k, a), K.add.succ(k, a)) : Gc.Le(_, t)
  h

def halves(ys: N.Halfs(), zs: Noteds(), +a: Nat, +q: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, +k: Mem(), +v: Mm.Buffers, +t: Mm.Buffers, h: Heads(ys, zs, n, ms, d, m, w), +e: {N.Halves.put(ys, a, Some{v}) == Some{t} : Maybe<&2, Mm.Buffers>}, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q),
  +le: Gc.Le(Nat.add(Halfs.len(ys), a), T(q)), x: Lw.Words(k, n, ms, v, 1, 0n)) -> Real(S.Puts.on(Ptrs(zs, a, d, m, w), k), n, ms, t, q):
  match ys zs h:
    case Nil{} Nil{} _:
      %K.some.inj(Mm.Buffers, v, t, e) : Real(k, n, ms, _, q)
      (x, pg)
    case Con{N.Half{+lo, +hi}, +rest} Con{S.Noted{_, +fs}, +more} Tuple{+hw, r}:
      +l1 = one.more(Halfs.len(rest), a, T(q), le)
      +i = {Rf.buf.in.slot(v, 1, q, a, pg, fq, l1) : K.P2(W.In(v, 1, Ls.At(a)), W.In(v, 1, U32.add(Ls.At(a), 1)))}
      +v1 = {St.After(Two(a, lo, hi), v) : Mm.Buffers}
      halves(rest, more, 1n+a, q, n, ms, d, m, w, Nt.Wds.set(k, a, Ptr(d, m, w, fs)), v1, t, r,
        (%both.write(v, a, lo, hi, K.p2.fst(W.In(v, 1, Ls.At(a)), W.In(v, 1, U32.add(Ls.At(a), 1)), i), K.p2.snd(W.In(v, 1, Ls.At(a)), W.In(v, 1, U32.add(Ls.At(a), 1)), i)) : {N.Halves.put(rest, 1n+a, _) == Some{t} : Maybe<&2, Mm.Buffers>}; e),
        fq, pages.after(Two(a, lo, hi), v, q, there(v, a, q, fq, pg, l1, lo, hi), pg), next.more(Halfs.len(rest), a, T(q), le), word(k, n, ms, v, a, q, lo, hi, Ptr(d, m, w, fs), l1, fq, pg, hw, x))
    case Nil{} Con{_, _} e1:
      match e1:
    case Con{N.Half{_, _}, _} Nil{} e1:
      match e1:

# One number more
# ---------------

def num(+k: Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +t: Mm.Buffers, +a: Nat, +q: Nat, +old: Nat, +x: Nat, +fq: Wa.Fits16(q), +le: Gc.Le(1n+a, T(q)), +sm: Gc.Le(x, 24n), +o: {Nt.Mem.get(k, a) == Nt.Wd.num{old} : Nt.Wd}, +e: {N.Note.put(a, 0, U32.from_nat(x), v) == Some{t} : Maybe<&2, Mm.Buffers>}, h: Real(k, n, ms, v, q)) -> Real(Nt.Wds.set(k, a, Nt.Wd.num{x}), n, ms, t, q):
  match h:
    case Tuple{+ws, +pg}:
      +i = Td.slot(v, a, q, fq, pg, le)
      +e1 = {first.write(v, a, U32.from_nat(x), 0, i) : {N.Note.put(a, 0, U32.from_nat(x), v) == Some{St.After([St.Store{1, Ls.At(a), U32.from_nat(x)}], v)} : Maybe<&2, Mm.Buffers>}}
      %K.some.inj(Mm.Buffers, St.After([St.Store{1, Ls.At(a), U32.from_nat(x)}], v), t, Equal.trans(Maybe<&2, Mm.Buffers>, Some{St.After([St.Store{1, Ls.At(a), U32.from_nat(x)}], v)}, N.Note.put(a, 0, U32.from_nat(x), v), Some{t}, Equal.sym(Maybe<&2, Mm.Buffers>, N.Note.put(a, 0, U32.from_nat(x), v), Some{St.After([St.Store{1, Ls.At(a), U32.from_nat(x)}], v)}, e1), e)) :
        Real(Nt.Wds.set(k, a, Nt.Wd.num{x}), n, ms, _, q)
      (Td.put(k, a, old, x, n, ms, v, q, fq, pg, le, Td.small(x, sm), o, ws), pages.after([St.Store{1, Ls.At(a), U32.from_nat(x)}], v, q, (i, Unit{}), pg))

# What is written, and where
# --------------------------

def Snoc(+vs: Puts(), +p: S.Put) -> Puts():
  List.append(&2, S.Put, vs, [p])

def on.snoc(vs: Puts(), +a: Nat, +x: Nt.Wd, +m: Mem()) -> {S.Puts.on(Snoc(vs, S.Put{a, x}), m) == Nt.Wds.set(S.Puts.on(vs, m), a, x) : Mem()}:
  match vs:
    case Nil{}:
      {==}
    case Con{S.Put{+b, +y}, +rest}:
      on.snoc(rest, a, x, Nt.Wds.set(m, b, y))

def in.snoc(vs: Puts(), +a: Nat, +x: Nt.Wd, +ls: List<&2, Gc.Spot>, h: S.Puts.in(vs, ls), +i: S.In(ls, a, 1n)) -> S.Puts.in(Snoc(vs, S.Put{a, x}), ls):
  match vs h:
    case Nil{} _:
      (i, Unit{})
    case Con{S.Put{+b, +y}, +rest} Tuple{g, r}:
      (g, in.snoc(rest, a, x, ls, r, i))

def miss.snoc(vs: Puts(), +a: Nat, +x: Nt.Wd, +b: Nat, h: Wa.Miss(vs, b), +i: {Nat.is_eq(a, b) == False{} : Bool}) -> Wa.Miss(Snoc(vs, S.Put{a, x}), b):
  match vs h:
    case Nil{} _:
      (i, Unit{})
    case Con{S.Put{+c, +y}, +rest} Tuple{g, r}:
      (g, miss.snoc(rest, a, x, b, r, i))

# a is none of the n numbers from b on
def Off(n: Nat, +a: Nat, +b: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And({Nat.is_eq(a, b) == False{} : Bool}, Off(p, a, 1n+b))

def misses.snoc(n: Nat, +vs: Puts(), +a: Nat, +x: Nt.Wd, +b: Nat, h: Wa.Misses(n, vs, b), i: Off(n, a, b)) -> Wa.Misses(n, Snoc(vs, S.Put{a, x}), b):
  match n h i:
    case 0n _ _:
      Unit{}
    case 1n+(+p) Tuple{g, r} Tuple{j, s}:
      (miss.snoc(vs, a, x, b, g, j), misses.snoc(p, vs, a, x, 1n+b, r, s))

def off.low(n: Nat, +a: Nat, +b: Nat, +l: Gc.Le(1n+a, b)) -> Off(n, a, b):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (K.lt.ne(a, b, K.le.lt(a, b, l)), off.low(p, a, 1n+b, K.le.trans(1n+a, b, 1n+b, l, K.le.right(1n, b))))

def off.high(n: Nat, +a: Nat, +b: Nat, +l: Gc.Le(Nat.add(n, b), a)) -> Off(n, a, b):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Wa.ne.above(b, a, one.more(p, b, a, l)), off.high(p, a, 1n+b, next.more(p, b, a, l)))

# what is before the list, or behind it, no pointer meets
def ptrs.miss(zs: Noteds(), +a: Nat, +d: Nat, +m: Mem(), +w: Nt.Wd, +b: Nat, +l: Gc.Le(1n+b, a)) -> Wa.Miss(Ptrs(zs, a, d, m, w), b):
  match zs:
    case Nil{}:
      Unit{}
    case Con{S.Noted{_, +fs}, +more}:
      (Wa.ne.above(b, a, l), ptrs.miss(more, 1n+a, d, m, w, b, K.le.trans(1n+b, a, 1n+a, l, K.le.right(1n, a))))

def ptrs.over(zs: Noteds(), +a: Nat, +d: Nat, +m: Mem(), +w: Nt.Wd, +b: Nat, +l: Gc.Le(Nat.add(Count(zs), a), b)) -> Wa.Miss(Ptrs(zs, a, d, m, w), b):
  match zs:
    case Nil{}:
      Unit{}
    case Con{S.Noted{_, +fs}, +more}:
      (K.lt.ne(a, b, K.le.lt(a, b, one.more(Count(more), a, b, l))), ptrs.over(more, 1n+a, d, m, w, b, next.more(Count(more), a, b, l)))

def ptrs.misses(n: Nat, +zs: Noteds(), +a: Nat, +d: Nat, +m: Mem(), +w: Nt.Wd, +b: Nat, +l: Gc.Le(Nat.add(n, b), a)) -> Wa.Misses(n, Ptrs(zs, a, d, m, w), b):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (ptrs.miss(zs, a, d, m, w, b, one.more(p, b, a, l)), ptrs.misses(p, zs, a, d, m, w, 1n+b, next.more(p, b, a, l)))

def ptrs.in(zs: Noteds(), +a: Nat, +d: Nat, +m: Mem(), +w: Nt.Wd, +x: Nat, +k: Nat, +lo: Gc.Le(x, a), +hi: Gc.Le(Nat.add(Count(zs), a), Nat.add(k, x))) -> S.Puts.in(Ptrs(zs, a, d, m, w), [Gc.Spot{x, k}]):
  match zs:
    case Nil{}:
      Unit{}
    case Con{S.Noted{_, +fs}, +more}:
      (Inl{(lo, one.more(Count(more), a, Nat.add(k, x), hi))}, ptrs.in(more, 1n+a, d, m, w, x, k, K.le.trans(x, a, 1n+a, lo, K.le.right(1n, a)), next.more(Count(more), a, Nat.add(k, x), hi)))

def ptrs.listed(zs: Noteds(), +a: Nat, +d: Nat, +m: Mem(), +w: Nt.Wd, +k: Mem()) -> Listed(zs, S.Puts.on(Ptrs(zs, a, d, m, w), k), a, d, m, w):
  match zs:
    case Nil{}:
      Unit{}
    case Con{S.Noted{_, +fs}, +more}:
      +x = Ptr(d, m, w, fs)
      +k1 = {Nt.Wds.set(k, a, x) : Mem()}
      (Equal.trans(Nt.Wd, Nt.Mem.get(S.Puts.on(Ptrs(more, 1n+a, d, m, w), k1), a), Nt.Mem.get(k1, a), x, Wa.get.other(Ptrs(more, 1n+a, d, m, w), k1, a, ptrs.miss(more, 1n+a, d, m, w, a, K.le.refl(1n+a))), M.get.same(k, a, x)), ptrs.listed(more, 1n+a, d, m, w, k1))

def listed.set(zs: Noteds(), +k: Mem(), +a: Nat, +d: Nat, +m: Mem(), +w: Nt.Wd, +b: Nat, +x: Nt.Wd, o: Off(Count(zs), b, a), h: Listed(zs, k, a, d, m, w)) -> Listed(zs, Nt.Wds.set(k, b, x), a, d, m, w):
  match zs o h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Noted{_, +fs}, +more} Tuple{ne, os} Tuple{e, r}:
      (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(k, b, x), a), Nt.Mem.get(k, a), Ptr(d, m, w, fs), M.get.other(k, b, a, x, ne), e), listed.set(more, k, 1n+a, d, m, w, b, x, os, r))

def heads.len(ys: N.Halfs(), zs: Noteds(), +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, h: Heads(ys, zs, n, ms, d, m, w)) -> {Halfs.len(ys) == Count(zs) : Nat}:
  match ys zs h:
    case Nil{} Nil{} _:
      {==}
    case Con{N.Half{_, _}, +rest} Con{S.Noted{_, +fs}, +more} Tuple{_, r}:
      Equal.cong(Nat, Nat, z => 1n+z, Halfs.len(rest), Count(more), heads.len(rest, more, n, ms, d, m, w, r))
    case Nil{} Con{_, _} e1:
      match e1:
    case Con{N.Half{_, _}, _} Nil{} e1:
      match e1:

# The list of a lane
# ------------------

# k is m, but for the list of the space s: it has the n frames that it had, and behind them zs, and how many it has now. The slice t has the words of k
def Done.at(+vs: Puts(), +k: Mem(), +zs: Noteds(), +c: Nat, +s: S.Space, +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, +t: Mm.Buffers, +q: Nat) -> Data:
  Gc.And(Gc.And({k == S.Puts.on(vs, m) : Mem()}, Gc.And(S.Puts.in(vs, Wa.Area(s)), Wa.Misses(c, vs, S.Space.watch(s, 0n)))), Gc.And(Listed(zs, k, S.Space.watch(s, c), d, m, w), Gc.And(N.Room.now(k, s, Nat.add(c, Count(zs))), Real(k, n, ms, t, q))))

def Done(+zs: Noteds(), +c: Nat, +s: S.Space, +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, +t: Mm.Buffers, +q: Nat) -> Data:
  Hp.Ex(Puts(), vs => Hp.Ex(Mem(), k => Done.at(vs, k, zs, c, s, n, ms, d, m, w, t, q)))

def Sp(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay) -> S.Space:
  S.Space{start, lim, Nat.add(960n, b), old, r, y}

def in.list(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +a: Nat, +lo: Gc.Le(b, a), +hi: Gc.Le(1n+a, Nat.add(960n, b))) -> S.In(Wa.Area(Sp(start, lim, b, old, r, y)), a, 1n):
  %Equal.sym(Nat, Nat.sub(b, 0n), b, K.sub.zero(b)) : Gc.Alt(Gc.And(Gc.Le(_, a), Gc.Le(1n+a, Nat.add(960n, _))), Empty)
  Inl{(lo, hi)}

def ptrs.area(zs: Noteds(), +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +a: Nat, +d: Nat, +m: Mem(), +w: Nt.Wd, +lo: Gc.Le(b, a), +hi: Gc.Le(Nat.add(Count(zs), a), Nat.add(960n, b))) -> S.Puts.in(Ptrs(zs, a, d, m, w), Wa.Area(Sp(start, lim, b, old, r, y))):
  match zs:
    case Nil{}:
      Unit{}
    case Con{S.Noted{_, +fs}, +more}:
      (in.list(start, lim, b, old, r, y, a, lo, one.more(Count(more), a, Nat.add(960n, b), hi)), ptrs.area(more, start, lim, b, old, r, y, 1n+a, d, m, w, K.le.trans(b, a, 1n+a, lo, K.le.right(1n, a)), next.more(Count(more), a, Nat.add(960n, b), hi)))

def bound(x: Maybe<&2, Mm.Buffers>, +a: Nat, +i: U32, +t: Mm.Buffers, e: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, x, u => N.Note.put(a, 0, i, u)) == Some{t} : Maybe<&2, Mm.Buffers>}) -> Hp.Ex(Mm.Buffers, u => Gc.And({x == Some{u} : Maybe<&2, Mm.Buffers>}, {N.Note.put(a, 0, i, u) == Some{t} : Maybe<&2, Mm.Buffers>})):
  match x:
    case None{}:
      K.none.some(Mm.Buffers, Hp.Ex(Mm.Buffers, u => Gc.And({None{} == Some{u} : Maybe<&2, Mm.Buffers>}, {N.Note.put(a, 0, i, u) == Some{t} : Maybe<&2, Mm.Buffers>})), t, e)
    case Some{+u}:
      (u, ({==}, e))

# the word that counts them
def head(+b: Nat) -> {Nat.sub(1n+Nat.add(b, 0n), 1n) == b : Nat}:
  %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : {Nat.sub(_, 0n) == b : Nat}
  K.sub.zero(b)

def first(+b: Nat) -> {1n+Nat.add(b, 0n) == 1n+b : Nat}:
  Equal.cong(Nat, Nat, z => 1n+z, Nat.add(b, 0n), b, K.add.zero(b))

# a number in the list
def wrote(+vs: Puts(), +k: Mem(), +zs: Noteds(), +c: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +d: Nat, +m: Mem(), +w: Nt.Wd, +a: Nat, +x: Nt.Wd, +lo: Gc.Le(b, a), +hi: Gc.Le(1n+a, Nat.add(960n, b)), +o1: Off(c, a, 1n+Nat.add(b, 0n)), +o2: Off(Count(zs), a, 1n+Nat.add(b, c)),
  h: Gc.And({k == S.Puts.on(vs, m) : Mem()}, Gc.And(S.Puts.in(vs, Wa.Area(Sp(start, lim, b, old, r, y))), Wa.Misses(c, vs, 1n+Nat.add(b, 0n)))), l: Listed(zs, k, 1n+Nat.add(b, c), d, m, w)) ->
  Gc.And(Gc.And({Nt.Wds.set(k, a, x) == S.Puts.on(Snoc(vs, S.Put{a, x}), m) : Mem()}, Gc.And(S.Puts.in(Snoc(vs, S.Put{a, x}), Wa.Area(Sp(start, lim, b, old, r, y))), Wa.Misses(c, Snoc(vs, S.Put{a, x}), 1n+Nat.add(b, 0n)))), Listed(zs, Nt.Wds.set(k, a, x), 1n+Nat.add(b, c), d, m, w)):
  match h:
    case Tuple{+e, Tuple{i, j}}:
      (((%Equal.sym(Mem(), k, S.Puts.on(vs, m), e) : {Nt.Wds.set(_, a, x) == S.Puts.on(Snoc(vs, S.Put{a, x}), m) : Mem()}; Equal.sym(Mem(), S.Puts.on(Snoc(vs, S.Put{a, x}), m), Nt.Wds.set(S.Puts.on(vs, m), a, x), on.snoc(vs, a, x, m))),
        (in.snoc(vs, a, x, Wa.Area(Sp(start, lim, b, old, r, y)), i, in.list(start, lim, b, old, r, y, a, lo, hi)), misses.snoc(c, vs, a, x, 1n+Nat.add(b, 0n), j, o1))), listed.set(zs, k, 1n+Nat.add(b, c), d, m, w, a, x, o2, l))

def misses.nil(c: Nat, +a: Nat) -> Wa.Misses(c, Nil{}, a):
  match c:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Unit{}, misses.nil(p, 1n+a))

def none(+c: Nat, +s: S.Space, +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, +v: Mm.Buffers, +q: Nat, rm: N.Room.now(m, s, c), +r: Real(m, n, ms, v, q)) -> Done(Nil{}, c, s, n, ms, d, m, w, v, q):
  (Nil{}, (m, (({==}, (Unit{}, misses.nil(c, S.Space.watch(s, 0n)))), (Unit{}, ((%Equal.sym(Nat, Nat.add(c, 0n), c, K.add.zero(c)) : N.Room.now(m, s, _); rm), r)))))

# where the words of the list are
def in.first(+b: Nat, +c: Nat) -> Gc.Le(b, 1n+Nat.add(b, c)):
  Li.le([b, c], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==})

def in.last(+b: Nat, +c: Nat, +j: Nat, +l: Gc.Le(Nat.add(c, j), 24n)) -> Gc.Le(Nat.add(j, 1n+Nat.add(b, c)), Nat.add(960n, b)):
  Li.le([b, c, j], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.k{24n}}], Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (l, Unit{}), {==})

def in.late(+b: Nat, +c: Nat, +j: Nat, +l: Gc.Le(Nat.add(c, j), 24n)) -> Gc.Le(Nat.add(j, 1n+Nat.add(b, c)), 1n+Nat.add(b, 958n)):
  Li.le([b, c, j], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.k{24n}}], Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, (l, Unit{}), {==})

def low.late(+b: Nat, +c: Nat, +j: Nat, +l: Gc.Le(Nat.add(c, j), 24n)) -> Gc.Le(Nat.add(c, 1n+Nat.add(b, 0n)), 1n+Nat.add(b, 958n)):
  Li.le([b, c, j], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.k{24n}}], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, (l, Unit{}), {==})

def low.first(+b: Nat, +c: Nat) -> Gc.Le(Nat.add(c, 1n+Nat.add(b, 0n)), 1n+Nat.add(b, c)):
  Li.le([b, c], [], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==})

def head.in(+b: Nat) -> Gc.Le(1n+b, Nat.add(960n, b)):
  Li.le([b], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==})

def head.low(+b: Nat, +c: Nat) -> Gc.Le(1n+b, 1n+Nat.add(b, c)):
  Li.le([b, c], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==})

def late.in(+b: Nat) -> Gc.Le(1n+(1n+Nat.add(b, 958n)), Nat.add(960n, b)):
  Li.le([b], [], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{958n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==})

def done.of(+vs: Puts(), +k: Mem(), +zs: Noteds(), +c: Nat, +s: S.Space, +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, +t: Mm.Buffers, +q: Nat, h: Gc.And(Gc.And({k == S.Puts.on(vs, m) : Mem()}, Gc.And(S.Puts.in(vs, Wa.Area(s)), Wa.Misses(c, vs, S.Space.watch(s, 0n)))), Listed(zs, k, S.Space.watch(s, c), d, m, w)),
  rm: N.Room.now(k, s, Nat.add(c, Count(zs))), r: Real(k, n, ms, t, q)) -> Done(zs, c, s, n, ms, d, m, w, t, q):
  match h:
    case Tuple{a, l}:
      (vs, (k, (a, (l, (rm, r)))))

# how many frames there are now
def count.room(+k: Mem(), +k2: Mem(), +b: Nat, +c: Nat, +c2: Nat, +x: Nat, +e1: {k2 == Nt.Wds.set(k, b, Nt.Wd.num{c2}) : Mem()}, +e2: {Nt.Mem.get(k, 1n+Nat.add(b, 958n)) == Nt.Wd.num{x} : Nt.Wd}, +lx: Gc.Le(x, 24n), +l2: Gc.Le(c2, 24n)) ->
  Gc.And({Nt.Mem.get(k2, Nat.sub(1n+Nat.add(b, 0n), 1n)) == Nt.Wd.num{c2} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(k2, 1n+Nat.add(b, 958n)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c2, 24n))))):
  %Equal.sym(Mem(), k2, Nt.Wds.set(k, b, Nt.Wd.num{c2}), e1) : Gc.And({Nt.Mem.get(_, Nat.sub(1n+Nat.add(b, 0n), 1n)) == Nt.Wd.num{c2} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(_, 1n+Nat.add(b, 958n)) == Nt.Wd.num{x} : Nt.Wd}, Gc.And(Gc.Le(x, 24n), Gc.Le(c2, 24n)))))
  ((%Equal.sym(Nat, Nat.sub(1n+Nat.add(b, 0n), 1n), b, head(b)) : {Nt.Mem.get(Nt.Wds.set(k, b, Nt.Wd.num{c2}), _) == Nt.Wd.num{c2} : Nt.Wd}; M.get.same(k, b, Nt.Wd.num{c2})),
    (x, (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(k, b, Nt.Wd.num{c2}), 1n+Nat.add(b, 958n)), Nt.Mem.get(k, 1n+Nat.add(b, 958n)), Nt.Wd.num{x}, M.get.other(k, b, 1n+Nat.add(b, 958n), Nt.Wd.num{c2}, K.lt.ne(b, 1n+Nat.add(b, 958n), K.le.lt(b, 1n+Nat.add(b, 958n), head.low(b, 958n)))), e2), (lx, l2))))

# LEMMA. one fork or more is noted
def some(+ho: N.Half, +rest: N.Halfs(), +zs: Noteds(), +c: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, +v: Mm.Buffers, +t1: Mm.Buffers, +t: Mm.Buffers, +q: Nat,
  +fq: Wa.Fits16(q), +lg: Gc.Le(Nat.add(960n, b), T(q)), +h: Heads(Con{ho, rest}, zs, n, ms, d, m, w), +few: Gc.Le(Nat.add(c, Count(zs)), 24n), rm: N.Room.now(m, Sp(start, lim, b, old, r, y), c), re: Real(m, n, ms, v, q),
  +e0: {N.Halves.put(Con{ho, rest}, 1n+Nat.add(b, c), Some{v}) == Some{t1} : Maybe<&2, Mm.Buffers>}, +e1: {N.Note.put(Nat.sub(1n+Nat.add(b, 0n), 1n), 0, Gr.U(Nat.add(c, 1n+Halfs.len(rest))), t1) == Some{t} : Maybe<&2, Mm.Buffers>}) -> Done(zs, c, Sp(start, lim, b, old, r, y), n, ms, d, m, w, t, q):
  match rm re:
    case Tuple{+g, Tuple{+x, Tuple{+gx, Tuple{+lx, _}}}} Tuple{+ws, +pg}:
      +a = {1n+Nat.add(b, c) : Nat}
      +vs = {Ptrs(zs, a, d, m, w) : Puts()}
      +k = {S.Puts.on(vs, m) : Mem()}
      +ln = {heads.len(Con{ho, rest}, zs, n, ms, d, m, w, h) : {1n+Halfs.len(rest) == Count(zs) : Nat}}
      +c2 = {Nat.add(c, Count(zs)) : Nat}
      +hi = {in.last(b, c, Count(zs), few) : Gc.Le(Nat.add(Count(zs), a), Nat.add(960n, b))}
      +r1 = {halves(Con{ho, rest}, zs, a, q, n, ms, d, m, w, m, v, t1, h, e0, fq, pg, (%Equal.sym(Nat, 1n+Halfs.len(rest), Count(zs), ln) : Gc.Le(Nat.add(_, a), T(q)); K.le.trans(Nat.add(Count(zs), a), Nat.add(960n, b), T(q), hi, lg)), ws) : Real(k, n, ms, t1, q)}
      +go = {Equal.trans(Nt.Wd, Nt.Mem.get(k, b), Nt.Mem.get(m, b), Nt.Wd.num{c}, Wa.get.other(vs, m, b, ptrs.miss(zs, a, d, m, w, b, head.low(b, c))), (%head(b) : {Nt.Mem.get(m, _) == Nt.Wd.num{c} : Nt.Wd}; g)) : {Nt.Mem.get(k, b) == Nt.Wd.num{c} : Nt.Wd}}
      +e2 = {(%Equal.sym(U32, U32.from_nat(c2), Gr.U(c2), Nm.u32.from(c2)) : {N.Note.put(b, 0, _, t1) == Some{t} : Maybe<&2, Mm.Buffers>}; %ln : {N.Note.put(b, 0, Gr.U(Nat.add(c, _)), t1) == Some{t} : Maybe<&2, Mm.Buffers>}; %head(b) : {N.Note.put(_, 0, Gr.U(Nat.add(c, 1n+Halfs.len(rest))), t1) == Some{t} : Maybe<&2, Mm.Buffers>}; e1) : {N.Note.put(b, 0, U32.from_nat(c2), t1) == Some{t} : Maybe<&2, Mm.Buffers>}}
      +r2 = {num(k, n, ms, t1, t, b, q, c, c2, fq, K.le.trans(1n+b, Nat.add(960n, b), T(q), head.in(b), lg), few, go, e2, r1) : Real(Nt.Wds.set(k, b, Nt.Wd.num{c2}), n, ms, t, q)}
      done.of(Snoc(vs, S.Put{b, Nt.Wd.num{c2}}), Nt.Wds.set(k, b, Nt.Wd.num{c2}), zs, c, Sp(start, lim, b, old, r, y), n, ms, d, m, w, t, q,
        wrote(vs, k, zs, c, start, lim, b, old, r, y, d, m, w, b, Nt.Wd.num{c2}, K.le.refl(b), head.in(b), off.low(c, b, 1n+Nat.add(b, 0n), head.low(b, 0n)), off.low(Count(zs), b, a, head.low(b, c)),
          ({==}, (ptrs.area(zs, start, lim, b, old, r, y, a, d, m, w, in.first(b, c), hi), ptrs.misses(c, zs, a, d, m, w, 1n+Nat.add(b, 0n), low.first(b, c)))), ptrs.listed(zs, a, d, m, w, m)),
        count.room(k, Nt.Wds.set(k, b, Nt.Wd.num{c2}), b, c, c2, x, {==}, Equal.trans(Nt.Wd, Nt.Mem.get(k, 1n+Nat.add(b, 958n)), Nt.Mem.get(m, 1n+Nat.add(b, 958n)), Nt.Wd.num{x}, Wa.get.other(vs, m, 1n+Nat.add(b, 958n), ptrs.over(zs, a, d, m, w, 1n+Nat.add(b, 958n), in.late(b, c, Count(zs), few))), gx), lx, few), r2)

# LEMMA. and the last word of the list is written
def late(+zs: Noteds(), +c: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, +v: Mm.Buffers, +t: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +lg: Gc.Le(Nat.add(960n, b), T(q)), +few: Gc.Le(Nat.add(c, Count(zs)), 24n), +i: U32, +li: Gc.Le(U32.to_nat(i), 24n),
  +e: {N.Note.put(1n+Nat.add(b, 958n), 0, i, v) == Some{t} : Maybe<&2, Mm.Buffers>}, h: Done(zs, c, Sp(start, lim, b, old, r, y), n, ms, d, m, w, v, q)) -> Done(zs, c, Sp(start, lim, b, old, r, y), n, ms, d, m, w, t, q):
  match h:
    case Tuple{+vs, Tuple{+k, Tuple{+w0, Tuple{+ls, Tuple{Tuple{+g, Tuple{+x, Tuple{+gx, _}}}, +re}}}}}:
      +a = {1n+Nat.add(b, 958n) : Nat}
      +z = {U32.to_nat(i) : Nat}
      +k2 = {Nt.Wds.set(k, a, Nt.Wd.num{z}) : Mem()}
      done.of(Snoc(vs, S.Put{a, Nt.Wd.num{z}}), k2, zs, c, Sp(start, lim, b, old, r, y), n, ms, d, m, w, t, q,
        wrote(vs, k, zs, c, start, lim, b, old, r, y, d, m, w, a, Nt.Wd.num{z}, in.first(b, 958n), late.in(b), off.high(c, a, 1n+Nat.add(b, 0n), low.late(b, c, Count(zs), few)), off.high(Count(zs), a, 1n+Nat.add(b, c), in.late(b, c, Count(zs), few)), w0, ls),
        (Equal.trans(Nt.Wd, Nt.Mem.get(k2, Nat.sub(1n+Nat.add(b, 0n), 1n)), Nt.Mem.get(k, Nat.sub(1n+Nat.add(b, 0n), 1n)), Nt.Wd.num{Nat.add(c, Count(zs))}, M.get.other(k, a, Nat.sub(1n+Nat.add(b, 0n), 1n), Nt.Wd.num{z}, (%Equal.sym(Nat, Nat.sub(1n+Nat.add(b, 0n), 1n), b, head(b)) : {Nat.is_eq(a, _) == False{} : Bool}; Wa.ne.above(b, a, head.low(b, 958n)))), g),
          (z, (M.get.same(k, a, Nt.Wd.num{z}), (li, few)))),
        num(k, n, ms, v, t, a, q, x, z, fq, K.le.trans(1n+a, Nat.add(960n, b), T(q), late.in(b), lg), li, gx, (%Equal.sym(U32, U32.from_nat(z), i, U.back(i)) : {N.Note.put(a, 0, _, v) == Some{t} : Maybe<&2, Mm.Buffers>}; e), re))

def more(+ho: N.Half, +rest: N.Halfs(), +zs: Noteds(), +c: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, +v: Mm.Buffers, +t: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +lg: Gc.Le(Nat.add(960n, b), T(q)), +h: Heads(Con{ho, rest}, zs, n, ms, d, m, w), +few: Gc.Le(Nat.add(c, Count(zs)), 24n),
  rm: N.Room.now(m, Sp(start, lim, b, old, r, y), c), re: Real(m, n, ms, v, q), e: Hp.Ex(Mm.Buffers, u => Gc.And({N.Halves.put(Con{ho, rest}, 1n+Nat.add(b, c), Some{v}) == Some{u} : Maybe<&2, Mm.Buffers>}, {N.Note.put(Nat.sub(1n+Nat.add(b, 0n), 1n), 0, Gr.U(Nat.add(c, 1n+Halfs.len(rest))), u) == Some{t} : Maybe<&2, Mm.Buffers>}))) ->
  Done(zs, c, Sp(start, lim, b, old, r, y), n, ms, d, m, w, t, q):
  match e:
    case Tuple{+t1, Tuple{+e0, +e1}}:
      some(ho, rest, zs, c, start, lim, b, old, r, y, n, ms, d, m, w, v, t1, t, q, fq, lg, h, few, rm, re, e0, e1)

def noted(ys: N.Halfs(), +zs: Noteds(), +c: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, +v: Mm.Buffers, +t: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +lg: Gc.Le(Nat.add(960n, b), T(q)), +h: Heads(ys, zs, n, ms, d, m, w), +few: Gc.Le(Nat.add(c, Count(zs)), 24n),
  rm: N.Room.now(m, Sp(start, lim, b, old, r, y), c), +re: Real(m, n, ms, v, q), e: {N.Notes.put(ys, c, Sp(start, lim, b, old, r, y), v) == Some{t} : Maybe<&2, Mm.Buffers>}) -> Done(zs, c, Sp(start, lim, b, old, r, y), n, ms, d, m, w, t, q):
  match ys zs h:
    case Nil{} Nil{} _:
      %K.some.inj(Mm.Buffers, v, t, e) : Done(Nil{}, c, Sp(start, lim, b, old, r, y), n, ms, d, m, w, _, q)
      none(c, Sp(start, lim, b, old, r, y), n, ms, d, m, w, v, q, rm, re)
    case Nil{} Con{_, _} x:
      match x:
    case Con{+ho, +rest} +zs +h:
      more(ho, rest, zs, c, start, lim, b, old, r, y, n, ms, d, m, w, v, t, q, fq, lg, h, few, rm, re, bound(N.Halves.put(Con{ho, rest}, 1n+Nat.add(b, c), Some{v}), Nat.sub(1n+Nat.add(b, 0n), 1n), Gr.U(Nat.add(c, 1n+Halfs.len(rest))), t, e))

# LEMMA. c: how many frames the list of the walk has. ys: the forks that the lane noted, and zs: what they are at the call whose frames w has
def notes(+ys: N.Halfs(), +zs: Noteds(), +c: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +n: Lr.Nums, +ms: Lw.Marks(), +d: Nat, +m: Mem(), +w: Nt.Wd, +v: Mm.Buffers, +t: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +lg: Gc.Le(Nat.add(960n, b), T(q)), +h: Heads(ys, zs, n, ms, d, m, w), +few: Gc.Le(Nat.add(c, Count(zs)), 24n),
  rm: N.Room.now(m, Sp(start, lim, b, old, r, y), c), +re: Real(m, n, ms, v, q), k: N.Notes.kept(ys, c, Sp(start, lim, b, old, r, y), v, t)) -> Done(zs, c, Sp(start, lim, b, old, r, y), n, ms, d, m, w, t, q):
  match k:
    case Inl{e}:
      noted(ys, zs, c, start, lim, b, old, r, y, n, ms, d, m, w, v, t, q, fq, lg, h, few, rm, re, e)
    case Inr{Tuple{+i, Tuple{+li, Tuple{+v1, Tuple{e, +e2}}}}}:
      late(zs, c, start, lim, b, old, r, y, n, ms, d, m, w, v1, t, q, fq, lg, few, i, li, e2, noted(ys, zs, c, start, lim, b, old, r, y, n, ms, d, m, w, v, v1, q, fq, lg, h, few, rm, re, e))
