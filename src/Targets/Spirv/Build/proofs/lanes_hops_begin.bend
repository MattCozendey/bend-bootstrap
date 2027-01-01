# The lane at the start of a function, when the model is there
# ============================================================
#
# For ./lanes_hops_walk.bend. The model is before the first instruction of f (At.start of ../../Link/proofs/ruled_ins_turns.bend), and the lane is like it (Alike of ./lanes_follow.bend). Then the lane is there too (Begins of ./lanes_ways.bend): what is free in control no function
# reads at its start, and how many pages there are the lane says itself (Told).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../Link/proofs/writes.bend as Lw
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Re
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_at.bend as Ca
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/lane_start.bend as Ln
import ../../Link/proofs/lane_floor.bend as Fl
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Link/proofs/ruled_keep.bend as Kq
import ../../Link/proofs/session.bend as Se
import ./lanes_mark_loop.bend as Ml
import ./lanes_follow_plain.bend as Fp
import ./lanes_follow_any.bend as Fa
import ./lanes_lists.bend as Lis
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_steps.bend as Ss
import ./lanes_scans.bend as Sc
import ./lanes_follow.bend as F
import ./lanes_follow_far.bend as Ff
import ./lanes_like.bend as L
import ./lanes_one.bend as Oe
import ./lanes_like_host.bend as Lh
import ./lanes_done_grow.bend as Dg
import ./lanes_ways.bend as Wy
import ./lanes_zero_host.bend as Zh

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(+b: Bool) -> Data:
  {b == True{} : Bool}

def Ws() -> Data:
  List<&2, Nt.Wd>

# Control
# -------

# m: control of the model, and v that of the lane. What is not free is the same
def Ctl(+two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(L.Words(two, a, w, m, v), Gc.And({W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}))

def read(+two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, c: Ctl(two, a, w, m, v), +j: U32, +x: U32, +o: Ff.Off(j, a, w), +r: {Me.Read(m, 0, j) == Some{x} : Mu()}) -> {Me.Read(v, 0, j) == Some{x} : Mu()}:
  (ws, (em, _)) = c
  Equal.trans(Mu(), Me.Read(v, 0, j), Me.Read(m, 0, j), Some{x}, Equal.sym(Mu(), Me.Read(m, 0, j), Me.Read(v, 0, j), L.word.is(two, a, w, m, v, j, ws, em, Ss.in.some(m, 0, j, (x, r)), o)), r)

def there.in(+m: Mm.Buffers, +v: Mm.Buffers, +j: U32, +z: U32, +em: {W.Size(m, 0) == Some{z} : Mu()}, +ev: {W.Size(v, 0) == Some{z} : Mu()}, h: W.In(m, 0, j)) -> W.In(v, 0, j):
  (+n, (+e, l)) = h
  (n, (Equal.trans(Mu(), W.Size(v, 0), Some{z}, Some{n}, ev, Equal.trans(Mu(), Some{z}, W.Size(m, 0), Some{n}, Equal.sym(Mu(), W.Size(m, 0), Some{z}, em), e)), l))

# a free word is there too
def there(+two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, c: Ctl(two, a, w, m, v), +j: U32, +x: U32, +r: {Me.Read(m, 0, j) == Some{x} : Mu()}) -> Sigma<&2, &2, U32, y => {Me.Read(v, 0, j) == Some{y} : Mu()}>:
  (_, (+em, +ev)) = c
  Re.read.in(v, 0, j, there.in(m, v, j, Gr.U(Sl.Slice.size(two)), em, ev, Ss.in.some(m, 0, j, (x, r))))

def holds(+two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, w, m, v), +j: U32, +lo: U32, +hi: U32, +o: Ff.Off(j, a, w), +o1: Ff.Off(U32.add(j, 1), a, w), h: W.Holds(m, 0, j, lo, hi)) -> W.Holds(v, 0, j, lo, hi):
  (r, s) = h
  (read(two, a, w, m, v, c, j, lo, o, r), read(two, a, w, m, v, c, U32.add(j, 1), hi, o1, s))

# the slot i of control, of 64 bits, is none of the free ones
def Fine(+a: Bool, +w: Bool, +i: Nat) -> Data:
  Gc.And(Ff.Off(Ls.At(i), a, w), Ff.Off(U32.add(Ls.At(i), 1), a, w))

def has(+two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, w, m, v), +n: Lr.Nums, +x: Nt.Wd, +i: Nat, f: Fine(a, w, i), h: Ls.Has(n, x, m, 0, i)) -> Ls.Has(n, x, v, 0, i):
  (o, o1) = f
  (+lo, (+hi, (r, b))) = h
  (lo, (hi, (r, holds(two, a, w, m, v, c, Ls.At(i), lo, hi, o, o1, b))))

def fixed(+two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, w, m, v), +i: Nat, +lo: U32, +hi: U32, f: Fine(a, w, i), h: W.Holds(m, 0, Ls.At(i), lo, hi)) -> W.Holds(v, 0, Ls.At(i), lo, hi):
  (o, o1) = f
  holds(two, a, w, m, v, c, Ls.At(i), lo, hi, o, o1, h)

# a word of which nothing is known
def blank.of(+n: Lr.Nums, +v: Mm.Buffers, +i: Nat, a: Sigma<&2, &2, U32, y => {Me.Read(v, 0, Ls.At(i)) == Some{y} : Mu()}>, b: Sigma<&2, &2, U32, y => {Me.Read(v, 0, U32.add(Ls.At(i), 1)) == Some{y} : Mu()}>) -> Ls.Has(n, Ls.Blank(), v, 0, i):
  match a b:
    case Tuple{+lo, r} Tuple{+hi, s}:
      (lo, (hi, (Unit{}, (r, s))))

def blank(+two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, w, m, v), +n: Lr.Nums, +x: Nt.Wd, +i: Nat, h: Ls.Has(n, x, m, 0, i)) -> Ls.Has(n, Ls.Blank(), v, 0, i):
  (+lo, (+hi, (_, (r, s)))) = h
  blank.of(n, v, i, there(two, a, w, m, v, c, Ls.At(i), lo, r), there(two, a, w, m, v, c, U32.add(Ls.At(i), 1), hi, s))

# The registers
# -------------

def Fines(n: Nat, +a: Bool, +w: Bool, +i: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Fine(a, w, i), Fines(p, a, w, 1n+i))

def Both(+gs: Ws(), +n: Lr.Nums, +m: Mm.Buffers, +v: Mm.Buffers, +i: Nat) -> Type:
  Ls.Words(gs, n, m, 0, i) -> Ls.Words(gs, n, v, 0, i)

# at most k words, and all their slots are fine
def last(gs: Ws(), +k: Nat, +two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, w, m, v), +n: Lr.Nums, +i: Nat, +l: Gc.Le(List.length(&2, Nt.Wd, gs), k), f: Fines(k, a, w, i), h: Ls.Words(gs, n, m, 0, i)) -> Ls.Words(gs, n, v, 0, i):
  match gs k f h:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} 0n _ _:
      K.ff(Ls.Words(Con{x, rest}, n, v, 0, i), l)
    case Con{+x, +rest} 1n+(+p) Tuple{f0, fs} Tuple{b, more}:
      (has(two, a, w, m, v, c, n, x, i, f0, b), last(rest, p, two, a, w, m, v, c, n, 1n+i, l, fs, more))

# k blanks, and j fine slots behind them
def mid(gs: Ws(), k: Nat, +j: Nat, +e: Nat, +two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, w, m, v), +n: Lr.Nums, +i: Nat, +q: {Nat.add(k, i) == e : Nat}, +l: Gc.Le(List.length(&2, Nt.Wd, gs), Nat.add(k, j)), +f: Fines(j, a, w, e), b: Ls.Blanks(k, gs), h: Ls.Words(gs, n, m, 0, i)) -> Ls.Words(gs, n, v, 0, i):
  match gs k b h:
    case +gs0 0n _ +h0:
      last(gs0, j, two, a, w, m, v, c, n, i, l, (%Equal.sym(Nat, i, e, q) : Fines(j, a, w, _); f), h0)
    case Nil{} 1n+_ _ _:
      Unit{}
    case Con{+x, +rest} 1n+(+p) Tuple{+ex, more} Tuple{g, gr}:
      ((%Equal.sym(Nt.Wd, x, Ls.Blank(), ex) : Ls.Has(n, _, v, 0, i); blank(two, a, w, m, v, c, n, x, i, g)), mid(rest, p, j, e, two, a, w, m, v, c, n, 1n+i, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : {_ == e : Nat}; q), l, f, more, gr))

# k fine slots, 4 blanks, and j fine slots
def regs(gs: Ws(), k: Nat, +j: Nat, +e: Nat, +two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, w, m, v), +n: Lr.Nums, +i: Nat, +q: {Nat.add(k, i) == e : Nat}, +l: Gc.Le(List.length(&2, Nt.Wd, gs), Nat.add(k, Nat.add(4n, j))), +f: Fines(j, a, w, Nat.add(4n, e)), g: Ls.Gap(k, gs), fs: Fines(k, a, w, i), h: Ls.Words(gs, n, m, 0, i)) -> Ls.Words(gs, n, v, 0, i):
  match gs k g fs h:
    case +gs0 0n +b _ +h0:
      mid(gs0, 4n, j, Nat.add(4n, e), two, a, w, m, v, c, n, i, (%q : {Nat.add(4n, i) == Nat.add(4n, _) : Nat}; {==}), l, f, b, h0)
    case Nil{} 1n+_ _ _ _:
      Unit{}
    case Con{+x, +rest} 1n+(+p) +g0 Tuple{f0, fr} Tuple{b, more}:
      (has(two, a, w, m, v, c, n, x, i, f0, b), regs(rest, p, j, e, two, a, w, m, v, c, n, 1n+i, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : {_ == e : Nat}; q), l, f, g0, fr, more))

def front() -> @+a: Bool -> @+w: Bool -> Fines(8n, a, w, 8n):
  +a => +w => (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))

def back() -> @+a: Bool -> @+w: Bool -> Fines(12n, a, w, 20n):
  +a => +w => (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))

# LEMMA
def registers(+gs: Ws(), +two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, w, m, v), +n: Lr.Nums, r: Ls.Regs(gs), h: Ls.Words(gs, n, m, 0, 8n)) -> Ls.Words(gs, n, v, 0, 8n):
  (+l, g) = r
  regs(gs, 8n, 12n, 16n, two, a, w, m, v, c, n, 8n, {==}, l, back()(a)(w), g, front()(a)(w), h)

# The frames
# ----------

def high(+a: Bool, +w: Bool, +j: U32, +n: Nat, +e: {j == Gr.U(n) : U32}, +f: Pc.Fits(n), +l: Gc.Le(64n, n)) -> Ff.Off(j, a, w):
  Ff.far(j, a, w, (%Equal.sym(U32, j, Gr.U(n), e) : Yes(U32.is_le(64, _)); Lh.le.of.nat(64, Gr.U(n), (%Equal.sym(Nat, U32.to_nat(Gr.U(n)), n, Pc.to.u(n, f)) : Gc.Le(64n, _); l))))

def fine(+a: Bool, +w: Bool, +i: Nat, +e: Nat, +f: Pc.Fits(Nat.double(e)), +lo: Gc.Le(32n, i), +hi: Gc.Le(1n+i, e)) -> Fine(a, w, i):
  +l = {Li.le([i], [Li.Two{Li.E.k{32n}, Li.E.v{0n}}, Li.Two{Li.E.k{32n}, Li.E.v{0n}}], Li.E.k{64n}, Li.E.d{Li.E.v{0n}}, (lo, (lo, Unit{})), {==}) : Gc.Le(64n, Nat.double(i))}
  +g = {Nm.fits.le(Nu.n32(), 1n+Nat.double(i), Nat.double(e), Li.le([i, e], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (hi, (hi, Unit{})), {==}), f) : Pc.Fits(1n+Nat.double(i))}
  (high(a, w, Ls.At(i), Nat.double(i), Ls.at.u(i), Nm.fits.le(Nu.n32(), Nat.double(i), 1n+Nat.double(i), K.le.succ(Nat.double(i), Nat.double(i), K.le.refl(Nat.double(i))), g), l),
    high(a, w, U32.add(Ls.At(i), 1), 1n+Nat.double(i), Ls.at.next.u(i), g, K.le.succ(64n, Nat.double(i), l)))

def frames(ws: Ws(), +e: Nat, +f: Pc.Fits(Nat.double(e)), +two: Nat, +a: Bool, +w: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, w, m, v), +n: Lr.Nums, +i: Nat, +lo: Gc.Le(32n, i), +hi: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), i), e), h: Ls.Words(ws, n, m, 0, i)) -> Ls.Words(ws, n, v, 0, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{b, more}:
      (has(two, a, w, m, v, c, n, x, i, fine(a, w, i, e, f, lo, K.le.trans(1n+i, 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), e, K.le.right(List.length(&2, Nt.Wd, rest), i), hi)), b),
        frames(rest, e, f, two, a, w, m, v, c, n, 1n+i, K.le.succ(32n, i, lo), (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : Gc.Le(_, e); hi), more))

# The memory and the arrays
# -------------------------

def long(+n: Lr.Nums, +x: Nt.Wd, +m: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: Nat, +g: N.Longer(m, v, b), h: Ls.Has(n, x, m, b, i)) -> Ls.Has(n, x, v, b, i):
  (+lo, (+hi, (r, (+p, +q)))) = h
  (lo, (hi, (r, (Sc.longer(b, m, v, g, Ls.At(i), lo, p), Sc.longer(b, m, v, g, U32.add(Ls.At(i), 1), hi, q)))))

def longs(xs: Ws(), +n: Lr.Nums, +m: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: Nat, +g: N.Longer(m, v, b), h: Ls.Words(xs, n, m, b, i)) -> Ls.Words(xs, n, v, b, i):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, more}:
      (long(n, x, m, v, b, i, g, a), longs(rest, n, m, v, b, 1n+i, g, more))

def same.all(a: Maybe<&2, Mm.Buffer>, b: Maybe<&2, Mm.Buffer>, e: {Sa.Words.of(a) == Sa.Words.of(b) : Sa.Ws()}) -> {N.Buffer.all(a) == N.Buffer.all(b) : Zh.All()}:
  match a b e:
    case None{} None{} _:
      {==}
    case None{} Some{Mm.Buffer{_, _, _}} e0:
      e0
    case Some{Mm.Buffer{_, _, _}} None{} e0:
      e0
    case Some{Mm.Buffer{_, _, _}} Some{Mm.Buffer{_, _, _}} e0:
      e0

def zero.of(+a: Maybe<&2, Mm.Buffer>, +b: Maybe<&2, Mm.Buffer>, +k: Nat, e: {Sa.Words.of(a) == Sa.Words.of(b) : Sa.Ws()}, z: Ce.BufTreeZero(a, k)) -> Ce.BufTreeZero(b, k):
  Zh.zero.of(a, b, k, Equal.sym(Zh.All(), N.Buffer.all(a), N.Buffer.all(b), same.all(a, b, e)), z)
# The pages
# ---------

def more.of(+u: Mm.Buffers, +b: U32, +p: U32, +y: U32, +lp: Yes(U32.is_lt(p, 65536)), +pu: F.Pages(u, b, y), h: Sa.Alt({U32.mul(p, 16384) == 0 : U32}, Sa.Long(u, b, U32.mul(p, 16384)))) -> Yes(U32.is_le(p, y)):
  (+ly, +sy) = pu
  match h:
    case Inl{+e}:
      %Equal.sym(U32, p, 0, Dg.same.page(p, 0, lp, {==}, e)) : Yes(U32.is_le(_, y))
      Lh.le.of.nat(0, y, K.le.of_zero(U32.to_nat(y)))
    case Inr{Tuple{+q, Tuple{+eq, l}}}:
      +e = {K.some.inj(U32, q, U32.mul(y, 16384), Equal.trans(Mu(), Some{q}, W.Size(u, b), Some{U32.mul(y, 16384)}, Equal.sym(Mu(), W.Size(u, b), Some{q}, eq), sy)) : {q == U32.mul(y, 16384) : U32}}
      Dg.more.far(p, y, lp, ly, (%e : Sa.Alt(Yes(U32.is_le(U32.mul(p, 16384), _)), Yes(U32.is_le(1073741824, _))); l))

def more.step(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +p: U32, +y: U32, +pv: F.Pages(v, b, p), +pu: F.Pages(u, b, y), h: Sa.Less(v, u, b)) -> Yes(U32.is_le(p, y)):
  (+lp, +sp) = pv
  (+n, (+e, l)) = h
  more.of(u, b, p, y, lp, pu, (%K.some.inj(U32, n, U32.mul(p, 16384), Equal.trans(Mu(), Some{n}, W.Size(v, b), Some{U32.mul(p, 16384)}, Equal.sym(Mu(), W.Size(v, b), Some{n}, e), sp)) : Sa.Alt({_ == 0 : U32}, Sa.Long(u, b, _)); l))

def self(+v: Mm.Buffers, +b: U32, +p: U32, h: F.Pages(v, b, p)) -> Sa.Less(v, v, b):
  (_, +e) = h
  (U32.mul(p, 16384), (e, Inr{(U32.mul(p, 16384), (e, Inl{Lh.le.of.nat(U32.mul(p, 16384), U32.mul(p, 16384), K.le.refl(U32.to_nat(U32.mul(p, 16384))))}))}))

# LEMMA: a buffer that is longer has no fewer pages
def more(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +p: U32, +y: U32, +pv: F.Pages(v, b, p), +pu: F.Pages(u, b, y), +lo: N.Longer(v, u, b)) -> Yes(U32.is_le(p, y)):
  more.step(v, u, b, p, y, pv, pu, Lh.less(v, v, u, b, self(v, b, p, pv), lo))

# What the word i of the lane says of the pages of the buffer b. With a host (host) it is the number of them, and a helper has the word of the model
def Told(host: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +b: U32) -> Data:
  match host:
    case True{}:
      Wy.Count.true(v, i, b)
    case False{}:
      Gc.And(Hp.Ex(U32, q => F.Pages(v, b, q)), F.Word.same(m, v, i))

def small(+q: Nat, +lt: Yes(Nat.is_lt(q, Nu.n65536()))) -> {U32.to_nat(U32.from_nat(q)) == q : Nat}:
  U321.to.from(q, Nm.fits.more(Nu.n16(), 16n, q, Lw.lt.fits.of(Nu.n16(), q, K.lt.le(q, Q.times2(Nu.n16(), 1n), lt))))

# p pages of the model, which has q, are some of the y pages of the lane
def up(+m: Mm.Buffers, +v: Mm.Buffers, +b: U32, +p: Nat, +q: Nat, +y: U32, +le: Yes(Nat.is_le(p, q)), +lt: Yes(Nat.is_lt(q, Nu.n65536())), +e: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}, +pv: F.Pages(v, b, y), +lo: N.Longer(m, v, b)) -> Yes(Nat.is_le(p, U32.to_nat(y))):
  K.le.trans(p, q, U32.to_nat(y), le, (%small(q, lt) : Yes(Nat.is_le(_, U32.to_nat(y))); Q.le.nat(U32.from_nat(q), y, more(m, v, b, U32.from_nat(q), y, (Gw.page.small(q, lt), e), pv, lo))))

def count.is(+w: Bool, +v: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +y: U32, +le: Yes(Nat.is_le(p, U32.to_nat(y))), pv: F.Pages(v, b, y), h1: W.Holds(v, 0, Ls.At(i), Ls.Shown(w, p), 0), h2: W.Holds(v, 0, Ls.At(1n+i), Bool.pick(U32, w, y, 0), 0)) -> Ls.Counts(w, v, b, i, p):
  (+lt, sz) = pv
  (U32.to_nat(y), (le, (Q.lt.nat(y, 65536, lt), ((%Equal.sym(U32, U32.from_nat(U32.to_nat(y)), y, U321.back(y)) : {W.Size(v, b) == Some{U32.mul(_, 16384)} : Mu()}; sz), (h1, (%Equal.sym(U32, U32.from_nat(U32.to_nat(y)), y, U321.back(y)) : W.Holds(v, 0, Ls.At(1n+i), Bool.pick(U32, w, _, 0), 0); h2))))))

def count.of(w: Bool, +two: Nat, +a: Bool, +ww: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, ww, m, v), +b: U32, +i: Nat, +p: Nat, +q: Nat, +f: Fine(a, ww, i), +o: Ff.Off(U32.add(Ls.At(1n+i), 1), a, ww), +le: Yes(Nat.is_le(p, q)), +lt: Yes(Nat.is_lt(q, Nu.n65536())), +e: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}, +lo: N.Longer(m, v, b),
  h1: W.Holds(m, 0, Ls.At(i), Ls.Shown(w, p), 0), h2: W.Holds(m, 0, Ls.At(1n+i), Ls.Shown(w, q), 0), t: Told(w, m, v, Ls.At(1n+i), b)) -> Ls.Counts(w, v, b, i, p):
  match w h1 h2 t:
    case True{} g1 Tuple{_, r1} Tuple{+y, Tuple{cy, +pv}}:
      count.is(True{}, v, b, i, p, y, up(m, v, b, p, q, y, le, lt, e, pv, lo), pv, fixed(two, a, ww, m, v, c, i, U32.from_nat(p), 0, f, g1), (cy, read(two, a, ww, m, v, c, U32.add(Ls.At(1n+i), 1), 0, o, r1)))
    case False{} g1 Tuple{r0, r1} Tuple{Tuple{+y, +pv}, s}:
      count.is(False{}, v, b, i, p, y, up(m, v, b, p, q, y, le, lt, e, pv, lo), pv, fixed(two, a, ww, m, v, c, i, 0, 0, f, g1), (Equal.trans(Mu(), Me.Read(v, 0, Ls.At(1n+i)), Me.Read(m, 0, Ls.At(1n+i)), Some{0}, s, r0), read(two, a, ww, m, v, c, U32.add(Ls.At(1n+i), 1), 0, o, r1)))

# LEMMA: what control says of the pages of the buffer b
def counts(+w: Bool, +two: Nat, +a: Bool, +ww: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, ww, m, v), +b: U32, +i: Nat, +p: Nat, +f: Fine(a, ww, i), +o: Ff.Off(U32.add(Ls.At(1n+i), 1), a, ww), +lo: N.Longer(m, v, b), h: Ls.Counts(w, m, b, i, p), t: Told(w, m, v, Ls.At(1n+i), b)) -> Ls.Counts(w, v, b, i, p):
  (+q, (+le, (+lt, (+e, (h1, h2))))) = h
  count.of(w, two, a, ww, m, v, c, b, i, p, q, f, o, le, lt, e, lo, h1, h2, t)

# The words of a function
# -----------------------

def args.at(+ok: Bool, +ev: I.Env, +q: Ck.Rule, +f: Nt.Fn, +us: Ws(), +m: Mm.Buffers, +f0: Nt.Fn, +ar: Nat, +body: Nt.Ins, +c: Nt.Ins, +pe: I.Env.pe(ev, m), +ef: {Ck.Plain.find(q, I.Env.fs(ev), f) == Some{Nt.Fun{f0, ar, body}} : Maybe<&2, Nt.Fun>}, +e: {Nat.is_eq(ar, List.length(&2, Nt.Wd, us)) == ok : Bool}, h: {Nt.Fun.code.if(ok, body) == Some{c} : Maybe<&2, Nt.Ins>}) -> Li.Le(List.length(&2, Nt.Wd, us), I.Env.top(ev)):
  match ok:
    case True{}:
      I.with.prog_lead(ev, m, f, f0, ar, body, Li.Le(List.length(&2, Nt.Wd, us), I.Env.top(ev)), I.lookup.prog_env(ev, m, f, f0, ar, body, pe, Ca.found(q, I.Env.fs(ev), f, Nt.Fun{f0, ar, body}, ef)),
        _ => _ => +hlt => _ => +htop => _ => _ => _ => _ => _ =>
          I.le2.fst(List.length(&2, Nt.Wd, us), I.Env.top(ev), List.length(&2, Nt.Wd, us), Nu.n32768(), I.args.bounds(ev, ar, body, us, K.eq.nat(ar, List.length(&2, Nt.Wd, us), e), hlt, htop)))
    case False{}:
      K.none.some(Nt.Ins, Li.Le(List.length(&2, Nt.Wd, us), I.Env.top(ev)), c, h)

def args.of(d: Maybe<&2, Nt.Fun>, +ev: I.Env, +q: Ck.Rule, +f: Nt.Fn, +us: Ws(), +m: Mm.Buffers, +c: Nt.Ins, +pe: I.Env.pe(ev, m), +ef: {Ck.Plain.find(q, I.Env.fs(ev), f) == d : Maybe<&2, Nt.Fun>}, h: {Nt.Fun.code(d, List.length(&2, Nt.Wd, us)) == Some{c} : Maybe<&2, Nt.Ins>}) -> Li.Le(List.length(&2, Nt.Wd, us), I.Env.top(ev)):
  match d:
    case Some{Nt.Fun{+f0, +ar, +body}}:
      args.at(Nat.is_eq(ar, List.length(&2, Nt.Wd, us)), ev, q, f, us, m, f0, ar, body, c, pe, ef, {==}, h)
    case None{}:
      K.none.some(Nt.Ins, Li.Le(List.length(&2, Nt.Wd, us), I.Env.top(ev)), c, h)

# a frame has room for them
def args(+ev: I.Env, +q: Ck.Rule, +f: Nt.Fn, +us: Ws(), +m: Mm.Buffers, +c: Nt.Ins, +pe: I.Env.pe(ev, m), +e: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}) -> Li.Le(List.length(&2, Nt.Wd, us), I.Env.top(ev)):
  args.of(Ck.Plain.find(q, I.Env.fs(ev), f), ev, q, f, us, m, c, pe, {==}, e)

def no.bulk.of(d: Maybe<&2, Nt.Fun>, +ev: I.Env, +q: Ck.Rule, +f: Nt.Fn, +us: Ws(), +c: Nt.Ins, +as: Iq.Ask(q, I.Env.fs(ev)), +ef: {Ck.Plain.find(q, I.Env.fs(ev), f) == d : Maybe<&2, Nt.Fun>}, h: {Nt.Fun.code(d, List.length(&2, Nt.Wd, us)) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Ly.Fn.is_bulk(f) == False{} : Bool}:
  match d:
    case Some{+d0}:
      Wr.plain(q, I.Env.fs(ev), f, d0, as, ef)
    case None{}:
      K.none.some(Nt.Ins, {Ly.Fn.is_bulk(f) == False{} : Bool}, c, h)

# The start
# ---------

# What the way keeps of the lane: control is one slice, the word 5 is 0, and its buffers have whole pages
def Clean(+host: Bool, +top: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Ln.Slice(top, v), Gc.And(S.Control.is(v, 5, 0), Gc.And(F.Paged(host, Nat.double(top), v), Hp.Ex(U32, q => F.Pages(v, 2, q)))))

def paged.one(host: Bool, +v: Mm.Buffers, h: F.Paged.at(host, v)) -> Hp.Ex(U32, p => F.Pages(v, 1, p)):
  match host h:
    case True{} Tuple{a, _}:
      a
    case False{} Tuple{a, _}:
      a

def paged.any(+host: Bool, +two: Nat, +v: Mm.Buffers, h: F.Paged(host, two, v)) -> Hp.Ex(U32, p => F.Pages(v, 1, p)):
  (_, a) = h
  paged.one(host, v, a)

def env.move(+ev: I.Env, +m: Mm.Buffers, +v: Mm.Buffers, +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, h: I.Env.pe(ev, m)) -> I.Env.pe(ev, v):
  Se.prog_env.same3(I.Env.c(ev), I.Env.ds(ev), I.Env.top(ev), I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), m, v, e3, h)

def cap.of(g: Bool, +most: U32, +y: U32, +l: Yes(U32.is_lt(y, 65536))) -> Bool.pick(Data, Bool.or(False{}, g), Li.Le(U32.to_nat(y), U32.to_nat(Bool.pick(U32, g, 65535, most))), Unit):
  match g:
    case True{}:
      Lis.most(y, l)
    case False{}:
      Unit{}

def bound(+most: U32, +ep: {Md.Plain(most) == False{} : Bool}, +v: Mm.Buffers, +b: U32, h: Hp.Ex(U32, q => F.Pages(v, b, q))) -> Gw.SizeBound(v, b, most):
  (+y, (+l, +e)) = h
  (U32.to_nat(y), ((%Equal.sym(U32, U32.from_nat(U32.to_nat(y)), y, U321.back(y)) : {W.Size(v, b) == Some{U32.mul(_, 16384)} : Mu()}; e), (Q.lt.nat(y, 65536, l),
    (%Equal.sym(Bool, Md.Plain(most), False{}, ep) : Bool.pick(Data, Bool.or(_, Md.Gives(most)), Li.Le(U32.to_nat(y), U32.to_nat(Md.Cap(most))), Unit); cap.of(Md.Gives(most), most, y, l)))))

def state.of(+ev: I.Env, +st: I.St, +v: Mm.Buffers, +a: Bool, +ww: Bool, +m: Mm.Buffers, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +c: Ctl(Nat.double(I.Env.top(ev)), a, ww, m, v), +l1: N.Longer(m, v, 1), +l2: N.Longer(m, v, 2), +e2: {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}, +p1: Hp.Ex(U32, q => F.Pages(v, 1, q)), +p2: Hp.Ex(U32, q => F.Pages(v, 2, q)),
  t1: Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 34, 1), t2: Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 38, 2), h: Ln.Holds(ev, st, m)) -> Ln.Holds(ev, st, v):
  ((+gs, (ws, (c1, (fs, c2)))), (z, (_, (_, (+pg, +rg))))) = h
  +two = {Nat.double(I.Env.top(ev)) : Nat}
  +n = {I.Env.n(ev) : Lr.Nums}
  +w = Lr.Nums.has_host(n)
  ((registers(I.St.gs_r(st), two, a, ww, m, v, c, n, rg, gs), (longs(I.St.ws(st), n, m, v, 1, 0n, l1, ws), (counts(w, two, a, ww, m, v, c, 1, 16n, I.St.pg(st), ({==}, {==}), {==}, l1, c1, t1),
      (longs(Nt.Flat.ws(Nt.Mem.get(I.St.ws(st), Nt.Flat.at())), n, m, v, 2, 0n, l2, fs), counts(w, two, a, ww, m, v, c, 2, 18n, Nt.Flat.pages(Nt.Mem.get(I.St.ws(st), Nt.Flat.at())), ({==}, {==}), {==}, l2, c2, t2))))),
    (zero.of(Mm.Buffers.at(m, 2), Mm.Buffers.at(v, 2), Nat.double(List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(I.St.ws(st), Nt.Flat.at())))), e2, z), (bound(I.Env.most(ev), ep, v, 1, p1), (bound(I.Env.most(ev), ep, v, 2, p2), (pg, rg)))))

def code.read(+m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +x: U32, +e: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, h: {Me.Read(m, 3, i) == Some{x} : Mu()}) -> {Me.Read(v, 3, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(v, 3, i), Me.Read(m, 3, i), Some{x}, Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), b => Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, i)), Mm.Buffers.at(v, 3), Mm.Buffers.at(m, 3), e), h)

def slots(+top: Nat, +k: Nat, +bank: Bool, +l: Li.Le(k, top)) -> Gc.Le(Nat.add(k, Fr.Fp(1n, top, bank)), Nat.add(64n, Nat.double(Nat.double(top)))):
  match bank:
    case True{}:
      Li.le([k, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.k{0n}}}, Li.E.v{1n}}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.d{Li.E.v{1n}}}}, (l, Unit{}), {==})
    case False{}:
      Li.le([k, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.k{0n}}}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.d{Li.E.v{1n}}}}, (l, Unit{}), {==})

def from(+top: Nat, +bank: Bool) -> Gc.Le(32n, Fr.Fp(1n, top, bank)):
  match bank:
    case True{}:
      {==}
    case False{}:
      {==}

def slice.ends(+top: Nat) -> Gc.Le(Nat.double(Nat.add(64n, Nat.double(Nat.double(top)))), Sl.Slice.size(Nat.double(top))):
  +x = Nat.double(top)
  %Equal.sym(Nat, Nat.mul(32n, x), Nat.add(Nat.mul(4n, x), Nat.mul(28n, x)), Li.mul.add.l(4n, 28n, x)) : Gc.Le(Nat.double(Nat.add(64n, Nat.double(x))), Nat.add(128n, Nat.add(128n, _)))
  Li.le([x, Nat.mul(28n, x)], [], Li.E.d{Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}}, Li.E.a{Li.E.k{128n}, Li.E.a{Li.E.k{128n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}}}}, Li.E.v{1n}}}}, Unit{}, {==})

def ends.fit(+top: Nat, +f: Yes(Nm.fits(Nu.n30(), Sl.Slice.size(Nat.double(top))))) -> Pc.Fits(Nat.double(Nat.add(64n, Nat.double(Nat.double(top))))):
  Nm.fits.le(Nu.n32(), Nat.double(Nat.add(64n, Nat.double(Nat.double(top)))), Sl.Slice.size(Nat.double(top)), slice.ends(top), Nm.fits.more(Nu.n30(), 2n, Sl.Slice.size(Nat.double(top)), f))

# no scan is open
def link(+two: Nat, +a: Bool, +ww: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, ww, m, v), +j: U32, f: Fp.Fits(Gr.U(Sl.Slice.size(two)), j), +h: {Me.Read(m, 0, j) == Some{0} : Mu()}) -> {Me.Read(v, 0, j) == Some{0} : Mu()}:
  (g, _) = f
  read(two, a, ww, m, v, c, j, 0, Ff.far(j, a, ww, g), h)

def none.move(+two: Nat, +a: Bool, +ww: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: Ctl(two, a, ww, m, v), +l: Yes(U32.is_lt(127, Gr.U(Sl.Slice.size(two)))), h: N.Scan.none(m, two)) -> N.Scan.none(v, two):
  (+h1, +h2) = h
  (link(two, a, ww, m, v, c, Fp.At(two, 96), Fa.fits.at(two, 96, 32, 31n, {==}, {==}, {==}, l), h1), link(two, a, ww, m, v, c, Fp.At(two, 97), Fa.fits.at(two, 97, 31, 30n, {==}, {==}, {==}, l), h2))

def none.start(+ev: I.Env, +st: I.St, +us: Ws(), +bank: Bool, +m: Mm.Buffers, +dn: Kq.Done(m), si: H.SI(ev, H.Low(), bank, us, st, m)) -> N.Scan.none(m, Nat.double(I.Env.top(ev))):
  (inv, _) = si
  Ml.none.of(I.Env.n(ev), I.Env.top(ev), I.St.ws(st), I.St.gs_r(st), I.St.pg(st), Md.Max(I.Env.most(ev)), us, [Fr.Floor{}], bank, m, I.Env.most(ev), dn, inv)

def frame.in(+ev: I.Env, +us: Ws(), +bank: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +a: Bool, +ww: Bool, +c: Ctl(Nat.double(I.Env.top(ev)), a, ww, m, v), +f: Yes(Nm.fits(Nu.n30(), Sl.Slice.size(Nat.double(I.Env.top(ev))))), +l: Li.Le(List.length(&2, Nt.Wd, us), I.Env.top(ev)), h: Ls.Words(us, I.Env.n(ev), m, 0, Fr.Fp(1n, I.Env.top(ev), bank))) -> Ls.Words(us, I.Env.n(ev), v, 0, Fr.Fp(1n, I.Env.top(ev), bank)):
  +top = I.Env.top(ev)
  frames(us, Nat.add(64n, Nat.double(Nat.double(top))), ends.fit(top, f), Nat.double(top), a, ww, m, v, c, I.Env.n(ev), Fr.Fp(1n, top, bank), from(top, bank), slots(top, List.length(&2, Nt.Wd, us), bank, l), h)

def stands.in(+ev: I.Env, +st: I.St, +v: Mm.Buffers, +a: Bool, +ww: Bool, +m: Mm.Buffers, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +c: Ctl(Nat.double(I.Env.top(ev)), a, ww, m, v), +l1: N.Longer(m, v, 1), +l2: N.Longer(m, v, 2), +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, +e2: {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}, +p1: Hp.Ex(U32, q => F.Pages(v, 1, q)), +p2: Hp.Ex(U32, q => F.Pages(v, 2, q)),
  +t1: Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 34, 1), +t2: Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 38, 2), +sv: Ln.Slice(I.Env.top(ev), v), +v1: S.Control.is(v, 1, 0), +v5: S.Control.is(v, 5, 0), h: Ln.Stands(ev, st, m)) -> Ln.Stands(ev, st, v):
  (_, ((+r0, (_, (_, +r4))), ho)) = h
  (sv, ((read(Nat.double(I.Env.top(ev)), a, ww, m, v, c, 0, 0, {==}, r0), (v1, (v5, code.read(m, v, 4, I.Env.two(ev), e3, r4)))), state.of(ev, st, v, a, ww, m, ep, c, l1, l2, e2, p1, p2, t1, t2, ho)))

# so it is for the buffers with 0 in the word 1
def ctl.one(+two: Nat, +a: Bool, +ww: Bool, +m: Mm.Buffers, +v: Mm.Buffers, c: Ctl(two, a, ww, m, v)) -> Ctl(two, a, ww, m, Wy.One(v)):
  (ws, (em, +sv)) = c
  (Oe.likes(Sl.Slice.size(two), a, ww, m, v, ws), (em, Equal.trans(Mu(), W.Size(Wy.One(v), 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, Oe.size(v), sv)))

def pages.one(+v: Mm.Buffers, +b: U32, +p: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}, h: F.Pages(v, b, p)) -> F.Pages(Wy.One(v), b, p):
  (l, e) = h
  (l, Equal.trans(Mu(), W.Size(Wy.One(v), b), W.Size(v, b), Some{U32.mul(p, 16384)}, Oe.size.other(v, b, o), e))

def some.one(+v: Mm.Buffers, +b: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}, h: Hp.Ex(U32, q => F.Pages(v, b, q))) -> Hp.Ex(U32, q => F.Pages(Wy.One(v), b, q)):
  (+q, g) = h
  (q, pages.one(v, b, q, o, g))

def told.one(host: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, +b: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}, +w: {U32.is_eq(i, 1) == False{} : Bool}, h: Told(host, m, v, i, b)) -> Told(host, m, Wy.One(v), i, b):
  match host h:
    case True{} Tuple{+p, Tuple{r, g}}:
      (p, (Equal.trans(Mu(), Me.Read(Wy.One(v), 0, i), Me.Read(v, 0, i), Some{p}, Oe.word(v, i, w), r), pages.one(v, b, p, o, g)))
    case False{} Tuple{p, r}:
      (some.one(v, b, o, p), Equal.trans(Mu(), Me.Read(Wy.One(v), 0, i), Me.Read(v, 0, i), Me.Read(m, 0, i), Oe.word(v, i, w), r))

# LEMMA
def stands.one(+ev: I.Env, +st: I.St, +v: Mm.Buffers, +a: Bool, +ww: Bool, +m: Mm.Buffers, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +c: Ctl(Nat.double(I.Env.top(ev)), a, ww, m, v), +l1: N.Longer(m, v, 1), +l2: N.Longer(m, v, 2), +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, +e2: {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}, +p1: Hp.Ex(U32, q => F.Pages(v, 1, q)), +p2: Hp.Ex(U32, q => F.Pages(v, 2, q)),
  +t1: Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 34, 1), +t2: Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 38, 2), +sv: Ln.Slice(I.Env.top(ev), v), +v5: S.Control.is(v, 5, 0), h: Ln.Stands(ev, st, m)) -> Ln.Stands(ev, st, Wy.One(v)):
  +x = Wy.One(v)
  stands.in(ev, st, x, a, ww, m, ep, ctl.one(Nat.double(I.Env.top(ev)), a, ww, m, v, c), Oe.longer(m, v, 1, {==}, l1), Oe.longer(m, v, 2, {==}, l2),
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(x, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(m, 3), Oe.at(v, 3, {==}), e3), (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(x, 2), Mm.Buffers.at(v, 2), Oe.at(v, 2, {==})) : {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(_) : Sa.Ws()}; e2),
    some.one(v, 1, {==}, p1), some.one(v, 2, {==}, p2), told.one(Lr.Nums.has_host(I.Env.n(ev)), m, v, 34, 1, {==}, {==}, t1), told.one(Lr.Nums.has_host(I.Env.n(ev)), m, v, 38, 2, {==}, {==}, t2),
    Oe.slice(I.Env.top(ev), v, sv), Oe.zero(I.Env.top(ev), v, sv), Equal.trans(Mu(), Me.Read(x, 0, 5), Me.Read(v, 0, 5), Some{0}, Oe.word(v, 5, {==}), v5), h)

def begins.of(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Ws(), +q: Ck.Rule, +c: Nt.Ins, +bank: Bool, +at_f: U32, +m: Mm.Buffers, +v: Mm.Buffers, +a: Bool, +ww: Bool, +z: S.Cpu, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +fit: Wr.Fit(q, ev, m), +ec: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, +pl: Lr.Place.at(I.Env.n(ev), f, at_f), +sv: Ln.Slice(I.Env.top(ev), v), +sf: Yes(Nm.fits(Nu.n30(), Sl.Slice.size(Nat.double(I.Env.top(ev))))), +v5: S.Control.is(v, 5, 0), +pa: F.Paged(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v), +p1: Hp.Ex(U32, x => F.Pages(v, 1, x)), +p2: Hp.Ex(U32, x => F.Pages(v, 2, x)),
  +cc: Ctl(Nat.double(I.Env.top(ev)), a, ww, m, v), +bg: Lo.Big(m), +em: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(Nat.double(I.Env.top(ev))))} : Mu()}, +l1: N.Longer(m, v, 1), +l2: N.Longer(m, v, 2), +e3: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(m, 3) : Maybe<&2, Mm.Buffer>}, +e2: {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}, +t1: Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 34, 1), +t2: Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 38, 2),
  +ez: {z == S.Cpu{U32.inc(at_f), Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295} : S.Cpu}, +no: N.Scan.none(m, Nat.double(I.Env.top(ev))), h: K.P2(Ln.Stands(ev, st, m), Ls.Words(us, I.Env.n(ev), m, 0, Fr.Fp(1n, I.Env.top(ev), bank)))) -> Wy.Begins(ev, st, f, us, z, v):
  (hs, hw) = h
  +pe = {Wr.fit.pe(q, ev, m, fit) : I.Env.pe(ev, m)}
  (stands.one(ev, st, v, a, ww, m, ep, cc, l1, l2, e3, e2, p1, p2, t1, t2, sv, v5, hs),
    ((no.bulk.of(Ck.Plain.find(q, I.Env.fs(ev), f), ev, q, f, us, c, Wr.fit.ask(q, ev, m, fit), {==}, ec), none.move(Nat.double(I.Env.top(ev)), a, ww, m, v, cc, Fp.big.size(m, Gr.U(Sl.Slice.size(Nat.double(I.Env.top(ev)))), bg, em), no)),
      ((env.move(ev, m, v, e3, pe), pa), (bank, (at_f, (frame.in(ev, us, bank, m, v, a, ww, cc, sf, args(ev, q, f, us, m, c, pe, ec), hw), (pl, ez)))))))

# LEMMA
def begins(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Ws(), +q: Ck.Rule, +c: Nt.Ins, +bank: Bool, +at_f: U32, +m: Mm.Buffers, +v: Mm.Buffers, +waits: Bool, +z: S.Cpu, +ep: {Md.Plain(I.Env.most(ev)) == False{} : Bool}, +si: H.SI(ev, H.Low(), bank, us, st, m), +fit: Wr.Fit(q, ev, m), +ec: {Wr.Code(q, f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, +pl: Lr.Place.at(I.Env.n(ev), f, at_f),
  cl: Clean(Md.Has.host(I.Env.most(ev)), I.Env.top(ev), v), al: F.Alike(Nat.double(I.Env.top(ev)), I.Env.most(ev), waits, m, v), +t1: Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 34, 1), +t2: Told(Lr.Nums.has_host(I.Env.n(ev)), m, v, 38, 2),
  +ez: {z == S.Cpu{U32.inc(at_f), Gr.U(Fr.Fp(1n, I.Env.top(ev), bank)), Gr.U(Fr.Alt(1n, I.Env.top(ev), bank)), 1, 4294967295} : S.Cpu}) -> Wy.Begins(ev, st, f, us, z, v):
  ((+sv, +sf), (+v5, (+pa, +p2))) = cl
  (+em, (+ws, (_, (+l1, (+l2, (+e3, +e2)))))) = al
  begins.of(ev, st, f, us, q, c, bank, at_f, m, v, F.Asked(v), waits, z, ep, fit, ec, pl, (sv, sf), sf, v5, pa, paged.any(Md.Has.host(I.Env.most(ev)), Nat.double(I.Env.top(ev)), v, pa), p2, (L.of.like(Sl.Slice.size(Nat.double(I.Env.top(ev))), F.Asked(v), waits, m, v, ws), (em, sv)), Fl.big(m, I.Env.top(ev), em, sf), em, l1, l2, e3, e2, t1, t2, ez, none.start(ev, st, us, bank, m, Wr.fit.done(q, ev, m, fit), si), Ln.stays(ev, st, m, bank, us, (em, sf), si))
