# lanes: the lane is at its call after it showed
# ==============================================
#
# N.Call.at holds of the buffers u after the turn when it held of the buffers v before it: the machine is at the same place, with the same words, which hold the same trees. What is new is the memory, the space of the lane, and
# the cells that are shown now: their facts are premises here, from the files that prove them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_areas.bend as Are
import ./lanes_boots_host.bend as Bh
import ./lanes_enter_control.bend as Ec
import ./lanes_shows_words.bend as Sw

# Words
# -----

def now(+u: Mm.Buffers, +v: Mm.Buffers, +i: U32, +x: U32, e: Sw.Same(u, v, i), h: S.Control.is(v, i, x)) -> S.Control.is(u, i, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, i), Me.Read(v, 0, i), Some{x}, e, h)

# the word i of the slots
def slot(+n: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +lo: Gc.Le(64n, i), +hi: Gc.Le(1n+i, Nat.add(64n, n)), h: Sw.Slots(n, u, v)) -> Sw.Same(u, v, Gr.U(i)):
  +j = Nat.sub(i, 64n)
  +e = {K.le.sub(64n, i, lo) : {Nat.add(64n, j) == i : Nat}}
  +l = {(%Equal.sym(Nat, Nat.add(64n, j), i, e) : Gc.Le(1n+_, Nat.add(64n, n)); hi) : Gc.Le(1n+Nat.add(64n, j), Nat.add(64n, n))}
  %e : Sw.Same(u, v, Gr.U(_))
  Bh.both.at(n, j, u, 0, 64n, v, K.le.lt(j, n, Li.le([j, n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.v{1n}}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (l, Unit{}), {==})), h)

# a word of 64 bits between the registers and the links. t: how many the machine has
def has(+n: Nat, +t: Nat, +r: Lr.Nums, +w: Nt.Wd, +u: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +e: {Nat.double(t) == Nat.add(64n, n) : Nat}, +lo: Gc.Le(32n, i), +hi: Gc.Le(1n+i, t), +s: Sw.Slots(n, u, v), h: Ls.Has(r, w, v, 0, i)) -> Ls.Has(r, w, u, 0, i):
  (+x, (+y, (r0, (a, b)))) = h
  +d = Nat.double(i)
  +l1 = {(%e : Gc.Le(2n+d, _); Li.le([i, t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (hi, (hi, Unit{})), {==})) : Gc.Le(2n+d, Nat.add(64n, n))}
  +l0 = K.le.trans(1n+d, 2n+d, Nat.add(64n, n), Li.le([d], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Unit{}, {==}), l1)
  +g0 = {Li.le([i], [Li.Two{Li.E.k{32n}, Li.E.v{0n}}, Li.Two{Li.E.k{32n}, Li.E.v{0n}}], Li.E.k{64n}, Li.E.d{Li.E.v{0n}}, (lo, (lo, Unit{})), {==}) : Gc.Le(64n, d)}
  +g1 = K.le.trans(64n, d, 1n+d, g0, Li.le([d], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}))
  (x, (y, (r0, (now(u, v, Ls.At(i), x, (%Equal.sym(U32, Ls.At(i), Gr.U(d), Ls.at.u(i)) : Sw.Same(u, v, _); slot(n, u, v, d, g0, l0, s)), a),
    now(u, v, U32.add(Ls.At(i), 1), y, (%Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+d), Ec.one(i)) : Sw.Same(u, v, _); slot(n, u, v, 1n+d, g1, l1, s)), b)))))

def words(ws: List<&2, Nt.Wd>, +n: Nat, +t: Nat, +r: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +e: {Nat.double(t) == Nat.add(64n, n) : Nat}, +lo: Gc.Le(32n, i), +hi: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), i), t), +s: Sw.Slots(n, u, v), h: Ls.Words(ws, r, v, 0, i)) -> Ls.Words(ws, r, u, 0, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{a, more}:
      +k = List.length(&2, Nt.Wd, rest)
      (has(n, t, r, w, u, v, i, e, lo, K.le.trans(1n+i, Nat.add(1n+k, i), t, Li.le([i, k], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hi), s, a),
        words(rest, n, t, r, u, v, 1n+i, e, K.le.trans(32n, i, 1n+i, lo, Li.le([i], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==})), K.le.trans(Nat.add(k, 1n+i), Nat.add(1n+k, i), t, Li.le([i, k], [], Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hi), s, more))

def framed(+ws: List<&2, Nt.Wd>, +n: Nat, +two: Nat, +r: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +fp: Nat, +e: {Nat.double(Ln.Halves(two)) == Nat.add(64n, n) : Nat}, f: Are.Framed(two, fp, List.length(&2, Nt.Wd, ws)), +s: Sw.Slots(n, u, v), h: Ls.Words(ws, r, v, 0, fp)) -> Ls.Words(ws, r, u, 0, fp):
  (+lo, +hi) = f
  words(ws, n, Ln.Halves(two), r, u, v, fp, e, K.le.trans(32n, 64n, fp, {==}, lo), hi, s, h)

# as many words as trees
def long(+m: H.Mem(), +y: S.Lay, +shown: H.Spots(), zs: Gc.Tree, ws: List<&2, Nt.Wd>, h: S.Holds.all(m, y, shown, zs, ws)) -> {Gc.Tree.count(zs) == List.length(&2, Nt.Wd, ws) : Nat}:
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      {==}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{_, b}:
      Equal.cong(Nat, Nat, z => 1n+z, Gc.Tree.count(rest), List.length(&2, Nt.Wd, more), long(m, y, shown, rest, more, b))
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

# The frame below the call
# ------------------------

# a helper takes no page, so its count stays 0
def Count(l: Nat, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Sw.Same(u, v, 32)

def low(+k: Nat, +q: Nat, +two: Gc.Le(2n, k), +l: Gc.Le(q, 2n)) -> Gc.Le(Nat.add(64n, q), Nat.add(64n, k)):
  Li.le([q, k], [Li.Two{Li.E.v{0n}, Li.E.k{2n}}, Li.Two{Li.E.k{2n}, Li.E.v{1n}}], Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, (l, (two, Unit{})), {==})

def ground(l: Nat, +n: Lr.Nums, +top: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +k: Nat, +two: Gc.Le(2n, k), +s: Sw.Slots(k, u, v), c: Count(l, u, v), +e34: Sw.Same(u, v, 34), +e36: Sw.Same(u, v, 36), +e38: Sw.Same(u, v, 38), h: N.Ground.frame(l, n, top, v)) -> N.Ground.frame(l, n, top, u):
  match l c h:
    case 0n _ Tuple{+t, Tuple{+bank, Tuple{p, Tuple{a, b}}}}:
      (t, (bank, (p, (now(u, v, 64, U32.add(t, 33), slot(k, u, v, 64n, {==}, low(k, 1n, two, {==}), s), a), now(u, v, 65, Gr.U(Fr.Fp(0n, top, bank)), slot(k, u, v, 65n, {==}, low(k, 2n, two, {==}), s), b)))))
    case 1n+_ e32 Tuple{Tuple{a, b}, Tuple{Tuple{c0, d}, Tuple{f, g}}}:
      ((now(u, v, 64, 0, slot(k, u, v, 64n, {==}, low(k, 1n, two, {==}), s), a), now(u, v, 65, 0, slot(k, u, v, 65n, {==}, low(k, 2n, two, {==}), s), b)), ((now(u, v, 32, 0, e32, c0), now(u, v, 34, 0, e34, d)), (now(u, v, 36, 0, e36, f), now(u, v, 38, 0, e38, g))))

def bare(l: Nat, +k: H.Mem(), h: H.Flat.none(k)) -> N.Bare(l, k):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      h

# The call
# --------

# what it says of its room
def helped(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, cs, s)) -> N.Helper.low(l, s):
  match x cs h:
    case S.Cpu{_, _, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{Tuple{_, lo}, _}}, _}}}}}}}}}}}:
      lo

# LAW. The arrays of the new memory are as the lane may have them. lo: the new room, for a helper
def move(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +j: Nat,
  +et: {two == Nat.double(top) : Nat}, +ej: {Nat.double(Ln.Halves(two)) == Nat.add(64n, j) : Nat}, +j2: Gc.Le(2n, j), +wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), top), +sl: Sw.Slots(j, u, v), sm: Sw.Sames(Sw.Regs(), u, v), cn: Count(l, u, v),
  hold: @+ws: List<&2, Nt.Wd> -> S.Holds.all(m, S.Space.lay(s), shown, Ss.Call.trees(c), ws) -> S.Holds.all(k, S.Space.lay(s2), shown2, Ss.Call.trees(c), ws), wo: Lw.Words(k, n, ms, u, 1, 0n), sp: S.Space.at(n, u, s2), ti: S.Space.is_tight(s2), ar: S.Arrays.at(l, n, u, k, s2), fl: Ah.Flats(k, N.Pages.most()), fn: N.Bare(l, k), sd: Ls.Has(n, Nt.Wd.adr{N.Space.old(s2)}, u, 0, 28n),
  lo: N.Helper.low(l, s2), h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, shown, notes, ss}, s)) -> N.Call.at(n, ms, top, l, c, w, x, u, S.Cells{k, shown2, notes2, ss2}, s2):
  match x sm h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} Tuple{e0, Tuple{_, Tuple{e5, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e34, Tuple{_, Tuple{+e36, Tuple{_, Tuple{+e38, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{e57, _}}}}}}}}}}}}}}}}}}}}}}} Tuple{+bank, Tuple{+at, Tuple{+ws, Tuple{regs, Tuple{pl, Tuple{epc, Tuple{wh, Tuple{Tuple{ew, +ho}, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{Tuple{z57, _}, _}}, Tuple{_, Tuple{_, Tuple{ea, Tuple{Tuple{c0, c5}, Tuple{gr, _}}}}}}}}}}}}}}}}:
      +le = {(%long(m, S.Space.lay(s), shown, Ss.Call.trees(c), ws, ho) : Gc.Le(_, top); wide) : Gc.Le(List.length(&2, Nt.Wd, ws), top)}
      (bank, (at, (ws, (regs, (pl, (epc, (framed(ws, j, two, n, u, v, Fr.Fp(1n, top, bank), ej, Are.framed(bank, top, two, List.length(&2, Nt.Wd, ws), et, le), sl, wh), ((ew, hold(ws, ho)), (wo, (sp, ((ti, ((now(u, v, 57, 0, e57, z57), lo), sd)),
        (ar, (fl, (ea, ((now(u, v, 0, 0, e0, c0), now(u, v, 5, 0, e5, c5)), (ground(l, n, top, u, v, j, j2, sl, cn, e34, e36, e38, gr), fn))))))))))))))))

# LAW
def call(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +notes: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +j: Nat,
  +et: {two == Nat.double(top) : Nat}, +ej: {Nat.double(Ln.Halves(two)) == Nat.add(64n, j) : Nat}, +j2: Gc.Le(2n, j), +wide: Gc.Le(Gc.Tree.count(Ss.Call.trees(c)), top), +sl: Sw.Slots(j, u, v), sm: Sw.Sames(Sw.Regs(), u, v), cn: Count(l, u, v),
  hold: @+ws: List<&2, Nt.Wd> -> S.Holds.all(m, S.Space.lay(s), shown, Ss.Call.trees(c), ws) -> S.Holds.all(k, S.Space.lay(s2), shown2, Ss.Call.trees(c), ws), wo: Lw.Words(k, n, ms, u, 1, 0n), sp: S.Space.at(n, u, s2), ti: S.Space.is_tight(s2), ar: S.Arrays.at(l, n, u, k, s2), fl: Ah.Flats(k, N.Pages.most()), fn: H.Flat.none(k), sd: Ls.Has(n, Nt.Wd.adr{N.Space.old(s2)}, u, 0, 28n),
  lo: N.Helper.low(l, s2), h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, shown, notes, ss}, s)) -> N.Call.at(n, ms, top, l, c, w, x, u, S.Cells{k, shown2, notes2, ss2}, s2):
  move(n, ms, top, two, l, c, w, x, u, v, m, k, shown, shown2, notes, notes2, ss, ss2, s, s2, j, et, ej, j2, wide, sl, sm, cn, hold, wo, sp, ti, ar, fl, bare(l, k, fn), sd, lo, h)
