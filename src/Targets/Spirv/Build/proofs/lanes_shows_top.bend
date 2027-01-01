# lanes: a call after Top
# =======================
#
# Top of ../../Machine/group.bend writes two words of the lane's own list: how many frames it watches, and how many words a collection may keep (./lanes_topped.bend, whose run is in ./lanes_atop.bend). LAW call: a lane that is at a call is at the same call after them. Of the buffers only the memory changes, so all of control and the arrays stay.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nb
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_note_law.bend as Nl
import ./lanes_topped.bend as Td2
import ./lanes_atop.bend as At
import ./lanes_shows_words.bend as Sw
import ./lanes_shows_arrays.bend as Sa
import ./lanes_shows_pages.bend as Pg
import ./lanes_shows_holds.bend as Ho
import ./lanes_shows_call.bend as Ca

# Buffers with the same control
# -----------------------------

def sames(js: List<&2, U32>, +u: Mm.Buffers, +v: Mm.Buffers, +e: Wa.Same0(v, u)) -> Sw.Sames(js, u, v):
  match js:
    case Nil{}:
      Unit{}
    case Con{+j, rest}:
      (Wa.read0(v, u, e, j), sames(rest, u, v, e))

def slots(n: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +e: Wa.Same0(v, u)) -> Sw.Slots(n, u, v):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Wa.read0(v, u, e, Gr.U(Nat.add(64n, p))), slots(p, u, v, e))

def count(l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +e: Wa.Same0(v, u)) -> Ca.Count(l, u, v):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      Wa.read0(v, u, e, 32)

def counts(+u: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +e: Wa.Same0(v, u), +z: {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, h: Ls.Counts(True{}, v, 1, 16n, p)) -> Ls.Counts(True{}, u, 1, 16n, p):
  (+q, (a, (b, (s, ((c1, c2), (c3, c4)))))) = h
  (q, (a, (b, (Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, z, s),
    ((Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 32), Me.Read(v, 0, 32), Some{U32.from_nat(p)}, Wa.read0(v, u, e, 32), c1), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 33), Me.Read(v, 0, 33), Some{0}, Wa.read0(v, u, e, 33), c2)),
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 34), Me.Read(v, 0, 34), Some{U32.from_nat(q)}, Wa.read0(v, u, e, 34), c3), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 35), Me.Read(v, 0, 35), Some{0}, Wa.read0(v, u, e, 35), c4)))))))

def arrays(l: Nat, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +m: H.Mem(), +k: H.Mem(), s: S.Space, +e: Wa.Same0(v, u), +e2: Sa.Same2(v, u), +z: {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, +ef: {Nt.Mem.get(k, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, h: S.Arrays.at(l, n, v, m, s)) -> S.Arrays.at(l, n, u, k, s):
  match l s h:
    case 0n S.Space{_, _, _, _, +r, _} Tuple{Tuple{ar, az}, Tuple{+p, Tuple{en, c}}}:
      (((%Equal.sym(Nt.Wd, Nt.Mem.get(k, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), ef) : Ls.Arrays(_, n, u);
        Pg.arrays(Nt.Mem.get(m, Nt.Flat.at()), n, u, v, e2, Wa.read0(v, u, e, 36), Wa.read0(v, u, e, 37), Wa.read0(v, u, e, 38), Wa.read0(v, u, e, 39), ar)), Pg.zero(u, v, m, k, ef, e2, az)), (p, (en, counts(u, v, p, e, z, c))))
    case 1n+(+i) S.Space{+a, +b, +c, +d, +r, +y} h:
      Pg.helper(i, n, u, v, m, k, S.Space{a, b, c, d, r, y}, S.Space{a, b, c, d, r, y}, ef, e2, (Wa.read0(v, u, e, 32), Wa.read0(v, u, e, 33)), (Wa.read0(v, u, e, 34), Wa.read0(v, u, e, 35)), (Wa.read0(v, u, e, 36), Wa.read0(v, u, e, 37)), (Wa.read0(v, u, e, 38), Wa.read0(v, u, e, 39)), z, h)

# What the lane holds
# -------------------

def keep.all(+m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +k: H.Mem(), zs: Gc.Tree, ws: List<&2, Nt.Wd>, +kp: H.Keeps(m, y, shown, k, y, shown), +g: Ah.Grows(m, k), h: S.Holds.all(m, y, shown, zs, ws)) -> S.Holds.all(k, y, shown, zs, ws):
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (H.keep(m, y, shown, k, y, shown, x, w, kp, g, a), keep.all(m, y, shown, k, rest, more, kp, g, b))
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

# The call
# --------

# the parts of a call that the memory and the registers say
def Parts(+n: Lr.Nums, +ms: Lw.Marks(), +l: Nat, +v: Mm.Buffers, +m: H.Mem(), +s: S.Space) -> Data:
  K.P2(K.P2(Lw.Words(m, n, ms, v, 1, 0n), S.Space.at(n, v, s)), K.P2(K.P2(S.Space.is_tight(s), Ls.Has(n, Nt.Wd.adr{N.Space.old(s)}, v, 0, 28n)), K.P2(S.Arrays.at(l, n, v, m, s), Ah.Flats(m, N.Pages.most()))))

def parts(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, v, S.Cells{m, shown, notes, ss}, s)) -> Parts(n, ms, l, v, m, s):
  match x h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{wo, Tuple{sp, Tuple{Tuple{ti, Tuple{_, sd}}, Tuple{ar, Tuple{fl, _}}}}}}}}}}}}}:
      ((wo, sp), ((ti, sd), (ar, fl)))

def call.of(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, +cpu: S.Cpu, +u: Mm.Buffers, +v: Mm.Buffers, +m: H.Mem(), +mm: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +j: Nat,
  +et: {two == Nat.double(top) : Nat}, +ej: {Nat.double(Ln.Halves(two)) == Nat.add(64n, j) : Nat}, +j2: Gc.Le(2n, j), +wide: Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top), +e: Wa.Same0(v, u), +e2: Sa.Same2(v, u), +z: {W.Size(u, 1) == W.Size(v, 1) : Maybe<&2, U32>}, +kp: H.Keeps(m, S.Space.lay(s), shown, mm, S.Space.lay(s), shown), +g: Ah.Grows(m, mm),
  +ef: {Nt.Mem.get(mm, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, +none: H.Flat.none(m), wo: Lw.Words(mm, n, ms, u, 1, 0n), pr: Parts(n, ms, l, v, m, s), +h: N.Call.at(n, ms, top, l, c, w, cpu, v, S.Cells{m, shown, notes, ss}, s)) -> N.Call.at(n, ms, top, l, c, w, cpu, u, S.Cells{mm, shown, notes, ss}, s):
  ((_, sp), ((ti, sd), (ar, fl))) = pr
  Ca.call(n, ms, top, two, l, c, w, cpu, u, v, m, mm, shown, shown, notes, notes, ss, ss, s, s, j, et, ej, j2, wide, slots(j, u, v, e), sames(Sw.Regs(), u, v, e), count(l, u, v, e),
    ws => ho => keep.all(m, S.Space.lay(s), shown, mm, Ssp.Call.trees(c), ws, kp, g, ho), wo, Wa.space0(n, v, u, e, s, sp), ti, arrays(l, n, u, v, m, mm, s, e, e2, z, ef, ar), Ho.flats(m, mm, N.Pages.most(), ef, fl), Ho.flat.none(m, mm, ef, none), Wa.has0(v, u, e, n, Nt.Wd.adr{N.Space.old(s)}, 28n, sd), Ca.helped(n, ms, top, l, c, w, cpu, v, S.Cells{m, shown, notes, ss}, s, h), h)

# LAW. b: the word before the list; k, x: the two numbers that Top writes, and k0, x0: those before. q: the pages of the memory
def call(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, +cpu: S.Cpu, +v: Mm.Buffers, +m: H.Mem(), +y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +lay: S.Lay, +j: Nat, +q: Nat, +k: Nat, +x: Nat, +k0: Nat, +x0: Nat,
  +et: {two == Nat.double(top) : Nat}, +ej: {Nat.double(Ln.Halves(two)) == Nat.add(64n, j) : Nat}, +j2: Gc.Le(2n, j), +wide: Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +of: A.Of(ss, l, S.Space{start, lim, Nat.add(960n, b), old, r, lay}), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b),
  +hk: Gc.Le(k, 24n), +hx: Gc.Le(x, 24n), +none: H.Flat.none(m), +e0: {Nt.Mem.get(m, b) == Nt.Wd.num{k0} : Nt.Wd}, +f0: {Nt.Mem.get(m, Td2.Late(b)) == Nt.Wd.num{x0} : Nt.Wd}, +h: N.Call.at(n, ms, top, l, c, w, cpu, v, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, lay})) ->
  N.Call.at(n, ms, top, l, c, w, cpu, St.After(Td2.Cs(b, k, x), v), S.Cells{Td2.Mem(m, b, k, x), shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, lay}):
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, lay} : S.Space}
  +cs = {Td2.Cs(b, k, x) : St.Stores()}
  +u = St.After(cs, v)
  +mm = Td2.Mem(m, b, k, x)
  +t = {(Td2.slot(v, Td2.Late(b), q, fq, pg, At.long(b, q, le)), (Td2.slot(v, b, q, fq, pg, Nl.long.low(b, q, le)), Unit{})) : St.There(cs, v)}
  +e = Wa.same0(cs, v, t, {==})
  +g = At.grows(m, b, k, x, hb)
  +kp = Wa.keeps(y, m, shown, notes, ss, l, s, of, fine, Td2.Puts(b, k, x), At.in.area(start, lim, b, old, r, lay, k, x))
  +b2 = {K.le.trans(2n, 64n, b, {==}, hb) : Gc.Le(2n, b)}
  +ef = {Wa.get.other(Td2.Puts(b, k, x), m, Nt.Flat.at(), (Wa.ne.above(Nt.Flat.at(), b, b2), (Wa.ne.above(Nt.Flat.at(), Td2.Late(b), K.le.trans(2n, b, Td2.Late(b), b2, K.le.right(959n, b))), Unit{}))) : {Nt.Mem.get(mm, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}}
  +pr = parts(n, ms, top, l, c, w, cpu, v, m, shown, notes, ss, s, h)
  call.of(n, ms, top, two, l, c, w, cpu, u, v, m, mm, shown, notes, ss, s, j, et, ej, j2, wide, e, Sa.over(cs, Nil{}, v, t, {==}, {==}), St.after.size(cs, v, 1, t), kp, g, ef, none,
    Td2.words(m, b, k, x, k0, x0, n, ms, v, q, fq, pg, At.long(b, q, le), Td2.small(k, hk), Td2.small(x, hx), e0, f0, K.p2.fst(Lw.Words(m, n, ms, v, 1, 0n), S.Space.at(n, v, s), K.p2.fst(K.P2(Lw.Words(m, n, ms, v, 1, 0n), S.Space.at(n, v, s)), K.P2(K.P2(S.Space.is_tight(s), Ls.Has(n, Nt.Wd.adr{N.Space.old(s)}, v, 0, 28n)), K.P2(S.Arrays.at(l, n, v, m, s), Ah.Flats(m, N.Pages.most()))), pr))), pr, h)
