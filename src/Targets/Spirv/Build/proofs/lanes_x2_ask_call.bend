# The start of the call, with other words of the host
# ===================================================
#
# LEMMA starts: where the first lane is at a call, it is at this call too when the words 46 to 49 have other values. The word 1 is 0 there, and stays 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Compiler/Native/proofs/view.bend as Vi
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/cells.bend as Ce
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together_writes.bend as Tw
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/blind_exact.bend as Bx
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_boots_act.bend as A
import ./lanes_steps.bend as St
import ./lanes_first_turn.bend as Ft
import ./lanes_more_count.bend as Mc
import ./lanes_echo_touched.bend as Ect
import ./lanes_enter_control.bend as Ec
import ./lanes_hops_begin.bend as Hb
import ./lanes_home_view.bend as Hv
import ./lanes_placed.bend as Pd
import ./lanes_rides.bend as Ri
import ./lanes_solo_road.bend as Sr
import ./lanes_x2_ask_on.bend as Xo
import ./lanes_x2_ask_step.bend as Xs
import ./lanes_x2_ask_answer.bend as Xa

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the buffers v with other words of the host
def V(+b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers) -> Mm.Buffers:
  Xs.V(0, b, c, d, e, v)

def Free(+b: U32, +c: U32, +d: U32, +e: U32, +i: U32) -> Data:
  Bl.Other(Xo.Marks(0, b, c, d, e), 0, i)

def says(+b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +i: U32, +x: U32, +o: Free(b, c, d, e, i), h: S.Control.is(v, i, x)) -> S.Control.is(V(b, c, d, e, v), i, x):
  Xa.said(Xo.Marks(0, b, c, d, e), v, i, x, o, h)

# The words of a frame
# --------------------

def has(+b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +n: Lr.Nums, +w: Nt.Wd, +i: Nat, +o: Free(b, c, d, e, Ls.At(i)), +p: Free(b, c, d, e, U32.add(Ls.At(i), 1)), h: Ls.Has(n, w, v, 0, i)) -> Ls.Has(n, w, V(b, c, d, e, v), 0, i):
  (+lo, (+hi, (q, (x, y)))) = h
  (lo, (hi, (q, (says(b, c, d, e, v, Ls.At(i), lo, o, x), says(b, c, d, e, v, U32.add(Ls.At(i), 1), hi, p, y)))))

# both halves of the word i have a number of 32 bits
def Fits(+i: Nat) -> Data:
  Yes(Nm.fits(32n, 1n+Nat.double(i)))

def fifty(+i: Nat, +h: Gc.Le(25n, i)) -> Gc.Le(50n, Nat.double(i)):
  Li.le([i], [Li.Two{Li.E.k{25n}, Li.E.v{0n}}, Li.Two{Li.E.k{25n}, Li.E.v{0n}}], Li.E.k{50n}, Li.E.d{Li.E.v{0n}}, (h, (h, Unit{})), {==})

def free(+b: U32, +c: U32, +d: U32, +e: U32, +n: Nat, +f: Yes(Nm.fits(32n, n)), +h: Gc.Le(50n, n)) -> Free(b, c, d, e, Gr.U(n)):
  Xs.other.high(0, b, c, d, e, Gr.U(n), Ft.no.lt(n, 50n, f, {==}, h))

def has.high(+b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +n: Lr.Nums, +w: Nt.Wd, +i: Nat, +l: Gc.Le(25n, i), +f: Fits(i), h: Ls.Has(n, w, v, 0, i)) -> Ls.Has(n, w, V(b, c, d, e, v), 0, i):
  +k = fifty(i, l)
  has(b, c, d, e, v, n, w, i, (%Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : Free(b, c, d, e, _); free(b, c, d, e, Nat.double(i), Nm.fits.pred(32n, Nat.double(i), f), k)),
    (%Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+Nat.double(i)), Ec.one(i)) : Free(b, c, d, e, _); free(b, c, d, e, 1n+Nat.double(i), f, K.le.trans(50n, Nat.double(i), 1n+Nat.double(i), k, K.le.right(1n, Nat.double(i))))), h)

# what is read is in control, and so the next word has a number of 32 bits too
def under(+v: Mm.Buffers, +z: U32, +j: U32, +sz: {W.Size(v, 0) == Some{z} : Mu()}, h: W.In(v, 0, j)) -> Yes(U32.is_lt(j, z)):
  (+n, (s, l)) = h
  %Equal.sym(U32, z, n, K.some.inj(U32, z, n, Equal.trans(Mu(), Some{z}, W.Size(v, 0), Some{n}, Equal.sym(Mu(), W.Size(v, 0), Some{z}, sz), s))) : Yes(U32.is_lt(j, _))
  K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, n), l)

def next(+v: Mm.Buffers, +two: Nat, +n: Lr.Nums, +w: Nt.Wd, +i: Nat, +sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +fs: A.Fits(two), +f: Fits(i), h: Ls.Has(n, w, v, 0, i)) -> Fits(1n+i):
  (+lo, (+hi, (_, (_, y)))) = h
  +z = Sl.Slice.size(two)
  +f30 = {Sr.size.fits(two, fs) : Yes(Nm.fits(30n, z))}
  +r = {(%Ec.one(i) : {Me.Read(v, 0, _) == Some{hi} : Mu()}; y) : {Me.Read(v, 0, Gr.U(1n+Nat.double(i))) == Some{hi} : Mu()}}
  +lt = {Mc.under(1n+Nat.double(i), Gr.U(z), f, under(v, Gr.U(z), Gr.U(1n+Nat.double(i)), sz, St.in.read(v, 0, Gr.U(1n+Nat.double(i)), hi, r))) : Gc.Le(2n+Nat.double(i), U32.to_nat(Gr.U(z)))}
  +le = {(%Ect.number(z, Nm.fits.more(30n, 2n, z, f30)) : Gc.Le(2n+Nat.double(i), _); lt) : Gc.Le(2n+Nat.double(i), z)}
  Nm.fits.le(32n, 3n+Nat.double(i), 1n+z, le, Nm.fits.more(31n, 1n, 1n+z, Su.fits.sum(1n, z, 30n, {==}, f30)))

def words(ws: List<&2, Nt.Wd>, +b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +two: Nat, +n: Lr.Nums, +i: Nat, +sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +fs: A.Fits(two), +l: Gc.Le(25n, i), +f: Fits(i), h: Ls.Words(ws, n, v, 0, i)) -> Ls.Words(ws, n, V(b, c, d, e, v), 0, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{+x, r}:
      (has.high(b, c, d, e, v, n, w, i, l, f, x), words(rest, b, c, d, e, v, two, n, 1n+i, sz, fs, K.le.trans(25n, i, 1n+i, l, K.le.right(1n, i)), next(v, two, n, w, i, sz, fs, f, x), r))

def frame.fits(+top: Nat, +bank: Bool, t: Pd.Frames(top)) -> Fits(Fr.Fp(1n, top, bank)):
  (+a, +f) = t
  +fp = Fr.Fp(1n, top, bank)
  +g = {Nm.fits.le(28n, fp, Q.times2(4n, top), Pd.most(top, bank, a), Db.fits.times2(4n, 24n, top, f)) : Yes(Nm.fits(28n, fp))}
  Nm.fits.more(30n, 2n, 1n+Nat.double(fp), Su.fits.sum(1n, Nat.double(fp), 29n, {==}, Q.fits.double(fp, 28n, g)))

# The registers
# -------------

def F(+b: U32, +c: U32, +d: U32, +e: U32, +i: Nat) -> Data:
  Gc.And(Free(b, c, d, e, Ls.At(i)), Free(b, c, d, e, U32.add(Ls.At(i), 1)))

def reg(+b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +n: Lr.Nums, +w: Nt.Wd, +i: Nat, o: F(b, c, d, e, i), h: Ls.Has(n, w, v, 0, i)) -> Ls.Has(n, w, V(b, c, d, e, v), 0, i):
  (+p, +q) = o
  has(b, c, d, e, v, n, w, i, p, q, h)

def space(+b: U32, +c: U32, +d: U32, +e: U32, +n: Lr.Nums, +v: Mm.Buffers, s: S.Space, h: S.Space.at(n, v, s)) -> S.Space.at(n, V(b, c, d, e, v), s):
  match s h:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, +full, +end, +next}, _} Tuple{Tuple{r0, Tuple{r1, Tuple{r2, Tuple{r3, Tuple{r4, Tuple{r5, Tuple{r6, Tuple{r7, _}}}}}}}}, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, x5}}}}}:
      ((reg(b, c, d, e, v, n, Nt.Wd.adr{hp}, 8n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), r0), (reg(b, c, d, e, v, n, Nt.Wd.adr{l}, 9n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), r1), (reg(b, c, d, e, v, n, from, 10n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), r2), (reg(b, c, d, e, v, n, to, 11n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), r3),
        (reg(b, c, d, e, v, n, Nt.Wd.adr{top}, 12n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), r4), (reg(b, c, d, e, v, n, Nt.Wd.adr{full}, 13n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), r5), (reg(b, c, d, e, v, n, Nt.Wd.adr{end}, 14n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), r6), (reg(b, c, d, e, v, n, next, 15n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), r7), Unit{})))))))),
        (reg(b, c, d, e, v, n, Nt.Wd.adr{start}, 20n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), x1), (reg(b, c, d, e, v, n, Nt.Wd.adr{old}, 21n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), x2), (reg(b, c, d, e, v, n, Nt.Wd.num{0n}, 22n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), x3), (reg(b, c, d, e, v, n, Nt.Wd.adr{lim}, 25n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), x4), reg(b, c, d, e, v, n, Nt.Wd.adr{base}, 27n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), x5))))))

def at(+b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +k: U32, +o: {U32.is_eq(k, 0) == False{} : Bool}) -> Xa.At(V(b, c, d, e, v), v, k):
  Ri.on.at(Xo.Marks(0, b, c, d, e), v, k, o)

def counts(+h0: Bool, +b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +k: U32, +i: Nat, +p: Nat, +ok: {U32.is_eq(k, 0) == False{} : Bool}, o: F(b, c, d, e, i), r: F(b, c, d, e, 1n+i), h: Ls.Counts(h0, v, k, i, p)) -> Ls.Counts(h0, V(b, c, d, e, v), k, i, p):
  (+o0, +o1) = o
  (+r0, +r1) = r
  (+q, (x, (y, (s, ((c1, c2), (c3, c4)))))) = h
  (q, (x, (y, (Ri.size.at(V(b, c, d, e, v), v, k, at(b, c, d, e, v, k, ok), Some{U32.mul(U32.from_nat(q), 16384)}, s), ((says(b, c, d, e, v, Ls.At(i), Ls.Shown(h0, p), o0, c1), says(b, c, d, e, v, U32.add(Ls.At(i), 1), 0, o1, c2)),
    (says(b, c, d, e, v, Ls.At(1n+i), Ls.Shown(h0, q), r0, c3), says(b, c, d, e, v, U32.add(Ls.At(1n+i), 1), 0, r1, c4)))))))

def arrays(+b: U32, +c: U32, +d: U32, +e: U32, +n: Lr.Nums, +v: Mm.Buffers, +m: List<&2, Nt.Wd>, s: S.Space, h: S.Arrays.at(0n, n, v, m, s)) -> S.Arrays.at(0n, n, V(b, c, d, e, v), m, s):
  match s h:
    case S.Space{_, _, _, _, _, _} Tuple{Tuple{Tuple{x, y}, z}, Tuple{+p, Tuple{q, r}}}:
      +w = Nt.Mem.get(m, Nt.Flat.at())
      (((Hv.words(Nt.Flat.ws(w), n, v, V(b, c, d, e, v), 2, 0n, at(b, c, d, e, v, 2, {==}), x), counts(Lr.Nums.has_host(n), b, c, d, e, v, 2, 18n, Nt.Flat.pages(w), {==}, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), y)), Ce.flat.zero.move(v, V(b, c, d, e, v), Vi.Wds.length(Nt.Flat.ws(w)), at(b, c, d, e, v, 2, {==}), z)), (p, (q, counts(True{}, b, c, d, e, v, 1, 16n, p, {==}, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), r))))

# the word 1 is 0 before and after
def one(+b: U32, +c: U32, +d: U32, +e: U32, +v: Mm.Buffers, +h: S.Control.is(v, 1, 0)) -> S.Control.is(V(b, c, d, e, v), 1, 0):
  +u = Tw.Put(v, 0, 1, Me.Word.of(0))
  K.trans3(Mu(), Me.Read(V(b, c, d, e, v), 0, 1), Me.Read(u, 0, 1), Xa.New(1, 1, 0, Me.Read(v, 0, 1)), Some{0}, Bx.on.read([Bl.Mark{46, b}, Bl.Mark{47, c}, Bl.Mark{48, d}, Bl.Mark{49, e}], u, 0, 1, ({==}, ({==}, ({==}, ({==}, Unit{}))))), Xa.put.read(Mm.Buffers.at(v, 0), v, 1, 0, 1, {==}),
    (%Equal.sym(Mu(), Me.Read(v, 0, 1), Some{0}, h) : {Xa.New(1, 1, 0, _) == Some{0} : Mu()}; {==}))

# The call
# --------

def call(+b: U32, +c: U32, +d: U32, +e: U32, +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +q: Ss.Call, +w: Nt.Wd, x: S.Cpu, +v: Mm.Buffers, cs: S.Cells, +s: S.Space, +sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +fs: A.Fits(two), +t: Pd.Frames(top), h: N.Call.at(n, ms, top, 0n, q, w, x, v, cs, s)) -> N.Call.at(n, ms, top, 0n, q, w, x, V(b, c, d, e, v), cs, s):
  match x cs h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} S.Cells{+m, +shown, _, _} Tuple{+bank, Tuple{+p, Tuple{+ws, Tuple{r, Tuple{pl, Tuple{ep, Tuple{wh, Tuple{ho, Tuple{wo, Tuple{spc, Tuple{Tuple{ti, Tuple{hz, old}}, Tuple{ar, Tuple{fl, Tuple{ea, Tuple{Tuple{c0, Tuple{c1, c5}}, Tuple{Tuple{+k, Tuple{+bk, Tuple{pk, Tuple{g0, g1}}}}, ba}}}}}}}}}}}}}}}}:
      (bank, (p, (ws, (r, (pl, (ep, (words(ws, b, c, d, e, v, two, n, Fr.Fp(1n, top, bank), sz, fs, K.le.trans(25n, 32n, Fr.Fp(1n, top, bank), {==}, Hb.from(top, bank)), frame.fits(top, bank, t), wh), (ho, (Hv.words(m, Lw.Marked(n, ms), v, V(b, c, d, e, v), 1, 0n, at(b, c, d, e, v, 1, {==}), wo), (space(b, c, d, e, n, v, s, spc), ((ti, (says(b, c, d, e, v, 57, 0, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), hz), reg(b, c, d, e, v, n, Nt.Wd.adr{N.Space.old(s)}, 28n, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), old))),
        (arrays(b, c, d, e, n, v, m, s, ar), (fl, (ea, ((says(b, c, d, e, v, 0, 0, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), c0), (one(b, c, d, e, v, c1), says(b, c, d, e, v, 5, 0, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), c5))), ((k, (bk, (pk, (says(b, c, d, e, v, 64, U32.add(k, 33), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), g0), says(b, c, d, e, v, 65, Gr.U(Fr.Fp(0n, top, bk)), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), g1))))), ba))))))))))))))))

# LEMMA
def starts(+b: U32, +c: U32, +d: U32, +e: U32, g: N.Prog, +q: Ss.Call, +w: Nt.Wd, +x: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}, +fs: A.Fits(N.Prog.two(g)), +t: Pd.Frames(Pd.Top(g)), h: N.Prog.calls(g, 0n, q, w, x, v, cs, s)) -> N.Prog.calls(g, 0n, q, w, x, V(b, c, d, e, v), cs, s):
  match g h:
    case N.Prog{_, +n, _, +top, +two, +ms} h:
      call(b, c, d, e, n, ms, top, two, q, w, x, v, cs, s, sz, fs, t, h)
