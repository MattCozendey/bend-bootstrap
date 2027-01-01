# LAW: the mark of Rt.scan, for the link (Scan.law of lanes_bulk_fn.bend)
# =======================================================================
#
# What holds between two turns (Mid): the lane is at a place of the scan of lanes_scans.bend, with the state of the link of lanes_scan_state.bend there. A right heap (Scan.right of bulk_mark.bend) gives the first place. How much is left is
# how many steps there can be, and in a step how many words there are to copy.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32.bend as Su
import ../../../../Shared/proofs/u32_group.bend as Gu
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Gm
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as Gst
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/bulk_mark_is.bend as Bmi
import ../../../../Compiler/Runtime/proofs/bulk_kept.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/lane_start.bend as Lst
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/scan_spec.bend as Sp
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn_next.bend as Tn
import ../../Link/proofs/turn_row.bend as Rw
import ../../Link/proofs/turn_spec.bend as Ts
import ./lanes_scans.bend as Sc
import ./lanes_scan_fit.bend as Sf
import ./lanes_scan_state.bend as Sst
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_bulk_fn.bend as Bf
import ./lanes_slide_law.bend as Sll

# The entry
# ---------

# the word of the function is an address
def Shape(+us: Ss.Ws(), +s: Nt.State, +e: Bm.Entry) -> Data:
  Hp.Ex(Nat, x => Gc.And({us == [Nt.Wd.adr{x}] : Ss.Ws()}, {Bm.Scan.at(x, s) == Some{e} : Maybe<&2, Bm.Entry>}))

def shape.none(+us: Ss.Ws(), +s: Nt.State, +e: Bm.Entry, h: {None{} == Some{e} : Maybe<&2, Bm.Entry>}) -> Shape(us, s, e):
  K.none.some(Bm.Entry, Shape(us, s, e), e, h)

def shape.one(+i: Nat, rest: Ss.Ws(), +s: Nt.State, +e: Bm.Entry, h: {Bm.Scan.entry(Con{Nt.Wd.adr{i}, rest}, s) == Some{e} : Maybe<&2, Bm.Entry>}) -> Shape(Con{Nt.Wd.adr{i}, rest}, s, e):
  match rest:
    case Nil{}:
      (i, ({==}, h))
    case Con{+w, +more}:
      shape.none(Con{Nt.Wd.adr{i}, Con{w, more}}, s, e, h)

def shape.con(w: Nt.Wd, +rest: Ss.Ws(), +s: Nt.State, +e: Bm.Entry, h: {Bm.Scan.entry(Con{w, rest}, s) == Some{e} : Maybe<&2, Bm.Entry>}) -> Shape(Con{w, rest}, s, e):
  match w:
    case Nt.Wd.adr{+i}:
      shape.one(i, rest, s, e, h)
    case Nt.Wd.ptr{+zc1, +zc2, +zc3, +zc4}:
      shape.none(Con{Nt.Wd.ptr{zc1, zc2, zc3, zc4}, rest}, s, e, h)
    case Nt.Wd.ctor{+zc1}:
      shape.none(Con{Nt.Wd.ctor{zc1}, rest}, s, e, h)
    case Nt.Wd.odd{+zc1}:
      shape.none(Con{Nt.Wd.odd{zc1}, rest}, s, e, h)
    case Nt.Wd.lab{+zc1}:
      shape.none(Con{Nt.Wd.lab{zc1}, rest}, s, e, h)
    case Nt.Wd.rfl{}:
      shape.none(Con{Nt.Wd.rfl{}, rest}, s, e, h)
    case Nt.Wd.opq{}:
      shape.none(Con{Nt.Wd.opq{}, rest}, s, e, h)
    case Nt.Wd.nil{}:
      shape.none(Con{Nt.Wd.nil{}, rest}, s, e, h)
    case Nt.Wd.nat{+zc1}:
      shape.none(Con{Nt.Wd.nat{zc1}, rest}, s, e, h)
    case Nt.Wd.word{+zc1, +zc2}:
      shape.none(Con{Nt.Wd.word{zc1, zc2}, rest}, s, e, h)
    case Nt.Wd.u32{+zc1}:
      shape.none(Con{Nt.Wd.u32{zc1}, rest}, s, e, h)
    case Nt.Wd.fun{+zc1}:
      shape.none(Con{Nt.Wd.fun{zc1}, rest}, s, e, h)
    case Nt.Wd.exp{+zc1}:
      shape.none(Con{Nt.Wd.exp{zc1}, rest}, s, e, h)
    case Nt.Wd.none{}:
      shape.none(Con{Nt.Wd.none{}, rest}, s, e, h)
    case Nt.Wd.hdr{+zc1, +zc2}:
      shape.none(Con{Nt.Wd.hdr{zc1, zc2}, rest}, s, e, h)
    case Nt.Wd.fwd{+zc1}:
      shape.none(Con{Nt.Wd.fwd{zc1}, rest}, s, e, h)
    case Nt.Wd.num{+zc1}:
      shape.none(Con{Nt.Wd.num{zc1}, rest}, s, e, h)
    case Nt.Wd.arr{+zc1, +zc2, +zc3, +zc4}:
      shape.none(Con{Nt.Wd.arr{zc1, zc2, zc3, zc4}, rest}, s, e, h)
    case Nt.Wd.flat{+zc1, +zc2}:
      shape.none(Con{Nt.Wd.flat{zc1, zc2}, rest}, s, e, h)
    case Nt.Wd.slot{+zc1, +zc2}:
      shape.none(Con{Nt.Wd.slot{zc1, zc2}, rest}, s, e, h)
    case Nt.Wd.raw{+zc1}:
      shape.none(Con{Nt.Wd.raw{zc1}, rest}, s, e, h)

def shape(us: Ss.Ws(), +s: Nt.State, +e: Bm.Entry, h: {Bm.Scan.entry(us, s) == Some{e} : Maybe<&2, Bm.Entry>}) -> Shape(us, s, e):
  match us:
    case Nil{}:
      shape.none(Nil{}, s, e, h)
    case Con{+w, +rest}:
      shape.con(w, rest, s, e, h)

# what the test of the heap says
def Right(+m: Ss.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +t: Nat, +end: Nat) -> Data:
  Gc.And(Gc.And(Li.Le(2n, lo), Li.Le(lo, hi)), Gc.And(Gc.And(Li.Le(hi, x), Li.Le(x, t)), Gc.And(Li.Le(t, end), {Bm.Steps.ok(Bm.Many(end), Ps.Pass{m, t, x, False{}}, lo, hi, end) == True{} : Bool})))

def right.of(+m: Ss.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +t: Nat, +end: Nat, +h: {Bm.Scan.right(m, lo, hi, x, t, end) == True{} : Bool}) -> Right(m, lo, hi, x, t, end):
  +st = Bm.Steps.ok(Bm.Many(end), Ps.Pass{m, t, x, False{}}, lo, hi, end)
  +a = K.and.l(Bool.and(Nat.is_le(2n, lo), Nat.is_le(lo, hi)), Bool.and(Bool.and(Nat.is_le(hi, x), Nat.is_le(x, t)), Bool.and(Nat.is_le(t, end), st)), h)
  +r = K.and.r(Bool.and(Nat.is_le(2n, lo), Nat.is_le(lo, hi)), Bool.and(Bool.and(Nat.is_le(hi, x), Nat.is_le(x, t)), Bool.and(Nat.is_le(t, end), st)), h)
  +b = K.and.l(Bool.and(Nat.is_le(hi, x), Nat.is_le(x, t)), Bool.and(Nat.is_le(t, end), st), r)
  +c = K.and.r(Bool.and(Nat.is_le(hi, x), Nat.is_le(x, t)), Bool.and(Nat.is_le(t, end), st), r)
  ((K.and.l(Nat.is_le(2n, lo), Nat.is_le(lo, hi), a), K.and.r(Nat.is_le(2n, lo), Nat.is_le(lo, hi), a)), ((K.and.l(Nat.is_le(hi, x), Nat.is_le(x, t), b), K.and.r(Nat.is_le(hi, x), Nat.is_le(x, t), b)), (K.and.l(Nat.is_le(t, end), st, c), K.and.r(Nat.is_le(t, end), st, c))))

# What holds between two turns
# ----------------------------

def Mid(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +e: Ps.Pass, +k: Nat, +i: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(Ts.Kept, s => Gc.And({Ts.Kept.left(s) == i : Nat}, Gc.And(Sc.At(n, Nat.double(top), lo, hi, x, end, e, Bf.Cpu(pc, top, cs, bank, acc), v, s, k), Bf.State(n, top, [Nt.Wd.adr{Tn.Kept.x(s)}], cs, bank, most, pg, Nt.State{Ts.Kept.words(s), Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Sst.Up(s)}), pg, max, Nil{}}, v))))

# what stays the same in the whole scan
def Firm(+top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat) -> Data:
  Gc.And(Gc.And(Li.Le(1n, top), Li.Le(1n+Fr.Depth(cs), Nms.n16())), Gc.And(Gc.And(Li.Le(2n, lo), Li.Le(2n, x)), Gc.And(Sc.Order(lo, hi, x, end), Gc.And(Sc.Fit(Nat.double(top), U32.from_nat(Ss.Slot(cs, top, bank))), Sf.Fits(Sf.Six(Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top))))))))

# One turn
# --------

def goes(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +e: Ps.Pass, +k: Nat, +i: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), f: Firm(top, cs, bank, lo, hi, x, end), h: Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, e, k, i, v)) -> Sc.Went(Nat.double(top), vs, v):
  (_, (_, (+ord, (+fit, _)))) = f
  (+s, (_, (+a, _))) = h
  Sc.goes()(n)(Nat.double(top))(lo)(hi)(x)(end)(e)(pc)(U32.from_nat(Ss.Slot(cs, top, bank)))(U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Depth(cs)))(acc)(v)(s)(k)(vs)(fit)(ord)(a)(fr)

def after(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, e: Ps.Pass, +m: Ss.Ws(), +pg2: Nat, +le: Gc.Le(pg, pg2), +s: Ts.Kept, +k: Nat, +d: S.Cpu, +u: Mm.Buffers, h: Sst.Went(n, lo, hi, x, end, e, pc, U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, top, U32.from_nat(Nat.double(top)), gs, pg2, max, cs, bank, most, s, k, d, u)) -> Bf.After(k1 => i1 => v1 => Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, e, k1, i1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(e, Nt.State{m, gs, pg, max, Nil{}}), k, Ts.Kept.left(s), d, u):
  match e h:
    case Ps.Pass{+m2, +t2, +x2, +l2} Inl{Tuple{+ez, Tuple{+s2, Tuple{+k2, Tuple{Tuple{+a2, +sh}, +li}}}}}:
      Inl{(ez, (k2, (Ts.Kept.left(s2), (sh, (s2, ({==}, (a2, (pg2, (le, li)))))))))}
    case Ps.Pass{+m2, +t2, +x2, +l2} Inr{Tuple{+ez, Tuple{Tuple{_, Tuple{_, Tuple{+calm, Tuple{_, Tuple{_, Tuple{+hf, +hm}}}}}}, +la}}}:
      Inr{(ez, (calm, ((hf, hm), (pg2, (le, la)))))}

# What the turn does not write
# ----------------------------

def out.frame(+p: Nat, +J: Nat, h: Either<&2, &2, Li.Le(1n+p, Nat.double(J)), Li.Le(2n+Nat.double(J), p)>) -> {Nat.is_eq(p, Nat.double(J)) == False{} : Bool}:
  match h:
    case Inl{+a}:
      Gm.ne.lt(p, Nat.double(J), a)
    case Inr{+b}:
      Gm.ne.gt(p, Nat.double(J), K.le.trans(1n+Nat.double(J), 2n+Nat.double(J), p, K.le.right(1n, 1n+Nat.double(J)), b))

def out.link(+c: Nat, +p: Nat, +l: Nat, +ca: Li.Le(96n, c), +cb: Li.Le(c, 99n), h: Gc.Alt(Li.Le(1n+p, Nat.add(l, 96n)), Li.Le(Nat.add(l, 100n), p))) -> {Nat.is_eq(p, Nat.add(c, l)) == False{} : Bool}:
  match h:
    case Inl{+a}:
      Gm.ne.lt(p, Nat.add(c, l), Li.le([p, l, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{96n}}}, Li.Two{Li.E.k{96n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (a, (ca, Unit{})), {==}))
    case Inr{+b}:
      Gm.ne.gt(p, Nat.add(c, l), Li.le([p, l, c], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.k{100n}}, Li.E.v{0n}}, Li.Two{Li.E.v{2n}, Li.E.k{99n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}, Li.E.v{0n}, (b, (cb, Unit{})), {==}))

# the word o of control is not one that the turn writes
def out.of(+J: Nat, +two: Nat, +o: U32, +fs: Sf.Fits(Sf.Six(Nat.double(J), Sl.Slice.links(two))), c: Bf.Off.control(two, J, 1n, o)) -> {Ts.Among(Ts.Writes(U32.from_nat(J), Sc.Rel(two)), o) == False{} : Bool}:
  (+a, (+b, +d)) = c
  +p = U32.to_nat(o)
  +l = Sl.Slice.links(two)
  %Sf.writes(J, two) : {Ts.Among(_, o) == False{} : Bool}
  %Equal.sym(U32, o, Gu.U(U32.to_nat(o)), Nu.of(o)) : {Ts.Among(Sf.Us(Sf.Six(Nat.double(J), Sl.Slice.links(two))), _) == False{} : Bool}
  Sf.among(Sf.Six(Nat.double(J), l), p, Nu.to.fits(o), fs,
    (out.frame(p, J, a), (Equal.trans(Bool, Nat.is_eq(p, 24n), U32.is_eq(Gu.U(p), 24), False{}, Equal.sym(Bool, U32.is_eq(Gu.U(p), 24), Nat.is_eq(p, 24n), Nu.eq(p, 24n, Nu.to.fits(o), {==})), (%Nu.of(o) : {U32.is_eq(_, 24) == False{} : Bool}; b)),
      (out.link(96n, p, l, {==}, {==}, d), (out.link(97n, p, l, {==}, {==}, d), (out.link(98n, p, l, {==}, {==}, d), (out.link(99n, p, l, {==}, {==}, d), Unit{})))))))

def out.cells(+lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +o: U32, +lh: Li.Le(lo, hi), +xe: Li.Le(x, end), h: Bf.Off.all([Gc.Spot{lo, Nat.sub(hi, lo)}, Gc.Spot{x, Nat.sub(end, x)}], o)) -> K.P2(Sp.Off(o, lo, hi), Sp.Off(o, x, end)):
  (+a, (+b, _)) = h
  ((%Gst.gap(lo, hi, lh) : Sp.Off(o, lo, _); a), (%Gst.gap(x, end, xe) : Sp.Off(o, x, _); b))

def keep.if(a: Bool, b: Bool, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +J: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +fs: Sf.Fits(Sf.Six(Nat.double(J), Sl.Slice.links(two))), +lh: Li.Le(lo, hi), +xe: Li.Le(x, end), +q: U32, +o: U32, +ea: {U32.is_eq(q, 0) == a : Bool}, +eb: {U32.is_eq(q, 1) == b : Bool}, +out: Bf.Off.any(q, [Gc.Spot{lo, Nat.sub(hi, lo)}, Gc.Spot{x, Nat.sub(end, x)}], two, J, 1n, o), h: Ts.Else(v, u, U32.from_nat(J), Sc.Rel(two), lo, hi, x, end)) -> {Me.Read(u, q, o) == Me.Read(v, q, o) : Maybe<&2, U32>}:
  match a b:
    case True{} _:
      +e = {Su.u32.eq(q, 0, ea) : {q == 0 : U32}}
      %Equal.sym(U32, q, 0, e) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Maybe<&2, U32>}
      h(0)(o)(Inl{{==}})(out.of(J, two, o, fs, (%e : Bf.Off.any(_, [Gc.Spot{lo, Nat.sub(hi, lo)}, Gc.Spot{x, Nat.sub(end, x)}], two, J, 1n, o); out)))
    case False{} True{}:
      +e = {Su.u32.eq(q, 1, eb) : {q == 1 : U32}}
      %Equal.sym(U32, q, 1, e) : {Me.Read(u, _, o) == Me.Read(v, _, o) : Maybe<&2, U32>}
      h(1)(o)(Inr{out.cells(lo, hi, x, end, o, lh, xe, (%e : Bf.Off.any(_, [Gc.Spot{lo, Nat.sub(hi, lo)}, Gc.Spot{x, Nat.sub(end, x)}], two, J, 1n, o); out))})({==})
    case False{} False{}:
      h(q)(o)(Inl{eb})((%Equal.sym(Bool, U32.is_eq(q, 0), False{}, ea) : {Bool.and(_, Ts.Among(Ts.Writes(U32.from_nat(J), Sc.Rel(two)), o)) == False{} : Bool}; {==}))

def keeps(+lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +J: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +fs: Sf.Fits(Sf.Six(Nat.double(J), Sl.Slice.links(two))), +lh: Li.Le(lo, hi), +xe: Li.Le(x, end), h: Ts.Else(v, u, U32.from_nat(J), Sc.Rel(two), lo, hi, x, end)) -> Bf.Keeps([Gc.Spot{lo, Nat.sub(hi, lo)}, Gc.Spot{x, Nat.sub(end, x)}], two, J, 1n, v, u):
  +q => +o => out => keep.if(U32.is_eq(q, 0), U32.is_eq(q, 1), lo, hi, x, end, J, two, v, u, fs, lh, xe, q, o, {==}, {==}, out, h)

def else.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +e: Ps.Pass, +v: Mm.Buffers, +s: Ts.Kept, +k: Nat, +d: S.Cpu, +u: Mm.Buffers, h: Sc.After(n, Nat.double(top), lo, hi, x, end, e, Bf.Cpu(pc, top, cs, bank, acc), s, k, d, u) & Ts.Else(v, u, U32.from_nat(Ss.Slot(cs, top, bank)), Sc.Rel(Nat.double(top)), lo, hi, x, end)) -> Ts.Else(v, u, U32.from_nat(Ss.Slot(cs, top, bank)), Sc.Rel(Nat.double(top)), lo, hi, x, end):
  (_, f) = h
  f

def Got(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +e: Ps.Pass, +m: Ss.Ws(), +k: Nat, +i: Nat, +v: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers) -> Type:
  Bf.After(k1 => i1 => v1 => Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, e, k1, i1, v1), n, top, pc, cs, bank, acc, most, pg, Bm.Scan.done(e, Nt.State{m, gs, pg, max, Nil{}}), k, i, d, u) & Bf.Keeps([Gc.Spot{lo, Nat.sub(hi, lo)}, Gc.Spot{x, Nat.sub(end, x)}], Nat.double(top), Ss.Slot(cs, top, bank), 1n, v, u) & Bf.Sizes(v, u)

def turn(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +e: Ps.Pass, +m: Ss.Ws(), +k: Nat, +i: Nat, +v: Mm.Buffers, +vs: Sc.Vs(), +ws: Sc.Vs(), +u: Mm.Buffers, +d: S.Cpu, +fr: Sc.From(vs, Bf.Cpu(pc, top, cs, bank, acc)), +b: N.Bulk(Nat.double(top), vs, v, ws, u), +c: S.Vars.cpu(ws, d), f: Firm(top, cs, bank, lo, hi, x, end), h: Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, e, k, i, v)) -> Got(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, e, m, k, i, v, d, u):
  ((+t1, +deep), ((+lo2, +x2), (+ord, (+fit, +fs)))) = f
  (+s, (+ei, (+a, (+pg2, (+le, +li))))) = h
  +lh = {K.p2.fst(Li.Le(lo, hi), Gc.And(Li.Le(hi, x), Li.Le(x, end)), ord) : Li.Le(lo, hi)}
  +xe = {K.p2.snd(Li.Le(hi, x), Li.Le(x, end), K.p2.snd(Li.Le(lo, hi), Gc.And(Li.Le(hi, x), Li.Le(x, end)), ord)) : Li.Le(x, end)}
  %ei : Got(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, e, m, k, _, v, d, u)
  (after(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, e, m, pg2, le, s, k, d, u, Sst.bulk(n, lo, hi, x, end, e, pc, U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, top, U32.from_nat(Nat.double(top)), gs, pg2, max, cs, bank, most, t1, deep, lo2, x2, ord, v, s, k, vs, ws, u, d, a, fr, b, c, li)),
    (keeps(lo, hi, x, end, Ss.Slot(cs, top, bank), Nat.double(top), v, u, fs, lh, xe, else.of(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, e, v, s, k, d, u, Sc.turn()(n)(Nat.double(top))(lo)(hi)(x)(end)(e)(pc)(U32.from_nat(Ss.Slot(cs, top, bank)))(U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Depth(cs)))(acc)(v)(s)(k)(vs)(ws)(u)(d)(fit)(ord)(a)(fr)(b)(c))),
      (Sst.size(Nat.double(top), vs, v, ws, u, 0, b), Sst.size(Nat.double(top), vs, v, ws, u, 1, b))))

def hosts(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +gs: Ss.Ws(), +pg: Nat, +max: Nat, +lo: Nat, +hi: Nat, +x: Nat, +end: Nat, +e: Ps.Pass, +k: Nat, +i: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: N.Break.puts(v, w, Nat.double(top)), +gr: Sc.Grown(v, w), keep: Sll.Host.keeps(n, top, cs, bank, most, pg, v, w), f: Firm(top, cs, bank, lo, hi, x, end), h: Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, e, k, i, v)) -> Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, lo, hi, x, end, e, k, i, w):
  (_, (_, (_, (+fit, _)))) = f
  (+s, (+ei, (+a, +st))) = h
  (s, (ei, (Sc.host()(n)(Nat.double(top))(lo)(hi)(x)(end)(e)(pc)(U32.from_nat(Ss.Slot(cs, top, bank)))(U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Depth(cs)))(acc)(v)(w)(s)(k)(fit)(a)(b)(gr),
    keep([Nt.Wd.adr{Tn.Kept.x(s)}])(Nt.State{Ts.Kept.words(s), Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Sst.Up(s)}), pg, max, Nil{}})(st))))

# The first place
# ---------------

# control has the frames, the links and the four words of a scan, or more
def Held(+top: Nat, +v: Mm.Buffers) -> Data:
  Hp.Ex(Nat, z => Gc.And({W.Size(v, 0) == Some{Gu.U(z)} : Maybe<&2, U32>}, Gc.And({Nm.fits(Nms.n30(), z) == True{} : Bool}, Li.Le(Nat.add(Sl.Slice.links(Nat.double(top)), 100n), z))))

# a slice has all that
def held(+top: Nat, +v: Mm.Buffers, h: Lst.Slice(top, v)) -> Held(top, v):
  (+e, +f) = h
  (Sl.Slice.size(Nat.double(top)), (e, (f, Li.le([Sl.Slice.links(Nat.double(top))], [], Li.E.a{Li.E.v{0n}, Li.E.k{100n}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==}))))

# the word i is there
def there(+top: Nat, +v: Mm.Buffers, +i: Nat, h: Held(top, v), +l: Li.Le(1n+i, Nat.add(Sl.Slice.links(Nat.double(top)), 100n))) -> Tn.There(v, Gu.U(i)):
  (+z, (+e, (+f, +lz))) = h
  +l2 = {K.le.trans(1n+i, Nat.add(Sl.Slice.links(Nat.double(top)), 100n), z, l, lz) : Li.Le(1n+i, z)}
  Rf.read.in(v, 0, Gu.U(i), (Gu.U(z), (e, K.and.i(U32.is_lt(Gu.U(i), 1073741824), U32.is_lt(Gu.U(i), Gu.U(z)), Fr.lt.pow30(i, Nm.fits.le(Nms.n30(), i, z, K.le.trans(i, 1n+i, z, K.le.succ(i, i, K.le.refl(i)), l2), f)),
    Pw.below(i, z, Nm.fits.more(Nms.n30(), 2n, z, f), l2)))))

def reads(+top: Nat, +v: Mm.Buffers, +J: Nat, +sl: Held(top, v), +l: Li.Le(2n+Nat.double(J), Sl.Slice.links(Nat.double(top)))) -> Tn.Reads(v, U32.from_nat(J)):
  +z = Sl.Slice.links(Nat.double(top))
  +d = Nat.double(J)
  ((%Sf.local.two(J) : Tn.There(v, _); there(top, v, 4n+d, sl, Li.le([d, z], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{5n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{100n}}, (l, Unit{}), {==}))),
    ((%Sf.local.three(J) : Tn.There(v, _); there(top, v, 5n+d, sl, Li.le([d, z], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{100n}}, (l, Unit{}), {==}))),
      (%Sf.local.next(J) : Tn.There(v, _); there(top, v, 1n+d, sl, Li.le([d, z], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{100n}}, (l, Unit{}), {==})))))

def link.there(+top: Nat, +v: Mm.Buffers, +c: Nat, +sl: Held(top, v), +l: Li.Le(1n+c, 100n)) -> Tn.There(v, U32.add(Sc.Rel(Nat.double(top)), Gu.U(c))):
  +z = Sl.Slice.links(Nat.double(top))
  %Sf.link(Sl.Slice.links(Nat.double(top)), c) : Tn.There(v, _)
  there(top, v, Nat.add(c, z), sl, Li.le([c, z], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{100n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{1n}, Li.E.k{100n}}, (l, Unit{}), {==}))

# what a register says
def reg.low(+gs: Ss.Ws(), +k: Nat, +n: Lr.Nums, +v: Mm.Buffers, hg: Ls.Words(gs, n, v, 0, 8n), +r: Sll.Reg(gs, k)) -> {Me.Read(v, 0, Ls.At(Nat.add(k, 8n))) == Some{Cd.Low8(Bm.Adr(Nt.Mem.get(gs, k)))} : Maybe<&2, U32>}:
  K.p2.fst({Me.Read(v, 0, Ls.At(Nat.add(k, 8n))) == Some{Cd.Low8(Bm.Adr(Nt.Mem.get(gs, k)))} : Maybe<&2, U32>}, Tn.There(v, U32.add(Ls.At(Nat.add(k, 8n)), 1)),
    Sll.half.of(n, Bm.Adr(Nt.Mem.get(gs, k)), v, Nat.add(k, 8n), Ls.word.get(gs, k, n, v, 0, 8n, Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, k))}, hg, K.p2.fst({List.get(&2, Nt.Wd, gs, k) == Some{Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, k))}} : Maybe<&2, Nt.Wd>}, {Nt.Wds.set(gs, k, Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, k))}) == gs : Ss.Ws()}, r))))

def First(+m: Ss.Ws(), +t: Nat, +x: Nat) -> Ts.Kept:
  Ts.Kept{m, t, x, False{}, 0n, 0n, 0n}

def End(+m: Ss.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +t: Nat, +end: Nat) -> Ps.Pass:
  Ps.Pass.steps(Bm.Many(end), Ps.Pass{m, t, x, False{}}, lo, hi)

def ends.of(+k: Nat, +s: Ps.Pass, +lo: Nat, +hi: Nat, +end: Nat, h: Bmi.Ends(k, s, lo, hi, end)) -> Rw.Ends(k, s, lo, hi, end, Ps.Pass.steps(k, s, lo, hi)):
  (+a, +b) = h
  ({==}, (a, b))

# a scan needs the memory only up to the end of the old space that it leaves
def fin(+m: Ss.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +t: Nat, +end: Nat, r: Right(m, lo, hi, x, t, end)) -> Gc.And(Li.Le(t, Bm.Scan.top(m, lo, hi, x, t, end)), Gc.And(Li.Le(Bm.Scan.top(m, lo, hi, x, t, end), end), Bmi.Ends(Bm.Many(end), Ps.Pass{m, t, x, False{}}, lo, hi, Bm.Scan.top(m, lo, hi, x, t, end)))):
  (_, (_, (+te, +so))) = r
  +s = {Ps.Pass{m, t, x, False{}} : Ps.Pass}
  +w = {Bmi.steps.to(Bm.Many(end), s, lo, hi, end, so) : Bmi.Ends(Bm.Many(end), s, lo, hi, end)}
  +f = K.p2.snd(Bmi.No(Ps.Pass.more(Ps.Pass.steps(Bm.Many(end), s, lo, hi))), Ps.Fine(Bm.Many(end), s, lo, hi, end), w)
  (Bk.steps.top(Bm.Many(end), s, lo, hi, end, f), (Bk.steps.low(Bm.Many(end), s, lo, hi, end, te, f), (K.p2.fst(Bmi.No(Ps.Pass.more(Ps.Pass.steps(Bm.Many(end), s, lo, hi))), Ps.Fine(Bm.Many(end), s, lo, hi, end), w), Bk.steps.cap(Bm.Many(end), s, lo, hi, end, Bm.Scan.top(m, lo, hi, x, t, end), f, K.le.refl(Bm.Scan.top(m, lo, hi, x, t, end))))))

def start(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +v: Mm.Buffers, +mk: Mt.Marked(v, pc, 2), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +sl: Held(top, v), +l: Li.Le(2n+Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top))), +rf: Sll.Reg(gs, Nt.Reg.from()), +rt: Sll.Reg(gs, Nt.Reg.to()), +ru: Sll.Reg(gs, Nt.Reg.top()), r: Right(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{x}], cs, bank, v, most)) -> Sc.At(n, Nat.double(top), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), End(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Bf.Cpu(pc, top, cs, bank, acc), v, First(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x), Bm.Many(Nat.mul(pg, Nt.Page.words()))):
  (+hf, +hm) = none
  (+r1, (+r2, +r3)) = r
  ((_, (_, ((+hg, (+cells, ((+q, (+pq, (+qt, (+size, _)))), _))), ((+hx, _), _)))), _) = st
  +xt = {K.p2.snd(Li.Le(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x), Li.Le(x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))), r2) : Li.Le(x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())))}
  +fi = {fin(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()), (r1, (r2, r3))) : Gc.And(Li.Le(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()))), Gc.And(Li.Le(Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nat.mul(pg, Nt.Page.words())), Bmi.Ends(Bm.Many(Nat.mul(pg, Nt.Page.words())), Ps.Pass{m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x, False{}}, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())))))}
  +te = {K.p2.fst(Li.Le(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()))), Gc.And(Li.Le(Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nat.mul(pg, Nt.Page.words())), Bmi.Ends(Bm.Many(Nat.mul(pg, Nt.Page.words())), Ps.Pass{m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x, False{}}, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())))), fi) : Li.Le(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())))}
  +fe = {K.p2.snd(Li.Le(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()))), Gc.And(Li.Le(Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nat.mul(pg, Nt.Page.words())), Bmi.Ends(Bm.Many(Nat.mul(pg, Nt.Page.words())), Ps.Pass{m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x, False{}}, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())))), fi) : Gc.And(Li.Le(Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nat.mul(pg, Nt.Page.words())), Bmi.Ends(Bm.Many(Nat.mul(pg, Nt.Page.words())), Ps.Pass{m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x, False{}}, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()))))}
  +et = {K.p2.fst(Li.Le(Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nat.mul(pg, Nt.Page.words())), Bmi.Ends(Bm.Many(Nat.mul(pg, Nt.Page.words())), Ps.Pass{m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x, False{}}, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()))), fe) : Li.Le(Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nat.mul(pg, Nt.Page.words()))}
  +en = {K.p2.snd(Li.Le(Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nat.mul(pg, Nt.Page.words())), Bmi.Ends(Bm.Many(Nat.mul(pg, Nt.Page.words())), Ps.Pass{m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x, False{}}, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()))), fe) : Bmi.Ends(Bm.Many(Nat.mul(pg, Nt.Page.words())), Ps.Pass{m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x, False{}}, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())))}
  +fq = Sll.f16(q, qt)
  +x0 = K.p2.fst({Me.Read(v, 0, Ls.At(Ss.Slot(cs, top, bank))) == Some{Cd.Low8(x)} : Maybe<&2, U32>}, Tn.There(v, U32.add(Ls.At(Ss.Slot(cs, top, bank)), 1)), Sll.half.of(n, x, v, Ss.Slot(cs, top, bank), hx))
  (q, (Sll.room.of(Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), pg, q, fq, pq, et), (calm, ((mk, reads(top, v, Ss.Slot(cs, top, bank), sl, l)), (((cells, (size, Sll.long(m, n, v, q, fq, size, cells))),
    Tn.begin(v, U32.from_nat(Ss.Slot(cs, top, bank)), Sc.Rel(Nat.double(top)), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x, reg.low(gs, Nt.Reg.from(), n, v, hg, rf), reg.low(gs, Nt.Reg.to(), n, v, hg, rt), reg.low(gs, Nt.Reg.top(), n, v, hg, ru), (%Equal.sym(U32, B.Local(U32.from_nat(Ss.Slot(cs, top, bank)), 0), Ls.At(Ss.Slot(cs, top, bank)), Sst.local.at(Ss.Slot(cs, top, bank))) : {Me.Read(v, 0, _) == Some{Cd.Low8(x)} : Maybe<&2, U32>}; x0),
      hf, hm, link.there(top, v, 98n, sl, {==}), link.there(top, v, 99n, sl, {==}))),
    ((Unit{}, ((K.le.refl(x), xt), (te, Unit{}))), ends.of(Bm.Many(Nat.mul(pg, Nt.Page.words())), Ps.Pass{m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x, False{}}, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), en)))))))

# LAW
# ---

def Rest(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +v: Mm.Buffers, +us: Ss.Ws()) -> Type:
  Sigma<&1, &1, Bf.Mids(), M => Sigma<&1, &1, Nat, +k => Sigma<&1, &1, Nat, +i => M(k)(i)(v) & Bf.Goes(M, top, Bf.Cpu(pc, top, cs, bank, acc)) & Bf.Turns(M, Nt.Fn.rt{11n}, us, Nt.State{m, gs, pg, max, Nil{}}, n, top, pc, cs, bank, acc, most, pg, e) & Bf.Hosts(M, n, top, cs, bank, most, pg)>>>

def firm(+top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Ss.Ws(), +lo: Nat, +hi: Nat, +x: Nat, +t: Nat, +end: Nat, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +ge: Li.Le(128n, Nat.double(Ss.Slot(cs, top, bank))), +lt: Li.Le(2n+Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top))), +lm: Sst.Lim(Nat.double(top)), r: Right(m, lo, hi, x, t, end)) -> Firm(top, cs, bank, lo, hi, x, Bm.Scan.top(m, lo, hi, x, t, end)):
  ((+l2, +lh), ((+hx, +xt), (+te, +so))) = r
  +up = K.p2.fst(Li.Le(t, Bm.Scan.top(m, lo, hi, x, t, end)), Gc.And(Li.Le(Bm.Scan.top(m, lo, hi, x, t, end), end), Bmi.Ends(Bm.Many(end), Ps.Pass{m, t, x, False{}}, lo, hi, Bm.Scan.top(m, lo, hi, x, t, end))), fin(m, lo, hi, x, t, end, ((l2, lh), ((hx, xt), (te, so)))))
  ((t1, deep), ((l2, K.le.trans(2n, lo, x, l2, K.le.trans(lo, hi, x, lh, hx))), ((lh, (hx, K.le.trans(x, t, Bm.Scan.top(m, lo, hi, x, t, end), xt, up))), (Sf.fit(Nat.double(top), Ss.Slot(cs, top, bank), ge, lt, lm), Sf.fits.six(Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top)), ge, lt, lm)))))

def law.all(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +v: Mm.Buffers, +e: {Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}) == gs : Ss.Ws()}, +fc: Firm(top, cs, bank, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()))), +a: Sc.At(n, Nat.double(top), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), End(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Bf.Cpu(pc, top, cs, bank, acc), v, First(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x), Bm.Many(Nat.mul(pg, Nt.Page.words()))), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{x}], cs, bank, v, most)) -> Rest(n, top, cs, bank, most, pc, acc, m, gs, pg, max, Bm.Scan.done(End(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nt.State{m, gs, pg, max, Nil{}}), v, [Nt.Wd.adr{x}]):
  (k1 => i1 => v1 => Mid(n, top, cs, bank, most, pc, acc, gs, pg, max, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), End(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), k1, i1, v1), (Bm.Many(Nat.mul(pg, Nt.Page.words())), (0n, ((First(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), x), ({==}, (a, (pg, (K.le.refl(pg), Sll.set.on(n, top, U32.from_nat(Nat.double(top)), m, gs, Nt.Wds.set(gs, Nt.Reg.top(), Nt.Wd.adr{Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top()))}), pg, max, [Nt.Wd.adr{x}], cs, bank, v, most, e, st)))))),
    (+k => +i => +v1 => +vs => at => +from => goes(n, top, cs, bank, most, pc, acc, gs, pg, max, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), End(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), k, i, v1, vs, from, fc, at),
      (+k => +i => +v1 => +vs => +ws => +u => +d => at => +from => +b => +c => turn(n, top, cs, bank, most, pc, acc, gs, pg, max, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), End(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), m, k, i, v1, vs, ws, u, d, from, b, c, fc, at),
        +k => +i => +v1 => +w => at => +b => +gr => keep => hosts(n, top, cs, bank, most, pc, acc, gs, pg, max, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Scan.top(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), End(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), k, i, v1, w, b, gr, keep, fc, at)))))))

def regs.of(+m: Ss.Ws(), +gs: Ss.Ws(), +x: Nat, +end: Nat, r: Right(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), end)) -> Gc.And(Sll.Reg(gs, Nt.Reg.from()), Gc.And(Sll.Reg(gs, Nt.Reg.to()), Sll.Reg(gs, Nt.Reg.top()))):
  ((+l2, +lh), ((+hx, +xt), _)) = r
  +l1 = K.le.trans(1n, 2n, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), {==}, l2)
  +h1 = K.le.trans(1n, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), l1, lh)
  (Sll.reg.of(gs, Nt.Reg.from(), l1), (Sll.reg.of(gs, Nt.Reg.to(), h1), Sll.reg.of(gs, Nt.Reg.top(), K.le.trans(1n, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), h1, K.le.trans(Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), hx, xt)))))

def state.room(+n: Lr.Nums, +top: Nat, +tw: U32, +ws: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +vs: Ss.Ws(), +cs: List<&2, Fr.Saved>, +bank: Bool, +v: Mm.Buffers, +most: U32, h: Ic.StateInv(n, top, tw, ws, gs, pg, max, vs, cs, bank, v, most)) -> Fr.Room(v, top):
  ((_, (r, _)), _) = h
  r

def law.regs(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +v: Mm.Buffers, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 2), +sl: Held(top, v), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{x}], cs, bank, v, most), +r: Right(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), +ge: Li.Le(128n, Nat.double(Ss.Slot(cs, top, bank))), +lt: Li.Le(2n+Nat.double(Ss.Slot(cs, top, bank)), Sl.Slice.links(Nat.double(top))), +lm: Sst.Lim(Nat.double(top)), h: Gc.And(Sll.Reg(gs, Nt.Reg.from()), Gc.And(Sll.Reg(gs, Nt.Reg.to()), Sll.Reg(gs, Nt.Reg.top())))) -> Rest(n, top, cs, bank, most, pc, acc, m, gs, pg, max, Bm.Scan.done(End(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nt.State{m, gs, pg, max, Nil{}}), v, [Nt.Wd.adr{x}]):
  (+rf, (+rt, (+ra, +rb))) = h
  law.all(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, v, rb, firm(top, cs, bank, m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()), t1, deep, ge, lt, lm, r), start(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, v, mk, none, calm, sl, lt, rf, rt, (ra, rb), r, st), st)

def rest.pick(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +x: Nat, +e: Bm.Entry, +v: Mm.Buffers, +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 2), +sl: Held(top, v), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{x}], cs, bank, v, most), h: Gc.And({Bm.Scan.right(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())) == True{} : Bool}, {Bm.Scan.done(End(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nt.State{m, gs, pg, max, Nil{}}) == e : Bm.Entry})) -> Rest(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, v, [Nt.Wd.adr{x}]):
  (+ok, +ee) = h
  +r = right.of(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words()), ok)
  +ss = Ss.slots(top, cs, bank, t1, deep)
  %ee : Rest(n, top, cs, bank, most, pc, acc, m, gs, pg, max, _, v, [Nt.Wd.adr{x}])
  law.regs(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, v, t1, deep, mk, sl, none, calm, st, r, Sst.frame.ge(top, Ss.Slot(cs, top, bank), cs, ss), Sst.frame.lt(top, Ss.Slot(cs, top, bank), cs, ss), Sst.lim(top, Ss.Slot(cs, top, bank), cs, v, ss, state.room(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, [Nt.Wd.adr{x}], cs, bank, v, most, st)), regs.of(m, gs, x, Nat.mul(pg, Nt.Page.words()), r))

def rest.of(+n: Lr.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +most: U32, +pc: U32, +acc: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, +v: Mm.Buffers, +us: Ss.Ws(), +t1: Li.Le(1n, top), +deep: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +mk: Mt.Marked(v, pc, 2), +sl: Held(top, v), +none: N.Scan.none(v, Nat.double(top)), +calm: S.Control.is(v, 0, 0), +st: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, us, cs, bank, v, most), h: Shape(us, Nt.State{m, gs, pg, max, Nil{}}, e)) -> Rest(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, v, us):
  (+x, (+eu, +ea)) = h
  %Equal.sym(Ss.Ws(), us, [Nt.Wd.adr{x}], eu) : Rest(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, v, _)
  rest.pick(n, top, cs, bank, most, pc, acc, m, gs, pg, max, x, e, v, t1, deep, mk, sl, none, calm, (%eu : Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), m, gs, pg, max, _, cs, bank, v, most); st), Sll.pick.some(Bm.Scan.right(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Bm.Scan.done(End(m, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.from())), Bm.Adr(Nt.Mem.get(gs, Nt.Reg.to())), x, Bm.Adr(Nt.Mem.get(gs, Nt.Reg.top())), Nat.mul(pg, Nt.Page.words())), Nt.State{m, gs, pg, max, Nil{}}), e, ea))

# LAW: Scan.law of lanes_bulk_fn.bend
def scan() -> Bf.Scan.law():
  +n => +top => +cs => +bank => +most => +pc => +acc => +us => +m => +gs => +pg => +max => +e => +v => +t1 => +deep => wide => bulk => +mark => +slice => +none => +calm => +state => +right =>
    rest.of(n, top, cs, bank, most, pc, acc, m, gs, pg, max, e, v, us, t1, deep, mark, held(top, v, slice), none, calm, state, shape(us, Nt.State{m, gs, pg, max, Nil{}}, e, right))
