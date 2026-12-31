# The words that the start of a dispatch reads
# ============================================
#
# Boots of ./lanes_boots.bend says what some of them are, and each other one is there: control has a slice for each lane. Then they are those of ./lanes_boots_start.bend, also after the lane wrote its clock.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/first_start.bend as Fs
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/decides.bend as Dc
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/boots_given.bend as Bg
import ../../Machine/proofs/boots_hears.bend as Bh
import ../../Machine/proofs/owner_start_text.bend as Yo
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_boots_words.bend as Bw
import ./lanes_boots_decide.bend as De
import ./lanes_boots_begin.bend as Bg2
import ./lanes_boots_pass.bend as Bp
import ./lanes_boots_start.bend as Bs
import ./lanes_boots_run.bend as Br
import ./lanes_idle_clock.bend as Ck
import ./lanes_first.bend as Fi
import ./lanes_first_turn.bend as Ft
import ./lanes_epoch.bend as Le
import ./lanes_idle_apart.bend as Ap
import ../../Machine/proofs/reads.bend as Re

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def RS(+two: Nat) -> A.Areas():
  Y.Areas(two)

# A word of the first slice
# -------------------------

def Some.word(+two: Nat, +bs: Mm.Buffers, +r: Nat, +q: U32) -> Data:
  Sigma<&2, &2, U32, x => V.Holds(r, q, x, RS(two), 0, bs)>

def holds.at(+two: Nat, +bs: Mm.Buffers, +r: Nat, +q: U32, +x: U32, +hr: {Nat.is_lt(r, 2n) == True{} : Bool}, +g: {A.Has(RS(two), r, q) == True{} : Bool}, +e: {Me.Read(bs, 0, Gr.U(Ap.Off(two, r, q))) == Some{x} : Maybe<&2, U32>}) -> V.Holds(r, q, x, RS(two), 0, bs):
  ((%Equal.sym(U32, A.Addr(RS(two), 0, r, q), Gr.U(Ap.Off(two, r, q)), Ap.at(two, 0n, r, q, hr)) : {Me.Read(bs, A.Buf(RS(two), r), _) == Some{x} : Maybe<&2, U32>};
    (%Equal.sym(U32, A.Buf(RS(two), r), 0, Ap.buf(two, r, hr)) : {Me.Read(bs, _, Gr.U(Ap.Off(two, r, q))) == Some{x} : Maybe<&2, U32>}; e)), g)

def some.of(+two: Nat, +bs: Mm.Buffers, +r: Nat, +q: U32, +hr: {Nat.is_lt(r, 2n) == True{} : Bool}, +g: {A.Has(RS(two), r, q) == True{} : Bool}, h: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, Gr.U(Ap.Off(two, r, q))) == Some{x} : Maybe<&2, U32>}>) -> Some.word(two, bs, r, q):
  match h:
    case Tuple{+x, +e}:
      (x, holds.at(two, bs, r, q, x, hr, g, e))

def off.le(+two: Nat, +r: Nat, +q: U32, +hq: {U32.is_lt(q, 128) == True{} : Bool}) -> Gc.Le(1n+Ap.Off(two, r, q), Nat.mul(64n, Sl.Slice.size(two))):
  K.le.trans(1n+Ap.Off(two, r, q), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), Ap.off.in(two, r, q, K.lt.le(U32.to_nat(q), 128n, No.lt.nat(q, 128, hq))), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))))

# LEMMA: each word of it is there
def some.word(+two: Nat, +bs: Mm.Buffers, +size: U32, +r: Nat, +q: U32, +fine: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +hr: {Nat.is_lt(r, 2n) == True{} : Bool}, +hq: {U32.is_lt(q, 128) == True{} : Bool}, +g: {A.Has(RS(two), r, q) == True{} : Bool}) -> Some.word(two, bs, r, q):
  some.of(two, bs, r, q, hr, g, Fi.read(bs, two, size, Ap.Off(two, r, q), fine, off.le(two, r, q, hq)))

# All words
# ---------

# what the state says about them
def Knows(+two: Nat, +b: Bool, +q: Bool, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +cl: U32) -> V.Cells():
  [V.Cell{0n, 6, A.Num{pc}}, V.Cell{0n, 7, A.Num{kp}}, V.Cell{0n, 8, A.Num{ax}}, V.Cell{0n, 9, A.Num{sp}}, V.Cell{0n, 10, A.Num{ac}}, V.Cell{1n, 20, A.Num{0}}, V.Cell{1n, 21, A.Num{0}}, V.Cell{1n, 44, A.Num{0}}, V.Cell{1n, 45, A.Num{0}}, V.Cell{1n, G.At.parity(), A.Num{Me.Bit(b)}}, V.Cell{1n, G.At.ground(), A.Num{0}}, V.Cell{1n, G.At.mode(), A.Num{De.Md(q)}}, V.Cell{1n, G.At.park(), A.Num{0}}, V.Cell{1n, G.At.class(), A.Num{cl}}, V.Cell{1n, G.At.echo(), A.Num{0}}]

def All.given(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +bs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Bs.Vals, v => Bs.Given(two, b, q, tn, w, pc, kp, ax, sp, ac, v, bs)>

def given.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +bs: Mm.Buffers, +cl: U32, +k: Yo.Ask, +sh: U32, +sa: U32, +wb: U32, +ep: U32, +x: U32, +o: U32, +f: U32, +kn: V.All(Knows(two, b, q, pc, kp, ax, sp, ac, cl), RS(two), 0, bs), +hk: V.Holds(1n, G.At.asks(), Yo.Ask.num(k), RS(two), 0, bs), +hs: V.Holds(1n, G.At.short(), sh, RS(two), 0, bs),
  +hsa: V.Holds(0n, G.Reg.start(), sa, RS(two), 0, bs), +br: V.All(Bg2.Brd(b, wb, ep), RS(two), 0, bs), +oq: Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +me: Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>,
  +zse: Some.word(two, bs, 1n, 22), +zrd: Some.word(two, bs, 1n, G.At.ready()), +zr0: Some.word(two, bs, 1n, 64), +zp0: Some.word(two, bs, 1n, 65), +zr1: Some.word(two, bs, 1n, 66), +zp1: Some.word(two, bs, 1n, 67), +zr2: Some.word(two, bs, 1n, 68), +zp2: Some.word(two, bs, 1n, 69), +zr3: Some.word(two, bs, 1n, 70), +zp3: Some.word(two, bs, 1n, 71), +zr4: Some.word(two, bs, 1n, 72), +zp4: Some.word(two, bs, 1n, 73), +zr5: Some.word(two, bs, 1n, 74), +zp5: Some.word(two, bs, 1n, 75), +zr6: Some.word(two, bs, 1n, 76), +zp6: Some.word(two, bs, 1n, 77), +zr7: Some.word(two, bs, 1n, 78), +zp7: Some.word(two, bs, 1n, 79), +zhr: Some.word(two, bs, 0n, 4), +zal: Some.word(two, bs, 0n, 34), +ztw: Some.word(two, bs, 0n, 38)) -> All.given(two, b, q, tn, w, pc, kp, ax, sp, ac, bs):
  match kn zse zrd zr0 zp0 zr1 zp1 zr2 zp2 zr3 zp3 zr4 zp4 zr5 zp5 zr6 zp6 zr7 zp7 zhr zal ztw:
    case Tuple{+k0, Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, Tuple{+k5, Tuple{+k6, Tuple{+k7, Tuple{+k8, Tuple{+k9, Tuple{+k10, Tuple{+k11, Tuple{+k12, Tuple{+k13, Tuple{+k14, _}}}}}}}}}}}}}}} Tuple{+se, +hse} Tuple{+rd, +hrd} Tuple{+r0, +hr0} Tuple{+p0, +hp0} Tuple{+r1, +hr1} Tuple{+p1, +hp1} Tuple{+r2, +hr2} Tuple{+p2, +hp2} Tuple{+r3, +hr3} Tuple{+p3, +hp3} Tuple{+r4, +hr4} Tuple{+p4, +hp4} Tuple{+r5, +hr5} Tuple{+p5, +hp5} Tuple{+r6, +hr6} Tuple{+p6, +hp6} Tuple{+r7, +hr7} Tuple{+p7, +hp7} Tuple{+hr, +hhr} Tuple{+al, +hal} Tuple{+tw, +htw}:
      (Bs.Vals{se, rd, cl, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, k, hr, al, tw, sh, sa, wb, ep, x, o}, ((k0, (k1, (k2, (k3, (k4, (k5, (k6, (hse, (hrd, (k7, (k8, (k9, (k10, (k11, (k12, (k13, Unit{})))))))))))))))), ((k14, Unit{}), ((hhr, (hal, (htw, (hk, (hs, Unit{}))))), ((hsa, (hr0, (hp0, (hr1, (hp1, (hr2, (hp2, (hr3, (hp3, (hr4, (hp4, (hr5, (hp5, (hr6, (hp6, (hr7, (hp7, Unit{}))))))))))))))))), (br, (oq, (hf, me))))))))

def freed.of(+two: Nat, +bs: Mm.Buffers, +q: U32, h: Some.word(two, bs, 1n, q)) -> Sigma<&2, &2, U32, f => {Me.Read(bs, 0, U32.add(A.First(RS(two), 1n), q)) == Some{f} : Maybe<&2, U32>}>:
  match h:
    case Tuple{+x, Tuple{+e, _}}:
      (x, (%Gr.zero.l(U32.add(A.First(RS(two), 1n), q)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; e))

# the word of the freed pages in the bank b
def freed(b: Bool, +two: Nat, +bs: Mm.Buffers, +size: U32, +fine: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two))) -> Sigma<&2, &2, U32, f => {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}>:
  match b:
    case True{}:
      freed.of(two, bs, 108, some.word(two, bs, size, 1n, 108, fine, fs, {==}, {==}, {==}))
    case False{}:
      freed.of(two, bs, 107, some.word(two, bs, size, 1n, 107, fine, fs, {==}, {==}, {==}))

def with.freed(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +bs: Mm.Buffers, +size: U32, +fine: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +cl: U32, +k: Yo.Ask, +sh: U32, +sa: U32, +wb: U32, +ep: U32, +x: U32, +o: U32, +kn: V.All(Knows(two, b, q, pc, kp, ax, sp, ac, cl), RS(two), 0, bs), +hk: V.Holds(1n, G.At.asks(), Yo.Ask.num(k), RS(two), 0, bs), +hs: V.Holds(1n, G.At.short(), sh, RS(two), 0, bs),
  +hsa: V.Holds(0n, G.Reg.start(), sa, RS(two), 0, bs), +br: V.All(Bg2.Brd(b, wb, ep), RS(two), 0, bs), +oq: Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, +me: Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>, h: Sigma<&2, &2, U32, f => {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}>) -> All.given(two, b, q, tn, w, pc, kp, ax, sp, ac, bs):
  match h:
    case Tuple{+f, +hf}:
      given.of(two, b, q, tn, w, pc, kp, ax, sp, ac, bs, cl, k, sh, sa, wb, ep, x, o, f, kn, hk, hs, hsa, br, oq, hf, me, some.word(two, bs, size, 1n, 22, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, G.At.ready(), fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 64, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 65, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 66, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 67, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 68, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 69, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 70, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 71, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 72, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 73, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 74, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 75, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 76, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 77, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 78, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 1n, 79, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 0n, 4, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 0n, 34, fine, fs, {==}, {==}, {==}), some.word(two, bs, size, 0n, 38, fine, fs, {==}, {==}, {==}))

# LEMMA: with what the state says, each word that the start reads is there
def given(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +bs: Mm.Buffers, +size: U32, +fine: Fi.Fine(bs, two, size), +fs: Bw.Fits(Sl.Slice.size(two)), +cl: U32, +k: Yo.Ask, +sh: U32, +sa: U32, +wb: U32, +ep: U32, +x: U32, +o: U32, +kn: V.All(Knows(two, b, q, pc, kp, ax, sp, ac, cl), RS(two), 0, bs), +hk: V.Holds(1n, G.At.asks(), Yo.Ask.num(k), RS(two), 0, bs), +hs: V.Holds(1n, G.At.short(), sh, RS(two), 0, bs),
  +hsa: V.Holds(0n, G.Reg.start(), sa, RS(two), 0, bs), +br: V.All(Bg2.Brd(b, wb, ep), RS(two), 0, bs), +oq: Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, +me: Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>) -> All.given(two, b, q, tn, w, pc, kp, ax, sp, ac, bs):
  with.freed(two, b, q, tn, w, pc, kp, ax, sp, ac, bs, size, fine, fs, cl, k, sh, sa, wb, ep, x, o, kn, hk, hs, hsa, br, oq, me, freed(b, two, bs, size, fine, fs))

# After the clock
# ---------------

# none of these words is the clock
def Clear(+two: Nat, +r: Nat, +q: U32) -> Data:
  {Nat.is_eq(Ap.Off(two, r, q), Ap.Off(two, 1n, 23)) == False{} : Bool}

def Clears(ps: V.Cells(), +two: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{V.Cell{+r, +q, _}, rest}:
      K.P2(Clear(two, r, q), Clears(rest, two))

def clear(+two: Nat, +q: U32, +h: {Nat.is_eq(U32.to_nat(q), 23n) == False{} : Bool}) -> Clear(two, 1n, q):
  Equal.trans(Bool, Nat.is_eq(Nat.add(Sl.Slice.links(two), U32.to_nat(q)), Nat.add(Sl.Slice.links(two), 23n)), Nat.is_eq(U32.to_nat(q), 23n), False{}, Ck.left(Sl.Slice.links(two), U32.to_nat(q), 23n), h)

def fits.off(+two: Nat, +r: Nat, +q: U32, +fs: Bw.Fits(Sl.Slice.size(two)), +hq: {U32.is_lt(q, 128) == True{} : Bool}) -> Bw.Fits(Ap.Off(two, r, q)):
  +x = Ap.Off(two, r, q)
  Nu.fits.le(Nm.n32(), x, Sl.Slice.size(two), K.le.trans(x, 1n+x, Sl.Slice.size(two), K.le.succ(x, x, K.le.refl(x)), Ap.off.in(two, r, q, K.lt.le(U32.to_nat(q), 128n, No.lt.nat(q, 128, hq)))), fs)

def after.one(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +p: Ck.Put(bs, cs, two, 0n), +r: Nat, +q: U32, +x: U32, +hr: {Nat.is_lt(r, 2n) == True{} : Bool}, +hq: {U32.is_lt(q, 128) == True{} : Bool}, +n: Clear(two, r, q), h: V.Holds(r, q, x, RS(two), 0, bs)) -> V.Holds(r, q, x, RS(two), 0, cs):
  Bs.cell(two, r, q, x, bs, cs, hr, Br.kept(bs, cs, two, Ap.Off(two, r, q), fs, fits.off(two, r, q, fs, hq), n, p), h)

def after.all(ps: V.Cells(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +p: Ck.Put(bs, cs, two, 0n), +i: {Ap.Ins(ps, Ln.Areas(Ln.Halves(two))) == True{} : Bool}, n: Clears(ps, two), h: V.All(ps, RS(two), 0, bs)) -> V.All(ps, RS(two), 0, cs):
  match ps n h:
    case Nil{} _ _:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{+a, more} Tuple{+b, mores}:
      +rs = Ln.Areas(Ln.Halves(two))
      +j = K.and.l(Nat.is_lt(r, 2n) && U32.is_lt(q, 128), Ap.Fair(r, q), K.and.l((Nat.is_lt(r, 2n) && U32.is_lt(q, 128)) && Ap.Fair(r, q), Ap.Ins(rest, rs), i))
      (after.one(two, bs, cs, fs, p, r, q, A.Real(v, RS(two)), K.and.l(Nat.is_lt(r, 2n), U32.is_lt(q, 128), j), K.and.r(Nat.is_lt(r, 2n), U32.is_lt(q, 128), j), a, b), after.all(rest, two, bs, cs, fs, p, K.and.r((Nat.is_lt(r, 2n) && U32.is_lt(q, 128)) && Ap.Fair(r, q), Ap.Ins(rest, rs), i), more, mores))

def freed.hold(+two: Nat, +bs: Mm.Buffers, +q: U32, +x: U32, +g: {A.Has(RS(two), 1n, q) == True{} : Bool}, h: {Me.Read(bs, 0, U32.add(A.First(RS(two), 1n), q)) == Some{x} : Maybe<&2, U32>}) -> V.Holds(1n, q, x, RS(two), 0, bs):
  ((%Equal.sym(U32, U32.add(0, U32.add(A.First(RS(two), 1n), q)), U32.add(A.First(RS(two), 1n), q), Gr.zero.l(U32.add(A.First(RS(two), 1n), q))) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; h), g)

def freed.back(+two: Nat, +bs: Mm.Buffers, +q: U32, +x: U32, h: V.Holds(1n, q, x, RS(two), 0, bs)) -> {Me.Read(bs, 0, U32.add(A.First(RS(two), 1n), q)) == Some{x} : Maybe<&2, U32>}:
  match h:
    case Tuple{+e, _}:
      %Gr.zero.l(U32.add(A.First(RS(two), 1n), q)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
      e

def after.freed(b: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +p: Ck.Put(bs, cs, two, 0n), +f: U32, +h: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}) -> {Me.Read(cs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}:
  match b:
    case True{}:
      freed.back(two, cs, 108, f, after.one(two, bs, cs, fs, p, 1n, 108, f, {==}, {==}, clear(two, 108, {==}), freed.hold(two, bs, 108, f, {==}, h)))
    case False{}:
      freed.back(two, cs, 107, f, after.one(two, bs, cs, fs, p, 1n, 107, f, {==}, {==}, clear(two, 107, {==}), freed.hold(two, bs, 107, f, {==}, h)))

def after.brd(b: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +p: Ck.Put(bs, cs, two, 0n), +wb: U32, +ep: U32, +h: V.All(Bg2.Brd(b, wb, ep), RS(two), 0, bs)) -> V.All(Bg2.Brd(b, wb, ep), RS(two), 0, cs):
  match b:
    case True{}:
      after.all(Bg2.Brd(True{}, wb, ep), two, bs, cs, fs, p, {==}, (clear(two, 114, {==}), (clear(two, 47, {==}), Unit{})), h)
    case False{}:
      after.all(Bg2.Brd(False{}, wb, ep), two, bs, cs, fs, p, {==}, (clear(two, 109, {==}), (clear(two, 47, {==}), Unit{})), h)

def same(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +j: U32, +x: U32, h: C.Kept(bs, cs, i, j), e: {Me.Read(bs, i, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, i, j) == Some{x} : Maybe<&2, U32>}:
  match h:
    case Tuple{+k, _}:
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, i, j), Me.Read(bs, i, j), Some{x}, k, e)

def after.mem(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +p: Ck.Put(bs, cs, two, 0n), +sa: U32, +x: U32, +o: U32, h: Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, bs)))>) -> Either<&2, &2, {sa == 0 : U32}, K.P2({U32.is_ne(sa, 0) == True{} : Bool}, K.P2({Me.Read(cs, 2, 0) == Some{x} : Maybe<&2, U32>}, V.All(To.Words(0n, 0, o, A.Num{0}, A.Num{0}), Bw.Tops(two), 0, cs)))>:
  match h:
    case Inl{+e}:
      Inl{e}
    case Inr{Tuple{+n, Tuple{+hx, Tuple{Tuple{+m0, +g0}, Tuple{Tuple{+m1, +g1}, Tuple{Tuple{+m2, +g2}, _}}}}}}:
      Inr{(n, (same(bs, cs, 2, 0, x, Br.far(bs, cs, two, 2, 0, {==}, p), hx), ((same(bs, cs, 0, 54, 8192, Br.kept(bs, cs, two, 54n, fs, {==}, {==}, p), m0), g0), ((same(bs, cs, 1, 128, 0, Br.far(bs, cs, two, 1, 128, {==}, p), m1), g1), ((same(bs, cs, 1, 2046, o, Br.far(bs, cs, two, 1, 2046, {==}, p), m2), g2), Unit{})))))}

# LEMMA: the clock is none of these words
def after(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, v: Bs.Vals, +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +p: Ck.Put(bs, cs, two, 0n), h: Bs.Given(two, b, q, tn, w, pc, kp, ax, sp, ac, v, bs)) -> Bs.Given(two, b, q, tn, w, pc, kp, ax, sp, ac, v, cs):
  match v h:
    case Bs.Vals{+se, +rd, +cl, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +k, +hr, +al, +tw, +sh, +sa, +wb, +ep, +x, +o} Tuple{+wd, Tuple{+he, Tuple{+aw, Tuple{+ce, Tuple{+cq, Tuple{+oq, Tuple{+hf, +me}}}}}}}:
      (after.all(De.Words(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), two, bs, cs, fs, p, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, (clear(two, 20, {==}), (clear(two, 21, {==}), (clear(two, 22, {==}), (clear(two, G.At.ready(), {==}), (clear(two, 44, {==}), (clear(two, 45, {==}), (clear(two, G.At.parity(), {==}), (clear(two, G.At.ground(), {==}), (clear(two, G.At.mode(), {==}), (clear(two, G.At.park(), {==}), (clear(two, G.At.class(), {==}), Unit{})))))))))))))))), wd), (after.all([V.Cell{1n, G.At.echo(), A.Num{0}}], two, bs, cs, fs, p, {==}, (clear(two, G.At.echo(), {==}), Unit{}), he), (after.all(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), two, bs, cs, fs, p, {==}, ({==}, ({==}, ({==}, (clear(two, G.At.asks(), {==}), (clear(two, G.At.short(), {==}), Unit{}))))), aw), (after.all(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, two, bs, cs, fs, p, {==}, ({==}, (clear(two, 64, {==}), (clear(two, 65, {==}), (clear(two, 66, {==}), (clear(two, 67, {==}), (clear(two, 68, {==}), (clear(two, 69, {==}), (clear(two, 70, {==}), (clear(two, 71, {==}), (clear(two, 72, {==}), (clear(two, 73, {==}), (clear(two, 74, {==}), (clear(two, 75, {==}), (clear(two, 76, {==}), (clear(two, 77, {==}), (clear(two, 78, {==}), (clear(two, 79, {==}), Unit{}))))))))))))))))), ce),
        (after.brd(b, two, bs, cs, fs, p, wb, ep, cq), (oq, (after.freed(b, two, bs, cs, fs, p, f, hf), after.mem(two, bs, cs, fs, p, sa, x, o, me))))))))
