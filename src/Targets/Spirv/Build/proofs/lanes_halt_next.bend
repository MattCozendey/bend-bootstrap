# After a stop: the machine
# =========================
#
# What Collected of ../../Machine/group.bend (lanes_halt_second.bend) leaves in the buffers of the first lane after the collection of a stop: the registers are those of the new nursery at b, the arrays, the pages and the checkpoint
# are as they were. This is what the way into another stop asks of the machine (Machine of lanes_halt_enter.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/halt_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/writes.bend as Wr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_words.bend as Mw
import ./lanes_make_places.bend as Mp
import ./lanes_halt_same.bend as Hx
import ./lanes_halt_regs.bend as Hr0
import ./lanes_halt_second.bend as Hz

def Read(+bs: Mm.Buffers, +j: U32, +x: U32) -> Data:
  {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}

# a: where the list of the watched frames is. No pieces come at once, and the nursery is large enough
def Ready(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32) -> Data:
  Gc.And(Sw.Small(two), Gc.And(Le.Room(vs), Gc.And(Ar.Areas.fine(Hz.Areas(Ln.Halves(two), a)), Gc.And(Le.Has.all(V.Un(Hz.Facts(ri, on, fl, wd), Hz.Areas(Ln.Halves(two), a)), vs), Gc.And(V.All(Hz.Words(Hz.La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), Hz.Areas(Ln.Halves(two), a), 0, bs), Gc.And({U32.is_ne(Hz.Makes(ri, on, fl, wd, en, U32.sub(ol, 512)), 0) == False{} : Bool}, {U32.is_ne(Hz.Tight(on, fl, cl, U32.sub(ol, 512), Y.Base(gd, Hz.La(w))), 0) == False{} : Bool}))))))

def Done(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers) -> Data:
  {T.Code(G.Collected(), n, vs, bs) == Some{Me.St{Le.Puts(V.Un(Con{V.Fact{G.Again(), Ar.Num{1}}, Hz.Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Hz.Areas(Ln.Halves(two), a)), vs), cs}} : Maybe<&2, Me.St>}

def After(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers) -> Data:
  V.All(Hz.Words(Hz.La.next(w), Hz.Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), ol), Hz.Areas(Ln.Halves(two), a), 0, cs)

# LEMMA: the run
def got(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n)) -> Sigma<&2, &2, Mm.Buffers, cs => K.P2(Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), After(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs))>:
  (+sm, (+r, (+fi, (+ha, (+al, (+hm, +ht)))))) = h
  Hz.got(w, Ln.Halves(two), a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, 0, Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, 0n, 17), hm, ht, r, fi, ha, al, Mw.misses(Hz.Words(Hz.La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), 0n, 17, Hz.Areas(Ln.Halves(two), a), fi, {==}, {==}, {==}))

def kept(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +r: Nat, +j: U32, h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n), +dn: Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +g1: {Ar.Has(Hz.Areas(Ln.Halves(two), a), r, j) == True{} : Bool}, +g2: {Ar.Buf(Hz.Areas(Ln.Halves(two), a), r) == 0 : U32}, +fr: {Mw.Free(Hz.Words(Hz.La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), r, j, Hz.Areas(Ln.Halves(two), a)) == True{} : Bool}) -> C.Kept(bs, cs, 0, Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, r, j)):
  (+sm, (+ro, (+fi, (+ha, (+al, (+hm, +ht)))))) = h
  Hz.kept(w, Ln.Halves(two), a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 0, Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, r, j), hm, ht, ro, fi, ha, al, dn, Mw.misses(Hz.Words(Hz.La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), r, j, Hz.Areas(Ln.Halves(two), a), fi, g1, g2, fr))

# a word that it does not write
def stay(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +j: U32, +h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n), +dn: Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +g1: {Ar.Has(Hz.Areas(Ln.Halves(two), a), 0n, j) == True{} : Bool}, +fr: {Mw.Free(Hz.Words(Hz.La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), 0n, j, Hz.Areas(Ln.Halves(two), a)) == True{} : Bool}) -> {Me.Read(cs, 0, Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, 0n, j)) == Me.Read(bs, 0, Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, 0n, j)) : Maybe<&2, U32>}:
  K.p2.fst({Me.Read(cs, 0, Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, 0n, j)) == Me.Read(bs, 0, Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, 0n, j)) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}, kept(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 0n, j, h, dn, g1, {==}, fr))

def Same(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({Me.Read(cs, 0, 17) == Me.Read(bs, 0, 17) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 19) == Me.Read(bs, 0, 19) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 20) == Me.Read(bs, 0, 20) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 21) == Me.Read(bs, 0, 21) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 22) == Me.Read(bs, 0, 22) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 23) == Me.Read(bs, 0, 23) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 24) == Me.Read(bs, 0, 24) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 25) == Me.Read(bs, 0, 25) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 26) == Me.Read(bs, 0, 26) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 27) == Me.Read(bs, 0, 27) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 28) == Me.Read(bs, 0, 28) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 29) == Me.Read(bs, 0, 29) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 30) == Me.Read(bs, 0, 30) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 31) == Me.Read(bs, 0, 31) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 41) == Me.Read(bs, 0, 41) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 43) == Me.Read(bs, 0, 43) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 44) == Me.Read(bs, 0, 44) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 45) == Me.Read(bs, 0, 45) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 51) == Me.Read(bs, 0, 51) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 54) == Me.Read(bs, 0, 54) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 55) == Me.Read(bs, 0, 55) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 56) == Me.Read(bs, 0, 56) : Maybe<&2, U32>}, {Me.Read(cs, 0, 57) == Me.Read(bs, 0, 57) : Maybe<&2, U32>}))))))))))))))))))))))

# the place of the watched frames is only read
def base.stays(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n), +al: After(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs)) -> {Me.Read(cs, 0, 54) == Me.Read(bs, 0, 54) : Maybe<&2, U32>}:
  (+sm, (+ro, (+fi, (+ha, (+a0, (+hm, +ht)))))) = h
  +x = Ar.Real(Ar.Ptr{2n, 1920}, Hz.Areas(Ln.Halves(two), a))
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 54), Some{x}, Me.Read(bs, 0, 54), K.p2.fst(Read(cs, 54, x), {Ar.Has(Hz.Areas(Ln.Halves(two), a), 0n, 54) == True{} : Bool}, V.find(Hz.Words(Hz.La.next(w), Hz.Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), ol), 0n, 54, Ar.Ptr{2n, 1920}, Hz.Areas(Ln.Halves(two), a), 0, cs, al, {==})),
    Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 54), Some{x}, K.p2.fst(Read(bs, 54, x), {Ar.Has(Hz.Areas(Ln.Halves(two), a), 0n, 54) == True{} : Bool}, V.find(Hz.Words(Hz.La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), 0n, 54, Ar.Ptr{2n, 1920}, Hz.Areas(Ln.Halves(two), a), 0, bs, a0, {==}))))

def same(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n), +dn: Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +al: After(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs)) -> Same(bs, cs):
  (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 17, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 19, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 20, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 21, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 22, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 23, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 24, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 25, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 26, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 27, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 28, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 29, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 30, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 31, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 41, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 43, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 44, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 45, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 51, h, dn, {==}, {==}), (base.stays(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, h, al), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 55, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 56, h, dn, {==}, {==}), stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 57, h, dn, {==}, {==})))))))))))))))))))))))

def Lows(+cs: Mm.Buffers, +b: Nat, +l: Nat, +z: Nat) -> Data:
  Gc.And(Read(cs, 16, S.Bytes(b)), Gc.And(Read(cs, 18, S.Bytes(l)), Gc.And(Read(cs, 40, S.Bytes(b)), Gc.And(Read(cs, 50, S.Bytes(l)), Read(cs, 42, S.Bytes(z))))))

def lows(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +b: Nat, +z: Nat, +al: After(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +eb: {Y.Base(gd, Hz.La(w)) == S.Bytes(b) : U32}, +ez: {ol == S.Bytes(z) : U32}, +le: Gc.Le(64n, z)) -> Lows(cs, b, Nat.sub(z, 64n), z):
  +el = {(%Equal.sym(U32, ol, S.Bytes(z), ez) : {U32.sub(_, 512) == S.Bytes(Nat.sub(z, 64n)) : U32}; Mn.room(z, le)) : {U32.sub(ol, 512) == S.Bytes(Nat.sub(z, 64n)) : U32}}
  ((%eb : Read(cs, 16, _); K.p2.fst(Read(cs, 16, Y.Base(gd, Hz.La(w))), {Ar.Has(Hz.Areas(Ln.Halves(two), a), 0n, 16) == True{} : Bool}, V.find(Hz.Words(Hz.La.next(w), Hz.Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), ol), 0n, 16, Ar.Num{Y.Base(gd, Hz.La(w))}, Hz.Areas(Ln.Halves(two), a), 0, cs, al, {==}))), ((%el : Read(cs, 18, _); K.p2.fst(Read(cs, 18, U32.sub(ol, 512)), {Ar.Has(Hz.Areas(Ln.Halves(two), a), 0n, 18) == True{} : Bool}, V.find(Hz.Words(Hz.La.next(w), Hz.Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), ol), 0n, 18, Ar.Num{U32.sub(ol, 512)}, Hz.Areas(Ln.Halves(two), a), 0, cs, al, {==}))), ((%eb : Read(cs, 40, _); K.p2.fst(Read(cs, 40, Y.Base(gd, Hz.La(w))), {Ar.Has(Hz.Areas(Ln.Halves(two), a), 0n, 40) == True{} : Bool}, V.find(Hz.Words(Hz.La.next(w), Hz.Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), ol), 0n, 40, Ar.Num{Y.Base(gd, Hz.La(w))}, Hz.Areas(Ln.Halves(two), a), 0, cs, al, {==}))), ((%el : Read(cs, 50, _); K.p2.fst(Read(cs, 50, U32.sub(ol, 512)), {Ar.Has(Hz.Areas(Ln.Halves(two), a), 0n, 50) == True{} : Bool}, V.find(Hz.Words(Hz.La.next(w), Hz.Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), ol), 0n, 50, Ar.Num{U32.sub(ol, 512)}, Hz.Areas(Ln.Halves(two), a), 0, cs, al, {==}))), (%ez : Read(cs, 42, _); K.p2.fst(Read(cs, 42, ol), {Ar.Has(Hz.Areas(Ln.Halves(two), a), 0n, 42) == True{} : Bool}, V.find(Hz.Words(Hz.La.next(w), Hz.Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), ol), 0n, 42, Ar.Num{ol}, Hz.Areas(Ln.Halves(two), a), 0, cs, al, {==})))))))

def high.of(+nn: Lr.Nums, +w: Nt.Wd, +p: Nat, +bs: Mm.Buffers, +i: Nat, +f: Mn.Near(p), +e: {w == Nt.Wd.adr{p} : Nt.Wd}, h: Ls.Has(nn, w, bs, 0, i)) -> {Me.Read(bs, 0, U32.add(Ls.At(i), 1)) == Some{0} : Maybe<&2, U32>}:
  Mp.high(nn, p, bs, i, f, (%e : Ls.Has(nn, _, bs, 0, i); h))

def Nears(+b: Nat, +l: Nat, +from: Nt.Wd, +z: Nat, +hp0: Nat, +l0: Nat, +start: Nat, +lim: Nat) -> Data:
  Gc.And(Mn.Near(b), Gc.And(Mn.Near(l), Gc.And(Mn.Near(Gc.Wd.place(from)), Gc.And(Mn.Near(z), Gc.And(Mn.Near(hp0), Gc.And(Mn.Near(l0), Gc.And(Mn.Near(start), Mn.Near(lim))))))))

def regs.of(+nn: Lr.Nums, +bs: Mm.Buffers, +cs: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +l: Nat, +z: Nat, +hp0: Nat, +l0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: List<&2, Gc.Spot>, +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, be: N.Halted.regs(nn, bs, start, lim, base, z, z, 0n, Gc.Regs{hp0, l0, from, to, top, full, end, next}), hi: N.Highs.zero(bs), sa: Same(bs, cs), lo: Lows(cs, b, l, z), ne: Nears(b, l, from, z, hp0, l0, start, lim)) ->
  Hr0.Regs.before(nn, cs, b, l, base, z, b, l, from, to, top, full, end, next, Nil{}, olds):
  match be hi sa lo ne:
    case Tuple{Tuple{+a8, Tuple{+a9, Tuple{+a10, Tuple{+a11, Tuple{+a12, Tuple{+a13, Tuple{+a14, Tuple{+a15, _}}}}}}}}, Tuple{+a20, Tuple{+a21, Tuple{+a22, Tuple{+a25, Tuple{+a27, +a28}}}}}}
      _
      Tuple{+s17, Tuple{+s19, Tuple{+s20, Tuple{+s21, Tuple{+s22, Tuple{+s23, Tuple{+s24, Tuple{+s25, Tuple{+s26, Tuple{+s27, Tuple{+s28, Tuple{+s29, Tuple{+s30, Tuple{+s31, Tuple{+s41, Tuple{+s43, Tuple{+s44, Tuple{+s45, Tuple{+s51, Tuple{+s54, Tuple{+s55, Tuple{+s56, +s57}}}}}}}}}}}}}}}}}}}}}}
      Tuple{+w16, Tuple{+w18, Tuple{+w40, Tuple{+w50, +w42}}}}
      Tuple{+n1, Tuple{+n2, Tuple{+n3, Tuple{+n4, Tuple{+n5, Tuple{+n6, Tuple{+n7, +n8}}}}}}}:
      (((Mp.has(nn, b, cs, 8n, n1, w16, Hr0.zero(bs, cs, 17, s17, Mp.high(nn, hp0, bs, 8n, n5, a8))), (Mp.has(nn, l, cs, 9n, n2, w18, Hr0.zero(bs, cs, 19, s19, Mp.high(nn, l0, bs, 9n, n6, a9))), (Mp.stays(nn, from, bs, cs, 10n, s20, s21, a10), (Mp.stays(nn, to, bs, cs, 11n, s22, s23, a11), (Mp.stays(nn, Nt.Wd.adr{top}, bs, cs, 12n, s24, s25, a12), (Mp.stays(nn, Nt.Wd.adr{full}, bs, cs, 13n, s26, s27, a13), (Mp.stays(nn, Nt.Wd.adr{end}, bs, cs, 14n, s28, s29, a14), (Mp.stays(nn, next, bs, cs, 15n, s30, s31, a15), Unit{})))))))),
        (Mp.has(nn, b, cs, 20n, n1, w40, Hr0.zero(bs, cs, 41, s41, Mp.high(nn, start, bs, 20n, n7, a20))), (Mp.has(nn, z, cs, 21n, n4, w42, Hr0.zero(bs, cs, 43, s43, Mp.high(nn, z, bs, 21n, n4, a21))), (Mp.stays(nn, Nt.Wd.num{0n}, bs, cs, 22n, s44, s45, a22), (Mp.has(nn, l, cs, 25n, n2, w50, Hr0.zero(bs, cs, 51, s51, Mp.high(nn, lim, bs, 25n, n8, a25))), Mp.stays(nn, Nt.Wd.adr{base}, bs, cs, 27n, s54, s55, a27)))))),
        (Hr0.zero(bs, cs, 21, s21, high.of(nn, from, Gc.Wd.place(from), bs, 10n, n3, ef, a10)), Hr0.zero(bs, cs, 57, s57, Mp.high(nn, z, bs, 28n, n4, a28))))

# LEMMA: the registers of the first lane, with the empty nursery at b
def regs(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n), +dn: Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +al: After(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +nn: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +b: Nat, +z: Nat, +hp0: Nat, +l0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: List<&2, Gc.Spot>, +eb: {Y.Base(gd, Hz.La(w)) == S.Bytes(b) : U32}, +ez: {ol == S.Bytes(z) : U32}, +le: Gc.Le(64n, z), +ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd},
  +be: N.Halted.regs(nn, bs, start, lim, base, z, z, 0n, Gc.Regs{hp0, l0, from, to, top, full, end, next}), +hi: N.Highs.zero(bs), +ne: Nears(b, Nat.sub(z, 64n), from, z, hp0, l0, start, lim)) -> Hr0.Regs.before(nn, cs, b, Nat.sub(z, 64n), base, z, b, Nat.sub(z, 64n), from, to, top, full, end, next, Nil{}, olds):
  regs.of(nn, bs, cs, start, lim, base, b, Nat.sub(z, 64n), z, hp0, l0, from, to, top, full, end, next, olds, ef, be, hi, same(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, h, dn, al), lows(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, b, z, al, eb, ez, le), ne)

# The pages and the arrays
# ------------------------

def others(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +k: U32, e: Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), w1: {Sp.Spares(G.Collected(), k) == True{} : Bool}) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  Sp.spares(G.Collected(), k, w1)(n)(vs)(bs)(Le.Puts(V.Un(Con{V.Fact{G.Again(), Ar.Num{1}}, Hz.Told(w, Con{V.Fact{G.Mode(), Ar.Num{G.Mode.none()}}, [V.Fact{G.Ent(), Ar.Num{en}}]})}, Hz.Areas(Ln.Halves(two), a)), vs))(cs)(e)

def counted(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n), +dn: Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs)) -> Hx.Counted(bs, cs):
  (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 32, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 33, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 34, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 35, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 36, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 37, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 38, h, dn, {==}, {==}), stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 39, h, dn, {==}, {==}))))))))

# LEMMA: they stay
def arrays(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n), +dn: Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +nn: Lr.Nums, +m: List<&2, Nt.Wd>, +end: Nat, +ar: Gc.And(Gc.And(Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), nn, bs), S.Arrays.zero(bs, Nt.Mem.get(m, Nt.Flat.at()))), Hp.Ex(Nat, p => Gc.And({end == Nat.mul(p, Nt.Page.words()) : Nat}, Ls.Counts(True{}, bs, 1, 16n, p))))) ->
  Gc.And(Gc.And(Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), nn, cs), S.Arrays.zero(cs, Nt.Mem.get(m, Nt.Flat.at()))), Hp.Ex(Nat, p => Gc.And({end == Nat.mul(p, Nt.Page.words()) : Nat}, Ls.Counts(True{}, cs, 1, 16n, p)))):
  Hx.arrays.go(bs, cs, nn, m, end, counted(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, h, dn), others(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 1, dn, {==}), others(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 2, dn, {==}), ar)

# The checkpoint
# --------------

def addr(+two: Nat, +a: Nat, +i: Nat) -> {Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, 1n, Gr.U(i)) == U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)) : U32}:
  Hx.addr(two, i)

def link.stay(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +i: Nat, +h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n), +dn: Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +g1: {Ar.Has(Hz.Areas(Ln.Halves(two), a), 1n, Gr.U(i)) == True{} : Bool}, +fr: {Mw.Free(Hz.Words(Hz.La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), 1n, Gr.U(i), Hz.Areas(Ln.Halves(two), a)) == True{} : Bool}) -> {S.Link(cs, two, Gr.U(i)) == S.Link(bs, two, Gr.U(i)) : Maybe<&2, U32>}:
  %addr(two, a, i) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 0, Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, 1n, Gr.U(i))) == Me.Read(bs, 0, Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, 1n, Gr.U(i))) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}, kept(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 1n, Gr.U(i), h, dn, g1, {==}, fr))

def link.is(+ps: V.Cells(), +two: Nat, +a: Nat, +bs: Mm.Buffers, +i: Nat, +x: U32, +al: V.All(ps, Hz.Areas(Ln.Halves(two), a), 0, bs), f: {V.Find(ps, 1n, Gr.U(i)) == Some{Ar.Num{x}} : Maybe<&2, Ar.Val>}) -> S.Link.is(bs, two, Gr.U(i), x):
  %addr(two, a, i) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(bs, 0, Ar.Addr(Hz.Areas(Ln.Halves(two), a), 0, 1n, Gr.U(i))) == Some{x} : Maybe<&2, U32>}, {Ar.Has(Hz.Areas(Ln.Halves(two), a), 1n, Gr.U(i)) == True{} : Bool}, V.find(ps, 1n, Gr.U(i), Ar.Num{x}, Hz.Areas(Ln.Halves(two), a), 0, bs, al, f))

# where the checkpoint ends stays, but after the last stop
def ground(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n), +al: After(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +ek: {Hz.Gd.next(w, gd) == gd : U32}) -> {S.Link(cs, two, Gr.U(124n)) == S.Link(bs, two, Gr.U(124n)) : Maybe<&2, U32>}:
  (+sm, (+ro, (+fi, (+ha, (+a0, (+hm, +ht)))))) = h
  Equal.trans(Maybe<&2, U32>, S.Link(cs, two, Gr.U(124n)), Some{gd}, S.Link(bs, two, Gr.U(124n)), (%ek : {S.Link(cs, two, Gr.U(124n)) == Some{_} : Maybe<&2, U32>}; link.is(Hz.Words(Hz.La.next(w), Hz.Gd.next(w, gd), 0, 0, G.Mode.none(), cl, en, Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), Y.Base(gd, Hz.La(w)), U32.sub(ol, 512), ol), two, a, cs, 124n, Hz.Gd.next(w, gd), al, {==})), Equal.sym(Maybe<&2, U32>, S.Link(bs, two, Gr.U(124n)), Some{gd}, link.is(Hz.Words(Hz.La(w), gd, ho, fu, G.Mode.stop(), cl, en, r16, r18, sa, li, ol), two, a, bs, 124n, gd, a0, {==})))

# LEMMA: the checkpoint stays
def marks(+w: Hz.Way, +two: Nat, +a: Nat, +ri: U32, +on: U32, +fl: U32, +wd: U32, +gd: U32, +ho: U32, +fu: U32, +cl: U32, +en: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +ol: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +cs: Mm.Buffers, +h: Ready(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n), +dn: Done(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +al: After(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs), +ek: {Hz.Gd.next(w, gd) == gd : U32}) -> Hx.Marks.same(bs, cs, two):
  (ground(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, h, al, ek), (link.stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 58n, h, dn, {==}, {==}), (link.stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 59n, h, dn, {==}, {==}), (link.stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 60n, h, dn, {==}, {==}), (link.stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 61n, h, dn, {==}, {==}), (link.stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 62n, h, dn, {==}, {==}), (link.stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 63n, h, dn, {==}, {==}), (stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 28, h, dn, {==}, {==}), stay(w, two, a, ri, on, fl, wd, gd, ho, fu, cl, en, r16, r18, sa, li, ol, vs, bs, n, cs, 29, h, dn, {==}, {==})))))))))
