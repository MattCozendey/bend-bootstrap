# What the start of a dispatch leaves
# ===================================
#
# Each word but a few is as the last dispatch and the host left it: this is Near of ./lanes_boots.bend, with the slices of the other lanes and the words behind the machine.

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
import ./lanes_boots_given.bend as Gi
import ./lanes_idle_after.bend as Af
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/rooms.bend as Ro
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/back_flat.bend as Bf
import ./lanes_boots.bend as B
import ./lanes_boards.bend as Bo
import ./lanes_idle_board.bend as Rb
import ./lanes_boots_act.bend as Act
import ../../Model/proofs/up.bend as Up
import ../../Link/proofs/boot.bend as Lb
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/order.bend as Oo
import ../../../../Shared/proofs/order_inc.bend as Oi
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

# The words that may change
# -------------------------

# the pages of the memory and of the arrays, what the lane asked for, whether it was short, and its clock
def Still(+two: Nat, +j: Nat) -> Data:
  K.P2({Nat.is_eq(j, 34n) == False{} : Bool}, K.P2({Nat.is_eq(j, 38n) == False{} : Bool}, K.P2({Nat.is_eq(j, Ap.Off(two, 1n, G.At.asks())) == False{} : Bool}, K.P2({Nat.is_eq(j, Ap.Off(two, 1n, G.At.short())) == False{} : Bool}, {Nat.is_eq(j, Ap.Off(two, 1n, 23)) == False{} : Bool}))))

def above(a: Nat, x: Nat, h: Gc.Le(1n+a, x)) -> {Nat.is_eq(x, a) == False{} : Bool}:
  match a x h:
    case 0n 0n h:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_ _:
      {==}
    case 1n+_ 0n h:
      K.ff({Nat.is_eq(0n, 1n+a) == False{} : Bool}, h)
    case 1n+p 1n+q h:
      above(p, q, h)

# a word before the links
def still.low(+two: Nat, +j: Nat, +lt: Gc.Le(1n+j, Sl.Slice.links(two)), +a: {Nat.is_eq(j, 34n) == False{} : Bool}, +b: {Nat.is_eq(j, 38n) == False{} : Bool}) -> Still(two, j):
  +o = Sl.Slice.links(two)
  (a, (b, (K.lt.ne(j, Nat.add(o, 123n), K.le.lt(j, Nat.add(o, 123n), K.le.trans(1n+j, o, Nat.add(o, 123n), lt, K.le.add(o, 123n)))), (K.lt.ne(j, Nat.add(o, 89n), K.le.lt(j, Nat.add(o, 89n), K.le.trans(1n+j, o, Nat.add(o, 89n), lt, K.le.add(o, 89n)))), K.lt.ne(j, Nat.add(o, 23n), K.le.lt(j, Nat.add(o, 23n), K.le.trans(1n+j, o, Nat.add(o, 23n), lt, K.le.add(o, 23n))))))))

def high.not(+two: Nat, +i: Nat, +k: Nat, +h: Gc.Le(1n+k, 128n)) -> {Nat.is_eq(Nat.add(Sl.Slice.links(two), i), k) == False{} : Bool}:
  above(k, Nat.add(Sl.Slice.links(two), i), K.le.trans(1n+k, 128n, Nat.add(Sl.Slice.links(two), i), h, K.le.trans(128n, Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), i), K.le.add(128n, Nat.mul(32n, two)), K.le.add(Sl.Slice.links(two), i))))

def of.left(+two: Nat, +i: Nat, +k: Nat, +h: {Nat.is_eq(i, k) == False{} : Bool}) -> {Nat.is_eq(Nat.add(Sl.Slice.links(two), i), Nat.add(Sl.Slice.links(two), k)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(Nat.add(Sl.Slice.links(two), i), Nat.add(Sl.Slice.links(two), k)), Nat.is_eq(i, k), False{}, Ck.left(Sl.Slice.links(two), i, k), h)

# the word i of the links
def still.link(+two: Nat, +i: Nat, +a: {Nat.is_eq(i, 123n) == False{} : Bool}, +b: {Nat.is_eq(i, 89n) == False{} : Bool}, +c: {Nat.is_eq(i, 23n) == False{} : Bool}) -> Still(two, Nat.add(Sl.Slice.links(two), i)):
  (high.not(two, i, 34n, {==}), (high.not(two, i, 38n, {==}), (of.left(two, i, 123n, a), (of.left(two, i, 89n, b), of.left(two, i, 23n, c)))))

# a word behind the slice
def still.far(+two: Nat, +j: Nat, +h: Gc.Le(Sl.Slice.size(two), j)) -> Still(two, j):
  +z = Sl.Slice.size(two)
  (above(34n, j, K.le.trans(35n, z, j, Ap.off.in(two, 0n, 34, {==}), h)), (above(38n, j, K.le.trans(39n, z, j, Ap.off.in(two, 0n, 38, {==}), h)), (above(Ap.Off(two, 1n, G.At.asks()), j, K.le.trans(1n+Ap.Off(two, 1n, G.At.asks()), z, j, Ap.off.in(two, 1n, G.At.asks(), {==}), h)),
    (above(Ap.Off(two, 1n, G.At.short()), j, K.le.trans(1n+Ap.Off(two, 1n, G.At.short()), z, j, Ap.off.in(two, 1n, G.At.short(), {==}), h)), above(Ap.Off(two, 1n, 23), j, K.le.trans(1n+Ap.Off(two, 1n, 23), z, j, Ap.off.in(two, 1n, 23, {==}), h))))))

# The run
# -------

# the first pass from the variables vs, on all buffers with the clock of the lane
def Sees(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers) -> Data:
  K.P2({Me.Read(cs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, K.P2(Sw.Small(two), K.P2(Bw.Fits(Sl.Slice.size(two)), K.P2(L.Room(vs), K.P2(L.Has.all(V.Un(De.Before(two, b, q, tn, w, 0, 0, 0, pc, kp, ax, sp, ac), RS(two)), vs), K.P2(Bs.Given(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, cs), K.P2(Ck.Put(bs, cs, two, 0n), {Bs.First(vs, cs) == Some{Me.St{ws, ds}} : Mst()})))))))

def out.kept(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +i: U32, +j: U32, +e: {Bs.First(vs, cs) == Some{Me.St{ws, ds}} : Mst()}, h: Bs.Out(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, cs, i, j)) -> C.Kept(cs, ds, i, j):
  match h:
    case Tuple{+w2, Tuple{+d2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +k}}}}}}}}}}}}:
      %Ie.same.buffers(ws, w2, ds, d2, Bs.First(vs, cs), e, e2) : C.Kept(cs, _, i, j)
      k

def out.said(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +i: U32, +j: U32, +e: {Bs.First(vs, cs) == Some{Me.St{ws, ds}} : Mst()}, h: Bs.Out(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, cs, i, j)) -> K.P2(Bs.Watched(cs, ds), Bs.Said(two, cs, ds)):
  match h:
    case Tuple{+w2, Tuple{+d2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e2, Tuple{_, Tuple{_, Tuple{_, Tuple{+w, Tuple{+s, _}}}}}}}}}}}}:
      %Ie.same.buffers(ws, w2, ds, d2, Bs.First(vs, cs), e, e2) : K.P2(Bs.Watched(cs, _), Bs.Said(two, cs, _))
      (w, s)

def both(+as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +j: U32, h: C.Kept(as, bs, i, j), g: C.Kept(bs, cs, i, j)) -> C.Kept(as, cs, i, j):
  Bg2.both(as, bs, cs, i, j, h, g)

def seen(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +i: U32, +j: U32, +c: C.Kept(bs, cs, i, j), +p: Bs.Place(two, i, j), +t: Either<&2, &2, S.Control.is(cs, G.Reg.start(), 0), Bs.Top.place(two, i, j)>, h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> C.Kept(bs, ds, i, j):
  match h:
    case Tuple{+code, Tuple{+sm, Tuple{+fs, Tuple{+r, Tuple{+ha, Tuple{+g, Tuple{+put, +e}}}}}}}:
      both(bs, cs, ds, i, j, c, out.kept(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, cs, ws, ds, i, j, e, Bs.start(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, cs, i, j, code, sm, fs, r, ha, p, t, g)))

def said(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> K.P2(Bs.Watched(cs, ds), Bs.Said(two, cs, ds)):
  match h:
    case Tuple{+code, Tuple{+sm, Tuple{+fs, Tuple{+r, Tuple{+ha, Tuple{+g, Tuple{+put, +e}}}}}}}:
      out.said(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, cs, ws, ds, 3, 0, e, Bs.start(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, cs, 3, 0, code, sm, fs, r, ha, Inr{{==}}, Inr{Inr{Inr{({==}, {==})}}}, g))

def sees.put(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> Ck.Put(bs, cs, two, 0n):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+put, _}}}}}}}:
      put

# a word of another buffer than control, but two of the memory
def other(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +i: U32, +j: U32, +n: {U32.is_eq(i, 0) == False{} : Bool}, +t: Either<&2, &2, S.Control.is(cs, G.Reg.start(), 0), Bs.Top.place(two, i, j)>, +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> C.Kept(bs, ds, i, j):
  seen(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, i, j, Br.far(bs, cs, two, i, j, n, sees.put(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)), Inr{n}, t, h)

def sees.fits(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> Bw.Fits(Sl.Slice.size(two)):
  match h:
    case Tuple{_, Tuple{_, Tuple{+fs, _}}}:
      fs

# A word of control
# -----------------

def Reads(+bs: Mm.Buffers, +ds: Mm.Buffers, +j: Nat) -> Data:
  {Me.Read(bs, 0, Gr.U(j)) == Me.Read(ds, 0, Gr.U(j)) : Maybe<&2, U32>}

def reads.of(+bs: Mm.Buffers, +ds: Mm.Buffers, +j: Nat, h: C.Kept(bs, ds, 0, Gr.U(j))) -> Reads(bs, ds, j):
  match h:
    case Tuple{+e, _}:
      Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(j)), Me.Read(bs, 0, Gr.U(j)), e)

def eq.nat(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {b == a : Nat}:
  Equal.sym(Nat, a, b, K.eq.nat(a, b, h))

def word.four(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, k: C.Kept(bs, cs, 0, 4), h: K.P2(Bs.Watched(cs, ds), Bs.Said(two, cs, ds))) -> Reads(bs, ds, 4n):
  match k h:
    case Tuple{+e, _} Tuple{_, Tuple{+f, _}}:
      Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, 4), Me.Read(cs, 0, 4), Me.Read(ds, 0, 4), Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, 4), Me.Read(bs, 0, 4), e), f)

# the place of the frames: Top only reads it
def word.base(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +k: C.Kept(bs, cs, 0, 54), s: K.P2(Bs.Watched(cs, ds), Bs.Said(two, cs, ds))) -> Reads(bs, ds, 54n):
  match s:
    case Tuple{Inl{+z}, _}:
      reads.of(bs, ds, 54n, seen(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 0, 54, k, Inl{(54n, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))}, Inl{z}, h))
    case Tuple{Inr{Tuple{Tuple{+a, +b}, _}}, _}:
      Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, 54), Me.Read(cs, 0, 54), Me.Read(ds, 0, 54), reads.of(bs, cs, 54n, k), Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 54), Some{8192}, Me.Read(ds, 0, 54), a, Equal.sym(Maybe<&2, U32>, Me.Read(ds, 0, 54), Some{8192}, b)))

def word.of(z4: Bool, z5: Bool, +two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +j: Nat, +fj: Bw.Fits(j), +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +e4: {Nat.is_eq(j, 4n) == z4 : Bool}, +e5: {Nat.is_eq(j, 54n) == z5 : Bool}, n: Still(two, j)) -> Reads(bs, ds, j):
  match z4 z5 n:
    case True{} _ _:
      +fs = sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)
      %eq.nat(j, 4n, e4) : Reads(bs, ds, _)
      word.four(two, bs, cs, ds, Br.kept(bs, cs, two, 4n, fs, {==}, {==}, sees.put(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)), said(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h))
    case False{} True{} _:
      +fs = sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)
      %eq.nat(j, 54n, e5) : Reads(bs, ds, _)
      word.base(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h, Br.kept(bs, cs, two, 54n, fs, {==}, {==}, sees.put(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)), said(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h))
    case False{} False{} Tuple{+n1, Tuple{+n2, Tuple{+n3, Tuple{+n4, +n5}}}}:
      +fs = sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)
      reads.of(bs, ds, j, seen(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 0, Gr.U(j), Br.kept(bs, cs, two, j, fs, fj, n5, sees.put(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)), Inl{(j, ({==}, ({==}, (fj, (e4, (n1, (n2, (n3, (n4, Unit{})))))))))}, Inr{Inl{(j, ({==}, ({==}, (fj, e5))))}}, h))

# LEMMA. A word of control that is none of the five
def word(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +j: Nat, +fj: Bw.Fits(j), +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +n: Still(two, j)) -> Reads(bs, ds, j):
  word.of(Nat.is_eq(j, 4n), Nat.is_eq(j, 54n), two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, j, fj, h, {==}, {==}, n)

# Many words
# ----------

def fits.at(+two: Nat, +j: Nat, +fs: Bw.Fits(Sl.Slice.size(two)), +h: Gc.Le(j, Sl.Slice.size(two))) -> Bw.Fits(j):
  Nu.fits.le(Nm.n32(), j, Sl.Slice.size(two), h, fs)

def links.le(+two: Nat, +i: Nat, +h: Gc.Le(i, 128n)) -> Gc.Le(Nat.add(Sl.Slice.links(two), i), Sl.Slice.size(two)):
  Li.lin([i, two], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{128n}}], Li.Ex.add{Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{1n}}}}, {==}, (h, {==}))

def links.start(+two: Nat) -> Gc.Le(Sl.Slice.links(two), Sl.Slice.size(two)):
  Li.lin([two], [], Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==})

def before(+two: Nat, +j: Nat, +h: Gc.Le(1n+j, Sl.Slice.links(two))) -> Gc.Le(j, Sl.Slice.size(two)):
  K.le.trans(j, 1n+j, Sl.Slice.size(two), K.le.succ(j, j, K.le.refl(j)), K.le.trans(1n+j, Sl.Slice.links(two), Sl.Slice.size(two), h, links.start(two)))

def Fine(n: Nat, +i: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      (Bool.not(Nat.is_eq(Nat.add(i, p), 34n)) && Bool.not(Nat.is_eq(Nat.add(i, p), 38n))) && Fine(p, i)

def not.of(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def range.low(n: Nat, +two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +i: Nat, +hn: Gc.Le(Nat.add(i, n), Sl.Slice.links(two)), +ok: {Fine(n, i) == True{} : Bool}, +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> S.Words.both(n, bs, 0, i, ds, 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +j = Nat.add(i, p)
      +le = {(%K.add.succ(i, p) : Gc.Le(_, Sl.Slice.links(two)); hn) : Gc.Le(1n+j, Sl.Slice.links(two))}
      +o = K.and.l(Bool.not(Nat.is_eq(j, 34n)) && Bool.not(Nat.is_eq(j, 38n)), Fine(p, i), ok)
      (word(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, j, fits.at(two, j, sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h), before(two, j, le)), h, still.low(two, j, le, not.of(Nat.is_eq(j, 34n), K.and.l(Bool.not(Nat.is_eq(j, 34n)), Bool.not(Nat.is_eq(j, 38n)), o)), not.of(Nat.is_eq(j, 38n), K.and.r(Bool.not(Nat.is_eq(j, 34n)), Bool.not(Nat.is_eq(j, 38n)), o)))),
        range.low(p, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, i, K.le.trans(j, 1n+j, Sl.Slice.links(two), K.le.succ(j, j, K.le.refl(j)), le), K.and.r(Bool.not(Nat.is_eq(j, 34n)) && Bool.not(Nat.is_eq(j, 38n)), Fine(p, i), ok), h))

# from the word 39 on none is one of the two
def fine.up(n: Nat) -> {Fine(n, 39n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      fine.up(p)

def Links.fine(n: Nat, +i: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n++p:
      (Bool.not(Nat.is_eq(Nat.add(i, p), 123n)) && (Bool.not(Nat.is_eq(Nat.add(i, p), 89n)) && Bool.not(Nat.is_eq(Nat.add(i, p), 23n)))) && Links.fine(p, i)

def range.link(n: Nat, +two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +i: Nat, +hn: Gc.Le(Nat.add(i, n), 128n), +ok: {Links.fine(n, i) == True{} : Bool}, +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> S.Words.both(n, bs, 0, Nat.add(Sl.Slice.links(two), i), ds, 0, Nat.add(Sl.Slice.links(two), i)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +o = Sl.Slice.links(two)
      +j = Nat.add(i, p)
      +le = {(%K.add.succ(i, p) : Gc.Le(_, 128n); hn) : Gc.Le(1n+j, 128n)}
      +le1 = K.le.trans(j, 1n+j, 128n, K.le.succ(j, j, K.le.refl(j)), le)
      +a = Bool.not(Nat.is_eq(j, 123n))
      +c = Bool.not(Nat.is_eq(j, 89n))
      +d = Bool.not(Nat.is_eq(j, 23n))
      +f = K.and.l(a && (c && d), Links.fine(p, i), ok)
      +g = K.and.r(a, c && d, f)
      ((%Equal.sym(Nat, Nat.add(Nat.add(o, i), p), Nat.add(o, j), K.add.assoc(o, i, p)) : Reads(bs, ds, _); word(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, Nat.add(o, j), fits.at(two, Nat.add(o, j), sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h), links.le(two, j, le1)), h, still.link(two, j, not.of(Nat.is_eq(j, 123n), K.and.l(a, c && d, f)), not.of(Nat.is_eq(j, 89n), K.and.l(c, d, g)), not.of(Nat.is_eq(j, 23n), K.and.r(c, d, g))))),
        range.link(p, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, i, le1, K.and.r(a && (c && d), Links.fine(p, i), ok), h))

# as the first lane sees them
def in.view(n: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +i: Nat, +hn: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), h: S.Words.both(n, bs, 0, i, ds, 0, i)) -> S.Words.both(n, v, 0, i, u, 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+e, more}:
      +j = Nat.add(i, p)
      +z = Sl.Slice.size(two)
      +le = {(%K.add.succ(i, p) : Gc.Le(_, Sl.Slice.size(two)); hn) : Gc.Le(1n+j, z)}
      +lt = K.le.lt(j, z, le)
      (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(j)), Me.Read(bs, 0, Gr.U(j)), Me.Read(u, 0, Gr.U(j)), Ft.inside(v, bs, z, j, lt, vw), Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, Gr.U(j)), Me.Read(ds, 0, Gr.U(j)), Me.Read(u, 0, Gr.U(j)), e, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(j)), Me.Read(ds, 0, Gr.U(j)), Ft.inside(u, ds, z, j, lt, uw)))),
        in.view(p, two, v, u, bs, ds, i, K.le.trans(j, 1n+j, z, K.le.succ(j, j, K.le.refl(j)), le), vw, uw, more))
