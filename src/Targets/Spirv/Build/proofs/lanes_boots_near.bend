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
import ./lanes_boots_opens.bend as Op
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/rooms.bend as Ro
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/back_flat.bend as Bf
import ./lanes_boots.bend as B
import ./lanes_sees.bend as Sn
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
import ../../Machine/proofs/spares.bend as Sp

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
    case Tuple{+w2, Tuple{+d2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, _}}}}}}}}}}}}}:
      %Ie.same.buffers(ws, w2, ds, d2, Bs.First(vs, cs), e, e2) : C.Kept(cs, _, i, j)
      k

def out.said(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +i: U32, +j: U32, +e: {Bs.First(vs, cs) == Some{Me.St{ws, ds}} : Mst()}, h: Bs.Out(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, cs, i, j)) -> K.P2(Bs.Watched(q, cs, ds), Bs.Said(two, cs, ds)):
  match h:
    case Tuple{+w2, Tuple{+d2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e2, Tuple{_, Tuple{_, Tuple{_, Tuple{+w, Tuple{+s, _}}}}}}}}}}}}:
      %Ie.same.buffers(ws, w2, ds, d2, Bs.First(vs, cs), e, e2) : K.P2(Bs.Watched(q, cs, _), Bs.Said(two, cs, _))
      (w, s)

def both(+as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +j: U32, h: C.Kept(as, bs, i, j), g: C.Kept(bs, cs, i, j)) -> C.Kept(as, cs, i, j):
  Bg2.both(as, bs, cs, i, j, h, g)

def seen(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +i: U32, +j: U32, +c: C.Kept(bs, cs, i, j), +p: Bs.Place(two, i, j), +t: Either<&2, &2, S.Control.is(cs, G.Reg.start(), 0), Bs.Top.place(two, i, j)>, h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> C.Kept(bs, ds, i, j):
  match h:
    case Tuple{+code, Tuple{+sm, Tuple{+fs, Tuple{+r, Tuple{+ha, Tuple{+g, Tuple{+put, +e}}}}}}}:
      both(bs, cs, ds, i, j, c, out.kept(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, cs, ws, ds, i, j, e, Bs.start(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, cs, i, j, code, sm, fs, r, ha, p, t, g)))

def said(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> K.P2(Bs.Watched(q, cs, ds), Bs.Said(two, cs, ds)):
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

def word.four(+two: Nat, +q: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, k: C.Kept(bs, cs, 0, 4), h: K.P2(Bs.Watched(q, cs, ds), Bs.Said(two, cs, ds))) -> Reads(bs, ds, 4n):
  match k h:
    case Tuple{+e, _} Tuple{_, Tuple{+f, _}}:
      Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, 4), Me.Read(cs, 0, 4), Me.Read(ds, 0, 4), Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, 4), Me.Read(bs, 0, 4), e), f)

# the place of the frames: Top only reads it
def word.base(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +k: C.Kept(bs, cs, 0, 54), s: K.P2(Bs.Watched(q, cs, ds), Bs.Said(two, cs, ds))) -> Reads(bs, ds, 54n):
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
      word.four(two, q, bs, cs, ds, Br.kept(bs, cs, two, 4n, fs, {==}, {==}, sees.put(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)), said(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h))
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

# What the host said
# ------------------

# a word that the clock is not, back in the view
def back(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: Nat, +x: U32, +lt: {Nat.is_lt(j, Sl.Slice.size(two)) == True{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +e: Reads(bs, cs, j), +h: S.Control.is(cs, Gr.U(j), x)) -> S.Control.is(v, Gr.U(j), x):
  Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(j)), Me.Read(bs, 0, Gr.U(j)), Some{x}, Ft.inside(v, bs, Sl.Slice.size(two), j, lt, vw), Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, Gr.U(j)), Me.Read(cs, 0, Gr.U(j)), Some{x}, e, h))

def link.control(+two: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, h: S.Link.is(v, two, Gr.U(i), x)) -> S.Control.is(v, Gr.U(Nat.add(Sl.Slice.links(two), i)), x):
  %Gr.add.nat(Sl.Slice.links(two), i) : {Me.Read(v, 0, _) == Some{x} : Maybe<&2, U32>}
  h

def control.link(+two: Nat, +v: Mm.Buffers, +i: Nat, +x: U32, h: S.Control.is(v, Gr.U(Nat.add(Sl.Slice.links(two), i)), x)) -> S.Link.is(v, two, Gr.U(i), x):
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.U(Nat.add(Sl.Slice.links(two), i)), Gr.add.nat(Sl.Slice.links(two), i)) : {Me.Read(v, 0, _) == Some{x} : Maybe<&2, U32>}
  h

def back.link(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +x: U32, +fs: Bw.Fits(Sl.Slice.size(two)), +hi: Gc.Le(1n+i, 128n), +n: {Nat.is_eq(i, 23n) == False{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +put: Ck.Put(bs, cs, two, 0n), h: S.Link.is(cs, two, Gr.U(i), x)) -> S.Link.is(v, two, Gr.U(i), x):
  +j = Nat.add(Sl.Slice.links(two), i)
  +le = Sl.link.word(two, i, hi)
  control.link(two, v, i, x, back(two, v, bs, cs, j, x, K.le.lt(j, Sl.Slice.size(two), le), vw, reads.of(bs, cs, j, Br.kept(bs, cs, two, j, fs, fits.at(two, j, fs, K.le.trans(j, 1n+j, Sl.Slice.size(two), K.le.succ(j, j, K.le.refl(j)), le)), of.left(two, i, 23n, n), put)), link.control(two, cs, i, x, h)))

def same.two(+m: Maybe<&2, U32>, +a: U32, +b: U32, +e: {m == Some{a} : Maybe<&2, U32>}, +f: {m == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, m, Some{b}, Equal.sym(Maybe<&2, U32>, m, Some{a}, e), f))

# what the word 4 says, for the buffer q that was asked for
def asked.said(+two: Nat, +v: Mm.Buffers, +q: U32, +n: {U32.is_eq(q, 0) == False{} : Bool}, +a: S.Link.is(v, two, G.At.asks(), q), h: B.Asks.said(two, v)) -> B.Pages.said(v, q):
  match h:
    case Tuple{+x, Tuple{+l, Inl{+e}}}:
      +e1 = {same.two(Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.asks())), q, x, a, l) : {q == x : U32}}
      K.ft(B.Pages.said(v, q), Equal.trans(Bool, True{}, U32.is_eq(q, 0), False{}, (%Equal.sym(U32, q, 0, Equal.trans(U32, q, x, 0, e1, e)) : {True{} == U32.is_eq(_, 0) : Bool}; {==}), n))
    case Tuple{+x, Tuple{+l, Inr{Tuple{_, +p}}}}:
      %Equal.sym(U32, q, x, same.two(Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.asks())), q, x, a, l)) : B.Pages.said(v, _)
      p

def short.said(+two: Nat, +v: Mm.Buffers, +a: S.Link.is(v, two, G.At.short(), 2), h: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1))) -> B.Pages.said(v, 1):
  match h:
    case Inl{Tuple{+x, Tuple{+l, +n}}}:
      K.ft(B.Pages.said(v, 1), (%Equal.sym(U32, 2, x, same.two(Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.short())), 2, x, a, l)) : {U32.is_eq(_, 2) == False{} : Bool}; n))
    case Inr{+p}:
      p

# the buffer k is as long in the two views
def Long(+v: Mm.Buffers, +u: Mm.Buffers, +k: U32) -> Data:
  {W.Size(u, k) == W.Size(v, k) : Maybe<&2, U32>}

def all.of(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +k: U32, +y: U32, +l: Long(v, u, k), +h4: S.Control.is(v, 4, y), +hu: S.Control.is(u, i, y), h: B.Pages.said(v, k)) -> B.Pages.all(u, i, k):
  match h:
    case Tuple{+p, Tuple{+a, Tuple{+lt, +s}}}:
      (y, (hu, ((%same.two(Me.Read(v, 0, 4), p, y, a, h4) : S.Yes(U32.is_lt(_, 65536)); lt), Equal.trans(Maybe<&2, U32>, W.Size(u, k), W.Size(v, k), Some{U32.mul(y, 16384)}, l, (%same.two(Me.Read(v, 0, 4), p, y, a, h4) : {W.Size(v, k) == Some{U32.mul(_, 16384)} : Maybe<&2, U32>}; s)))))

def near.pages.of(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +k: U32, +y: U32, +l: Long(v, u, k), +h4: S.Control.is(v, 4, y), +hu: S.Control.is(u, i, y), +h: B.Pages.said(v, k)) -> B.Pages.near(v, u, i, k):
  Inr{all.of(v, u, i, k, y, l, h4, hu, h)}

# The other buffers
# -----------------

def two.then(+a: Mm.Buffers, +b: Mm.Buffers, +c: Mm.Buffers, h: K.P2({Mm.Buffers.at(a, 2) == Mm.Buffers.at(b, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(a, 3) == Mm.Buffers.at(b, 3) : Maybe<&2, Mm.Buffer>}), k: K.P2({Mm.Buffers.at(b, 2) == Mm.Buffers.at(c, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(b, 3) == Mm.Buffers.at(c, 3) : Maybe<&2, Mm.Buffer>})) -> K.P2({Mm.Buffers.at(a, 2) == Mm.Buffers.at(c, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(a, 3) == Mm.Buffers.at(c, 3) : Maybe<&2, Mm.Buffer>}):
  (h2, h3) = h
  (k2, k3) = k
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(a, 2), Mm.Buffers.at(b, 2), Mm.Buffers.at(c, 2), h2, k2), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(a, 3), Mm.Buffers.at(b, 3), Mm.Buffers.at(c, 3), h3, k3))

def out.program(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +i: U32, +j: U32, +e: {Bs.First(vs, cs) == Some{Me.St{ws, ds}} : Mst()}, h: Bs.Out(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, cs, i, j)) -> K.P2({Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>}):
  match h:
    case Tuple{+w2, Tuple{+d2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+k, _}}}}}}}}}}}}}}:
      %Ie.same.buffers(ws, w2, ds, d2, Bs.First(vs, cs), e, e2) : K.P2({Mm.Buffers.at(_, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(_, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>})
      k

def clock.program(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, p: Ck.Put(bs, cs, two, 0n)) -> K.P2({Mm.Buffers.at(cs, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}):
  match p:
    case Tuple{+y, +w}:
      (Sp.write.at(Mm.Buffers.at(bs, 0), bs, 0, Gr.U(Ck.Clock(two, 0n)), y, cs, 2, {==}, w), Sp.write.at(Mm.Buffers.at(bs, 0), bs, 0, Gr.U(Ck.Clock(two, 0n)), y, cs, 3, {==}, w))

# the arrays and the program stay
def program(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> K.P2({Mm.Buffers.at(ds, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}):
  match h:
    case Tuple{+code, Tuple{+sm, Tuple{+fs, Tuple{+r, Tuple{+ha, Tuple{+g, Tuple{+put, +e}}}}}}}:
      +o = {out.program(two, b, q, tn, w, pc, kp, ax, sp, ac, vs, cs, ws, ds, 3, 0, e, Bs.start(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, cs, 3, 0, code, sm, fs, r, ha, Inr{{==}}, Inr{Inr{Inr{({==}, {==})}}}, g)) : K.P2({Mm.Buffers.at(ds, 2) == Mm.Buffers.at(cs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>})}
      +c = {clock.program(two, bs, cs, put) : K.P2({Mm.Buffers.at(cs, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(cs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>})}
      two.then(ds, cs, bs, o, c)

def long.of(+v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +k: U32, +a: {Mm.Buffers.at(v, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}, +b: {Mm.Buffers.at(u, k) == Mm.Buffers.at(ds, k) : Maybe<&2, Mm.Buffer>}, h: C.Kept(bs, ds, k, 0)) -> Long(v, u, k):
  match h:
    case Tuple{_, +s}:
      Equal.trans(Maybe<&2, U32>, W.Size(u, k), W.Size(ds, k), W.Size(v, k), Bf.size.at(ds, u, k, b), Equal.trans(Maybe<&2, U32>, W.Size(ds, k), W.Size(bs, k), W.Size(v, k), s, Equal.sym(Maybe<&2, U32>, W.Size(v, k), W.Size(bs, k), Bf.size.at(bs, v, k, a))))

# a word that stays, in the two views
def far.view(+v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +k: U32, +j: U32, +a: {Mm.Buffers.at(v, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}, +b: {Mm.Buffers.at(u, k) == Mm.Buffers.at(ds, k) : Maybe<&2, Mm.Buffer>}, h: C.Kept(bs, ds, k, j)) -> {Me.Read(v, k, j) == Me.Read(u, k, j) : Maybe<&2, U32>}:
  match h:
    case Tuple{+e, _}:
      Equal.trans(Maybe<&2, U32>, Me.Read(v, k, j), Me.Read(bs, k, j), Me.Read(u, k, j), Sp.reads(v, bs, k, j, a), Equal.sym(Maybe<&2, U32>, Me.Read(u, k, j), Me.Read(bs, k, j), Equal.trans(Maybe<&2, U32>, Me.Read(u, k, j), Me.Read(ds, k, j), Me.Read(bs, k, j), Sp.reads(u, ds, k, j, b), e)))

# The memory: way: the lane has no registers, or its frames begin at 8192
def Way(+q: Bool, +cs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Either<&2, &2, S.Control.is(cs, G.Reg.start(), 0), K.P2(S.Control.is(v, G.Reg.base(), 8192), K.P2({Me.Read(v, 1, 128) == Some{0} : Maybe<&2, U32>}, K.P2({Me.Read(ds, 1, 128) == Some{0} : Maybe<&2, U32>}, {Me.Read(ds, 1, 2046) == Some{To.Keeps(0, De.Md(q))} : Maybe<&2, U32>})))>

def way(+q: Bool, +cs: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +e: {Me.Read(v, 0, G.Reg.start()) == Me.Read(cs, 0, G.Reg.start()) : Maybe<&2, U32>}, c: B.Count.zero(v), h: K.P2(Bs.Watched(q, cs, ds), Bs.Said(two, cs, ds))) -> Way(q, cs, ds, v):
  match c h:
    case Inl{+y} _:
      Inl{(%e : {_ == Some{0} : Maybe<&2, U32>}; y)}
    case Inr{_} Tuple{Inl{+z}, _}:
      Inl{z}
    case Inr{Tuple{+c0, Tuple{+c1, _}}} Tuple{Inr{Tuple{_, Tuple{+d1, +d2}}}, _}:
      Inr{(c0, (c1, (d1, d2)))}

def Spot(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +j: U32) -> Data:
  Gc.Alt({Me.Read(v, 1, j) == Me.Read(u, 1, j) : Maybe<&2, U32>}, Gc.And(B.Spare.is(v, j), B.Spare.most(two, v, Me.Read(u, 1, j))))

def of.u(+u: Mm.Buffers, +ds: Mm.Buffers, +j: U32, +x: U32, +b: {Mm.Buffers.at(u, 1) == Mm.Buffers.at(ds, 1) : Maybe<&2, Mm.Buffer>}, +e: {Me.Read(ds, 1, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(u, 1, j) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, j), Me.Read(ds, 1, j), Some{x}, Sp.reads(u, ds, 1, j, b), e)

# the number of the mode, and the mode before the start
def number(q: Bool) -> {Some{To.Keeps(0, De.Md(q))} == Some{U32.from_nat(Sn.Cap.of(De.Md(q)))} : Maybe<&2, U32>}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def given.mode(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, gv: Bs.Vals, +cs: Mm.Buffers, h: Bs.Given(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, cs)) -> S.Link.is(cs, two, G.At.mode(), De.Md(q)):
  match gv h:
    case Bs.Vals{+se, +rd, +cl, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +k, +hr, +al, +tw, +sh, +sa, +wb, +ep, +x, +o} Tuple{+wd, _}:
      Bs.link.back(two, G.At.mode(), De.Md(q), cs, V.find(De.Words(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), 1n, G.At.mode(), A.Num{De.Md(q)}, RS(two), 0, cs, wd, {==}))

def sees.mode(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> S.Link.is(v, two, G.At.mode(), De.Md(q)):
  match h:
    case Tuple{_, Tuple{_, Tuple{+fs, Tuple{_, Tuple{_, Tuple{+g, Tuple{+put, _}}}}}}}:
      back.link(two, v, bs, cs, 49n, De.Md(q), fs, {==}, {==}, vw, put, given.mode(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, cs, g))

def spot(z1: Bool, z2: Bool, +two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +a: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +c: {Mm.Buffers.at(u, 1) == Mm.Buffers.at(ds, 1) : Maybe<&2, Mm.Buffer>}, +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +lm: S.Link.is(v, two, G.At.mode(), De.Md(q)), +e1: {U32.is_eq(j, 128) == z1 : Bool}, +e2: {U32.is_eq(j, 2046) == z2 : Bool}, t: Way(q, cs, ds, v)) -> Spot(two, v, u, j):
  match z1 z2 t:
    case _ _ Inl{+y}:
      Inl{far.view(v, u, bs, ds, 1, j, a, c, other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 1, j, {==}, Inl{y}, h))}
    case True{} _ Inr{Tuple{_, Tuple{+c1, Tuple{+d1, _}}}}:
      %Equal.sym(U32, j, 128, U3.u32.eq(j, 128, e1)) : Spot(two, v, u, _)
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(v, 1, 128), Some{0}, Me.Read(u, 1, 128), c1, Equal.sym(Maybe<&2, U32>, Me.Read(u, 1, 128), Some{0}, of.u(u, ds, 128, 0, c, d1)))}
    case False{} True{} Inr{Tuple{+c0, Tuple{_, Tuple{_, +d2}}}}:
      %Equal.sym(U32, j, 2046, U3.u32.eq(j, 2046, e2)) : Spot(two, v, u, _)
      Inr{((8192, (c0, {==})), (De.Md(q), (lm, Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, 2046), Some{To.Keeps(0, De.Md(q))}, Some{U32.from_nat(Sn.Cap.of(De.Md(q)))}, of.u(u, ds, 2046, To.Keeps(0, De.Md(q)), c, d2), number(q)))))}
    case False{} False{} Inr{_}:
      Inl{far.view(v, u, bs, ds, 1, j, a, c, other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 1, j, {==}, Inr{Inr{Inl{({==}, (e1, e2))}}}, h))}

def memory.words(n: Nat, +two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +a: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +c: {Mm.Buffers.at(u, 1) == Mm.Buffers.at(ds, 1) : Maybe<&2, Mm.Buffer>}, +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +lm: S.Link.is(v, two, G.At.mode(), De.Md(q)), +t: Way(q, cs, ds, v)) -> B.Memory.words(n, two, v, u):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (spot(U32.is_eq(Gr.U(p), 128), U32.is_eq(Gr.U(p), 2046), two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, Gr.U(p), a, c, h, lm, {==}, {==}, t), memory.words(p, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, a, c, h, lm, t))

# From the end of a turn to the start of the next one
# ---------------------------------------------------

def one(+v: Mm.Buffers, +u: Mm.Buffers, +j: Nat, h: S.Words.both(1n, v, 0, j, u, 0, j)) -> {Me.Read(v, 0, Gr.U(Nat.add(j, 0n))) == Me.Read(u, 0, Gr.U(Nat.add(j, 0n))) : Maybe<&2, U32>}:
  match h:
    case Tuple{+e, _}:
      e

# a control word of all buffers with the clock, in the view v
def of.cs(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: Nat, +lt: {Nat.is_lt(j, Sl.Slice.size(two)) == True{} : Bool}, +fs: Bw.Fits(Sl.Slice.size(two)), +fj: Bw.Fits(j), +n: {Nat.is_eq(j, Ap.Off(two, 1n, 23)) == False{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +put: Ck.Put(bs, cs, two, 0n)) -> {Me.Read(v, 0, Gr.U(j)) == Me.Read(cs, 0, Gr.U(j)) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(j)), Me.Read(bs, 0, Gr.U(j)), Me.Read(cs, 0, Gr.U(j)), Ft.inside(v, bs, Sl.Slice.size(two), j, lt, vw), reads.of(bs, cs, j, Br.kept(bs, cs, two, j, fs, fj, n, put)))

# i: 34 or 38, k: the buffer. ec, e4, eu: the words i and 4 of the views
def pages.of(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +i: U32, +k: U32, -A: Data, +l: Long(v, u, k), +ec: {Me.Read(v, 0, i) == Me.Read(cs, 0, i) : Maybe<&2, U32>}, +e4: {Me.Read(v, 0, 4) == Me.Read(cs, 0, 4) : Maybe<&2, U32>}, +eu: {Me.Read(u, 0, i) == Me.Read(ds, 0, i) : Maybe<&2, U32>}, f: A -> B.Pages.said(v, k), h: Bs.Pages(two, cs, ds, i, Unit, A)) -> B.Pages.near(v, u, i, k):
  match h:
    case Inl{Tuple{+e, _}}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, i), Me.Read(cs, 0, i), Me.Read(u, 0, i), ec, Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, i), Me.Read(ds, 0, i), Me.Read(u, 0, i), e, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, i), Me.Read(ds, 0, i), eu)))}
    case Inr{Tuple{a, Tuple{+y, Tuple{+c4, +d}}}}:
      near.pages.of(two, v, u, i, k, y, l, Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 4), Me.Read(cs, 0, 4), Some{y}, e4, c4), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, i), Me.Read(ds, 0, i), Some{y}, eu, d), f(a))

def short.link(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +vw: S.View.of(bs, 0n, two, v), +put: Ck.Put(bs, cs, two, 0n), h: Bs.Memory.stays(two, cs)) -> B.Told.all(two, v):
  match h:
    case Inl{Tuple{+x, Tuple{+l, +n}}}:
      Inl{(x, (back.link(two, v, bs, cs, 89n, x, fs, {==}, {==}, vw, put, l), n))}
    case Inr{Tuple{+x, Tuple{+y, Tuple{+a, Tuple{+b, +n}}}}}:
      Inr{(x, (y, (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 34), Me.Read(cs, 0, 34), Some{x}, of.cs(two, v, bs, cs, 34n, {==}, fs, {==}, {==}, vw, put), a),
        (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 4), Me.Read(cs, 0, 4), Some{y}, of.cs(two, v, bs, cs, 4n, {==}, fs, {==}, {==}, vw, put), b), n))))}

# as pages.of, for the memory and the word 34
def memory.pages(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, -A: Data, +l: Long(v, u, 1), +ec: {Me.Read(v, 0, 34) == Me.Read(cs, 0, 34) : Maybe<&2, U32>}, +e4: {Me.Read(v, 0, 4) == Me.Read(cs, 0, 4) : Maybe<&2, U32>}, +eu: {Me.Read(u, 0, 34) == Me.Read(ds, 0, 34) : Maybe<&2, U32>}, f: A -> B.Pages.said(v, 1),
  t: Bs.Memory.stays(two, cs) -> B.Told.all(two, v), h: Bs.Pages(two, cs, ds, 34, Bs.Memory.stays(two, cs), A)) -> B.Memory.pages(B.Told.all(two, v), v, u):
  match h:
    case Inl{Tuple{+e, +y}}:
      Inr{(Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 34), Me.Read(cs, 0, 34), Me.Read(u, 0, 34), ec, Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 34), Me.Read(ds, 0, 34), Me.Read(u, 0, 34), e, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 34), Me.Read(ds, 0, 34), eu))), Inl{(l, t(y))})}
    case Inr{Tuple{a, Tuple{+y, Tuple{+c4, +d}}}}:
      Inl{all.of(v, u, 34, 1, y, l, Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 4), Me.Read(cs, 0, 4), Some{y}, e4, c4), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 34), Me.Read(ds, 0, 34), Some{y}, eu, d), f(a))}

def memory.asked(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +vw: S.View.of(bs, 0n, two, v), +put: Ck.Put(bs, cs, two, 0n), +as: B.Asks.said(two, v), +sh: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)), h: Either<&2, &2, S.Link.is(cs, two, G.At.asks(), 1), S.Link.is(cs, two, G.At.short(), 2)>) -> B.Pages.said(v, 1):
  match h:
    case Inl{+a}:
      asked.said(two, v, 1, {==}, back.link(two, v, bs, cs, 123n, 1, fs, {==}, {==}, vw, put, a), as)
    case Inr{+a}:
      short.said(two, v, back.link(two, v, bs, cs, 89n, 2, fs, {==}, {==}, vw, put, a), sh)

def Pages.both(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(B.Memory.pages(B.Told.all(two, v), v, u), B.Pages.near(v, u, 38, 2))

def pages(+two: Nat, +q: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, +fs: Bw.Fits(Sl.Slice.size(two)), +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +put: Ck.Put(bs, cs, two, 0n), +as: B.Asks.said(two, v), +sh: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)), +l1: Long(v, u, 1), +l2: Long(v, u, 2), h: K.P2(Bs.Watched(q, cs, ds), Bs.Said(two, cs, ds))) -> Pages.both(two, v, u):
  match h:
    case Tuple{_, Tuple{_, Tuple{+p1, Tuple{+p2, _}}}}:
      +e4 = of.cs(two, v, bs, cs, 4n, {==}, fs, {==}, {==}, vw, put)
      (memory.pages(two, v, u, cs, ds, Either<&2, &2, S.Link.is(cs, two, G.At.asks(), 1), S.Link.is(cs, two, G.At.short(), 2)>, l1, of.cs(two, v, bs, cs, 34n, {==}, fs, {==}, {==}, vw, put), e4, Ft.inside(u, ds, Sl.Slice.size(two), 34n, {==}, uw), a => memory.asked(two, v, bs, cs, fs, vw, put, as, sh, a), y => short.link(two, v, bs, cs, fs, vw, put, y), p1),
        pages.of(two, v, u, cs, ds, 38, 2, S.Link.is(cs, two, G.At.asks(), 2), l2, of.cs(two, v, bs, cs, 38n, {==}, fs, {==}, {==}, vw, put), e4, Ft.inside(u, ds, Sl.Slice.size(two), 38n, {==}, uw), a => asked.said(two, v, 2, {==}, back.link(two, v, bs, cs, 123n, 2, fs, {==}, {==}, vw, put, a), as), p2))

# the words of the question or of the answer
def keep.of(+keep: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +l: Long(v, u, 1), +w: S.Words.both(2n, v, 0, 3n, u, 0, 3n), +e: {Me.Read(v, 0, 5) == Me.Read(u, 0, 5) : Maybe<&2, U32>}, h: B.Kept(keep, v)) -> Gc.Alt({keep == False{} : Bool}, Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v, u, 1)))):
  match h:
    case Inl{+a}:
      Inl{a}
    case Inr{+a}:
      Inr{(w, ((%e : {_ == Some{0} : Maybe<&2, U32>}; a), l))}

def low.view(+n: Nat, +two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +i: Nat, +hn: Gc.Le(Nat.add(i, n), Sl.Slice.links(two)), +ok: {Fine(n, i) == True{} : Bool}, +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> S.Words.both(n, v, 0, i, u, 0, i):
  in.view(n, two, v, u, bs, ds, i, K.le.trans(Nat.add(i, n), Sl.Slice.links(two), Sl.Slice.size(two), hn, links.start(two)), vw, uw, range.low(n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, i, hn, ok, h))

def link.view(+n: Nat, +two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +i: Nat, +hn: Gc.Le(Nat.add(i, n), 128n), +ok: {Links.fine(n, i) == True{} : Bool}, +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> S.Words.both(n, v, 0, Nat.add(Sl.Slice.links(two), i), u, 0, Nat.add(Sl.Slice.links(two), i)):
  +o = Sl.Slice.links(two)
  in.view(n, two, v, u, bs, ds, Nat.add(o, i), (%Equal.sym(Nat, Nat.add(Nat.add(o, i), n), Nat.add(o, Nat.add(i, n)), K.add.assoc(o, i, n)) : Gc.Le(_, Sl.Slice.size(two)); links.le(two, Nat.add(i, n), hn)), vw, uw, range.link(n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, i, hn, ok, h))

def low.le(+two: Nat, +k: Nat, +h: Gc.Le(k, 128n)) -> Gc.Le(k, Sl.Slice.links(two)):
  K.le.trans(k, 128n, Sl.Slice.links(two), h, K.le.add(128n, Nat.mul(32n, two)))

def rest.le(+two: Nat) -> Gc.Le(Nat.add(39n, Nat.sub(Sl.Slice.links(two), 39n)), Sl.Slice.links(two)):
  %Equal.sym(Nat, Nat.add(39n, Nat.sub(Sl.Slice.links(two), 39n)), Sl.Slice.links(two), K.le.sub(39n, Sl.Slice.links(two), low.le(two, 39n, {==}))) : Gc.Le(_, Sl.Slice.links(two))
  K.le.refl(Sl.Slice.links(two))

def last.of(+v: Mm.Buffers, +u: Mm.Buffers, h: S.Words.both(1n, v, 0, 5n, u, 0, 5n)) -> {Me.Read(v, 0, 5) == Me.Read(u, 0, 5) : Maybe<&2, U32>}:
  match h:
    case Tuple{+e, _}:
      e

def zero.of(+v: Mm.Buffers, +u: Mm.Buffers, h: S.Words.both(1n, v, 0, 0n, u, 0, 0n)) -> {Me.Read(v, 0, 0) == Me.Read(u, 0, 0) : Maybe<&2, U32>}:
  match h:
    case Tuple{+e, _}:
      e

def memory.near(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +a: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +c: {Mm.Buffers.at(u, 1) == Mm.Buffers.at(ds, 1) : Maybe<&2, Mm.Buffer>}, +t: Way(q, cs, ds, v), +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), +lm: S.Link.is(v, two, G.At.mode(), De.Md(q)), +l: Long(v, u, 1), m: B.Memory(v)) -> B.Memory.near(two, v, u):
  match m:
    case Tuple{+n, Tuple{+s, _}}:
      Inr{(n, (s, (Inl{l}, memory.words(U32.to_nat(n), two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, a, c, h, lm, t))))}

def two.back(+a: Mm.Buffers, +b: Mm.Buffers, h: K.P2({Mm.Buffers.at(a, 2) == Mm.Buffers.at(b, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(a, 3) == Mm.Buffers.at(b, 3) : Maybe<&2, Mm.Buffer>})) -> K.P2({Mm.Buffers.at(b, 2) == Mm.Buffers.at(a, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(b, 3) == Mm.Buffers.at(a, 3) : Maybe<&2, Mm.Buffer>}):
  (x, y) = h
  (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(a, 2), Mm.Buffers.at(b, 2), x), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(a, 3), Mm.Buffers.at(b, 3), y))

# what both slices share is the same
def shared.near(+v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, a: K.P2({Mm.Buffers.at(v, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(v, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}), c: K.P2({Mm.Buffers.at(u, 2) == Mm.Buffers.at(ds, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(u, 3) == Mm.Buffers.at(ds, 3) : Maybe<&2, Mm.Buffer>}), p: K.P2({Mm.Buffers.at(ds, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>})) -> K.P2({Mm.Buffers.at(v, 2) == Mm.Buffers.at(u, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}):
  two.then(v, bs, u, a, two.back(u, bs, two.then(u, ds, bs, c, p)))

def Shared(+v: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  K.P2({Mm.Buffers.at(v, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, K.P2({Mm.Buffers.at(v, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(v, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}))

def mode.near(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: S.Words.both(1n, v, 0, Nat.add(Sl.Slice.links(two), 49n), u, 0, Nat.add(Sl.Slice.links(two), 49n))) -> {S.Link(v, two, G.At.mode()) == S.Link(u, two, G.At.mode()) : Maybe<&2, U32>}:
  match h:
    case Tuple{+e, _}:
      +o = Sl.Slice.links(two)
      %Equal.sym(U32, U32.add(Gr.U(o), Gr.U(49n)), Gr.U(Nat.add(o, 49n)), Gr.add.nat(o, 49n)) : {Me.Read(v, 0, _) == Me.Read(u, 0, _) : Maybe<&2, U32>}
      %K.add.zero(Nat.add(o, 49n)) : {Me.Read(v, 0, Gr.U(_)) == Me.Read(u, 0, Gr.U(_)) : Maybe<&2, U32>}
      e

def near.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +keep: Bool, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +as: B.Asks.said(two, v), +sh: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)), +ke: B.Kept(keep, v), +cz: B.Count.zero(v), +mem: B.Memory(v), +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds), sv: Shared(v, bs), su: Shared(u, ds)) -> B.Near(keep, two, v, u):
  match sv su:
    case Tuple{+a1, Tuple{+a2, +a3}} Tuple{+c1, Tuple{+c2, +c3}}:
      +o = Sl.Slice.links(two)
      +fs = sees.fits(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)
      +put = sees.put(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)
      +sd = said(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h)
      +l1 = long.of(v, u, bs, ds, 1, a1, c1, other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 1, 0, {==}, Inr{Inr{Inl{({==}, ({==}, {==}))}}}, h))
      +l2 = long.of(v, u, bs, ds, 2, a2, c2, other(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, 2, 0, {==}, Inr{Inr{Inr{({==}, {==})}}}, h))
      ((zero.of(v, u, low.view(1n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 0n, low.le(two, 1n, {==}), {==}, h)), B.size.views(two, bs, ds, v, u, vw, uw)), (keep.of(keep, v, u, l1, low.view(2n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 3n, low.le(two, 5n, {==}), {==}, h), last.of(v, u, low.view(1n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 5n, low.le(two, 6n, {==}), {==}, h)), ke),
        ((low.view(18n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 16n, low.le(two, 34n, {==}), {==}, h), (low.view(3n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 35n, low.le(two, 38n, {==}), {==}, h), low.view(Nat.sub(o, 39n), two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 39n, rest.le(two), fine.up(Nat.sub(o, 39n)), h))),
          (pages(two, q, v, u, bs, cs, ds, fs, vw, uw, put, as, sh, l1, l2, sd), ((link.view(4n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 96n, {==}, {==}, h), mode.near(two, v, u, link.view(1n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 49n, {==}, {==}, h))),
            (memory.near(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, a1, c1, way(q, cs, ds, v, two, of.cs(two, v, bs, cs, 40n, {==}, fs, {==}, {==}, vw, put), cz, sd), h, sees.mode(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, vw, h), l1, mem), shared.near(v, u, bs, ds, (a2, a3), (c2, c3), program(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, h))))))))

# LEMMA. v, u: what the first lane sees before the start and after it
def near(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +keep: Bool, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +as: B.Asks.said(two, v), +sh: Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)), +ke: B.Kept(keep, v), +cz: B.Count.zero(v), +mem: B.Memory(v), +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> B.Near(keep, two, v, u):
  near.of(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, keep, vw, uw, as, sh, ke, cz, mem, h, Op.shared(two, bs, v, vw), Op.shared(two, ds, u, uw))

# the words behind the machine: all but its clock, what it asks for and whether it was short
def Links(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  +o = Sl.Slice.links(two)
  Gc.And(Gc.And(S.Words.both(23n, v, 0, Nat.add(o, 0n), u, 0, Nat.add(o, 0n)), S.Words.both(65n, v, 0, Nat.add(o, 24n), u, 0, Nat.add(o, 24n))), Gc.And(S.Words.both(33n, v, 0, Nat.add(o, 90n), u, 0, Nat.add(o, 90n)), S.Words.both(4n, v, 0, Nat.add(o, 124n), u, 0, Nat.add(o, 124n))))

def links(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +gv: Bs.Vals, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(bs, 0n, two, v), +uw: S.View.of(ds, 0n, two, u), +h: Sees(two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds)) -> Links(two, v, u):
  ((link.view(23n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 0n, {==}, {==}, h), link.view(65n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 24n, {==}, {==}, h)), (link.view(33n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 90n, {==}, {==}, h), link.view(4n, two, b, q, tn, w, pc, kp, ax, sp, ac, gv, vs, bs, cs, ws, ds, v, u, vw, uw, 124n, {==}, {==}, h)))
