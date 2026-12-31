import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/frames.bend as Fr
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_pass.bend as Ip
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/idle_start.bend as Is
import ../../Machine/proofs/idle_begin.bend as Ib
import ../../Machine/proofs/epoch.bend as Ep
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/park_pass.bend as Pp
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_idle_board.bend as Rb
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_apart.bend as Ap
import ./lanes_idle_words.bend as Wd
import ./lanes_first.bend as Fi
import ./lanes_idle_new.bend as Nw
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_shows.bend as Sh2
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/banks_run.bend as Bu

# A lane without work, from what the state says of it
# ===================================================
#
# The premises of its run (lanes_idle_words.bend, lanes_idle_new.bend), all of the memory at its start: its own slice, the words of the first lane, and the boards that it reads.

def Xs() -> Data:
  List<&2, U32>

# control has a slice for each lane that there can be, and the counts behind them
def Fit(+bs: Mm.Buffers, +two: Nat, +z: U32) -> Data:
  K.P2(Fi.Fine(bs, two, z), K.P2(Li.Le(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(z)), Sc.Yes(Nu.fits(Nm.n30(), U32.to_nat(z)))))

# what the first lane says in the bank b: the epoch, that there are no pieces, and how many lanes the dispatch before had
def Told(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +u: Nat) -> Data:
  K.P2(Bt.Slot.is(bs, two, 0n, Nat.add(50n, A.One(b)), e), K.P2(Bt.Slot.is(bs, two, 0n, Nat.add(52n, A.One(b)), 0), Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u))))

# the boards of the lanes that were in that dispatch and are in this one: nobody shows anything
def Boards(+xs: Xs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +u: Nat, +wn: Nat) -> Data:
  K.P2({List.length(&2, U32, xs) == Nat.min(u, wn) : Nat}, K.P2(If.Calm(xs), Bt.Shown(xs, 0n, bs, two, b, e)))

# the lane knows another epoch, or it knows this one and has nothing to do
def Ages(+bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32) -> Data:
  Gc.Alt({U32.is_ne(e, Ls.Get(bs, two, l, 1n, 47)) == True{} : Bool}, K.P2({e == Ls.Get(bs, two, l, 1n, 47) : U32}, K.P2({Ls.Get(bs, two, l, 1n, 45) == 0 : U32}, K.P2({Ls.Get(bs, two, l, 1n, 44) == 0 : U32}, K.P2({Ls.Get(bs, two, l, 1n, 17) == 0 : U32}, K.P2({Ls.Get(bs, two, l, 1n, 104) == 0 : U32}, Gc.Alt({Ls.Get(bs, two, l, 1n, 87) == 0 : U32}, {Ls.Get(bs, two, l, 1n, 87) == 1 : U32})))))))

# its status is not that of a wrong jump, and it did not use its piece in this epoch
def Rests(+bs: Mm.Buffers, +two: Nat, +l: Nat, +e: U32) -> Data:
  K.P2({U32.is_eq(Ls.Get(bs, two, l, 0n, 0), 6) == False{} : Bool}, K.P2({U32.is_eq(Ls.Get(bs, two, l, 1n, 86), U32.add(e, 1)) == False{} : Bool}, Ages(bs, two, l, e)))

# A word of the first lane, as another lane finds it
def first(+bs: Mm.Buffers, +two: Nat, +b: Bool, +c: Nat, +i: U32, +x: U32, +e: {i == Gr.U(Nat.add(c, A.One(b))) : U32}, h: Bt.Slot.is(bs, two, 0n, Nat.add(c, A.One(b)), x)) -> {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), i)) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(Gr.U(Nat.double(Ln.Halves(two))), i), Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(c, A.One(b)))), Wd.told.at(two, b, c, i, e)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
  h

# and the word of its class
def away(+bs: Mm.Buffers, +two: Nat, +l: Nat, +y: U32, +l1: Li.Le(1n, l), +lt: Li.Le(l, 63n), h: Bt.Slot.is(bs, two, 0n, Nat.add(90n, Bn.Class(l)), y)) -> {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(G.At.away(), Me.Ones(U32.sub(Bn.Highest(l), 1))))) == Some{y} : Maybe<&2, U32>}:
  +c = Bn.Class(l)
  +v = Me.Ones(U32.sub(Bn.Highest(l), 1))
  %Equal.sym(U32, v, Gr.U(c), No.eq.of(v, Gr.U(c), Bu.class.in(63n, l, l1, {==}, lt))) : {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(90, _))) == Some{y} : Maybe<&2, U32>}
  %Gr.nat(90n, c) : {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), _)) == Some{y} : Maybe<&2, U32>}
  %Equal.sym(U32, U32.add(Gr.U(Nat.double(Ln.Halves(two))), Gr.U(Nat.add(90n, c))), Gr.U(Nat.add(Sl.Slice.links(two), Nat.add(90n, c))), Wd.root(two, Nat.add(90n, c))) : {Me.Read(bs, 0, _) == Some{y} : Maybe<&2, U32>}
  h

# its count is there
def count(+bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +lt: Li.Le(1n+l, 64n), f: Fit(bs, two, z)) -> Wr.In(bs, 0, Gr.U(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l))):
  match f:
    case Tuple{Tuple{+s, _}, Tuple{+le, +small}}:
      +n = Nat.add(Nat.mul(64n, Sl.Slice.size(two)), l)
      +hn = {K.le.trans(1n+n, Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(z), Li.lin([Nat.mul(64n, Sl.Slice.size(two)), l], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.k{64n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{64n}}, {==}, (lt, {==})), le) : Li.Le(1n+n, U32.to_nat(z))}
      +fi = Nu.fits.le(Nm.n30(), n, U32.to_nat(z), K.le.trans(n, 1n+n, U32.to_nat(z), K.le.succ(n, n, K.le.refl(n)), hn), small)
      +e = {Nu.fits.eq(Nm.n32(), n, Nu.fits.more(Nm.n30(), 2n, n, fi)) : {U32.to_nat(Gr.U(n)) == n : Nat}}
      (z, (s, K.and.i(U32.is_lt(Gr.U(n), 1073741824), U32.is_lt(Gr.U(n), z), Fr.lt.pow30(n, fi), (%Equal.sym(Bool, U32.is_lt(Gr.U(n), z), Nat.is_lt(U32.to_nat(Gr.U(n)), U32.to_nat(z)), Na.lt.to(Gr.U(n), z)) : {_ == True{} : Bool};
        %Equal.sym(Nat, U32.to_nat(Gr.U(n)), n, e) : {Nat.is_lt(_, U32.to_nat(z)) == True{} : Bool}; K.le.lt(n, U32.to_nat(z), hn)))))

# WHAT IT LEAVES. br: its board for the next dispatch
def Ends(+m: Maybe<&2, Me.St>, +two: Nat, +l: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +j: U32) -> Data:
  Sigma<&2, &2, U32, br => Sigma<&2, &2, U32, fg => K.P2(Sh2.Shut(br, fg, e), Wd.Got(m, Wd.Left(b, e, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 0n, 0), U32.xor(Ls.Get(bs, two, l, 1n, 48), 1), br, Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fg), two, l, bs, j))>>

def quiet(+l: Nat, +made: U32, +ep: U32, +old: U32, +lo: U32, +fl: U32, l1: Li.Le(1n, l), h: Li.Le(1n+l, 64n), hf: Gc.Alt({fl == 0 : U32}, {fl == 1 : U32}), +hm: {U32.is_eq(made, U32.add(ep, 1)) == False{} : Bool}) -> Sh2.Quiet(Rt.Said(Rt.Free(Gr.U(l), 0, 0, fl, 0), 0, Rt.Full(Gr.U(l), fl), Rt.Pages(Gr.U(l), made, ep, old, lo), ep), ep):
  match l l1 h:
    case 0n no _:
      K.ff(Sh2.Quiet(Rt.Said(Rt.Free(Gr.U(0n), 0, 0, fl, 0), 0, Rt.Full(Gr.U(0n), fl), Rt.Pages(Gr.U(0n), made, ep, old, lo), ep), ep), no)
    case 1n+(+q) _ +g:
      Sh2.quiet(q, made, ep, old, lo, fl, g, hf, hm)

# in the epoch that it knows
def same(+k0: Nat, +u: Nat, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +b: Bool, +e: U32, +z: U32, +jn: Nat, +ck: U32, +fv: U32, +ft: Fit(bs, two, z), +g4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +bk: Bn.Bank.of(bs, two, b, l), +to: Told(bs, two, b, e, u), +bo: Boards(xs, bs, two, b, e, u, wn), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, Bn.Highest(l), Gr.U(wn)), Y.Areas(two)), vs), +hy: {U32.is_eq(Ls.Get(bs, two, l, 0n, 0), 6) == False{} : Bool}, +hw: Li.Le(1n+l, wn), +w64: Li.Le(wn, 64n), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two))), +hm: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +f30: Wd.Fits(two), +fi: Ar.Areas.fine(Y.Areas(two)), +hd: {U32.is_lt(Gr.U(l), Gr.U(wn)) == True{} : Bool}, +hf1: {Me.Read(bs, 0, Dt.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{fv} : Maybe<&2, U32>}, +ck1: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(G.At.away(), Me.Ones(U32.sub(Bn.Highest(l), 1))))) == Some{ck} : Maybe<&2, U32>}, +hx: {U32.xor(Ls.Get(bs, two, l, 1n, 48), ck) == Me.Bit(b) : U32}, +he1: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(G.At.epochs(), Me.Bit(b)))) == Some{e} : Maybe<&2, U32>}, +hp1: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(G.At.pieces(), Me.Bit(b)))) == Some{0} : Maybe<&2, U32>}, +hu: Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)), +ln: {List.length(&2, U32, xs) == Nat.min(u, wn) : Nat}, +ca: If.Calm(xs), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +len: A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +al: V.All(Is.Slice(Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), Ls.Get(bs, two, l, 1n, 45), Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), Ls.Get(bs, two, l, 1n, 44), Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 88), Ls.Get(bs, two, l, 0n, 0), b, Rt.Recs{Ls.Get(bs, two, l, 1n, 64), Ls.Get(bs, two, l, 1n, 66), Ls.Get(bs, two, l, 1n, 68), Ls.Get(bs, two, l, 1n, 70), Ls.Get(bs, two, l, 1n, 72), Ls.Get(bs, two, l, 1n, 74), Ls.Get(bs, two, l, 1n, 76), Ls.Get(bs, two, l, 1n, 78), Ls.Get(bs, two, l, 1n, 80), Ls.Get(bs, two, l, 1n, 82), Ls.Get(bs, two, l, 1n, 84), Ls.Get(bs, two, l, 1n, 86)}, Ls.Get(bs, two, l, 1n, 17), Ls.Get(bs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Ls.Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ls.Get(bs, two, l, 0n, 40), Ls.Get(bs, two, l, 1n, 65), Ls.Get(bs, two, l, 1n, 67), Ls.Get(bs, two, l, 1n, 69), Ls.Get(bs, two, l, 1n, 71), Ls.Get(bs, two, l, 1n, 73), Ls.Get(bs, two, l, 1n, 75), Ls.Get(bs, two, l, 1n, 77), Ls.Get(bs, two, l, 1n, 79), Ls.Get(bs, two, l, 1n, 81), Ls.Get(bs, two, l, 1n, 96), Ls.Get(bs, two, l, 1n, 97), Ls.Get(bs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, 49), Ls.Get(bs, two, l, 1n, 119), Ls.Get(bs, two, l, 1n, 100), Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b)))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +hq: {U32.is_eq(Ls.Get(bs, two, l, 1n, 86), U32.add(e, 1)) == False{} : Bool}, +ee: {e == Ls.Get(bs, two, l, 1n, 47) : U32}, +z_q45: {Ls.Get(bs, two, l, 1n, 45) == 0 : U32}, +z_q44: {Ls.Get(bs, two, l, 1n, 44) == 0 : U32}, +z_wk: {Ls.Get(bs, two, l, 1n, 17) == 0 : U32}, +z_ec: {Ls.Get(bs, two, l, 1n, 104) == 0 : U32}, +hf: Gc.Alt({Ls.Get(bs, two, l, 1n, 87) == 0 : U32}, {Ls.Get(bs, two, l, 1n, 87) == 1 : U32})) -> Ends(Wh.Whole(9n+k0, Gr.U(l), vs, bs), two, l, b, e, bs, Gr.U(jn)):
  +lt = K.le.trans(1n+l, wn, 64n, hw, w64)
  +sl = {K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), lt), {==}) : Se.Small(l)}
  +l64 = K.le.lt(l, 64n, lt)
  +al0 = {(%z_ec : V.All(Is.Slice(Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), 0, Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), 0, Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 88), Ls.Get(bs, two, l, 0n, 0), b, Rt.Recs{Ls.Get(bs, two, l, 1n, 64), Ls.Get(bs, two, l, 1n, 66), Ls.Get(bs, two, l, 1n, 68), Ls.Get(bs, two, l, 1n, 70), Ls.Get(bs, two, l, 1n, 72), Ls.Get(bs, two, l, 1n, 74), Ls.Get(bs, two, l, 1n, 76), Ls.Get(bs, two, l, 1n, 78), Ls.Get(bs, two, l, 1n, 80), Ls.Get(bs, two, l, 1n, 82), Ls.Get(bs, two, l, 1n, 84), Ls.Get(bs, two, l, 1n, 86)}, 0, Ls.Get(bs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Ls.Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ls.Get(bs, two, l, 0n, 40), Ls.Get(bs, two, l, 1n, 65), Ls.Get(bs, two, l, 1n, 67), Ls.Get(bs, two, l, 1n, 69), Ls.Get(bs, two, l, 1n, 71), Ls.Get(bs, two, l, 1n, 73), Ls.Get(bs, two, l, 1n, 75), Ls.Get(bs, two, l, 1n, 77), Ls.Get(bs, two, l, 1n, 79), Ls.Get(bs, two, l, 1n, 81), Ls.Get(bs, two, l, 1n, 96), Ls.Get(bs, two, l, 1n, 97), _, Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, 49), Ls.Get(bs, two, l, 1n, 119), Ls.Get(bs, two, l, 1n, 100), Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b)))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs); (%z_wk : V.All(Is.Slice(Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), 0, Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), 0, Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 88), Ls.Get(bs, two, l, 0n, 0), b, Rt.Recs{Ls.Get(bs, two, l, 1n, 64), Ls.Get(bs, two, l, 1n, 66), Ls.Get(bs, two, l, 1n, 68), Ls.Get(bs, two, l, 1n, 70), Ls.Get(bs, two, l, 1n, 72), Ls.Get(bs, two, l, 1n, 74), Ls.Get(bs, two, l, 1n, 76), Ls.Get(bs, two, l, 1n, 78), Ls.Get(bs, two, l, 1n, 80), Ls.Get(bs, two, l, 1n, 82), Ls.Get(bs, two, l, 1n, 84), Ls.Get(bs, two, l, 1n, 86)}, _, Ls.Get(bs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Ls.Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ls.Get(bs, two, l, 0n, 40), Ls.Get(bs, two, l, 1n, 65), Ls.Get(bs, two, l, 1n, 67), Ls.Get(bs, two, l, 1n, 69), Ls.Get(bs, two, l, 1n, 71), Ls.Get(bs, two, l, 1n, 73), Ls.Get(bs, two, l, 1n, 75), Ls.Get(bs, two, l, 1n, 77), Ls.Get(bs, two, l, 1n, 79), Ls.Get(bs, two, l, 1n, 81), Ls.Get(bs, two, l, 1n, 96), Ls.Get(bs, two, l, 1n, 97), Ls.Get(bs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, 49), Ls.Get(bs, two, l, 1n, 119), Ls.Get(bs, two, l, 1n, 100), Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b)))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs); (%z_q44 : V.All(Is.Slice(Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), 0, Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), _, Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 88), Ls.Get(bs, two, l, 0n, 0), b, Rt.Recs{Ls.Get(bs, two, l, 1n, 64), Ls.Get(bs, two, l, 1n, 66), Ls.Get(bs, two, l, 1n, 68), Ls.Get(bs, two, l, 1n, 70), Ls.Get(bs, two, l, 1n, 72), Ls.Get(bs, two, l, 1n, 74), Ls.Get(bs, two, l, 1n, 76), Ls.Get(bs, two, l, 1n, 78), Ls.Get(bs, two, l, 1n, 80), Ls.Get(bs, two, l, 1n, 82), Ls.Get(bs, two, l, 1n, 84), Ls.Get(bs, two, l, 1n, 86)}, Ls.Get(bs, two, l, 1n, 17), Ls.Get(bs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Ls.Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ls.Get(bs, two, l, 0n, 40), Ls.Get(bs, two, l, 1n, 65), Ls.Get(bs, two, l, 1n, 67), Ls.Get(bs, two, l, 1n, 69), Ls.Get(bs, two, l, 1n, 71), Ls.Get(bs, two, l, 1n, 73), Ls.Get(bs, two, l, 1n, 75), Ls.Get(bs, two, l, 1n, 77), Ls.Get(bs, two, l, 1n, 79), Ls.Get(bs, two, l, 1n, 81), Ls.Get(bs, two, l, 1n, 96), Ls.Get(bs, two, l, 1n, 97), Ls.Get(bs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, 49), Ls.Get(bs, two, l, 1n, 119), Ls.Get(bs, two, l, 1n, 100), Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b)))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs); (%z_q45 : V.All(Is.Slice(Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), _, Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), Ls.Get(bs, two, l, 1n, 44), Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 88), Ls.Get(bs, two, l, 0n, 0), b, Rt.Recs{Ls.Get(bs, two, l, 1n, 64), Ls.Get(bs, two, l, 1n, 66), Ls.Get(bs, two, l, 1n, 68), Ls.Get(bs, two, l, 1n, 70), Ls.Get(bs, two, l, 1n, 72), Ls.Get(bs, two, l, 1n, 74), Ls.Get(bs, two, l, 1n, 76), Ls.Get(bs, two, l, 1n, 78), Ls.Get(bs, two, l, 1n, 80), Ls.Get(bs, two, l, 1n, 82), Ls.Get(bs, two, l, 1n, 84), Ls.Get(bs, two, l, 1n, 86)}, Ls.Get(bs, two, l, 1n, 17), Ls.Get(bs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Ls.Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ls.Get(bs, two, l, 0n, 40), Ls.Get(bs, two, l, 1n, 65), Ls.Get(bs, two, l, 1n, 67), Ls.Get(bs, two, l, 1n, 69), Ls.Get(bs, two, l, 1n, 71), Ls.Get(bs, two, l, 1n, 73), Ls.Get(bs, two, l, 1n, 75), Ls.Get(bs, two, l, 1n, 77), Ls.Get(bs, two, l, 1n, 79), Ls.Get(bs, two, l, 1n, 81), Ls.Get(bs, two, l, 1n, 96), Ls.Get(bs, two, l, 1n, 97), Ls.Get(bs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, 49), Ls.Get(bs, two, l, 1n, 119), Ls.Get(bs, two, l, 1n, 100), Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b)))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs); al)))) : V.All(Is.Slice(Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), 0, Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), 0, Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 88), Ls.Get(bs, two, l, 0n, 0), b, Rt.Recs{Ls.Get(bs, two, l, 1n, 64), Ls.Get(bs, two, l, 1n, 66), Ls.Get(bs, two, l, 1n, 68), Ls.Get(bs, two, l, 1n, 70), Ls.Get(bs, two, l, 1n, 72), Ls.Get(bs, two, l, 1n, 74), Ls.Get(bs, two, l, 1n, 76), Ls.Get(bs, two, l, 1n, 78), Ls.Get(bs, two, l, 1n, 80), Ls.Get(bs, two, l, 1n, 82), Ls.Get(bs, two, l, 1n, 84), Ls.Get(bs, two, l, 1n, 86)}, 0, Ls.Get(bs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Ls.Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ls.Get(bs, two, l, 0n, 40), Ls.Get(bs, two, l, 1n, 65), Ls.Get(bs, two, l, 1n, 67), Ls.Get(bs, two, l, 1n, 69), Ls.Get(bs, two, l, 1n, 71), Ls.Get(bs, two, l, 1n, 73), Ls.Get(bs, two, l, 1n, 75), Ls.Get(bs, two, l, 1n, 77), Ls.Get(bs, two, l, 1n, 79), Ls.Get(bs, two, l, 1n, 81), Ls.Get(bs, two, l, 1n, 96), Ls.Get(bs, two, l, 1n, 97), 0, Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, 49), Ls.Get(bs, two, l, 1n, 119), Ls.Get(bs, two, l, 1n, 100), Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b)))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs)}
  %Equal.sym(U32, e, Ls.Get(bs, two, l, 1n, 47), ee) : Ends(Wh.Whole(9n+k0, Gr.U(l), vs, bs), two, l, b, _, bs, Gr.U(jn))
  (Rt.Said(Rt.Free(Gr.U(l), 0, 0, Ls.Get(bs, two, l, 1n, 87), 0), 0, Rt.Full(Gr.U(l), Ls.Get(bs, two, l, 1n, 87)), Rt.Pages(Gr.U(l), Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Dt.Low(0, Gr.U(l), Y.Pages(0))), Ls.Get(bs, two, l, 1n, 47)), (Ls.Get(bs, two, l, 1n, 87), ((quiet(l, Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Dt.Low(0, Gr.U(l), Y.Pages(0)), Ls.Get(bs, two, l, 1n, 87), l1, lt, hf, (%ee : {U32.is_eq(Ls.Get(bs, two, l, 1n, 86), U32.add(_, 1)) == False{} : Bool}; hq)), hf),
    Wd.same.at(k0, u, xs, vs, bs, two, l, wn, tn, Bn.Highest(l), ck, e, 0, Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 88), Ls.Get(bs, two, l, 0n, 0), b, Ls.Get(bs, two, l, 1n, 64), Ls.Get(bs, two, l, 1n, 66), Ls.Get(bs, two, l, 1n, 68), Ls.Get(bs, two, l, 1n, 70), Ls.Get(bs, two, l, 1n, 72), Ls.Get(bs, two, l, 1n, 74), Ls.Get(bs, two, l, 1n, 76), Ls.Get(bs, two, l, 1n, 78), Ls.Get(bs, two, l, 1n, 80), Ls.Get(bs, two, l, 1n, 82), Ls.Get(bs, two, l, 1n, 84), Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Ls.Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ls.Get(bs, two, l, 0n, 40), Ls.Get(bs, two, l, 1n, 65), Ls.Get(bs, two, l, 1n, 67), Ls.Get(bs, two, l, 1n, 69), Ls.Get(bs, two, l, 1n, 71), Ls.Get(bs, two, l, 1n, 73), Ls.Get(bs, two, l, 1n, 75), Ls.Get(bs, two, l, 1n, 77), Ls.Get(bs, two, l, 1n, 79), Ls.Get(bs, two, l, 1n, 81), Ls.Get(bs, two, l, 1n, 96), Ls.Get(bs, two, l, 1n, 97), Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, 49), Ls.Get(bs, two, l, 1n, 119), Ls.Get(bs, two, l, 1n, 100), Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fv, jn, hm, Equal.sym(U32, U32.mul(Gr.U(l), U32.add(256, O.Left(Gr.U(two), 5n))), Gr.U(Nat.mul(l, Sl.Slice.size(two))), Pl.start(l, two, sl)), g4, ck1, hx, he1, hp1, fi, r, ha, al0, hy, hd, hf1, count(bs, two, l, z, lt, ft), w64, u64, hu, ln, l64, len, ca, (%ee : Bt.Shown(xs, 0n, bs, two, b, _); sh), sl, ee, f30, l1, lt, o, hj))))

# in a new one
def new(+k0: Nat, +u: Nat, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +b: Bool, +e: U32, +z: U32, +jn: Nat, +ck: U32, +fv: U32, +ft: Fit(bs, two, z), +g4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +bk: Bn.Bank.of(bs, two, b, l), +to: Told(bs, two, b, e, u), +bo: Boards(xs, bs, two, b, e, u, wn), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, Bn.Highest(l), Gr.U(wn)), Y.Areas(two)), vs), +hy: {U32.is_eq(Ls.Get(bs, two, l, 0n, 0), 6) == False{} : Bool}, +hw: Li.Le(1n+l, wn), +w64: Li.Le(wn, 64n), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two))), +hm: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +f30: Wd.Fits(two), +fi: Ar.Areas.fine(Y.Areas(two)), +hd: {U32.is_lt(Gr.U(l), Gr.U(wn)) == True{} : Bool}, +hf1: {Me.Read(bs, 0, Dt.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{fv} : Maybe<&2, U32>}, +ck1: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(G.At.away(), Me.Ones(U32.sub(Bn.Highest(l), 1))))) == Some{ck} : Maybe<&2, U32>}, +hx: {U32.xor(Ls.Get(bs, two, l, 1n, 48), ck) == Me.Bit(b) : U32}, +he1: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(G.At.epochs(), Me.Bit(b)))) == Some{e} : Maybe<&2, U32>}, +hp1: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(G.At.pieces(), Me.Bit(b)))) == Some{0} : Maybe<&2, U32>}, +hu: Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)), +ln: {List.length(&2, U32, xs) == Nat.min(u, wn) : Nat}, +ca: If.Calm(xs), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +len: A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +al: V.All(Is.Slice(Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), Ls.Get(bs, two, l, 1n, 45), Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), Ls.Get(bs, two, l, 1n, 44), Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 88), Ls.Get(bs, two, l, 0n, 0), b, Rt.Recs{Ls.Get(bs, two, l, 1n, 64), Ls.Get(bs, two, l, 1n, 66), Ls.Get(bs, two, l, 1n, 68), Ls.Get(bs, two, l, 1n, 70), Ls.Get(bs, two, l, 1n, 72), Ls.Get(bs, two, l, 1n, 74), Ls.Get(bs, two, l, 1n, 76), Ls.Get(bs, two, l, 1n, 78), Ls.Get(bs, two, l, 1n, 80), Ls.Get(bs, two, l, 1n, 82), Ls.Get(bs, two, l, 1n, 84), Ls.Get(bs, two, l, 1n, 86)}, Ls.Get(bs, two, l, 1n, 17), Ls.Get(bs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Ls.Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ls.Get(bs, two, l, 0n, 40), Ls.Get(bs, two, l, 1n, 65), Ls.Get(bs, two, l, 1n, 67), Ls.Get(bs, two, l, 1n, 69), Ls.Get(bs, two, l, 1n, 71), Ls.Get(bs, two, l, 1n, 73), Ls.Get(bs, two, l, 1n, 75), Ls.Get(bs, two, l, 1n, 77), Ls.Get(bs, two, l, 1n, 79), Ls.Get(bs, two, l, 1n, 81), Ls.Get(bs, two, l, 1n, 96), Ls.Get(bs, two, l, 1n, 97), Ls.Get(bs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, 49), Ls.Get(bs, two, l, 1n, 119), Ls.Get(bs, two, l, 1n, 100), Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b)))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +hq: {U32.is_eq(Ls.Get(bs, two, l, 1n, 86), U32.add(e, 1)) == False{} : Bool}, +ne: {U32.is_ne(e, Ls.Get(bs, two, l, 1n, 47)) == True{} : Bool}) -> Ends(Wh.Whole(9n+k0, Gr.U(l), vs, bs), two, l, b, e, bs, Gr.U(jn)):
  +lt = K.le.trans(1n+l, wn, 64n, hw, w64)
  +sl = {K.le.trans(l, 64n, 448n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), lt), {==}) : Se.Small(l)}
  +l64 = K.le.lt(l, 64n, lt)
  (Rt.Said(Rt.Free(Gr.U(l), 0, 0, 0, 0), 0, Rt.Full(Gr.U(l), 0), Rt.Pages(Gr.U(l), Ls.Get(bs, two, l, 1n, 86), e, Ls.Get(bs, two, l, 0n, 42), Dt.Low(0, Gr.U(l), Y.Pages(0))), e), (0, ((quiet(l, Ls.Get(bs, two, l, 1n, 86), e, Ls.Get(bs, two, l, 0n, 42), Dt.Low(0, Gr.U(l), Y.Pages(0)), 0, l1, lt, Inl{{==}}, hq), Inl{{==}}),
    Nw.new(k0, u, xs, vs, bs, two, l, wn, tn, Bn.Highest(l), ck, e, 0, Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), Ls.Get(bs, two, l, 1n, 45), Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), Ls.Get(bs, two, l, 1n, 44), Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 88), Ls.Get(bs, two, l, 0n, 0), b, Ls.Get(bs, two, l, 1n, 64), Ls.Get(bs, two, l, 1n, 66), Ls.Get(bs, two, l, 1n, 68), Ls.Get(bs, two, l, 1n, 70), Ls.Get(bs, two, l, 1n, 72), Ls.Get(bs, two, l, 1n, 74), Ls.Get(bs, two, l, 1n, 76), Ls.Get(bs, two, l, 1n, 78), Ls.Get(bs, two, l, 1n, 80), Ls.Get(bs, two, l, 1n, 82), Ls.Get(bs, two, l, 1n, 84), Ls.Get(bs, two, l, 1n, 86), Ls.Get(bs, two, l, 1n, 17), Ls.Get(bs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Ls.Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ls.Get(bs, two, l, 0n, 40), Ls.Get(bs, two, l, 1n, 65), Ls.Get(bs, two, l, 1n, 67), Ls.Get(bs, two, l, 1n, 69), Ls.Get(bs, two, l, 1n, 71), Ls.Get(bs, two, l, 1n, 73), Ls.Get(bs, two, l, 1n, 75), Ls.Get(bs, two, l, 1n, 77), Ls.Get(bs, two, l, 1n, 79), Ls.Get(bs, two, l, 1n, 81), Ls.Get(bs, two, l, 1n, 96), Ls.Get(bs, two, l, 1n, 97), Ls.Get(bs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, 49), Ls.Get(bs, two, l, 1n, 119), Ls.Get(bs, two, l, 1n, 100), Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), fv, jn, hm, Equal.sym(U32, U32.mul(Gr.U(l), U32.add(256, O.Left(Gr.U(two), 5n))), Gr.U(Nat.mul(l, Sl.Slice.size(two))), Pl.start(l, two, sl)), g4, ck1, hx, he1, hp1, fi, r, ha, al, hy, hd, hf1, count(bs, two, l, z, lt, ft), w64, u64, hu, ln, l64, len, ca, sh, sl, ne, f30, l1, lt, o, hj))))

def either(+k0: Nat, +u: Nat, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +b: Bool, +e: U32, +z: U32, +jn: Nat, +ck: U32, +fv: U32, +ft: Fit(bs, two, z), +g4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +bk: Bn.Bank.of(bs, two, b, l), +to: Told(bs, two, b, e, u), +bo: Boards(xs, bs, two, b, e, u, wn), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, Bn.Highest(l), Gr.U(wn)), Y.Areas(two)), vs), +hy: {U32.is_eq(Ls.Get(bs, two, l, 0n, 0), 6) == False{} : Bool}, +hw: Li.Le(1n+l, wn), +w64: Li.Le(wn, 64n), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two))), +hm: {U32.is_ne(Gr.U(l), 0) == True{} : Bool}, +f30: Wd.Fits(two), +fi: Ar.Areas.fine(Y.Areas(two)), +hd: {U32.is_lt(Gr.U(l), Gr.U(wn)) == True{} : Bool}, +hf1: {Me.Read(bs, 0, Dt.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{fv} : Maybe<&2, U32>}, +ck1: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(G.At.away(), Me.Ones(U32.sub(Bn.Highest(l), 1))))) == Some{ck} : Maybe<&2, U32>}, +hx: {U32.xor(Ls.Get(bs, two, l, 1n, 48), ck) == Me.Bit(b) : U32}, +he1: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(G.At.epochs(), Me.Bit(b)))) == Some{e} : Maybe<&2, U32>}, +hp1: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), U32.add(G.At.pieces(), Me.Bit(b)))) == Some{0} : Maybe<&2, U32>}, +hu: Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)), +ln: {List.length(&2, U32, xs) == Nat.min(u, wn) : Nat}, +ca: If.Calm(xs), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +len: A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), +al: V.All(Is.Slice(Ls.Get(bs, two, l, 0n, 6), Ls.Get(bs, two, l, 0n, 7), Ls.Get(bs, two, l, 0n, 8), Ls.Get(bs, two, l, 0n, 9), Ls.Get(bs, two, l, 0n, 10), Ls.Get(bs, two, l, 1n, 45), Ls.Get(bs, two, l, 1n, 20), Ls.Get(bs, two, l, 1n, 21), Ls.Get(bs, two, l, 1n, 22), Ls.Get(bs, two, l, 1n, 44), Ls.Get(bs, two, l, 1n, 103), Ls.Get(bs, two, l, 1n, 48), Ls.Get(bs, two, l, 1n, 88), Ls.Get(bs, two, l, 0n, 0), b, Rt.Recs{Ls.Get(bs, two, l, 1n, 64), Ls.Get(bs, two, l, 1n, 66), Ls.Get(bs, two, l, 1n, 68), Ls.Get(bs, two, l, 1n, 70), Ls.Get(bs, two, l, 1n, 72), Ls.Get(bs, two, l, 1n, 74), Ls.Get(bs, two, l, 1n, 76), Ls.Get(bs, two, l, 1n, 78), Ls.Get(bs, two, l, 1n, 80), Ls.Get(bs, two, l, 1n, 82), Ls.Get(bs, two, l, 1n, 84), Ls.Get(bs, two, l, 1n, 86)}, Ls.Get(bs, two, l, 1n, 17), Ls.Get(bs, two, l, 1n, 87), Ls.Get(bs, two, l, 1n, 47), Ls.Get(bs, two, l, 0n, 42), Ls.Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ls.Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ls.Get(bs, two, l, 0n, 40), Ls.Get(bs, two, l, 1n, 65), Ls.Get(bs, two, l, 1n, 67), Ls.Get(bs, two, l, 1n, 69), Ls.Get(bs, two, l, 1n, 71), Ls.Get(bs, two, l, 1n, 73), Ls.Get(bs, two, l, 1n, 75), Ls.Get(bs, two, l, 1n, 77), Ls.Get(bs, two, l, 1n, 79), Ls.Get(bs, two, l, 1n, 81), Ls.Get(bs, two, l, 1n, 96), Ls.Get(bs, two, l, 1n, 97), Ls.Get(bs, two, l, 1n, 104), Ls.Get(bs, two, l, 1n, 124), Ls.Get(bs, two, l, 1n, 49), Ls.Get(bs, two, l, 1n, 119), Ls.Get(bs, two, l, 1n, 100), Ls.Get(bs, two, l, 1n, Rt.Board(Bool.not(b)))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +hq: {U32.is_eq(Ls.Get(bs, two, l, 1n, 86), U32.add(e, 1)) == False{} : Bool}, a: Ages(bs, two, l, e)) -> Ends(Wh.Whole(9n+k0, Gr.U(l), vs, bs), two, l, b, e, bs, Gr.U(jn)):
  match a:
    case Inl{+ne}:
      new(k0, u, xs, vs, bs, two, l, wn, tn, b, e, z, jn, ck, fv, ft, g4, bk, to, bo, r, ha, hy, hw, w64, u64, l1, o, hj, hm, f30, fi, hd, hf1, ck1, hx, he1, hp1, hu, ln, ca, sh, len, al, hq, ne)
    case Inr{Tuple{+ee, Tuple{+z45, Tuple{+z44, Tuple{+z17, Tuple{+z104, +hf}}}}}}:
      same(k0, u, xs, vs, bs, two, l, wn, tn, b, e, z, jn, ck, fv, ft, g4, bk, to, bo, r, ha, hy, hw, w64, u64, l1, o, hj, hm, f30, fi, hd, hf1, ck1, hx, he1, hp1, hu, ln, ca, sh, len, al, hq, ee, z45, z44, z17, z104, hf)

# What is left
# ------------

# a slot is the word that the lane reads there
def slot(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, +h: Bt.Slot.is(bs, two, l, i, x)) -> {Ls.Get(bs, two, l, 1n, Gr.U(i)) == x : U32}:
  %Equal.sym(U32, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Gr.U(i)), Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))), Ln.place(two, l, Ln.Halves(two), i, Ln.halves(two))) : {Ls.Get.of(Me.Read(bs, 0, _)) == x : U32}
  %Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, i), Some{x}, h) : {Ls.Get.of(_) == x : U32}
  {==}

def fit.small(+bs: Mm.Buffers, +two: Nat, +z: U32, f: Fit(bs, two, z)) -> Sw.Small(two):
  match f:
    case Tuple{_, Tuple{+le, _}}:
      Sw.small(two, z, le)

def fit.fits(+bs: Mm.Buffers, +two: Nat, +z: U32, f: Fit(bs, two, z)) -> Wd.Fits(two):
  match f:
    case Tuple{Tuple{_, Tuple{_, +g}}, _}:
      g

def fit.fine(+bs: Mm.Buffers, +two: Nat, +z: U32, f: Fit(bs, two, z)) -> Fi.Fine(bs, two, z):
  match f:
    case Tuple{+g, _}:
      g

# a word of the first lane is there
def first.there(+bs: Mm.Buffers, +two: Nat, +z: U32, +b: Bool, +c: Nat, +f: Fit(bs, two, z), +hc: Li.Le(2n+c, 128n)) -> Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, 0n, Nat.add(c, A.One(b)), x)>:
  +h = Wd.links.in(two, Nat.add(c, A.One(b)), Wd.bank.in(b, c, hc))
  Fi.read(bs, two, z, Nat.add(Sl.Slice.links(two), Nat.add(c, A.One(b))), fit.fine(bs, two, z, f), K.le.trans(1n+Nat.add(Sl.Slice.links(two), Nat.add(c, A.One(b))), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), h, Wd.slice.most(two)))

def not.first(+l: Nat, l1: Li.Le(1n, l), h: Li.Le(1n+l, 64n)) -> {U32.is_ne(Gr.U(l), 0) == True{} : Bool}:
  match l l1 h:
    case 0n no _:
      K.ff({U32.is_ne(Gr.U(0n), 0) == True{} : Bool}, no)
    case 1n+(+q) _ +g:
      Sh2.not.first(q, g)

def below(+l: Nat, +wn: Nat, +hw: Li.Le(1n+l, wn), +w64: Li.Le(wn, 64n)) -> {U32.is_lt(Gr.U(l), Gr.U(wn)) == True{} : Bool}:
  +lt = K.le.trans(1n+l, wn, 64n, hw, w64)
  Equal.trans(Bool, U32.is_lt(Gr.U(l), Gr.U(wn)), Nat.is_lt(l, wn), True{}, Wi.lt.word(l, wn, Nu.fits.le(Nm.n32(), l, 64n, K.le.trans(l, 1n+l, 64n, K.le.succ(l, l, K.le.refl(l)), lt), {==}), Nu.fits.le(Nm.n32(), wn, 64n, w64, {==})), K.le.lt(l, wn, hw))

def run.of(+k0: Nat, +u: Nat, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +b: Bool, +e: U32, +z: U32, +jn: Nat, +ft: Fit(bs, two, z), +g4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +bk: Bn.Bank.of(bs, two, b, l), +to: Told(bs, two, b, e, u), +bo: Boards(xs, bs, two, b, e, u, wn), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, Bn.Highest(l), Gr.U(wn)), Y.Areas(two)), vs), +hw: Li.Le(1n+l, wn), +w64: Li.Le(wn, 64n), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two))), x1: Bn.Bank.of(bs, two, b, l), x2: Told(bs, two, b, e, u), x3: Boards(xs, bs, two, b, e, u, wn), x4: Rests(bs, two, l, e), x5: Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, 0n, Nat.add(107n, A.One(b)), x)>) -> Ends(Wh.Whole(9n+k0, Gr.U(l), vs, bs), two, l, b, e, bs, Gr.U(jn)):
  match x1 x2 x3 x4 x5:
    case Tuple{+x, Tuple{+y, Tuple{+sx, Tuple{+sy, +ex}}}} Tuple{+t1, Tuple{+t2, +t3}} Tuple{+ln, Tuple{+ca, +sh}} Tuple{+hy, Tuple{+hq, +a}} Tuple{+fv, +hfv}:
      +lt = K.le.trans(1n+l, wn, 64n, hw, w64)
      either(k0, u, xs, vs, bs, two, l, wn, tn, b, e, z, jn, y, fv, ft, g4, bk, to, bo, r, ha, hy, hw, w64, u64, l1, o, hj, not.first(l, l1, lt), fit.fits(bs, two, z, ft), Ln.fine(two, fit.small(bs, two, z, ft)), below(l, wn, hw, w64), first(bs, two, b, 107n, U32.add(G.At.free.said(), Me.Bit(b)), fv, Wd.at.free.said(b), hfv), away(bs, two, l, y, l1, lt, sy), (%Equal.sym(U32, Ls.Get(bs, two, l, 1n, 48), x, slot(bs, two, l, 48n, x, sx)) : {U32.xor(_, y) == Me.Bit(b) : U32}; ex), first(bs, two, b, 50n, U32.add(G.At.epochs(), Me.Bit(b)), e, Wd.at.epochs(b), t1), first(bs, two, b, 52n, U32.add(G.At.pieces(), Me.Bit(b)), 0, Wd.at.pieces(b), t2), t3, ln, ca, sh, (%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(u, wn), ln) : Li.Le(_, 64n); K.le.trans(Nat.min(u, wn), u, 64n, Mx.min.l(u, wn), u64)), Ls.slice(b, bs, two, l, z, fit.fine(bs, two, z, ft), lt), hq, a)

# LEMMA. A lane that has nothing to do comes to its end, shows a quiet board, and leaves the word jn of another lane
def run(+k0: Nat, +u: Nat, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +b: Bool, +e: U32, +z: U32, +jn: Nat, +ft: Fit(bs, two, z), +g4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +bk: Bn.Bank.of(bs, two, b, l), +to: Told(bs, two, b, e, u), +bo: Boards(xs, bs, two, b, e, u, wn), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, Bn.Highest(l), Gr.U(wn)), Y.Areas(two)), vs), +hw: Li.Le(1n+l, wn), +w64: Li.Le(wn, 64n), +u64: Li.Le(u, 64n), +l1: Li.Le(1n, l), +o: Ap.Out(l, two, jn), +hj: Li.Le(1n+jn, Nat.mul(64n, Sl.Slice.size(two))), +rs: Rests(bs, two, l, e)) -> Ends(Wh.Whole(9n+k0, Gr.U(l), vs, bs), two, l, b, e, bs, Gr.U(jn)):
  run.of(k0, u, xs, vs, bs, two, l, wn, tn, b, e, z, jn, ft, g4, bk, to, bo, r, ha, hw, w64, u64, l1, o, hj, bk, to, bo, rs, first.there(bs, two, z, b, 107n, ft, {==}))
