# lanes: the frame of the call after the way back
# ===============================================
#
# Goes.law of lanes_home_goes.bend: the machine is at the function that loads the words of the call, in the first frame of the depth 1, with the address of the words and the function in its first two locals.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_holds.bend as H
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Code/impl.bend as Cd
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/fetch.bend as Fe
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tu
import ./lanes_boots_act.bend as Boa
import ./lanes_clean_code.bend as Cc
import ./lanes_ground.bend as Eg
import ./lanes_home.bend as Hm
import ./lanes_home_kept.bend as Hk
import ./lanes_loads.bend as Lo
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/back_flat_text.bend as Hf
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as Sx
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/back_text.bend as Y
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_home_turn.bend as H2
import ./lanes_home_turn_proof.bend as Hq
import ./lanes_home_goes.bend as Go
import ../../Link/proofs/control.bend as Lc
import ../../Machine/proofs/operand.bend as O
import ./lanes_home_regs.bend as Rg
import ./lanes_home_view.bend as Vw
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/slot_view.bend as Sw

# Where the frames are
# --------------------

def fp.is(+tp: Nat, +two: Nat, +e: {two == Nat.double(tp) : Nat}) -> {Lo.F(tp) == Nat.add(64n, two) : Nat}:
  %Equal.sym(Nat, two, Nat.double(tp), e) : {Lo.F(tp) == Nat.add(64n, _) : Nat}
  Equal.cong(Nat, Nat, x => Nat.add(64n, x), Nat.add(Nat.double(tp), 0n), Nat.double(tp), K.add.zero(Nat.double(tp)))

def fp(+tp: Nat, +two: Nat, +e: {two == Nat.double(tp) : Nat}) -> {Gr.U(Nat.add(64n, two)) == U32.from_nat(Lo.F(tp)) : U32}:
  %fp.is(tp, two, e) : {Gr.U(_) == U32.from_nat(Lo.F(tp)) : U32}
  Equal.sym(U32, U32.from_nat(Lo.F(tp)), Gr.U(Lo.F(tp)), Nu.u32.from(Lo.F(tp)))

def alt(+tp: Nat, +two: Nat, +e: {two == Nat.double(tp) : Nat}, +hh: {O.Right(Gr.U(two), 1n) == Gr.U(tp) : U32}) -> {Y.Alt(two) == U32.from_nat(Lo.A(tp)) : U32}:
  %Equal.sym(U32, O.Right(Gr.U(two), 1n), Gr.U(tp), hh) : {U32.add(Gr.U(Nat.add(64n, two)), _) == U32.from_nat(Lo.A(tp)) : U32}
  %fp.is(tp, two, e) : {U32.add(Gr.U(_), Gr.U(tp)) == U32.from_nat(Lo.A(tp)) : U32}
  %Gr.nat(Lo.F(tp), tp) : {_ == U32.from_nat(Lo.A(tp)) : U32}
  Equal.sym(U32, U32.from_nat(Lo.A(tp)), Gr.U(Lo.A(tp)), Nu.u32.from(Lo.A(tp)))

# the word j of this frame, in the view
def word(+ds: Mm.Buffers, +two: Nat, +j: Nat, +x: U32, +l: Gc.Le(1n+j, 4n), +lg: Hk.Long(two, ds), h: {Me.Read(ds, 0, A.Addr(H2.Areas(Ln.Halves(two), two), 0, 2n, Gr.U(j))) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(Vw.View(ds, two), 0, Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), j))) == Some{x} : Maybe<&2, U32>}:
  Vw.word(ds, two, Nat.add(Nat.double(Nat.add(64n, two)), j), x, Hk.frm.in(two, j, l), lg,
    (%Equal.sym(U32, Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), j)), U32.add(Gr.U(Nat.double(Nat.add(64n, two))), Gr.U(j)), Gr.nat(Nat.double(Nat.add(64n, two)), j)) : {Me.Read(ds, 0, _) == Some{x} : Maybe<&2, U32>};
     %Gr.zero.l(U32.add(Gr.U(Nat.double(Nat.add(64n, two))), Gr.U(j))) : {Me.Read(ds, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def at.f(+tp: Nat, +two: Nat, +e: {two == Nat.double(tp) : Nat}) -> {Ls.At(Lo.F(tp)) == Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 0n)) : U32}:
  %Equal.sym(Nat, Lo.F(tp), Nat.add(64n, two), fp.is(tp, two, e)) : {Ls.At(_) == Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 0n)) : U32}
  %Equal.sym(Nat, Nat.add(Nat.double(Nat.add(64n, two)), 0n), Nat.double(Nat.add(64n, two)), K.add.zero(Nat.double(Nat.add(64n, two)))) : {Ls.At(Nat.add(64n, two)) == Gr.U(_) : U32}
  Ls.at.u(Nat.add(64n, two))

def at.g(+tp: Nat, +two: Nat, +e: {two == Nat.double(tp) : Nat}) -> {Ls.At(1n+Lo.F(tp)) == Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 2n)) : U32}:
  %Equal.sym(Nat, Lo.F(tp), Nat.add(64n, two), fp.is(tp, two, e)) : {Ls.At(1n+_) == Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 2n)) : U32}
  %K.add.comm(2n, Nat.double(Nat.add(64n, two))) : {Ls.At(1n+Nat.add(64n, two)) == Gr.U(_) : U32}
  Ls.at.u(1n+Nat.add(64n, two))

def at.h(+tp: Nat, +two: Nat, +e: {two == Nat.double(tp) : Nat}) -> {U32.add(Ls.At(1n+Lo.F(tp)), 1) == Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 3n)) : U32}:
  %Equal.sym(U32, Ls.At(1n+Lo.F(tp)), Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 2n)), at.g(tp, two, e)) : {U32.add(_, 1) == Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 3n)) : U32}
  %Gr.nat(Nat.add(Nat.double(Nat.add(64n, two)), 2n), 1n) : {_ == Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 3n)) : U32}
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.double(Nat.add(64n, two)), 2n), 1n), Nat.add(Nat.double(Nat.add(64n, two)), 3n), Li.lineq([Nat.double(Nat.add(64n, two))], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}, Li.Ex.k{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{3n}}, {==})) : {Gr.U(_) == Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 3n)) : U32}
  {==}

# The machine, saved
# ------------------

def Cpu(+tp: Nat, +z: U32) -> S.Cpu:
  S.Cpu{U32.add(z, 1), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295}

# LEMMA saved
def saved(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +tp: Nat, +e: {two == Nat.double(tp) : Nat}, +hh: {O.Right(Gr.U(two), 1n) == Gr.U(tp) : U32}, +lg: Hk.Long(two, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds)) -> S.Cpu.saved(Cpu(tp, z), Vw.View(ds, two)):
  (Vw.ctl(ds, two, 6n, U32.add(z, 1), {==}, lg, Hk.got(bs, two, z, ds, 0n, 6, A.Num{U32.add(z, 1)}, {==}, al)),
    (Vw.ctl(ds, two, 7n, U32.from_nat(Lo.F(tp)), {==}, lg, Rg.same.on(ds, 7, Gr.U(Nat.add(64n, two)), U32.from_nat(Lo.F(tp)), fp(tp, two, e), Hk.got(bs, two, z, ds, 0n, 7, A.Hlf{2n}, {==}, al))),
      (Vw.ctl(ds, two, 8n, U32.from_nat(Lo.A(tp)), {==}, lg, Rg.same.on(ds, 8, Y.Alt(two), U32.from_nat(Lo.A(tp)), alt(tp, two, e, hh), Hk.got(bs, two, z, ds, 0n, 8, A.Num{Y.Alt(two)}, {==}, al))),
        (Vw.ctl(ds, two, 9n, 1, {==}, lg, Hk.got(bs, two, z, ds, 0n, 9, A.Num{1}, {==}, al)), Vw.ctl(ds, two, 10n, 4294967295, {==}, lg, Hk.got(bs, two, z, ds, 0n, 10, A.Num{4294967295}, {==}, al))))))

def val.on(+bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +i: U32, +j: U32, +x: U32, k: S.Link.is(bs, two, j, x), h: {Me.Read(ds, 0, i) == Some{Hk.link(bs, two, j)} : Maybe<&2, U32>}) -> {Me.Read(ds, 0, i) == Some{x} : Maybe<&2, U32>}:
  Rg.val.on(bs, ds, two, i, j, x, k, h)

# LEMMA first: the address of the words of the call
def first(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +tp: Nat, +a: Nat, +e: {two == Nat.double(tp) : Nat}, +lg: Hk.Long(two, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +k0: S.Link.is(bs, two, G.At.back(), S.Bytes(a))) -> {Me.Read(Vw.View(ds, two), 0, Ls.At(Lo.F(tp))) == Some{Cd.Low8(a)} : Maybe<&2, U32>}:
  %Equal.sym(U32, Ls.At(Lo.F(tp)), Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 0n)), at.f(tp, two, e)) : {Me.Read(Vw.View(ds, two), 0, _) == Some{Cd.Low8(a)} : Maybe<&2, U32>}
  %Equal.sym(U32, Cd.Low8(a), S.Bytes(a), Mp.low8(a)) : {Me.Read(Vw.View(ds, two), 0, Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 0n))) == Some{_} : Maybe<&2, U32>}
  word(ds, two, 0n, S.Bytes(a), {==}, lg, val.on(bs, ds, two, A.Addr(H2.Areas(Ln.Halves(two), two), 0, 2n, 0), G.At.back(), S.Bytes(a), k0, Hk.got(bs, two, z, ds, 2n, 0, A.Num{Hk.link(bs, two, G.At.back())}, {==}, al)))

# LEMMA second: and its function
def second(+flat: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +tb: U32, +k: U32, +z: U32, +le: U32, +cs: Mm.Buffers, +ds: Mm.Buffers, +tp: Nat, +fw: U32, +e: {two == Nat.double(tp) : Nat}, +lg: Hk.Long(two, ds), +al: V.All(H2.All(H2.Saves.end(two, z), H2.Words.back(Hk.Olds.of(bs, two))), H2.Areas(Ln.Halves(two), two), 0, ds), +k1: S.Link.is(bs, two, U32.inc(G.At.back()), fw)) -> W.Holds(Vw.View(ds, two), 0, Ls.At(1n+Lo.F(tp)), fw, 1920):
  (
    (%Equal.sym(U32, Ls.At(1n+Lo.F(tp)), Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 2n)), at.g(tp, two, e)) : {Me.Read(Vw.View(ds, two), 0, _) == Some{fw} : Maybe<&2, U32>}; word(ds, two, 2n, fw, {==}, lg, val.on(bs, ds, two, A.Addr(H2.Areas(Ln.Halves(two), two), 0, 2n, 2), U32.inc(G.At.back()), fw, k1, Hk.got(bs, two, z, ds, 2n, 2, A.Num{Hk.link(bs, two, U32.inc(G.At.back()))}, {==}, al)))),
    (%Equal.sym(U32, U32.add(Ls.At(1n+Lo.F(tp)), 1), Gr.U(Nat.add(Nat.double(Nat.add(64n, two)), 3n)), at.h(tp, two, e)) : {Me.Read(Vw.View(ds, two), 0, _) == Some{1920} : Maybe<&2, U32>}; word(ds, two, 3n, 1920, {==}, lg, Hk.got(bs, two, z, ds, 2n, 3, A.Num{1920}, {==}, al))))

def above(+two: Nat) -> {Nat.is_eq(Nat.add(64n, two), 0n) == False{} : Bool}:
  {==}

# LEMMA. The frame is not at 0
def placed(+two: Nat, +tp: Nat, +z: U32, +sm: Sw.Small(two), +e: {two == Nat.double(tp) : Nat}) -> S.Placed(Cpu(tp, z)):
  %fp(tp, two, e) : {U32.is_eq(_, 0) == False{} : Bool}
  +l = {Li.lin([two], [], Li.Ex.add{Li.Ex.k{64n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.add{Li.Ex.k{128n}, Li.Ex.mul{32n, Li.Ex.v{0n}}}}, {==}, {==}) : Gc.Le(Nat.add(64n, two), Sl.Slice.size(two))}
  +f = {Nu.fits.le(Nms.n32(), Nat.add(64n, two), Sl.Slice.size(two), l, K.p2.fst(Sc.Yes(Nu.fits(Nms.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nms.n30(), Sl.Slice.size(two))), sm)) : Fn.Fits(Nat.add(64n, two))}
  Equal.trans(Bool, U32.is_eq(Gr.U(Nat.add(64n, two)), 0), Nat.is_eq(Nat.add(64n, two), 0n), False{}, Fn.eq(Nat.add(64n, two), 0n, f, {==}), above(two))
