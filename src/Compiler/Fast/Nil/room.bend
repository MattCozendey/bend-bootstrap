import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../../Machine/impl.bend as Mc
import ../../Machine/memory/impl.bend as M
import ../../Machine/memory/spec.bend as S
import ../../Machine/shared.bend as K
import ../../need_big.bend as N

def pages(+len: U32, r: Maybe<&2, U32>) ->
  {S.Start.pg(r) == True{} : Bool} -> &pg:U32 -> {Some{len} == Some{len} : Maybe<&2, U32>} & {r == Some{pg} : Maybe<&2, U32>}:
  match r:
    case Some{+pg}:
      e => (pg, {==}, {==})
    case None{}:
      e => Empty.absurd(&pg:U32 -> {Some{len} == Some{len} : Maybe<&2, U32>} & {None{} == Some{pg} : Maybe<&2, U32>}, N.false_ne_true(e))

def sized(r: Maybe<&2, U32>, +lim: U32) ->
  {S.Start.len(r, 0, 1, lim) == True{} : Bool} ->
  &len:U32 -> &pg:U32 -> {r == Some{len} : Maybe<&2, U32>} & {Cr.Cir.alloc.pages(0, len, 1, lim) == Some{pg} : Maybe<&2, U32>}:
  match r:
    case Some{+len}:
      e => (len, pages(len, Cr.Cir.alloc.pages(0, len, 1, lim), e))
    case None{}:
      e => Empty.absurd(&len:U32 -> &pg:U32 -> {None{} == Some{len} : Maybe<&2, U32>} &
        {Cr.Cir.alloc.pages(0, len, 1, lim) == Some{pg} : Maybe<&2, U32>}, N.false_ne_true(e))

def room(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +m: U32,
  rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}) ->
  {U32.is_le(1, m) == True{} : Bool} &
  (&len:U32 -> &pg:U32 -> {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>} &
    {Cr.Cir.alloc.pages(0, len, 1, Wa.Wasm.min(m, 65536)) == Some{pg} : Maybe<&2, U32>}):
  # The general memory bound includes the image. Drop all image cells,
  # retaining the header and the spare 16 bytes at the address limit.
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds))
  +K0 = U32.to_nat(k)
  +I0 = List.length(&2, Word(8n), i)
  +lim = Wa.Wasm.min(m, 65536)
  +L0 = N.D(16n, U32.to_nat(Wa.Wasm.min(lim, 65536)))
  +L = N.D(16n, U32.to_nat(lim))
  +hmem = N.le_trans(Pg.Program.need(p, i, n), Pg.Program.memory(m), L,
    N.toLe(Pg.Program.need(p, i, n), Pg.Program.memory(m), big),
    N.le_trans(Pg.Program.memory(m), L0, L, M.me.memory.le(m, lim, {==}),
      M.me.D_mono(16n, U32.to_nat(Wa.Wasm.min(lim, 65536)), U32.to_nat(lim), M.cf.min.le_p(lim))))
  +hfull = N.le_trans(Nat.add(Nat.mul(16n, 2n+K0), I0), Pg.Program.need(p, i, n), L,
    M.so.start.need(p, ds, i, n, k, rd, {==}), hmem)
  +hh = N.le_rw_r(32n, 16n+N.D(4n, 1n+K0), Nat.mul(16n, 2n+K0),
    Equal.sym(Nat, Nat.mul(16n, 2n+K0), 16n+N.D(4n, 1n+K0), M.so.mul16(K0)),
    M.me.D_mono(4n, 1n, 1n+K0, N.le_zero(K0)))
  +hlim = N.le_trans(Nat.add(32n, I0), Nat.add(Nat.mul(16n, 2n+K0), I0), L,
    N.add_mono(32n, Nat.mul(16n, 2n+K0), I0, I0, hh, N.le_refl(I0)), hfull)
  +ok = M.so.start.go(0, i, m, hlim, Z.H.W(32n), {==}, U32.to_nat(65536), {==},
    M.cf.w32(), U32.to_nat(4294967280), {==}, M.so.lit_4294967280_add())
  +b = S.Start.len(Wa.Wasm.length32(i), 0, 1, lim)
  (K.bool.and_l(U32.is_le(1, m), b, ok), sized(Wa.Wasm.length32(i), lim, K.bool.and_r(U32.is_le(1, m), b, ok)))
