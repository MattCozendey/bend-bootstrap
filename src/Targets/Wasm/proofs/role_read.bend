# What the others read in the memory of a role
# ============================================
#
# LEMMA slice.is: the bytes that a role in the low language has at an address (Cell.look) are those that the host reads in the memory of its module.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/nums.bend as Nms
import ../../../Compiler/Native/impl.bend as Nt
import ../../shared/target.bend as T
import ../../shared/roles/proofs/state.bend as St
import ../Model/shared/shared/memory.bend as Mm
import ../Model/impl.bend as W
import ../Model/host.bend as Wh
import ../Model/proofs/keep.bend as Kp
import ../Model/proofs/reads.bend as Rd
import ../shared/proofs/access.bend as A
import ../shared/proofs/host.bend as Hs
import ../shared/proofs/mem.bend as M
import ../Link/proofs/nums.bend as Nu
import ../Link/proofs/state.bend as Sa
import ../Link/proofs/turn_get.bend as Tg

def MB() -> Data:
  Maybe<&2, T.Bytes()>

# n bytes from the address a on, when the memory has all of them. Cell.read of state.bend also gives no bytes at an address past the end of the memory, where the host fails
def Cell.look(x: St.Cell, +a: Nat, +n: Nat) -> MB():
  match x:
    case St.Cell{_, Nt.State{+m, _, +pages, _, _}}:
      Nt.State.read.if(Nat.is_le(Nt.Byte.words(Nat.add(a, n)), Nat.mul(pages, Nt.Page.words())), Nt.Mem.bytes(n, a, 0n, m, pages))

# the byte at t
def byte.is(+t: Nat, +mem: Mm.Wasm.Bytes()) -> {Mm.Wasm.Bytes.get(False{}, N.from(64n, t), mem) == Hs.At(t, mem) : Word(8n)}:
  Equal.trans(Word(8n), Mm.Wasm.Bytes.get(False{}, N.from(64n, t), mem), M.Tree.get(32n, Sd.Word.low(32n, 32n, N.from(64n, t)), mem), Hs.At(t, mem),
    M.get.eq(32n, 32n, N.from(64n, t), mem), Equal.cong(Word(32n), Word(8n), w => M.Tree.get(32n, w, mem), Sd.Word.low(32n, 32n, N.from(64n, t)), N.from(32n, t), N.low(t, 32n, 32n)))

def bytes.are(n: Nat, +t: Nat, +mem: Mm.Wasm.Bytes()) -> {Rd.Part(n, False{}, mem, t) == Hs.Read(n, t, mem) : T.Bytes()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Word(8n), Mm.Wasm.Bytes.get(False{}, N.from(64n, t), mem), Hs.At(t, mem), byte.is(t, mem)) : {Con{_, Rd.Part(p, False{}, mem, 1n+t)} == Con{Hs.At(t, mem), Hs.Read(p, 1n+t, mem)} : T.Bytes()}
      Equal.cong(T.Bytes(), T.Bytes(), l => Con{Hs.At(t, mem), l}, Rd.Part(p, False{}, mem, 1n+t), Hs.Read(p, 1n+t, mem), bytes.are(p, 1n+t, mem))

# the end of the memory of p pages
def end.is(+p: Nat, +x: Nat, +few: A.Few(p), h: {Nat.is_le(Nt.Byte.words(x), Nat.mul(p, Nt.Page.words())) == True{} : Bool}) -> {Nat.is_le(x, Rd.End(False{}, N.from(64n, p))) == True{} : Bool}:
  +e = {N.fits.eq(64n, p, N.fits.more(32n, 32n, p, A.pages.fit(p, few))) : {N.to(64n, N.from(64n, p)) == p : Nat}}
  Rd.in.end(False{}, N.from(64n, p), x,
    (%Equal.sym(Nat, N.to(64n, N.from(64n, p)), p, e) : {Nat.is_le(_, Q.times2(16n, 1n)) == True{} : Bool};
     %A.most() : {Nat.is_le(p, _) == True{} : Bool};
     A.few.le(p, few) : Kp.Capped(16n, N.from(64n, p))),
    (%Equal.sym(Nat, N.to(64n, N.from(64n, p)), p, e) : {Nat.is_le(x, Q.times2(16n, _)) == True{} : Bool};
     Tg.room(0n, x, p, (%Equal.sym(Nat, Nat.add(Nt.Byte.words(x), 0n), Nt.Byte.words(x), K.add.zero(Nt.Byte.words(x))) : {Nat.is_le(_, Nat.mul(p, Nt.Page.words())) == True{} : Bool}; h : {Nat.is_le(Nat.add(Nt.Byte.words(x), 0n), A.Pages.words(p)) == True{} : Bool}))
     : {Nat.is_le(x, Kp.Size(N.from(64n, p))) == True{} : Bool}))

# LEMMA
def slice.is(+m: Sa.Wds(), +p: Nat, +mem: Mm.Wasm.Bytes(), +n: Nu.Nums, +a: Nat, +k: Nat, +bs: T.Bytes(), +few: A.Few(p), +h: Sa.Mems(m, 0n, mem, n),
  +e: {Nt.State.read.if(Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(p, Nt.Page.words())), Nt.Mem.bytes(k, a, 0n, m, p)) == Some{bs} : MB()}) -> {Wh.Wasm.slice(a, k, A.Pages(p, mem)) == Some{bs} : MB()}:
  +q = {Tg.read.if(Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(p, Nt.Page.words())), Nt.Mem.bytes(k, a, 0n, m, p), bs, e) :
    K.P2({Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(p, Nt.Page.words())) == True{} : Bool}, {Nt.Mem.bytes(k, a, 0n, m, p) == Some{bs} : MB()})}
  +e1 = {K.p2.fst({Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(p, Nt.Page.words())) == True{} : Bool}, {Nt.Mem.bytes(k, a, 0n, m, p) == Some{bs} : MB()}, q) : {Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(p, Nt.Page.words())) == True{} : Bool}}
  +e2 = {K.p2.snd({Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(p, Nt.Page.words())) == True{} : Bool}, {Nt.Mem.bytes(k, a, 0n, m, p) == Some{bs} : MB()}, q) : {Nt.Mem.bytes(k, a, 0n, m, p) == Some{bs} : MB()}}
  +e3 = {(%K.add.zero(a) : {Hs.Read(k, _, mem) == bs : T.Bytes()}; Tg.bytes(k, a, 0n, m, p, mem, n, bs, h, e2) : {Hs.Read(k, a, mem) == bs : T.Bytes()}) : {Hs.Read(k, a, mem) == bs : T.Bytes()}}
  %Equal.sym(Bool, Nat.is_le(Nat.add(a, k), Rd.End(False{}, N.from(64n, p))), True{}, end.is(p, Nat.add(a, k), few, e1)) : {Rd.Cut(_, Rd.Part(k, False{}, mem, a)) == Some{bs} : MB()}
  %Equal.sym(T.Bytes(), Rd.Part(k, False{}, mem, a), Hs.Read(k, a, mem), bytes.are(k, a, mem)) : {Some{_} == Some{bs} : MB()}
  %Equal.sym(T.Bytes(), Hs.Read(k, a, mem), bs, e3) : {Some{_} == Some{bs} : MB()}
  {==}
