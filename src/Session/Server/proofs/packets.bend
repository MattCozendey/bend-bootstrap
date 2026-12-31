# The SPIR-V compile server: a packet and its piece
# =================================================
#
# A packet that waits at the server is a patch with its length. It goes out as one piece (patch.put).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/wire.bend as Wi
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/proofs/num_form.bend as Nf
import ../../../Targets/Spirv/Build/impl.bend as C
import ../../../Targets/Spirv/Build/proofs/walk_prog.bend as Wp
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../../../Targets/Spirv/Link/words.bend as Wd
import ../../../Targets/Spirv/Link/proofs/host_pieces.bend as Hp
import ../../pieces.bend as H
import ../core.bend as Sc
import ../contract.bend as G
import ./parts.bend as Pa

def Packets() -> Data: List<&2, Ed.Packet>

def patch(p: Ed.Packet) -> Ed.Patch:
  match p:
    case Ed.Packet{k, i, _, ws}:
      Ed.Patch{k, i, ws}

def pieces(p: Ed.Packet) -> Pa.Pieces():
  [Hp.Piece.of(patch(p))]

# a packet that says its length and has one of the four kinds
def Sized(p: Ed.Packet) -> Data:
  match p:
    case Ed.Packet{+k, +i, +n, +ws}:
      K.P2({n == List.length(&2, U32, ws) : Nat}, Hp.Letter(k, i))

def Patches.put(xs: Packets(), r: G.Bytes()) -> G.Bytes():
  Sc.Patches.put(~Ed.Packet, ~Ed.Packet.put, xs, r)

# what a client with the pieces c has after the packets qs
def Host.patches(qs: Packets(), c: Pa.Pieces()) -> Pa.Pieces():
  match qs:
    case Nil{}:
      c
    case Con{q, rest}:
      Host.patches(rest, H.Host.pieces(pieces(q), c))

# The bytes of a packet
# ---------------------

def word.same(+x: U32, +r: G.Bytes()) -> {C.U32.bytes(x, r) == Wd.U32.bytes(x, r) : G.Bytes()}:
  Wp.u32.bytes.same(x, r)

def words.same(ws: List<&2, U32>, +r: G.Bytes()) -> {C.Words.bytes(ws, r) == Wd.Words.bytes(ws, r) : G.Bytes()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(G.Bytes(), C.U32.bytes(x, C.Words.bytes(rest, r)), C.U32.bytes(x, Wd.Words.bytes(rest, r)), Wd.U32.bytes(x, Wd.Words.bytes(rest, r)),
        Equal.cong(G.Bytes(), G.Bytes(), y => C.U32.bytes(x, y), C.Words.bytes(rest, r), Wd.Words.bytes(rest, r), words.same(rest, r)), word.same(x, Wd.Words.bytes(rest, r)))

def word.len(x: U32, +r: G.Bytes()) -> {Pa.Len(Wd.U32.bytes(x, r)) == Nat.add(4n, Pa.Len(r)) : Nat}:
  match x:
    case U32{_}:
      {==}

# how many bytes n words take
def Four(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      Nat.add(4n, Four(m))

def four.is(n: Nat) -> {Four(n) == Nat.mul(4n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      %Equal.sym(Nat, Four(m), Nat.mul(4n, m), four.is(m)) : {Nat.add(4n, _) == Nat.mul(4n, 1n+m) : Nat}
      Equal.sym(Nat, Nat.mul(4n, 1n+m), Nat.add(4n, Nat.mul(4n, m)), Li.mul.succ(4n, m))

def words.len(ws: List<&2, U32>) -> {Pa.Len(Hp.Put(ws)) == Four(List.length(&2, U32, ws)) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, Pa.Len(Wd.U32.bytes(x, Hp.Put(rest))), Nat.add(4n, Pa.Len(Hp.Put(rest))), Nat.add(4n, Four(List.length(&2, U32, rest))),
        word.len(x, Hp.Put(rest)), Equal.cong(Nat, Nat, n => Nat.add(4n, n), Pa.Len(Hp.Put(rest)), Four(List.length(&2, U32, rest)), words.len(rest)))

# the number of bytes that the packet says
def size.is(+ws: List<&2, U32>) -> {U32.mul(4, U32.from_nat(List.length(&2, U32, ws))) == U32.from_nat(Pa.Len(Hp.Put(ws))) : U32}:
  +n = List.length(&2, U32, ws)
  %Equal.sym(Nat, Pa.Len(Hp.Put(ws)), Nat.mul(4n, n), Equal.trans(Nat, Pa.Len(Hp.Put(ws)), Four(n), Nat.mul(4n, n), words.len(ws), four.is(n))) : {U32.mul(4, U32.from_nat(n)) == U32.from_nat(_) : U32}
  Nf.mul.u32(4n, n, {==})

def bytes.is(+k: U32, +i: U32, +ws: List<&2, U32>, +r: G.Bytes()) -> {Ed.Packet.put(Ed.Packet{k, i, List.length(&2, U32, ws), ws}, r) == Lk.Pieces.put([H.Piece{k, i, Hp.Put(ws)}], r) : G.Bytes()}:
  +bs = Hp.Put(ws)
  +m = U32.mul(4, U32.from_nat(List.length(&2, U32, ws)))
  %{{==} : {Wi.Put(k, Wi.Put.u32(i, Wi.Put.u32(m, C.Words.bytes(ws, r)))) == Ed.Packet.put(Ed.Packet{k, i, List.length(&2, U32, ws), ws}, r) : G.Bytes()}} : {_ == Lk.Pieces.put([H.Piece{k, i, bs}], r) : G.Bytes()}
  %Equal.sym(G.Bytes(), C.Words.bytes(ws, r), List.append(&2, Word(8n), bs, r), Equal.trans(G.Bytes(), C.Words.bytes(ws, r), Wd.Words.bytes(ws, r), List.append(&2, Word(8n), bs, r), words.same(ws, r), Hp.put.app(ws, r))) :
    {Wi.Put(k, Wi.Put.u32(i, Wi.Put.u32(m, _))) == Lk.Pieces.put([H.Piece{k, i, bs}], r) : G.Bytes()}
  %Equal.sym(U32, m, U32.from_nat(Pa.Len(bs)), size.is(ws)) : {Wi.Put(k, Wi.Put.u32(i, Wi.Put.u32(_, List.append(&2, Word(8n), bs, r)))) == Lk.Pieces.put([H.Piece{k, i, bs}], r) : G.Bytes()}
  {==}

# FACT: a packet goes out as its piece
def patch.put(p: Ed.Packet, +r: G.Bytes(), h: Sized(p)) -> {Ed.Packet.put(p, r) == Lk.Pieces.put(pieces(p), r) : G.Bytes()}:
  match p:
    case Ed.Packet{+k, +i, +n, +ws}:
      (e, _) = h
      %Equal.sym(Nat, n, List.length(&2, U32, ws), e) : {Ed.Packet.put(Ed.Packet{k, i, _, ws}, r) == Lk.Pieces.put(pieces(Ed.Packet{k, i, _, ws}), r) : G.Bytes()}
      bytes.is(k, i, ws, r)

def letter.byte(+k: U32, -i: U32, l: Hp.Letter(k, i)) -> {Sd.Byte.to_u32(Sd.Byte.from_u32(k)) == k : U32}:
  match l:
    case Inl{Tuple{e, _}}:
      %Equal.sym(U32, k, 77, e) : {Sd.Byte.to_u32(Sd.Byte.from_u32(_)) == _ : U32}
      {==}
    case Inr{Inl{Tuple{e, _}}}:
      %Equal.sym(U32, k, 72, e) : {Sd.Byte.to_u32(Sd.Byte.from_u32(_)) == _ : U32}
      {==}
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, k, 70, e) : {Sd.Byte.to_u32(Sd.Byte.from_u32(_)) == _ : U32}
      {==}
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, k, 78, e) : {Sd.Byte.to_u32(Sd.Byte.from_u32(_)) == _ : U32}
      {==}

# FACT: its kind is a byte
def letters.put(p: Ed.Packet, +r: Pa.Pieces(), g: Sized(p), h: Pa.Letters(r)) -> Pa.Letters(List.append(&2, H.Piece, pieces(p), r)):
  match p:
    case Ed.Packet{+k, +i, +n, +ws}:
      (_, l) = g
      (letter.byte(k, i, l), h)
