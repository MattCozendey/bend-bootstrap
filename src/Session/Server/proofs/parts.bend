# The compile server: the parts of a module
# =========================================
#
# The server cuts the patches that wait into parts. A client that reads the parts one after the
# other has the pieces that the host of the incremental law has (cut.good).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Wasm/shared/bytes.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/proofs/num_bytes.bend as B
import ../../../Compiler/Wasm/Build/proofs/walk_codes.bend as Cd
import ../../../Incremental/Engine/spec.bend as Is
import ../../../Incremental/Engine/impl.bend as En
import ../impl.bend as Sv
import ../spec.bend as Sp
import ./wire.bend as W

def Pieces() -> Data:
  List<&2, Lk.Piece>

def Patches() -> Data:
  List<&2, Lk.Patch>

# Pieces one after the other
# --------------------------

# the pieces of the patches xs, the last one first, then r
def All(xs: Patches(), r: Pieces()) -> Pieces():
  match xs:
    case Nil{}:
      r
    case Con{x, rest}:
      All(rest, List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r))

def put.app(ps: Pieces(), +qs: Pieces()) -> {Lk.Pieces.put(ps, Lk.Pieces.put(qs, Nil{})) == Lk.Pieces.put(List.append(&2, Lk.Piece, ps, qs), Nil{}) : Sp.Bytes()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      %put.app(rest, qs) : {Lk.Piece.put(p, Lk.Pieces.put(rest, Lk.Pieces.put(qs, Nil{}))) == Lk.Piece.put(p, _) : Sp.Bytes()}
      {==}

def host.app(as: Pieces(), +bs: Pieces(), +c: Pieces()) -> {Is.Host.pieces(List.append(&2, Lk.Piece, as, bs), c) == Is.Host.pieces(bs, Is.Host.pieces(as, c)) : Pieces()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      host.app(rest, bs, Con{a, c})

# what a host with the pieces c has after the patches xs, the last one first
def Host(xs: Patches(), +c: Pieces()) -> Pieces():
  match xs:
    case Nil{}:
      c
    case Con{x, rest}:
      Is.Host.pieces(Lk.Patch.pieces(x), Host(rest, c))

def host.all(xs: Patches(), +r: Pieces(), +c: Pieces()) -> {Is.Host.pieces(All(xs, r), c) == Is.Host.pieces(r, Host(xs, c)) : Pieces()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %host.app(Lk.Patch.pieces(x), r, Host(rest, c)) : {Is.Host.pieces(All(rest, List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r)), c) == _ : Pieces()}
      host.all(rest, List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r), c)

# what it has after the first part of a cut and then all others
def Cut.host(k: Sv.Cut, +c: Pieces()) -> Pieces():
  match k:
    case Sv.Cut{xs, ps}:
      Is.Host.patches(ps, Host(xs, c))

# FACT: a cut loses and moves nothing
def cut.host(ps: Patches(), room: Nat, +r: Patches(), +c: Pieces()) -> {Cut.host(Sv.Patches.cut(ps, room, r), c) == Is.Host.patches(ps, Host(r, c)) : Pieces()}:
  match ps room:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{+p, +rest} 1n++m:
      cut.host(rest, Nat.sub(1n+m, Lk.Patch.room(p)), Con{p, r}, c)

# FACT: one list of patches after the other
def patches.app(as: Patches(), +bs: Patches(), +c: Pieces()) -> {Is.Host.patches(List.append(&2, Lk.Patch, as, bs), c) == Is.Host.patches(bs, Is.Host.patches(as, c)) : Pieces()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      patches.app(rest, bs, Is.Host.pieces(Lk.Patch.pieces(a), c))

# Sized patches
# -------------

# a function among the patches says how many bytes it has
def Sized(p: Lk.Patch) -> Data:
  match p:
    case Lk.Patch.fn{_, b, _}:
      Cd.Sized(b)
    case _:
      Unit

def All.sized(ps: Patches()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2(Sized(p), All.sized(rest))

# FACT: such a patch goes out as its pieces
def patch.put(p: Lk.Patch, +r: Sp.Bytes(), h: Sized(p)) -> {Lk.Patch.put(p, r) == Lk.Pieces.put(Lk.Patch.pieces(p), r) : List<&2, Word(8n)>}:
  match p:
    case Lk.Patch.fn{+i, +b, +t}:
      +c = Ob.Body.bytes(b, t, Nil{})
      -t1 = List.length(&2, Word(8n), c)
      +g = {h : Cd.Sized(b)}
      +z = {Equal.trans(Nat, Lk.Body.room(b), Ob.Body.room(b), t1, B.body.room(b), Equal.sym(Nat, t1, Ob.Body.room(b),
        (%K.add.zero(Ob.Body.room(b)) : {t1 == _ : Nat}; Cd.body.room(b, t, Nil{}, g)))) : {Lk.Body.room(b) == t1 : Nat}}
      %z : {Lk.Patch.put(p, r) == By.Put(70, Sd.Byte.put4(i, Sd.Byte.put4(U32.from_nat(_), List.append(&2, Word(8n), c, r)))) : Sp.Bytes()}
      %Cd.body.app(b, t, r, g) : {Lk.Patch.put(p, r) == By.Put(70, Sd.Byte.put4(i, Sd.Byte.put4(U32.from_nat(Lk.Body.room(b)), _))) : Sp.Bytes()}
      {==}
    case Lk.Patch.count{_, _}:
      {==}
    case Lk.Patch.start{_, _, _}:
      {==}
    case Lk.Patch.table{+n, +a, +es}:
      K.heads.eq(Word(8n), Lk.Patch.put(p, r), Lk.Pieces.put(Lk.Patch.pieces(p), r), {==})
    case Lk.Patch.code{_, _}:
      {==}
    case Lk.Patch.names{_, _}:
      {==}
    case Lk.Patch.part{Lk.Part{_, _, _}, _}:
      {==}

# FACT: and a list of them
def patches.put(xs: Patches(), +r: Pieces(), h: All.sized(xs)) -> {Sv.Patches.put(xs, Lk.Pieces.put(r, Nil{})) == Lk.Pieces.put(All(xs, r), Nil{}) : Sp.Bytes()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      (a, b) = h
      +t2 = Lk.Pieces.put(r, Nil{})
      +t1 = Lk.Patch.pieces(x)
      %Equal.sym(Sp.Bytes(), Lk.Patch.put(x, t2), Lk.Pieces.put(List.append(&2, Lk.Piece, t1, r), Nil{}),
        (%put.app(t1, r) : {Lk.Patch.put(x, t2) == _ : Sp.Bytes()}; patch.put(x, t2, a))) :
        {Sv.Patches.put(rest, _) == Lk.Pieces.put(All(rest, List.append(&2, Lk.Piece, t1, r)), Nil{}) : Sp.Bytes()}
      patches.put(rest, List.append(&2, Lk.Piece, t1, r), b)

# Short pieces
# ------------

# each kind is a letter
def Letters(ps: Pieces()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Lk.Piece{+k, _, _}, rest}:
      K.P2({Sd.Byte.to_u32(Sd.Byte.from_u32(k)) == k : U32}, Letters(rest))

def letters.all(xs: Patches(), +r: Pieces(), h: Letters(r)) -> Letters(All(xs, r)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      letters.all(rest, List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r), {\{Lk.Patch.fn: _ => _ => _ => ({==}, h); \{Lk.Patch.count: _ => _ => ({==}, ({==}, h)); \{Lk.Patch.start: _ => _ => _ => ({==}, h); \{Lk.Patch.table: _ => _ => _ => ({==}, h); \{Lk.Patch.code: _ => _ => ({==}, h); \{Lk.Patch.names: _ => _ => ({==}, h); \{Lk.Patch.part: \{Lk.Part: _ => _ => _ => _ => ({==}, ({==}, ({==}, h))); \{}}; \{}}}}}}}} : @p2: Lk.Patch -> Letters(List.append(&2, Lk.Piece, Lk.Patch.pieces(p2), r))}(x))

def Piece.bytes(p: Lk.Piece) -> Sp.Bytes():
  match p:
    case Lk.Piece{_, _, bs}:
      bs

# how many bytes a piece takes before the bytes r
def piece.len(p: Lk.Piece, +r: Sp.Bytes()) -> K.P2(K.Yes(Nat.is_le(Sd.Name.len(Piece.bytes(p)), Sd.Name.len(Lk.Piece.put(p, r)))), K.Yes(Nat.is_le(1n+Sd.Name.len(r), Sd.Name.len(Lk.Piece.put(p, r))))):
  match p:
    case Lk.Piece{+k, +i, +bs}:
      -t1 = Nat.add(9n, Nat.add(Sd.Name.len(bs), Sd.Name.len(r)))
      +e = {Equal.sym(Nat, Sd.Name.len(Lk.Piece.put(p, r)), t1, (%K.len.app(Word(8n), bs, r) : {Nat.add(9n, Sd.Name.len(List.append(&2, Word(8n), bs, r))) == Nat.add(9n, _) : Nat}; {==})) : {t1 == Sd.Name.len(Lk.Piece.put(p, r)) : Nat}}
      ((%e : K.Yes(Nat.is_le(Sd.Name.len(bs), _)); K.le.more(9n, Sd.Name.len(bs), Nat.add(Sd.Name.len(bs), Sd.Name.len(r)), K.le.add(Sd.Name.len(bs), Sd.Name.len(r)))),
       (%e : K.Yes(Nat.is_le(1n+Sd.Name.len(r), _)); K.le.more(8n, Sd.Name.len(r), Nat.add(Sd.Name.len(bs), Sd.Name.len(r)), K.le.more(Sd.Name.len(bs), Sd.Name.len(r), Sd.Name.len(r), K.le.refl(Sd.Name.len(r))))))

# FACT: when the bytes of some pieces are few, each piece is short
def short.all(ps: Pieces(), h: Letters(ps), +f: K.Yes(N.fits(32n, Sd.Name.len(Lk.Pieces.put(ps, Nil{}))))) -> W.All.short(ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Lk.Piece{+k, +i, +bs}, +rest}:
      (a, b) = h
      +r = Lk.Pieces.put(rest, Nil{})
      +t1 = Lk.Piece.put(Lk.Piece{k, i, bs}, r)
      +l = {piece.len(Lk.Piece{k, i, bs}, r) : K.P2(K.Yes(Nat.is_le(Sd.Name.len(bs), Sd.Name.len(t1))), K.Yes(Nat.is_le(1n+Sd.Name.len(r), Sd.Name.len(t1))))}
      +z = Sd.Name.len(t1)
      ((a, N.fits.le(32n, Sd.Name.len(bs), z, K.p2.fst(K.Yes(Nat.is_le(Sd.Name.len(bs), z)), K.Yes(Nat.is_le(1n+Sd.Name.len(r), z)), l), f)),
        short.all(rest, b, N.fits.le(32n, Sd.Name.len(r), z, K.le.trans(Sd.Name.len(r), 1n+Sd.Name.len(r), z, K.le.succ(Sd.Name.len(r), Sd.Name.len(r), K.le.refl(Sd.Name.len(r))), K.p2.snd(K.Yes(Nat.is_le(Sd.Name.len(bs), z)), K.Yes(Nat.is_le(1n+Sd.Name.len(r), z)), l)), f)))

# there are no more pieces than bytes
def count.le(ps: Pieces()) -> K.Yes(Nat.is_le(List.length(&2, Lk.Piece, ps), Sd.Name.len(Lk.Pieces.put(ps, Nil{})))):
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +r = Lk.Pieces.put(rest, Nil{})
      K.le.trans(1n+List.length(&2, Lk.Piece, rest), 1n+Sd.Name.len(r), Sd.Name.len(Lk.Piece.put(p, r)), count.le(rest), K.p2.snd(K.Yes(Nat.is_le(Sd.Name.len(Piece.bytes(p)), Sd.Name.len(Lk.Piece.put(p, r)))), K.Yes(Nat.is_le(1n+Sd.Name.len(r), Sd.Name.len(Lk.Piece.put(p, r)))), piece.len(p, r)))
