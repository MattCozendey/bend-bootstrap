# The SPIR-V compile server: the parts of a module
# ================================================
#
# parts.bend for the packets of SPIR-V: a client that reads the parts one after the other gets the pieces of all packets.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/nums.bend as Nu
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../../../Targets/Spirv/Link/proofs/host_pieces.bend as Hp
import ../../pieces.bend as H
import ../core.bend as Sc
import ../contract.bend as G
import ./wire.bend as Wr
import ./parts.bend as Pa
import ./spirv_words.bend as W
import ./packets.bend as Pk

def Patches() -> Data:
  List<&2, Ed.Packet>

def Pending() -> Data:
  W.Pending()

def Waiting(ps: Pending()) -> Patches():
  match ps:
    case Qu.Queue{front, back}:
      K.app(Ed.Packet, front, K.rev(Ed.Packet, back, Nil{}))

def enqueue.tail(+f: Patches(), +b: Patches(), +xs: Patches()) ->
  {K.app(Ed.Packet, f, K.rev(Ed.Packet, K.rev(Ed.Packet, xs, b), Nil{})) ==
    K.app(Ed.Packet, K.app(Ed.Packet, f, K.rev(Ed.Packet, b, Nil{})), xs) : Patches()}:
  +last = K.rev(Ed.Packet, b, Nil{})
  +after = K.rev(Ed.Packet, K.rev(Ed.Packet, xs, b), Nil{})
  +then = K.rev(Ed.Packet, b, K.app(Ed.Packet, xs, Nil{}))
  %Equal.sym(Patches(), after, then, K.rev.rev(Ed.Packet, xs, b, Nil{})) :
    {K.app(Ed.Packet, f, _) == K.app(Ed.Packet, K.app(Ed.Packet, f, last), xs) : Patches()}
  %Equal.sym(Patches(), K.app(Ed.Packet, xs, Nil{}), xs, K.app.nil(Ed.Packet, xs)) :
    {K.app(Ed.Packet, f, K.rev(Ed.Packet, b, _)) == K.app(Ed.Packet, K.app(Ed.Packet, f, last), xs) : Patches()}
  %K.rev.app(Ed.Packet, b, Nil{}, xs) :
    {K.app(Ed.Packet, f, _) == K.app(Ed.Packet, K.app(Ed.Packet, f, last), xs) : Patches()}
  Equal.sym(Patches(), K.app(Ed.Packet, K.app(Ed.Packet, f, last), xs), K.app(Ed.Packet, f, K.app(Ed.Packet, last, xs)),
    K.app.assoc(Ed.Packet, f, last, xs))

def enqueue.is(ps: Pending(), +xs: Patches()) ->
  {Waiting(W.Patches.enqueue(ps, xs)) == K.app(Ed.Packet, Waiting(ps), xs) : Patches()}:
  match ps:
    case Qu.Queue{Nil{}, Nil{}}:
      K.app.nil(Ed.Packet, xs)
    case Qu.Queue{Nil{}, Con{+x, +b}}:
      enqueue.tail(Nil{}, Con{x, b}, xs)
    case Qu.Queue{Con{+x, +f}, +b}:
      enqueue.tail(Con{x, f}, b, xs)

# Pieces one after the other
# --------------------------

# the pieces of the patches xs, the last one first, then r
def All(xs: Patches(), r: Pa.Pieces()) -> Pa.Pieces():
  match xs:
    case Nil{}:
      r
    case Con{x, rest}:
      All(rest, List.append(&2, H.Piece, Pk.pieces(x), r))

# what a host with the pieces c has after the patches xs, the last one first
def Host(xs: Patches(), +c: Pa.Pieces()) -> Pa.Pieces():
  match xs:
    case Nil{}:
      c
    case Con{x, rest}:
      H.Host.pieces(Pk.pieces(x), Host(rest, c))

def host.all(xs: Patches(), +r: Pa.Pieces(), +c: Pa.Pieces()) -> {H.Host.pieces(All(xs, r), c) == H.Host.pieces(r, Host(xs, c)) : Pa.Pieces()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Pa.Pieces(), H.Host.pieces(All(rest, List.append(&2, H.Piece, Pk.pieces(x), r)), c), H.Host.pieces(List.append(&2, H.Piece, Pk.pieces(x), r), Host(rest, c)), H.Host.pieces(r, H.Host.pieces(Pk.pieces(x), Host(rest, c))),
        host.all(rest, List.append(&2, H.Piece, Pk.pieces(x), r), c), Pa.host.app(Pk.pieces(x), r, Host(rest, c)))

# what it has after the first part of a cut and then all others
def Cut.host(k: Sc.Cut<Ed.Packet>, +c: Pa.Pieces()) -> Pa.Pieces():
  match k:
    case Sc.Cut{xs, ps}:
      Pk.Host.patches(Waiting(ps), Host(xs, c))

def cut.host.go(rotations: Nat, front: Patches(), back: Patches(), room: Nat, +r: Patches(), +c: Pa.Pieces()) ->
  {Cut.host(Sc.Patches.drain(~Ed.Packet, ~Ed.Packet.room, rotations, front, back, room, r), c) ==
    Pk.Host.patches(Waiting(Qu.Queue{front, back}), Host(r, c)) : Pa.Pieces()}:
  match rotations front back room:
    case 1n++n Nil{} Con{+p, +ps} +left:
      +bs = K.rev(Ed.Packet, Con{p, ps}, Nil{})
      %K.app.nil(Ed.Packet, bs) :
        {Cut.host(Sc.Patches.drain(~Ed.Packet, ~Ed.Packet.room, n, bs, Nil{}, left, r), c) ==
          Pk.Host.patches(_, Host(r, c)) : Pa.Pieces()}
      cut.host.go(n, bs, Nil{}, left, r, c)
    case +n Con{+p, +rest} +tail 1n++m:
      cut.host.go(n, rest, tail, Nat.sub(1n+m, Ed.Packet.room(p)), Con{p, r}, c)
    case 1n+_ Nil{} Nil{} _:
      {==}
    case 0n Nil{} _ _:
      {==}
    case _ Con{_, _} _ 0n:
      {==}

# FACT: a cut loses and moves nothing
def cut.host(ps: Pending(), +room: Nat, +r: Patches(), +c: Pa.Pieces()) -> {Cut.host(W.Patches.cut(ps, room, r), c) == Pk.Host.patches(Waiting(ps), Host(r, c)) : Pa.Pieces()}:
  match ps:
    case Qu.Queue{+f, +b}:
      cut.host.go(1n, f, b, room, r, c)

# FACT: one list of patches after the other
def patches.app(as: Patches(), +bs: Patches(), +c: Pa.Pieces()) -> {Pk.Host.patches(List.append(&2, Ed.Packet, as, bs), c) == Pk.Host.patches(bs, Pk.Host.patches(as, c)) : Pa.Pieces()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      patches.app(rest, bs, H.Host.pieces(Pk.pieces(a), c))

def enqueue.host(+ps: Pending(), +xs: Patches(), +c: Pa.Pieces()) ->
  {Pk.Host.patches(Waiting(W.Patches.enqueue(ps, xs)), c) == Pk.Host.patches(xs, Pk.Host.patches(Waiting(ps), c)) : Pa.Pieces()}:
  %Equal.sym(Patches(), Waiting(W.Patches.enqueue(ps, xs)), K.app(Ed.Packet, Waiting(ps), xs), enqueue.is(ps, xs)) :
    {Pk.Host.patches(_, c) == Pk.Host.patches(xs, Pk.Host.patches(Waiting(ps), c)) : Pa.Pieces()}
  patches.app(Waiting(ps), xs, c)

# Sized patches
# -------------

def All.sized(ps: Patches()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2(Pk.Sized(p), All.sized(rest))

# FACT: and a list of them
def patches.put(xs: Patches(), +r: Pa.Pieces(), h: All.sized(xs)) -> {Pk.Patches.put(xs, Lk.Pieces.put(r, Nil{})) == Lk.Pieces.put(All(xs, r), Nil{}) : G.Bytes()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      (a, b) = h
      %Equal.sym(G.Bytes(), Ed.Packet.put(x, Lk.Pieces.put(r, Nil{})), Lk.Pieces.put(List.append(&2, H.Piece, Pk.pieces(x), r), Nil{}),
        Equal.trans(G.Bytes(), Ed.Packet.put(x, Lk.Pieces.put(r, Nil{})), Lk.Pieces.put(Pk.pieces(x), Lk.Pieces.put(r, Nil{})), Lk.Pieces.put(List.append(&2, H.Piece, Pk.pieces(x), r), Nil{}), Pk.patch.put(x, Lk.Pieces.put(r, Nil{}), a), Pa.put.app(Pk.pieces(x), r))) :
        {Pk.Patches.put(rest, _) == Lk.Pieces.put(All(rest, List.append(&2, H.Piece, Pk.pieces(x), r)), Nil{}) : G.Bytes()}
      patches.put(rest, List.append(&2, H.Piece, Pk.pieces(x), r), b)

# Short pieces
# ------------

def letters.all(xs: Patches(), +r: Pa.Pieces(), g: All.sized(xs), h: Pa.Letters(r)) -> Pa.Letters(All(xs, r)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      (a, b) = g
      letters.all(rest, List.append(&2, H.Piece, Pk.pieces(x), r), b, Pk.letters.put(x, r, a, h))

# FACT: what a client reads after the letter of a part: the pieces of its patches
def part.read(+xs: Patches(), +h: All.sized(xs), +f: Pa.Yes(N.fits(Nu.n32(), Pa.Len(Pk.Patches.put(xs, Nil{}))))) -> {H.Pieces.read(Pa.Len(Pk.Patches.put(xs, Nil{})), Pk.Patches.put(xs, Nil{})) == All(xs, Nil{}) : Pa.Pieces()}:
  +e = {patches.put(xs, Nil{}, h) : {Pk.Patches.put(xs, Nil{}) == Lk.Pieces.put(All(xs, Nil{}), Nil{}) : G.Bytes()}}
  %Equal.sym(G.Bytes(), Pk.Patches.put(xs, Nil{}), Lk.Pieces.put(All(xs, Nil{}), Nil{}), e) : {H.Pieces.read(Pa.Len(_), _) == All(xs, Nil{}) : Pa.Pieces()}
  Wr.pieces.read(All(xs, Nil{}), Pa.Len(Lk.Pieces.put(All(xs, Nil{}), Nil{})), Pa.short.all(All(xs, Nil{}), letters.all(xs, Nil{}, h, Unit{}), (%e : Pa.Yes(N.fits(Nu.n32(), Pa.Len(_))); f)), Pa.count.le(All(xs, Nil{})))

# FACT: the packets of nice patches
def sized.of(ps: Hp.Patches(), h: Hp.All.nice(ps)) -> All.sized(Ed.Packets.of(ps)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Ed.Patch{+k, +i, +ws}, +rest}:
      (a, b) = h
      (({==}, a), sized.of(rest, b))
