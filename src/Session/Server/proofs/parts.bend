# The compile server: the parts of a module
# =========================================
#
# The server cuts the patches that wait into parts. A client that reads the parts one after the
# other has the pieces that the host of the incremental law has (cut.good).

import Base
import ../../../Shared/queue.bend as Qu
import ../../pieces.bend as H
import ../../../Shared/shared.bend as Sd
import ../../../Targets/Wasm/shared/bytes.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Link/proofs/num_bytes.bend as B
import ../../../Targets/Wasm/Build/proofs/walk_codes.bend as Cd
import ../../../Incremental/Engine/spec.bend as Is
import ../../../Incremental/Engine/impl.bend as En
import ../impl.bend as Sv
import ../core.bend as Sc
import ../spec.bend as Sp
import ./wire.bend as W
import ../../../Shared/proofs/nums.bend as Nu

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Pieces() -> Data:
  List<&2, Lk.Piece>

def Patches() -> Data:
  List<&2, Lk.Patch>

def Pending() -> Data:
  Qu.Queue<Lk.Patch>

def Waiting(ps: Pending()) -> Patches():
  match ps:
    case Qu.Queue{front, back}:
      K.app(Lk.Patch, front, K.rev(Lk.Patch, back, Nil{}))

def enqueue.tail(+f: Patches(), +b: Patches(), +xs: Patches()) ->
  {K.app(Lk.Patch, f, K.rev(Lk.Patch, K.rev(Lk.Patch, xs, b), Nil{})) ==
    K.app(Lk.Patch, K.app(Lk.Patch, f, K.rev(Lk.Patch, b, Nil{})), xs) : Patches()}:
  +last = K.rev(Lk.Patch, b, Nil{})
  +after = K.rev(Lk.Patch, K.rev(Lk.Patch, xs, b), Nil{})
  +then = K.rev(Lk.Patch, b, K.app(Lk.Patch, xs, Nil{}))
  %Equal.sym(Patches(), after, then, K.rev.rev(Lk.Patch, xs, b, Nil{})) :
    {K.app(Lk.Patch, f, _) == K.app(Lk.Patch, K.app(Lk.Patch, f, last), xs) : Patches()}
  %Equal.sym(Patches(), K.app(Lk.Patch, xs, Nil{}), xs, K.app.nil(Lk.Patch, xs)) :
    {K.app(Lk.Patch, f, K.rev(Lk.Patch, b, _)) == K.app(Lk.Patch, K.app(Lk.Patch, f, last), xs) : Patches()}
  %K.rev.app(Lk.Patch, b, Nil{}, xs) :
    {K.app(Lk.Patch, f, _) == K.app(Lk.Patch, K.app(Lk.Patch, f, last), xs) : Patches()}
  Equal.sym(Patches(), K.app(Lk.Patch, K.app(Lk.Patch, f, last), xs), K.app(Lk.Patch, f, K.app(Lk.Patch, last, xs)),
    K.app.assoc(Lk.Patch, f, last, xs))

def enqueue.is(ps: Pending(), +xs: Patches()) ->
  {Waiting(Sv.Patches.enqueue(ps, xs)) == K.app(Lk.Patch, Waiting(ps), xs) : Patches()}:
  match ps:
    case Qu.Queue{Nil{}, Nil{}}:
      K.app.nil(Lk.Patch, xs)
    case Qu.Queue{Nil{}, Con{+x, +b}}:
      enqueue.tail(Nil{}, Con{x, b}, xs)
    case Qu.Queue{Con{+x, +f}, +b}:
      enqueue.tail(Con{x, f}, b, xs)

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
      Equal.cong(Sp.Bytes(), Sp.Bytes(), x => Lk.Piece.put(p, x), Lk.Pieces.put(rest, Lk.Pieces.put(qs, Nil{})), Lk.Pieces.put(List.append(&2, Lk.Piece, rest, qs), Nil{}), put.app(rest, qs))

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
      Equal.trans(Pieces(), Is.Host.pieces(All(rest, List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r)), c), Is.Host.pieces(List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r), Host(rest, c)), Is.Host.pieces(r, Is.Host.pieces(Lk.Patch.pieces(x), Host(rest, c))),
        host.all(rest, List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r), c), host.app(Lk.Patch.pieces(x), r, Host(rest, c)))

# what it has after the first part of a cut and then all others
def Cut.host(k: Sc.Cut<Lk.Patch>, +c: Pieces()) -> Pieces():
  match k:
    case Sc.Cut{xs, ps}:
      Is.Host.patches(Waiting(ps), Host(xs, c))

def cut.host.go(rotations: Nat, front: Patches(), back: Patches(), room: Nat, +r: Patches(), +c: Pieces()) ->
  {Cut.host(Sc.Patches.drain(~Lk.Patch, ~Lk.Patch.room, rotations, front, back, room, r), c) ==
    Is.Host.patches(Waiting(Qu.Queue{front, back}), Host(r, c)) : Pieces()}:
  match rotations front back room:
    case 1n++n Nil{} Con{+p, +ps} +left:
      +bs = K.rev(Lk.Patch, Con{p, ps}, Nil{})
      %K.app.nil(Lk.Patch, bs) :
        {Cut.host(Sc.Patches.drain(~Lk.Patch, ~Lk.Patch.room, n, bs, Nil{}, left, r), c) ==
          Is.Host.patches(_, Host(r, c)) : Pieces()}
      cut.host.go(n, bs, Nil{}, left, r, c)
    case +n Con{+p, +rest} +tail 1n++m:
      cut.host.go(n, rest, tail, Nat.sub(1n+m, Lk.Patch.room(p)), Con{p, r}, c)
    case 1n+_ Nil{} Nil{} _:
      {==}
    case 0n Nil{} _ _:
      {==}
    case _ Con{_, _} _ 0n:
      {==}

# FACT: a cut loses and moves nothing
def cut.host(ps: Pending(), +room: Nat, +r: Patches(), +c: Pieces()) -> {Cut.host(Sv.Patches.cut(ps, room, r), c) == Is.Host.patches(Waiting(ps), Host(r, c)) : Pieces()}:
  match ps:
    case Qu.Queue{+f, +b}:
      cut.host.go(1n, f, b, room, r, c)

# FACT: one list of patches after the other
def patches.app(as: Patches(), +bs: Patches(), +c: Pieces()) -> {Is.Host.patches(List.append(&2, Lk.Patch, as, bs), c) == Is.Host.patches(bs, Is.Host.patches(as, c)) : Pieces()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      patches.app(rest, bs, Is.Host.pieces(Lk.Patch.pieces(a), c))

def enqueue.host(+ps: Pending(), +xs: Patches(), +c: Pieces()) ->
  {Is.Host.patches(Waiting(Sv.Patches.enqueue(ps, xs)), c) == Is.Host.patches(xs, Is.Host.patches(Waiting(ps), c)) : Pieces()}:
  %Equal.sym(Patches(), Waiting(Sv.Patches.enqueue(ps, xs)), K.app(Lk.Patch, Waiting(ps), xs), enqueue.is(ps, xs)) :
    {Is.Host.patches(_, c) == Is.Host.patches(xs, Is.Host.patches(Waiting(ps), c)) : Pieces()}
  patches.app(Waiting(ps), xs, c)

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
      +g = {h : Cd.Sized(b)}
      +z = {Equal.trans(Nat, Lk.Body.room(b), Ob.Body.room(b), List.length(&2, Word(8n), c), B.body.room(b), Equal.sym(Nat, List.length(&2, Word(8n), c), Ob.Body.room(b),
        Equal.trans(Nat, List.length(&2, Word(8n), c), Nat.add(Ob.Body.room(b), 0n), Ob.Body.room(b), Cd.body.room(b, t, Nil{}, g), K.add.zero(Ob.Body.room(b))))) : {Lk.Body.room(b) == List.length(&2, Word(8n), c) : Nat}}
      %z : {Lk.Patch.put(Lk.Patch.fn{i, b, t}, r) == By.Put(70, Lk.Put.number(i, Lk.Put.number(U32.from_nat(_), List.append(&2, Word(8n), c, r)))) : Sp.Bytes()}
      %Cd.body.app(b, t, r, g) : {Lk.Patch.put(Lk.Patch.fn{i, b, t}, r) == By.Put(70, Lk.Put.number(i, Lk.Put.number(U32.from_nat(Lk.Body.room(b)), _))) : Sp.Bytes()}
      {==}
    case Lk.Patch.count{_, _}:
      {==}
    case Lk.Patch.start{_, _, _}:
      {==}
    case Lk.Patch.table{+n, +a, +es}:
      K.heads.eq(Word(8n), Lk.Patch.put(Lk.Patch.table{n, a, es}, r), Lk.Pieces.put(Lk.Patch.pieces(Lk.Patch.table{n, a, es}), r), {==})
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
      %Equal.sym(Sp.Bytes(), Lk.Patch.put(x, Lk.Pieces.put(r, Nil{})), Lk.Pieces.put(List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r), Nil{}),
        Equal.trans(Sp.Bytes(), Lk.Patch.put(x, Lk.Pieces.put(r, Nil{})), Lk.Pieces.put(Lk.Patch.pieces(x), Lk.Pieces.put(r, Nil{})), Lk.Pieces.put(List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r), Nil{}), patch.put(x, Lk.Pieces.put(r, Nil{}), a), put.app(Lk.Patch.pieces(x), r))) :
        {Sv.Patches.put(rest, _) == Lk.Pieces.put(All(rest, List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r)), Nil{}) : Sp.Bytes()}
      patches.put(rest, List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r), b)

# Short pieces
# ------------

# each kind is a letter
def Letters(ps: Pieces()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{H.Piece{+k, _, _}, rest}:
      K.P2({Sd.Byte.to_u32(Sd.Byte.from_u32(k)) == k : U32}, Letters(rest))

def letters.put(p: Lk.Patch, +r: Pieces(), h: Letters(r)) -> Letters(List.append(&2, Lk.Piece, Lk.Patch.pieces(p), r)):
  match p:
    case Lk.Patch.fn{_, _, _}:
      ({==}, h)
    case Lk.Patch.count{_, _}:
      ({==}, ({==}, h))
    case Lk.Patch.start{_, _, _}:
      ({==}, h)
    case Lk.Patch.table{_, _, _}:
      ({==}, h)
    case Lk.Patch.code{_, _}:
      ({==}, h)
    case Lk.Patch.names{_, _}:
      ({==}, h)
    case Lk.Patch.part{Lk.Part{_, _, _}, _}:
      ({==}, ({==}, ({==}, h)))

def letters.all(xs: Patches(), +r: Pieces(), h: Letters(r)) -> Letters(All(xs, r)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      letters.all(rest, List.append(&2, Lk.Piece, Lk.Patch.pieces(x), r), letters.put(x, r, h))

def Len(xs: Sp.Bytes()) -> Nat:
  List.length(&2, Word(8n), xs)

def le.more(k: Nat, +a: Nat, +b: Nat, h: Yes(Nat.is_le(a, b))) -> Yes(Nat.is_le(a, Nat.add(k, b))):
  match k:
    case 0n:
      h
    case 1n++m:
      K.le.succ(a, Nat.add(m, b), le.more(m, a, b, h))

def Piece.bytes(p: Lk.Piece) -> Sp.Bytes():
  match p:
    case H.Piece{_, _, bs}:
      bs

def piece.len.is(+k: U32, +i: U32, +bs: Sp.Bytes(), +r: Sp.Bytes()) -> {Len(Lk.Piece.put(H.Piece{k, i, bs}, r)) == Nat.add(9n, Nat.add(Len(bs), Len(r))) : Nat}:
  Equal.cong(Nat, Nat, n => Nat.add(9n, n), Len(List.append(&2, Word(8n), bs, r)), Nat.add(Len(bs), Len(r)), K.len.app(Word(8n), bs, r))

# how many bytes a piece takes before the bytes r
def piece.len(p: Lk.Piece, +r: Sp.Bytes()) -> K.P2(Yes(Nat.is_le(Len(Piece.bytes(p)), Len(Lk.Piece.put(p, r)))), Yes(Nat.is_le(1n+Len(r), Len(Lk.Piece.put(p, r))))):
  match p:
    case H.Piece{+k, +i, +bs}:
      +e = {Equal.sym(Nat, Len(Lk.Piece.put(H.Piece{k, i, bs}, r)), Nat.add(9n, Nat.add(Len(bs), Len(r))), piece.len.is(k, i, bs, r)) : {Nat.add(9n, Nat.add(Len(bs), Len(r))) == Len(Lk.Piece.put(H.Piece{k, i, bs}, r)) : Nat}}
      ((%e : Yes(Nat.is_le(Len(bs), _)); le.more(9n, Len(bs), Nat.add(Len(bs), Len(r)), K.le.add(Len(bs), Len(r)))),
       (%e : Yes(Nat.is_le(1n+Len(r), _)); le.more(8n, Len(r), Nat.add(Len(bs), Len(r)), le.more(Len(bs), Len(r), Len(r), K.le.refl(Len(r))))))

# FACT: when the bytes of some pieces are few, each piece is short
def short.all(ps: Pieces(), h: Letters(ps), +f: Yes(N.fits(Nu.n32(), Len(Lk.Pieces.put(ps, Nil{}))))) -> W.All.short(ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{H.Piece{+k, +i, +bs}, +rest}:
      (a, b) = h
      +r = Lk.Pieces.put(rest, Nil{})
      +l = {piece.len(H.Piece{k, i, bs}, r) : K.P2(Yes(Nat.is_le(Len(bs), Len(Lk.Piece.put(H.Piece{k, i, bs}, r)))), Yes(Nat.is_le(1n+Len(r), Len(Lk.Piece.put(H.Piece{k, i, bs}, r)))))}
      +z = Len(Lk.Piece.put(H.Piece{k, i, bs}, r))
      ((a, N.fits.le(Nu.n32(), Len(bs), z, K.p2.fst(Yes(Nat.is_le(Len(bs), z)), Yes(Nat.is_le(1n+Len(r), z)), l), f)),
        short.all(rest, b, N.fits.le(Nu.n32(), Len(r), z, K.le.trans(Len(r), 1n+Len(r), z, K.le.succ(Len(r), Len(r), K.le.refl(Len(r))), K.p2.snd(Yes(Nat.is_le(Len(bs), z)), Yes(Nat.is_le(1n+Len(r), z)), l)), f)))

# there are no more pieces than bytes
def count.le(ps: Pieces()) -> Yes(Nat.is_le(List.length(&2, Lk.Piece, ps), Len(Lk.Pieces.put(ps, Nil{})))):
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +r = Lk.Pieces.put(rest, Nil{})
      K.le.trans(1n+List.length(&2, Lk.Piece, rest), 1n+Len(r), Len(Lk.Piece.put(p, r)), count.le(rest), K.p2.snd(Yes(Nat.is_le(Len(Piece.bytes(p)), Len(Lk.Piece.put(p, r)))), Yes(Nat.is_le(1n+Len(r), Len(Lk.Piece.put(p, r)))), piece.len(p, r)))

# FACT: what a client reads after the letter of a part: the pieces of its patches
def part.read(+xs: Patches(), +h: All.sized(xs), +f: Yes(N.fits(Nu.n32(), Len(Sv.Patches.put(xs, Nil{}))))) -> {Sp.Pieces.read(Len(Sv.Patches.put(xs, Nil{})), Sv.Patches.put(xs, Nil{})) == All(xs, Nil{}) : Pieces()}:
  +e = {patches.put(xs, Nil{}, h) : {Sv.Patches.put(xs, Nil{}) == Lk.Pieces.put(All(xs, Nil{}), Nil{}) : Sp.Bytes()}}
  %Equal.sym(Sp.Bytes(), Sv.Patches.put(xs, Nil{}), Lk.Pieces.put(All(xs, Nil{}), Nil{}), e) : {Sp.Pieces.read(Len(_), _) == All(xs, Nil{}) : Pieces()}
  W.pieces.read(All(xs, Nil{}), Len(Lk.Pieces.put(All(xs, Nil{}), Nil{})), short.all(All(xs, Nil{}), letters.all(xs, Nil{}, Unit{}), (%e : Yes(N.fits(Nu.n32(), Len(_))); f)), count.le(All(xs, Nil{})))
