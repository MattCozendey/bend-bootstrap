# The SPIR-V host and the pieces of a client
# ==========================================
#
# The host of the incremental law (../host.bend) keeps the last patch for each place. A client of the server keeps all pieces,
# the newest first, and looks for the last one when it joins them. Both have the same program (join.is).

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Session/pieces.bend as H
import ../../edits.bend as E
import ../edit.bend as Ed
import ../host.bend as J
import ../words.bend as Wd
import ./edit.bend as Ep

def Bytes() -> Data: List<&2, Word(8n)>
def Patches() -> Data: List<&2, Ed.Patch>
def Pieces() -> Data: List<&2, H.Piece>

def Put(ws: List<&2, U32>) -> Bytes():
  Wd.Words.bytes(ws, Nil{})

def Piece.of(p: Ed.Patch) -> H.Piece:
  match p:
    case Ed.Patch{k, i, ws}:
      H.Piece{k, i, Put(ws)}

# the pieces of the patches xs, the newest first
def Pieces.of(xs: Patches()) -> Pieces():
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{Piece.of(x), Pieces.of(rest)}

# the host after them
def Host.of(xs: Patches()) -> J.Host:
  match xs:
    case Nil{}:
      J.Host{Nil{}, Nil{}, Bt.BitTree.none{}, 0n}
    case Con{x, rest}:
      J.Host.apply(x, Host.of(rest))

# the four kinds. Only a slot and a count have an index
def Letter(+k: U32, +i: U32) -> Data:
  Either<&2, &2, K.P2({k == 77 : U32}, {i == 0 : U32}), Either<&2, &2, K.P2({k == 72 : U32}, {i == 0 : U32}), Either<&2, &2, {k == 70 : U32}, {k == 78 : U32}>>>

def Nice(p: Ed.Patch) -> Data:
  match p:
    case Ed.Patch{+k, +i, _}:
      Letter(k, i)

def All.nice(xs: Patches()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2(Nice(x), All.nice(rest))

# What the host has at a place
# ----------------------------

def Mach(h: J.Host) -> Bytes():
  match h:
    case J.Host{ms, _, _, _}:
      Put(ms)

def Head(h: J.Host) -> Bytes():
  match h:
    case J.Host{_, hd, _, _}:
      Put(hd)

def Count(h: J.Host) -> Nat:
  match h:
    case J.Host{_, _, _, n}:
      n

def At(sl: Bt.BitTree<List<&2, U32>>, i: U32) -> List<&2, U32>:
  Maybe.default(&2, List<&2, U32>, Bt.BitTree.get32(List<&2, U32>, sl, i), Nil{})

def Slot(h: J.Host, i: U32) -> Bytes():
  match h:
    case J.Host{_, _, sl, _}:
      Put(At(sl, i))

# One patch more
# --------------

def mach.con(+k: U32, +i: U32, +ws: List<&2, U32>, n: Letter(k, i), h: J.Host, +ps: Pieces(), e: {H.Host.at(ps, 77, 0) == Mach(h) : Bytes()}) ->
  {H.Host.at(Con{H.Piece{k, i, Put(ws)}, ps}, 77, 0) == Mach(J.Host.apply(Ed.Patch{k, i, ws}, h)) : Bytes()}:
  match n h:
    case Inl{Tuple{ek, ei}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 77, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 77, 0) == Mach(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Bytes()}
      %Equal.sym(U32, i, 0, ei) : {H.Host.at(Con{H.Piece{77, _, Put(ws)}, ps}, 77, 0) == Mach(J.Host.apply(Ed.Patch{77, _, ws}, J.Host{ms, hd, sl, c})) : Bytes()}
      {==}
    case Inr{Inl{Tuple{ek, _}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 72, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 77, 0) == Mach(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Bytes()}
      e
    case Inr{Inr{Inl{ek}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 70, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 77, 0) == Mach(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Bytes()}
      e
    case Inr{Inr{Inr{ek}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 78, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 77, 0) == Mach(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Bytes()}
      e

def head.con(+k: U32, +i: U32, +ws: List<&2, U32>, n: Letter(k, i), h: J.Host, +ps: Pieces(), e: {H.Host.at(ps, 72, 0) == Head(h) : Bytes()}) ->
  {H.Host.at(Con{H.Piece{k, i, Put(ws)}, ps}, 72, 0) == Head(J.Host.apply(Ed.Patch{k, i, ws}, h)) : Bytes()}:
  match n h:
    case Inl{Tuple{ek, _}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 77, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 72, 0) == Head(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Bytes()}
      e
    case Inr{Inl{Tuple{ek, ei}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 72, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 72, 0) == Head(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Bytes()}
      %Equal.sym(U32, i, 0, ei) : {H.Host.at(Con{H.Piece{72, _, Put(ws)}, ps}, 72, 0) == Head(J.Host.apply(Ed.Patch{72, _, ws}, J.Host{ms, hd, sl, c})) : Bytes()}
      {==}
    case Inr{Inr{Inl{ek}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 70, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 72, 0) == Head(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Bytes()}
      e
    case Inr{Inr{Inr{ek}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 78, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 72, 0) == Head(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Bytes()}
      e

def count.con(+k: U32, +i: U32, +ws: List<&2, U32>, n: Letter(k, i), h: J.Host, +ps: Pieces(), e: {U32.to_nat(H.Host.count(ps, 78)) == Count(h) : Nat}) ->
  {U32.to_nat(H.Host.count(Con{H.Piece{k, i, Put(ws)}, ps}, 78)) == Count(J.Host.apply(Ed.Patch{k, i, ws}, h)) : Nat}:
  match n h:
    case Inl{Tuple{ek, _}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 77, ek) : {U32.to_nat(H.Host.count(Con{H.Piece{_, i, Put(ws)}, ps}, 78)) == Count(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Nat}
      e
    case Inr{Inl{Tuple{ek, _}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 72, ek) : {U32.to_nat(H.Host.count(Con{H.Piece{_, i, Put(ws)}, ps}, 78)) == Count(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Nat}
      e
    case Inr{Inr{Inl{ek}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 70, ek) : {U32.to_nat(H.Host.count(Con{H.Piece{_, i, Put(ws)}, ps}, 78)) == Count(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Nat}
      e
    case Inr{Inr{Inr{ek}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 78, ek) : {U32.to_nat(H.Host.count(Con{H.Piece{_, i, Put(ws)}, ps}, 78)) == Count(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c})) : Nat}
      {==}

# a new slot i: b says whether it is the slot j that is looked for
def slot.if(b: Bool, +i: U32, +j: U32, +ws: List<&2, U32>, +sl: Bt.BitTree<List<&2, U32>>, +ps: Pieces(), eb: {U32.is_eq(j, i) == b : Bool}, e: {H.Host.at(ps, 70, j) == Put(At(sl, j)) : Bytes()}) ->
  {H.Host.at.if(b, H.Piece{70, i, Put(ws)}, u => H.Host.at(ps, 70, j)) == Put(At(Bt.BitTree.set32(List<&2, U32>, sl, i, ws), j)) : Bytes()}:
  match b:
    case True{}:
      %U321.u32.eq(j, i, eb) : {Put(ws) == Put(At(Bt.BitTree.set32(List<&2, U32>, sl, _, ws), j)) : Bytes()}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Bt.BitTree.get32(List<&2, U32>, Bt.BitTree.set32(List<&2, U32>, sl, j, ws), j), Some{ws}, Btp.get32.set(List<&2, U32>, j, ws, sl)) :
        {Put(ws) == Put(Maybe.default(&2, List<&2, U32>, _, Nil{})) : Bytes()}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, List<&2, U32>>, Bt.BitTree.get32(List<&2, U32>, Bt.BitTree.set32(List<&2, U32>, sl, i, ws), j), Bt.BitTree.get32(List<&2, U32>, sl, j), Btp.get32.other(List<&2, U32>, j, i, ws, sl, eb)) :
        {H.Host.at(ps, 70, j) == Put(Maybe.default(&2, List<&2, U32>, _, Nil{})) : Bytes()}
      e

def slot.con(+k: U32, +i: U32, +ws: List<&2, U32>, n: Letter(k, i), h: J.Host, +ps: Pieces(), +j: U32, e: {H.Host.at(ps, 70, j) == Slot(h, j) : Bytes()}) ->
  {H.Host.at(Con{H.Piece{k, i, Put(ws)}, ps}, 70, j) == Slot(J.Host.apply(Ed.Patch{k, i, ws}, h), j) : Bytes()}:
  match n h:
    case Inl{Tuple{ek, _}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 77, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 70, j) == Slot(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c}), j) : Bytes()}
      e
    case Inr{Inl{Tuple{ek, _}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 72, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 70, j) == Slot(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c}), j) : Bytes()}
      e
    case Inr{Inr{Inl{ek}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 70, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 70, j) == Slot(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c}), j) : Bytes()}
      slot.if(U32.is_eq(j, i), i, j, ws, sl, ps, {==}, e)
    case Inr{Inr{Inr{ek}}} J.Host{+ms, +hd, +sl, +c}:
      %Equal.sym(U32, k, 78, ek) : {H.Host.at(Con{H.Piece{_, i, Put(ws)}, ps}, 70, j) == Slot(J.Host.apply(Ed.Patch{_, i, ws}, J.Host{ms, hd, sl, c}), j) : Bytes()}
      e

# All patches
# -----------

def mach.is(xs: Patches(), h: All.nice(xs)) -> {H.Host.at(Pieces.of(xs), 77, 0) == Mach(Host.of(xs)) : Bytes()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ed.Patch{+k, +i, +ws}, +rest}:
      (a, b) = h
      mach.con(k, i, ws, a, Host.of(rest), Pieces.of(rest), mach.is(rest, b))

def head.is(xs: Patches(), h: All.nice(xs)) -> {H.Host.at(Pieces.of(xs), 72, 0) == Head(Host.of(xs)) : Bytes()}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ed.Patch{+k, +i, +ws}, +rest}:
      (a, b) = h
      head.con(k, i, ws, a, Host.of(rest), Pieces.of(rest), head.is(rest, b))

def count.is(xs: Patches(), h: All.nice(xs)) -> {U32.to_nat(H.Host.count(Pieces.of(xs), 78)) == Count(Host.of(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Ed.Patch{+k, +i, +ws}, +rest}:
      (a, b) = h
      count.con(k, i, ws, a, Host.of(rest), Pieces.of(rest), count.is(rest, b))

def none.at(+j: U32) -> {Nil{} == Put(At(Bt.BitTree.none{}, j)) : Bytes()}:
  %Equal.sym(Maybe<&2, List<&2, U32>>, Bt.BitTree.get32(List<&2, U32>, Bt.BitTree.none{}, j), None{}, Btp.get32.none(List<&2, U32>, j)) : {Nil{} == Put(Maybe.default(&2, List<&2, U32>, _, Nil{})) : Bytes()}
  {==}

def slot.is(xs: Patches(), h: All.nice(xs), +j: U32) -> {H.Host.at(Pieces.of(xs), 70, j) == Slot(Host.of(xs), j) : Bytes()}:
  match xs:
    case Nil{}:
      none.at(j)
    case Con{Ed.Patch{+k, +i, +ws}, +rest}:
      (a, b) = h
      slot.con(k, i, ws, a, Host.of(rest), Pieces.of(rest), j, slot.is(rest, b, j))

# The joined bytes
# ----------------

def u32.app(x: U32, +a: Bytes(), +r: Bytes()) -> {Wd.U32.bytes(x, List.append(&2, Word(8n), a, r)) == List.append(&2, Word(8n), Wd.U32.bytes(x, a), r) : Bytes()}:
  match x:
    case U32{_}:
      {==}

# FACT: the bytes of the words ws and then r
def put.app(ws: List<&2, U32>, +r: Bytes()) -> {Wd.Words.bytes(ws, r) == List.append(&2, Word(8n), Put(ws), r) : Bytes()}:
  match ws:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Bytes(), Wd.U32.bytes(x, Wd.Words.bytes(rest, r)), Wd.U32.bytes(x, List.append(&2, Word(8n), Put(rest), r)), List.append(&2, Word(8n), Wd.U32.bytes(x, Put(rest)), r),
        Equal.cong(Bytes(), Bytes(), y => Wd.U32.bytes(x, y), Wd.Words.bytes(rest, r), List.append(&2, Word(8n), Put(rest), r), put.app(rest, r)), u32.app(x, Put(rest), r))

def put.two(+as: List<&2, U32>, +bs: List<&2, U32>, +r: Bytes()) -> {Wd.Words.bytes(List.append(&2, U32, as, bs), r) == List.append(&2, Word(8n), Put(as), Wd.Words.bytes(bs, r)) : Bytes()}:
  Equal.trans(Bytes(), Wd.Words.bytes(List.append(&2, U32, as, bs), r), Wd.Words.bytes(as, Wd.Words.bytes(bs, r)), List.append(&2, Word(8n), Put(as), Wd.Words.bytes(bs, r)),
    Ep.words.bytes.app(as, bs, r), put.app(as, Wd.Words.bytes(bs, r)))

def Slots(h: J.Host) -> Bt.BitTree<List<&2, U32>>:
  match h:
    case J.Host{_, _, sl, _}:
      sl

def slot.slots(h: J.Host, +j: U32) -> {Slot(h, j) == Put(At(Slots(h), j)) : Bytes()}:
  match h:
    case J.Host{_, _, _, _}:
      {==}

def rows.is(n: Nat, +i: Nat, +xs: Patches(), +h: All.nice(xs)) -> {H.Host.row(n, Pieces.of(xs), 70, U32.from_nat(i), Nil{}) == Put(J.Host.slots.words(n, i, Slots(Host.of(xs)))) : Bytes()}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      +sl = Slots(Host.of(xs))
      +j = U32.from_nat(i)
      %Equal.sym(Bytes(), H.Host.at(Pieces.of(xs), 70, j), Put(At(sl, j)), Equal.trans(Bytes(), H.Host.at(Pieces.of(xs), 70, j), Slot(Host.of(xs), j), Put(At(sl, j)), slot.is(xs, h, j), slot.slots(Host.of(xs), j))) :
        {List.append(&2, Word(8n), _, H.Host.row(m, Pieces.of(xs), 70, U32.inc(j), Nil{})) == Put(J.Host.slots.words(1n+m, i, sl)) : Bytes()}
      %Equal.sym(Bytes(), H.Host.row(m, Pieces.of(xs), 70, U32.from_nat(1n+i), Nil{}), Put(J.Host.slots.words(m, 1n+i, sl)), rows.is(m, 1n+i, xs, h)) :
        {List.append(&2, Word(8n), Put(At(sl, j)), _) == Put(J.Host.slots.words(1n+m, i, sl)) : Bytes()}
      Equal.sym(Bytes(), Put(J.Host.slots.words(1n+m, i, sl)), List.append(&2, Word(8n), Put(At(sl, j)), Put(J.Host.slots.words(m, 1n+i, sl))), put.two(At(sl, j), J.Host.slots.words(m, 1n+i, sl), Nil{}))

def host.is(h: J.Host) -> {List.append(&2, Word(8n), Mach(h), List.append(&2, Word(8n), Head(h), Put(J.Host.slots.words(Count(h), 0n, Slots(h))))) == J.Host.bytes(h) : Bytes()}:
  match h:
    case J.Host{+ms, +hd, +sl, +c}:
      +ws = J.Host.slots.words(c, 0n, sl)
      %put.two(hd, ws, Nil{}) : {List.append(&2, Word(8n), Put(ms), _) == Wd.Words.bytes(List.append(&2, U32, ms, List.append(&2, U32, hd, ws)), Nil{}) : Bytes()}
      Equal.sym(Bytes(), Wd.Words.bytes(List.append(&2, U32, ms, List.append(&2, U32, hd, ws)), Nil{}), List.append(&2, Word(8n), Put(ms), Put(List.append(&2, U32, hd, ws))), put.two(ms, List.append(&2, U32, hd, ws), Nil{}))

def join.row(+ps: Pieces()) -> {E.Client.join(ps) == List.append(&2, Word(8n), H.Host.at(ps, 77, 0), List.append(&2, Word(8n), H.Host.at(ps, 72, 0), H.Host.row(U32.to_nat(H.Host.count(ps, 78)), ps, 70, 0, Nil{}))) : Bytes()}:
  {==}

# FACT: a client with these pieces has the program of the host
def join.is(+xs: Patches(), +h: All.nice(xs)) -> {E.Client.join(Pieces.of(xs)) == J.Host.bytes(Host.of(xs)) : Bytes()}:
  +ps = Pieces.of(xs)
  +c = Count(Host.of(xs))
  +sl = Slots(Host.of(xs))
  %Equal.sym(Bytes(), E.Client.join(ps), List.append(&2, Word(8n), H.Host.at(ps, 77, 0), List.append(&2, Word(8n), H.Host.at(ps, 72, 0), H.Host.row(U32.to_nat(H.Host.count(ps, 78)), ps, 70, 0, Nil{}))), join.row(ps)) : {_ == J.Host.bytes(Host.of(xs)) : Bytes()}
  %Equal.sym(Bytes(), H.Host.at(ps, 77, 0), Mach(Host.of(xs)), mach.is(xs, h)) : {List.append(&2, Word(8n), _, List.append(&2, Word(8n), H.Host.at(ps, 72, 0), H.Host.row(U32.to_nat(H.Host.count(ps, 78)), ps, 70, 0, Nil{}))) == J.Host.bytes(Host.of(xs)) : Bytes()}
  %Equal.sym(Bytes(), H.Host.at(ps, 72, 0), Head(Host.of(xs)), head.is(xs, h)) : {List.append(&2, Word(8n), Mach(Host.of(xs)), List.append(&2, Word(8n), _, H.Host.row(U32.to_nat(H.Host.count(ps, 78)), ps, 70, 0, Nil{}))) == J.Host.bytes(Host.of(xs)) : Bytes()}
  %Equal.sym(Nat, U32.to_nat(H.Host.count(ps, 78)), c, count.is(xs, h)) : {List.append(&2, Word(8n), Mach(Host.of(xs)), List.append(&2, Word(8n), Head(Host.of(xs)), H.Host.row(_, ps, 70, 0, Nil{}))) == J.Host.bytes(Host.of(xs)) : Bytes()}
  %Equal.sym(Bytes(), H.Host.row(c, ps, 70, U32.from_nat(0n), Nil{}), Put(J.Host.slots.words(c, 0n, sl)), rows.is(c, 0n, xs, h)) : {List.append(&2, Word(8n), Mach(Host.of(xs)), List.append(&2, Word(8n), Head(Host.of(xs)), _)) == J.Host.bytes(Host.of(xs)) : Bytes()}
  host.is(Host.of(xs))
