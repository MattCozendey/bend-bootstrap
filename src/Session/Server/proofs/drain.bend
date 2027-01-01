# Every compile packet is eventually sent, even after repeated enqueues.

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Shared/proofs/kit.bend as K
import ../core.bend as Sc
import ../contract.bend as G

def Yes(b: Bool) -> Data: {b == True{} : Bool}

def Waiting(-P: Data, ps: Qu.Queue<P>) -> List<&2, P>:
  match ps:
    case Qu.Queue{front, back}:
      K.app(P, front, K.rev(P, back, Nil{}))

def Count(-P: Data, ps: Qu.Queue<P>) -> Nat: List.length(&2, P, Waiting(P, ps))

def Cut.rest(-P: Data, k: Sc.Cut<P>) -> Qu.Queue<P>:
  match k:
    case Sc.Cut{_, ps}: ps

def Ready(-P: Data, rotations: Nat, back: List<&2, P>) -> Data:
  match rotations back:
    case 0n Con{_, _}:
      Yes(False{})
    case _ _:
      Unit

def cut.le.go(~P: Data, ~size: P -> Nat, rotations: Nat, front: List<&2, P>, back: List<&2, P>, room: Nat, +r: List<&2, P>) ->
  Yes(Nat.is_le(Count(P, Cut.rest(P, Sc.Patches.drain(~P, ~size, rotations, front, back, room, r))), Count(P, Qu.Queue{front, back}))):
  match rotations front back room:
    case 1n++n Nil{} Con{+p, +ps} +left:
      +bs = K.rev(P, Con{p, ps}, Nil{})
      %K.app.nil(P, bs) :
        Yes(Nat.is_le(Count(P, Cut.rest(P, Sc.Patches.drain(~P, ~size, n, bs, Nil{}, left, r))), K.len(P, _)))
      cut.le.go(~P, ~size, n, bs, Nil{}, left, r)
    case +n Con{+p, +rest} +tail 1n++m:
      +left = Nat.sub(1n+m, size(p))
      K.le.succ(Count(P, Cut.rest(P, Sc.Patches.drain(~P, ~size, n, rest, tail, left, Con{p, r}))),
        Count(P, Qu.Queue{rest, tail}), cut.le.go(~P, ~size, n, rest, tail, left, Con{p, r}))
    case 1n+_ Nil{} Nil{} _:
      {==}
    case 0n Nil{} +ys _:
      K.le.refl(Count(P, Qu.Queue{Nil{}, ys}))
    case _ Con{+p, +xs} +ys 0n:
      K.le.refl(Count(P, Qu.Queue{Con{p, xs}, ys}))

def cut.le(~P: Data, ~size: P -> Nat, ps: Qu.Queue<P>, +room: Nat, +r: List<&2, P>) -> Yes(Nat.is_le(Count(P, Cut.rest(P, Sc.Patches.cut(~P, ~size, ps, room, r))), Count(P, ps))):
  match ps:
    case Qu.Queue{+f, +b}:
      cut.le.go(~P, ~size, 1n, f, b, room, r)

def ready.none(-P: Data, n: Nat) -> Ready(P, n, Nil{}):
  match n:
    case 0n: Unit{}
    case 1n+_: Unit{}

def cut.less.go(~P: Data, ~size: P -> Nat, rotations: Nat, front: List<&2, P>, back: List<&2, P>, room: Nat, +k: Nat, pos: Yes(Nat.is_lt(0n, room)),
  h: Yes(Nat.is_le(Count(P, Qu.Queue{front, back}), 1n+k)), ok: Ready(P, rotations, back)) ->
  Yes(Nat.is_le(Count(P, Cut.rest(P, Sc.Patches.drain(~P, ~size, rotations, front, back, room, Nil{}))), k)):
  match rotations front back room:
    case 1n++n Nil{} Con{+p, +ps} +left:
      +bs = K.rev(P, Con{p, ps}, Nil{})
      cut.less.go(~P, ~size, n, bs, Nil{}, left, k, pos,
        (%Equal.sym(List<&2, P>, K.app(P, bs, Nil{}), bs, K.app.nil(P, bs)) : Yes(Nat.is_le(K.len(P, _), 1n+k)); h), ready.none(P, n))
    case +n Con{+p, +rest} +tail 1n++m:
      +left = Nat.sub(1n+m, size(p))
      K.le.trans(Count(P, Cut.rest(P, Sc.Patches.drain(~P, ~size, n, rest, tail, left, Con{p, Nil{}}))),
        Count(P, Qu.Queue{rest, tail}), k, cut.le.go(~P, ~size, n, rest, tail, left, Con{p, Nil{}}), h)
    case 1n+_ Nil{} Nil{} _:
      K.le.of_zero(k)
    case 0n Nil{} Nil{} _:
      K.le.of_zero(k)
    case 0n Nil{} Con{+p, +ps} _:
      K.ff(Yes(Nat.is_le(Count(P, Qu.Queue{Nil{}, Con{p, ps}}), k)), ok)
    case _ Con{+p, +xs} +ys 0n:
      K.ff(Yes(Nat.is_le(Count(P, Qu.Queue{Con{p, xs}, ys}), k)), pos)

def cut.less(~P: Data, ~size: P -> Nat, ps: Qu.Queue<P>, +room: Nat, +k: Nat, pos: Yes(Nat.is_lt(0n, room)), h: Yes(Nat.is_le(Count(P, ps), 1n+k))) -> Yes(Nat.is_le(Count(P, Cut.rest(P, Sc.Patches.cut(~P, ~size, ps, room, Nil{}))), k)):
  match ps:
    case Qu.Queue{+f, +b}:
      cut.less.go(~P, ~size, 1n, f, b, room, k, pos, h, Unit{})

def None.left(-P: Data, ps: Qu.Queue<P>) -> Bool:
  match ps:
    case Qu.Queue{Nil{}, Nil{}}:
      True{}
    case _:
      False{}

def none.end(-P: Data, ps: Qu.Queue<P>, +l: G.Bytes(), h: Yes(Nat.is_le(Count(P, ps), 0n)), z: Yes(Bool.or(Bool.not(None.left(P, ps)), G.Reply.is_last(l)))) -> Yes(G.Reply.is_last(l)):
  match ps:
    case Qu.Queue{Nil{}, Nil{}}: z
    case Qu.Queue{Con{_, _}, _}: K.ff(Yes(G.Reply.is_last(l)), h)
    case Qu.Queue{Nil{}, Con{+p, +ps}}:
      K.ff(Yes(G.Reply.is_last(l)), (%K.rev.len(P, Con{p, ps}, Nil{}) : Yes(Nat.is_le(_, 0n)); h))
