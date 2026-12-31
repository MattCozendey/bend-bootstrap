# The heap while a role speaks
# ============================
#
# Each block brings one body. Here is what the sizes of the bodies are after it, and that the old bodies stay.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./tables.bend as Tb
import ./supply.bend as Su
import ./traces.bend as Tc
import ./arrive.bend as Ar
import ./rows.bend as R
import ./told_state.bend as S
import ./told_word.bend as Wo
import ./told_kids.bend as Kd

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The heap
# --------
#
# The body of a request is in the heap before the blocks, and the link gets it last

def weigh(m: Maybe<&2, T.Bytes()>) -> Maybe<&2, Nat>:
  Maybe.map(&2, T.Bytes(), Nat, bs => Ro.size(bs), m)

def Due.at(e: Maybe<&2, L.Body>, -h: I.Ranks(), -b: L.Dict(T.Bytes()), +n: U32) -> Data:
  match e:
    case None{}:
      {Tr.Tree.get(~Nat, h, n) == weigh(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>}
    case Some{L.Body{n0, sz}}:
      {Tb.pick(Nat, U32.is_eq(n0, n), Some{sz}, Tr.Tree.get(~Nat, h, n)) == weigh(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>}

def Alone(e: Maybe<&2, L.Body>, -h: I.Ranks()) -> Data:
  match e:
    case None{}:
      Unit
    case Some{L.Body{n0, _}}:
      {Tr.Tree.get(~Nat, h, n0) == None{} : Maybe<&2, Nat>}

def Heap(-names: L.Supply, -b: L.Dict(T.Bytes()), -h: I.Ranks(), +e: Maybe<&2, L.Body>) -> Data:
  K.P2(Su.Free(~T.Bytes(), names, b), K.P2(Ev.Every(n => Due.at(e, h, b, n)), Alone(e, h)))

def Heaps(+y: R.Fix, +e: Maybe<&2, L.Body>) -> Data:
  Heap(R.Fix.names(y), R.Fix.b(y), R.Fix.h(y), e)

def gone(-A: Data, m: Maybe<&2, A>, h: Su.Fa(Maybe.is_some(&2, A, m))) -> {m == None{} : Maybe<&2, A>}:
  match m:
    case Some{x}:
      K.ft({Some{x} == None{} : Maybe<&2, A>}, h)
    case None{}:
      {==}

def pick.none(-A: Data, b: Bool, -x: A, -m: Maybe<&2, A>, h: {Tb.pick(A, b, Some{x}, m) == None{} : Maybe<&2, A>}) -> K.P2({b == False{} : Bool}, {m == None{} : Maybe<&2, A>}):
  match b:
    case True{}:
      K.none.some(A, K.P2({True{} == False{} : Bool}, {m == None{} : Maybe<&2, A>}), x, Equal.sym(Maybe<&2, A>, Some{x}, None{}, h))
    case False{}:
      Tuple{{==}, h}

# the request is not the body n
def Apart(e: Maybe<&2, L.Body>, +n: U32) -> Data:
  match e:
    case None{}:
      Unit
    case Some{L.Body{n0, _}}:
      {U32.is_eq(n0, n) == False{} : Bool}

def due.none(e: Maybe<&2, L.Body>, -h: I.Ranks(), -b: L.Dict(T.Bytes()), +n: U32, a: Due.at(e, h, b, n), +g: {Tr.Tree.get(~T.Bytes(), b, n) == None{} : Maybe<&2, T.Bytes()>}) -> K.P2({Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, Apart(e, n)):
  match e:
    case None{}:
      Tuple{Equal.trans(Maybe<&2, Nat>, Tr.Tree.get(~Nat, h, n), weigh(Tr.Tree.get(~T.Bytes(), b, n)), None{}, a, Equal.cong(Maybe<&2, T.Bytes()>, Maybe<&2, Nat>, z => weigh(z), Tr.Tree.get(~T.Bytes(), b, n), None{}, g)), Unit{}}
    case Some{L.Body{+n0, +sz}}:
      Kd.flip({U32.is_eq(n0, n) == False{} : Bool}, {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, pick.none(Nat, U32.is_eq(n0, n), sz, Tr.Tree.get(~Nat, h, n),
        Equal.trans(Maybe<&2, Nat>, Tb.pick(Nat, U32.is_eq(n0, n), Some{sz}, Tr.Tree.get(~Nat, h, n)), weigh(Tr.Tree.get(~T.Bytes(), b, n)), None{}, a, Equal.cong(Maybe<&2, T.Bytes()>, Maybe<&2, Nat>, z => weigh(z), Tr.Tree.get(~T.Bytes(), b, n), None{}, g))))

type Hq is Data:
  Hq{b: L.Dict(T.Bytes()), h: I.Ranks(), e: Maybe<&2, L.Body>, n: U32, bs: T.Bytes()}

def add.know(q: Hq) -> Data:
  match q:
    case Hq{b, h, +e, +n, _}:
      K.P2(Ev.Every(j => Due.at(e, h, b, j)), Apart(e, n))

def add.goal(q: Hq, +j: U32) -> Data:
  match q:
    case Hq{b, h, +e, n, +bs}:
      Due.at(e, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), Tr.Tree.add(~T.Bytes(), b, n, bs), j)

def map.pick(b: Bool, -bs: T.Bytes(), -m: Maybe<&2, T.Bytes()>) -> {Tb.pick(Nat, b, Some{Ro.size(bs)}, weigh(m)) == weigh(Tb.pick(T.Bytes(), b, Some{bs}, m)) : Maybe<&2, Nat>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def add.plain(+b: L.Dict(T.Bytes()), +h: I.Ranks(), +n: U32, +bs: T.Bytes(), +j: U32, a: {Tr.Tree.get(~Nat, h, j) == weigh(Tr.Tree.get(~T.Bytes(), b, j)) : Maybe<&2, Nat>}) -> {Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), j) == weigh(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j)) : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), j), Tb.pick(Nat, U32.is_eq(n, j), Some{Ro.size(bs)}, Tr.Tree.get(~Nat, h, j)), Tb.dict.add(~Nat, h, n, Ro.size(bs), j)) : {_ == weigh(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j)) : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j), Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{bs}, Tr.Tree.get(~T.Bytes(), b, j)), Tb.dict.add(~T.Bytes(), b, n, bs, j)) : {Tb.pick(Nat, U32.is_eq(n, j), Some{Ro.size(bs)}, Tr.Tree.get(~Nat, h, j)) == weigh(_) : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, h, j), weigh(Tr.Tree.get(~T.Bytes(), b, j)), a) : {Tb.pick(Nat, U32.is_eq(n, j), Some{Ro.size(bs)}, _) == weigh(Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{bs}, Tr.Tree.get(~T.Bytes(), b, j))) : Maybe<&2, Nat>}
  map.pick(U32.is_eq(n, j), bs, Tr.Tree.get(~T.Bytes(), b, j))

# two different places
def two.pick(-A: Data, a: Bool, b: Bool, -x: A, -y: A, -m: Maybe<&2, A>, h: So(Bool.not(a && b))) -> {Tb.pick(A, a, Some{x}, Tb.pick(A, b, Some{y}, m)) == Tb.pick(A, b, Some{y}, Tb.pick(A, a, Some{x}, m)) : Maybe<&2, A>}:
  match a b:
    case True{} True{}:
      K.ff({Some{x} == Some{y} : Maybe<&2, A>}, h)
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def not.two(a: Bool, b: Bool, +n0: U32, +n: U32, +j: U32, ea: {U32.is_eq(n0, j) == a : Bool}, eb: {U32.is_eq(n, j) == b : Bool}, ne: {U32.is_eq(n0, n) == False{} : Bool}) -> So(Bool.not(a && b)):
  match a b:
    case True{} True{}:
      K.ft(So(False{}), Equal.trans(Bool, True{}, U32.is_eq(n0, n), False{}, Equal.sym(Bool, U32.is_eq(n0, n), True{}, Kd.eq.both(n0, n, j, ea, eb)), ne))
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def add.due(+b: L.Dict(T.Bytes()), +h: I.Ranks(), +n0: U32, +sz: Nat, +n: U32, +bs: T.Bytes(), +j: U32, +ne: {U32.is_eq(n0, n) == False{} : Bool}, a: {Tb.pick(Nat, U32.is_eq(n0, j), Some{sz}, Tr.Tree.get(~Nat, h, j)) == weigh(Tr.Tree.get(~T.Bytes(), b, j)) : Maybe<&2, Nat>}) ->
  {Tb.pick(Nat, U32.is_eq(n0, j), Some{sz}, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), j)) == weigh(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j)) : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, Ro.size(bs)), j), Tb.pick(Nat, U32.is_eq(n, j), Some{Ro.size(bs)}, Tr.Tree.get(~Nat, h, j)), Tb.dict.add(~Nat, h, n, Ro.size(bs), j)) : {Tb.pick(Nat, U32.is_eq(n0, j), Some{sz}, _) == weigh(Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j)) : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j), Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{bs}, Tr.Tree.get(~T.Bytes(), b, j)), Tb.dict.add(~T.Bytes(), b, n, bs, j)) : {Tb.pick(Nat, U32.is_eq(n0, j), Some{sz}, Tb.pick(Nat, U32.is_eq(n, j), Some{Ro.size(bs)}, Tr.Tree.get(~Nat, h, j))) == weigh(_) : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Nat>, Tb.pick(Nat, U32.is_eq(n0, j), Some{sz}, Tb.pick(Nat, U32.is_eq(n, j), Some{Ro.size(bs)}, Tr.Tree.get(~Nat, h, j))), Tb.pick(Nat, U32.is_eq(n, j), Some{Ro.size(bs)}, Tb.pick(Nat, U32.is_eq(n0, j), Some{sz}, Tr.Tree.get(~Nat, h, j))), two.pick(Nat, U32.is_eq(n0, j), U32.is_eq(n, j), sz, Ro.size(bs), Tr.Tree.get(~Nat, h, j), not.two(U32.is_eq(n0, j), U32.is_eq(n, j), n0, n, j, {==}, {==}, ne))) :
    {_ == weigh(Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{bs}, Tr.Tree.get(~T.Bytes(), b, j))) : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Nat>, Tb.pick(Nat, U32.is_eq(n0, j), Some{sz}, Tr.Tree.get(~Nat, h, j)), weigh(Tr.Tree.get(~T.Bytes(), b, j)), a) : {Tb.pick(Nat, U32.is_eq(n, j), Some{Ro.size(bs)}, _) == weigh(Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{bs}, Tr.Tree.get(~T.Bytes(), b, j))) : Maybe<&2, Nat>}
  map.pick(U32.is_eq(n, j), bs, Tr.Tree.get(~T.Bytes(), b, j))

def add.each(+q: Hq, +hs: add.know(q), +j: U32) -> add.goal(q, j):
  match q hs:
    case Hq{+b, +h, None{}, +n, +bs} Tuple{+a, _}:
      add.plain(b, h, n, bs, j, Ev.out(i => {Tr.Tree.get(~Nat, h, i) == weigh(Tr.Tree.get(~T.Bytes(), b, i)) : Maybe<&2, Nat>}, a, j))
    case Hq{+b, +h, Some{L.Body{+n0, +sz}}, +n, +bs} Tuple{+a, +ne}:
      add.due(b, h, n0, sz, n, bs, j, ne, Ev.out(i => {Tb.pick(Nat, U32.is_eq(n0, i), Some{sz}, Tr.Tree.get(~Nat, h, i)) == weigh(Tr.Tree.get(~T.Bytes(), b, i)) : Maybe<&2, Nat>}, a, j))

def alone.add(e: Maybe<&2, L.Body>, +h: I.Ranks(), +n: U32, +x: Nat, a: Alone(e, h), ne: Apart(e, n)) -> Alone(e, Tr.Tree.add(~Nat, h, n, x)):
  match e:
    case None{}:
      Unit{}
    case Some{L.Body{+n0, _}}:
      %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, x), n0), Tb.pick(Nat, U32.is_eq(n, n0), Some{x}, Tr.Tree.get(~Nat, h, n0)), Tb.dict.add(~Nat, h, n, x, n0)) : {_ == None{} : Maybe<&2, Nat>}
      %Equal.sym(Bool, U32.is_eq(n, n0), False{}, Equal.trans(Bool, U32.is_eq(n, n0), U32.is_eq(n0, n), False{}, Ar.eq.flip(n, n0), ne)) : {Tb.pick(Nat, _, Some{x}, Tr.Tree.get(~Nat, h, n0)) == None{} : Maybe<&2, Nat>}
      a

# LAW: the heap with the next body
def heap.add(+names: L.Supply, +b: L.Dict(T.Bytes()), +h: I.Ranks(), +e: Maybe<&2, L.Body>, +bs: T.Bytes(), +no: Su.Fa(L.Supply.is_full(names)), a: Heap(names, b, h, e)) ->
  K.P2(Heap(L.Supply.take(names), Tr.Tree.add(~T.Bytes(), b, L.Supply.next(names), bs), Tr.Tree.add(~Nat, h, L.Supply.next(names), Ro.size(bs)), e), K.P2({Tr.Tree.get(~T.Bytes(), b, L.Supply.next(names)) == None{} : Maybe<&2, T.Bytes()>}, {Tr.Tree.get(~Nat, h, L.Supply.next(names)) == None{} : Maybe<&2, Nat>})):
  match a:
    case Tuple{+f, Tuple{+d, al}}:
      +n = {L.Supply.next(names) : U32}
      +g = {gone(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, n), Su.next(~T.Bytes(), names, b, f)) : {Tr.Tree.get(~T.Bytes(), b, n) == None{} : Maybe<&2, T.Bytes()>}}
      +z = {due.none(e, h, b, n, Ev.out(j => Due.at(e, h, b, j), d, n), g) : K.P2({Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, Apart(e, n))}
      +ne = {Wo.snd({Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, Apart(e, n), z) : Apart(e, n)}
      Tuple{Tuple{Su.take(~T.Bytes(), names, b, bs, f, Su.not_full(~T.Bytes(), names, b, f, no)), Tuple{Ev.in(~Hq, ~add.know, ~add.goal, ~add.each, Hq{b, h, e, n, bs}, Tuple{d, ne}), alone.add(e, h, n, Ro.size(bs), al, ne)}},
        Tuple{g, Wo.fst({Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, Apart(e, n), z)}}

type Nq is Data:
  Nq{b: L.Dict(T.Bytes()), n: U32, bs: T.Bytes()}

def more.know(q: Nq) -> Data:
  match q:
    case Nq{b, n, _}:
      {Tr.Tree.get(~T.Bytes(), b, n) == None{} : Maybe<&2, T.Bytes()>}

def more.goal(q: Nq, +j: U32) -> Data:
  match q:
    case Nq{b, n, bs}:
      Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, j), Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j))

def more.if(b: Bool, +n: U32, +j: U32, +t: L.Dict(T.Bytes()), +bs: T.Bytes(), e: {U32.is_eq(n, j) == b : Bool}, h: {Tr.Tree.get(~T.Bytes(), t, n) == None{} : Maybe<&2, T.Bytes()>}) -> Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), t, j), Tb.pick(T.Bytes(), b, Some{bs}, Tr.Tree.get(~T.Bytes(), t, j))):
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), t, j), None{}, (%Kd.eq.of(n, j, e) : {Tr.Tree.get(~T.Bytes(), t, _) == None{} : Maybe<&2, T.Bytes()>}; h)) : Tc.Few(T.Bytes(), _, Some{bs})
      Unit{}
    case False{}:
      Tc.few.same(T.Bytes(), Tr.Tree.get(~T.Bytes(), t, j))

def more.each(+q: Nq, +h: more.know(q), +j: U32) -> more.goal(q, j):
  match q:
    case Nq{+b, +n, +bs}:
      %Equal.sym(Maybe<&2, T.Bytes()>, Tr.Tree.get(~T.Bytes(), Tr.Tree.add(~T.Bytes(), b, n, bs), j), Tb.pick(T.Bytes(), U32.is_eq(n, j), Some{bs}, Tr.Tree.get(~T.Bytes(), b, j)), Tb.dict.add(~T.Bytes(), b, n, bs, j)) : Tc.Few(T.Bytes(), Tr.Tree.get(~T.Bytes(), b, j), _)
      more.if(U32.is_eq(n, j), n, j, b, bs, {==}, h)

# the old bodies stay
def more(+b: L.Dict(T.Bytes()), +n: U32, +bs: T.Bytes(), +h: {Tr.Tree.get(~T.Bytes(), b, n) == None{} : Maybe<&2, T.Bytes()>}) -> S.Fewer(b, Tr.Tree.add(~T.Bytes(), b, n, bs)):
  Ev.in(~Nq, ~more.know, ~more.goal, ~more.each, Nq{b, n, bs}, h)
