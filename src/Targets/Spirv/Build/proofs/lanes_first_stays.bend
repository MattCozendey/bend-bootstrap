# The other variables of the first lane at the end of the pass in which it decides
# =================================================================================
#
# ./lanes_first_ends.bend says those that the lane saves. Here: each variable that the last part does not set is as it was before it, and what is so of Late.var, Flat and Aged.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/top_text.bend as To
import ./lanes_links.bend as Ln
import ./lanes_owner_last.bend as La
import ../../../../Shared/proofs/u32.bend as Nu
import ../../Machine/proofs/operand.bend as O
import ./lanes_first_ends.bend as Fe
import ../../Machine/proofs/decide_text.bend as D

def Xs() -> Data:
  List<&2, U32>

def Alt(+ru: Bool, +ws: Xs(), +cs: Mm.Buffers, +ws2: Xs(), +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool) -> Data:
  Gc.Alt(Gc.And({ru == False{} : Bool}, La.Quits(ws, cs, ws2, es)), Gc.And({ru == True{} : Bool}, La.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, ru, fc, rv, lt, rp, sp, fl, b)))

def lists.good(+vs: Xs(), +us: L.Sets(), +k: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, l: Fe.Lists(vs, us, k, fc, rv, rp, sp)) -> K.P2(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Fe.Set.vars()))):
  match l:
    case (a, (b, _)):
      (a, b)

def stay.tops(+kp: L.Sets(), +ws: Xs(), +cs: Mm.Buffers, +ws2: Xs(), +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +r: L.Room(ws), +h: L.Has.all(kp, ws), +n1: L.Sets.not(kp, [G.Late.var(), G.Flat()]), +n2: L.Sets.not(kp, Fe.Set.vars()),
    t: La.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, True{}, fc, rv, lt, rp, sp, fl, b)) -> L.Has.all(kp, ws2):
  match t:
    case (+ph, (+lt1, (_, (_, (_, (+e, _)))))):
      +q = U32.is_eq(U32.from_nat(k), To.Less(k, fc))
      +ks = {Fe.First(Me.Bit(U32.is_ne(x, 0)), lt1) : L.Sets()}
      +w2 = De.Known(ws, Me.Bit(U32.is_ne(x, 0)), lt1)
      +us = {Fe.Us(two, a, k, q, fc, rv, rp, sp, wt, Ar.Num{ph}) : L.Sets()}
      +g = {lists.good(w2, us, k, fc, rv, rp, sp, Fe.lists(k, q, w2, two, a, fc, rv, rp, sp, wt, Ar.Num{ph})) : K.P2(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Fe.Set.vars())))}
      %Equal.sym(Xs(), ws2, L.Puts(Fe.Us(two, a, k, q, fc, rv, rp, sp, wt, Ar.Num{ph}), w2), e) : L.Has.all(kp, _)
      L.keep(kp, us, Fe.Set.vars(), w2, L.room.puts(ks, ws, r), K.p2.fst(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Fe.Set.vars())), g), K.p2.snd(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Fe.Set.vars())), g), L.keep(kp, ks, [G.Late.var(), G.Flat()], ws, r, {==}, {==}, h, n1), n2)

# LAW
def stay(ru: Bool, +kp: L.Sets(), +ws: Xs(), +cs: Mm.Buffers, +ws2: Xs(), +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +lt: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +r: L.Room(ws), +h: L.Has.all(kp, ws), +n1: L.Sets.not(kp, [G.Late.var(), G.Flat()]), +n2: L.Sets.not(kp, Fe.Set.vars()),
    t: Alt(ru, ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, fc, rv, lt, rp, sp, fl, b)) -> L.Has.all(kp, ws2):
  match ru t:
    case False{} Inl{(_, (+e, _))}:
      %Equal.sym(Xs(), ws2, ws, e) : L.Has.all(kp, _)
      h
    case False{} Inr{(e, _)}:
      K.ff(L.Has.all(kp, ws2), e)
    case True{} Inl{(e, _)}:
      K.ft(L.Has.all(kp, ws2), e)
    case True{} Inr{(_, t2)}:
      stay.tops(kp, ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, fc, rv, lt, rp, sp, fl, b, r, h, n1, n2, t2)

# Late.var, Flat and Aged
# -----------------------

def Late.is(+k: Nat, +md: U32, +l: U32) -> Data:
  Gc.Alt({l == 0 : U32}, Gc.Alt({l == 1 : U32}, Gc.And({l == 2 : U32}, {md == G.Mode.new() : U32})))

def late.pick(b: Bool, +k: Nat, +md: U32, +l: U32, h: Late.is(k, md, l)) -> Late.is(k, md, Bool.pick(U32, b, 1, l)):
  match b:
    case True{}:
      Inr{Inl{{==}}}
    case False{}:
      h

def late.one(x: D.Seen, +i: Nat, +fc: U32, +rd: U32, +k: Nat, +md: U32, +l: U32, h: Late.is(k, md, l)) -> Late.is(k, md, D.Late(i, fc, x, rd, l)):
  match x:
    case D.Seen{_, +p, _}:
      late.pick(U32.is_lt(U32.from_nat(i), fc) && (U32.is_eq(p, 2) && U32.is_ne(U32.and(O.Right(rd, i), 1), 0)), k, md, l, h)

def lates(n: Nat, +i: Nat, xs: List<&2, D.Seen>, +fc: U32, +rd: U32, +k: Nat, +md: U32, +l: U32, h: Late.is(k, md, l)) -> Late.is(k, md, D.Lates(n, i, xs, fc, rd, l)):
  match n xs:
    case 0n _:
      h
    case 1n+n Nil{}:
      h
    case 1n+n Con{+x, xs}:
      lates(n, 1n+i, xs, fc, rd, k, md, D.Late(i, fc, x, rd, l), late.one(x, i, fc, rd, k, md, l, h))

def late.start(b: Bool, +k: Nat, +md: U32, +e: {U32.is_eq(md, G.Mode.new()) == b : Bool}) -> Late.is(k, md, Bool.pick(U32, b, 2, 0)):
  match b:
    case True{}:
      Inr{Inr{({==}, Nu.u32.eq(md, G.Mode.new(), e))}}
    case False{}:
      Inl{{==}}

# what the lane knows then: how it finds the forks, whether there are arrays, and its entries
def Looks(+ws2: Xs(), +two: Nat, +k: Nat, +md: U32, +x: U32) -> Data:
  Hp.Ex(U32, l => Gc.And(Late.is(k, md, l), L.Has.all([L.Known{G.Late.var(), l}, L.Known{G.Flat(), Me.Bit(U32.is_ne(x, 0))}, L.Known{G.Aged(), To.Less(k, U32.from_nat(k))}], ws2)))

def Three(+us: L.Sets(), +w2: Xs(), +k: Nat) -> Data:
  Gc.And({L.Look(us, w2, G.Late.var()) == Me.At(U32, w2, G.Late.var(), 0) : Maybe<&2, U32>}, Gc.And({L.Look(us, w2, G.Flat()) == Me.At(U32, w2, G.Flat(), 0) : Maybe<&2, U32>}, {L.Look(us, w2, G.Aged()) == Some{To.Less(k, U32.from_nat(k))} : Maybe<&2, U32>}))

def three(k: Nat, q: Bool, +w2: Xs(), +two: Nat, +a: Nat, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +wt: Ar.Val, +ph: Ar.Val) -> Three(Fe.Us(two, a, k, q, fc, rv, rp, sp, wt, ph), w2, k):
  match k q:
    case 0n True{}:
      ({==}, ({==}, {==}))
    case 0n False{}:
      ({==}, ({==}, {==}))
    case 1n+_ True{}:
      ({==}, ({==}, {==}))
    case 1n+_ False{}:
      ({==}, ({==}, {==}))

def looks.all(+us: L.Sets(), +ws: Xs(), +k: Nat, +v: U32, +l: U32, +r: L.Room(ws), +g: L.Yes(L.Sets.ok(us)), t: Three(us, De.Known(ws, v, l), k)) -> L.Has.all([L.Known{G.Late.var(), l}, L.Known{G.Flat(), v}, L.Known{G.Aged(), To.Less(k, U32.from_nat(k))}], L.Puts(us, De.Known(ws, v, l))):
  match t:
    case (+p, (+q, +s)):
      +ks = {Fe.First(v, l) : L.Sets()}
      +w2 = {De.Known(ws, v, l) : Xs()}
      +r2 = {L.room.puts(ks, ws, r) : L.Room(w2)}
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, w2), G.Late.var(), 0), L.Look(us, w2, G.Late.var()), Some{l}, L.look(us, w2, G.Late.var(), r2, g), Equal.trans(Maybe<&2, U32>, L.Look(us, w2, G.Late.var()), Me.At(U32, w2, G.Late.var(), 0), Some{l}, p, L.look(ks, ws, G.Late.var(), r, {==}))),
        (Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, w2), G.Flat(), 0), L.Look(us, w2, G.Flat()), Some{v}, L.look(us, w2, G.Flat(), r2, g), Equal.trans(Maybe<&2, U32>, L.Look(us, w2, G.Flat()), Me.At(U32, w2, G.Flat(), 0), Some{v}, q, L.look(ks, ws, G.Flat(), r, {==}))),
          (Equal.trans(Maybe<&2, U32>, Me.At(U32, L.Puts(us, w2), G.Aged(), 0), L.Look(us, w2, G.Aged()), Some{To.Less(k, U32.from_nat(k))}, L.look(us, w2, G.Aged(), r2, g), s), Unit{})))

# LAW. A lane with turns, whose Late.var was 0 when the dispatch began
def looked(+ws: Xs(), +cs: Mm.Buffers, +ws2: Xs(), +es: Mm.Buffers, +two: Nat, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +x: U32, +k: Nat, +md: U32, +fc: U32, +rv: U32, +rp: U32, +sp: U32, +fl: U32, +b: Bool, +r: L.Room(ws),
    t: La.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, md, True{}, fc, rv, 0, rp, sp, fl, b)) -> Looks(ws2, two, k, md, x):
  match t:
    case (+ph, (+lt1, (+xs, (+el, (_, (+e, _)))))):
      +q = U32.is_eq(U32.from_nat(k), To.Less(k, fc))
      +v = Me.Bit(U32.is_ne(x, 0))
      +w2 = De.Known(ws, v, lt1)
      +us = {Fe.Us(two, a, k, q, fc, rv, rp, sp, wt, Ar.Num{ph}) : L.Sets()}
      +g = {K.p2.fst(L.Yes(L.Sets.ok(us)), L.Yes(L.Sets.of(us, Fe.Set.vars())), lists.good(w2, us, k, fc, rv, rp, sp, Fe.lists(k, q, w2, two, a, fc, rv, rp, sp, wt, Ar.Num{ph}))) : L.Yes(L.Sets.ok(us))}
      %Equal.sym(Xs(), ws2, L.Puts(Fe.Us(two, a, k, q, fc, rv, rp, sp, wt, Ar.Num{ph}), w2), e) : Looks(_, two, k, md, x)
      (lt1, ((%Equal.sym(U32, lt1, D.Lates(8n, 0n, xs, fc, rv, Bool.pick(U32, U32.is_eq(md, G.Mode.new()), 2, 0)), el) : Late.is(k, md, _); lates(8n, 0n, xs, fc, rv, k, md, Bool.pick(U32, U32.is_eq(md, G.Mode.new()), 2, 0), late.start(U32.is_eq(md, G.Mode.new()), k, md, {==}))),
        looks.all(us, ws, k, v, lt1, r, g, three(k, q, w2, two, a, fc, rv, rp, sp, wt, Ar.Num{ph}))))
