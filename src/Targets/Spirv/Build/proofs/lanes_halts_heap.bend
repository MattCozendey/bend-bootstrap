# The memory of the lane behind a stop
# ====================================
#
# A pass writes two words of the memory of its lane, or none: how many frames the lane watches, and for how many there is room (La.Puts). Halt makes the last one 0. So the memory that the stop has (Cp.Out) and the one that the lane leaves (At.Cs, with the
# number c and the room 0) have the same words, when the number was c and the high half of the room is 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ./lanes_shows_late.bend as La
import ./lanes_more_writes.bend as Mw
import ./lanes_more_moved.bend as Mo
import ./lanes_topped.bend as Td2
import ./lanes_halts_cap.bend as Cp
import ./lanes_boot_keep.bend as Bk

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Bs() -> Data:
  Mm.Buffers

# the word of the number, and that of the room
def Num(+b: Nat) -> U32:
  Ls.At(b)

def Lim(+b: Nat) -> U32:
  Ls.At(Td2.Late(b))

# the number c, and the room 0
def Cs(+b: Nat, +c: U32) -> St.Stores():
  [St.Store{1, Lim(b), 0}, St.Store{1, Num(b), c}]

# the room, both halves 0
def Zs(+b: Nat) -> St.Stores():
  [St.Store{1, U32.add(Lim(b), 1), 0}, St.Store{1, Lim(b), 0}]

def Pick(+q: Bool, +a: Mu(), +b: Mu()) -> Mu():
  Bool.pick(Mu(), q, a, b)

# x: the word i of both memories behind the pass, where the pass wrote nothing
def pick(hl: Bool, hm: Bool, hn: Bool, +b: Nat, +c: U32, +i: U32, +w: Bs(), +v: Bs(), +el: {U32.is_eq(Lim(b), i) == hl : Bool}, +em: {U32.is_eq(Num(b), i) == hm : Bool}, +en: {U32.is_eq(U32.add(Lim(b), 1), i) == hn : Bool},
  +h1: {Me.Read(w, 1, U32.add(Lim(b), 1)) == Some{0} : Mu()}, +h2: {Me.Read(w, 1, Num(b)) == Some{c} : Mu()}, x: K.P2({hl == False{} : Bool}, {hm == False{} : Bool}) -> {Me.Read(w, 1, i) == Me.Read(v, 1, i) : Mu()}) ->
  {Pick(hn, Some{0}, Pick(hl, Some{0}, Me.Read(w, 1, i))) == Pick(hl, Some{0}, Pick(hm, Some{c}, Me.Read(v, 1, i))) : Mu()}:
  match hl hm hn:
    case True{} _ True{}:
      {==}
    case True{} _ False{}:
      {==}
    case False{} True{} True{}:
      Equal.trans(Mu(), Some{0}, Me.Read(w, 1, i), Some{c}, Equal.sym(Mu(), Me.Read(w, 1, i), Some{0}, (%Q.eq.of(U32.add(Lim(b), 1), i, en) : {Me.Read(w, 1, _) == Some{0} : Mu()}; h1)), (%Q.eq.of(Num(b), i, em) : {Me.Read(w, 1, _) == Some{c} : Mu()}; h2))
    case False{} True{} False{}:
      %Q.eq.of(Num(b), i, em) : {Me.Read(w, 1, _) == Some{c} : Mu()}
      h2
    case False{} False{} True{}:
      Equal.trans(Mu(), Some{0}, Me.Read(w, 1, i), Me.Read(v, 1, i), Equal.sym(Mu(), Me.Read(w, 1, i), Some{0}, (%Q.eq.of(U32.add(Lim(b), 1), i, en) : {Me.Read(w, 1, _) == Some{0} : Mu()}; h1)), x(({==}, {==})))
    case False{} False{} False{}:
      x(({==}, {==}))

def puts.kept(+b: Nat, +p: La.Two, +t: U32, +v: Bs(), +w: Bs(), +i: U32, +e: Mw.Two(t, b), +tp: St.There(La.Puts(p, t), v), +sw: Sc.Buffer.same(w, St.After(La.Puts(p, t), v), 1), o: K.P2({U32.is_eq(Lim(b), i) == False{} : Bool}, {U32.is_eq(Num(b), i) == False{} : Bool})) -> {Me.Read(w, 1, i) == Me.Read(v, 1, i) : Mu()}:
  (el, em) = o
  Equal.trans(Mu(), Me.Read(w, 1, i), Me.Read(St.After(La.Puts(p, t), v), 1, i), Me.Read(v, 1, i), Bk.read.of(w, St.After(La.Puts(p, t), v), 1, i, sw), St.kept(La.Puts(p, t), v, 1, i, tp, Mo.not(p, t, b, i, e, em, el)))

# w: behind the pass without a stop, v: before it, u: where the collection of the stop begins
def read(+b: Nat, +c: U32, +p: La.Two, +t: U32, +v: Bs(), +w: Bs(), +u: Bs(), +i: U32, +e: Mw.Two(t, b), +tp: St.There(La.Puts(p, t), v), +sw: Sc.Buffer.same(w, St.After(La.Puts(p, t), v), 1), +su: Sc.Buffer.same(u, v, 1), +tz: St.There(Zs(b), w), +tc: St.There(Cs(b, c), u),
  +h1: {Me.Read(w, 1, U32.add(Lim(b), 1)) == Some{0} : Mu()}, +h2: {Me.Read(w, 1, Num(b)) == Some{c} : Mu()}) -> {Me.Read(St.After(Zs(b), w), 1, i) == Me.Read(St.After(Cs(b, c), u), 1, i) : Mu()}:
  Equal.trans(Mu(), Me.Read(St.After(Zs(b), w), 1, i), St.Get(Zs(b), w, 1, i), Me.Read(St.After(Cs(b, c), u), 1, i), St.get(Zs(b), w, 1, i, tz),
    Equal.trans(Mu(), St.Get(Zs(b), w, 1, i), St.Get(Cs(b, c), v, 1, i), Me.Read(St.After(Cs(b, c), u), 1, i),
      pick(U32.is_eq(Lim(b), i), U32.is_eq(Num(b), i), U32.is_eq(U32.add(Lim(b), 1), i), b, c, i, w, v, {==}, {==}, {==}, h1, h2, n => puts.kept(b, p, t, v, w, i, e, tp, sw, n)),
      (%Bk.read.of(u, v, 1, i, su) : {Pick(U32.is_eq(Lim(b), i), Some{0}, Pick(U32.is_eq(Num(b), i), Some{c}, _)) == Me.Read(St.After(Cs(b, c), u), 1, i) : Mu()};
        Equal.sym(Mu(), Me.Read(St.After(Cs(b, c), u), 1, i), St.Get(Cs(b, c), u, 1, i), St.get(Cs(b, c), u, 1, i, tc)))))

# LEMMA
def words(n: Nat, +b: Nat, +c: U32, +p: La.Two, +t: U32, +v: Bs(), +w: Bs(), +u: Bs(), +e: Mw.Two(t, b), +tp: St.There(La.Puts(p, t), v), +sw: Sc.Buffer.same(w, St.After(La.Puts(p, t), v), 1), +su: Sc.Buffer.same(u, v, 1), +tz: St.There(Zs(b), w), +tc: St.There(Cs(b, c), u),
  +h1: {Me.Read(w, 1, U32.add(Lim(b), 1)) == Some{0} : Mu()}, +h2: {Me.Read(w, 1, Num(b)) == Some{c} : Mu()}) -> S.Words.both(n, St.After(Zs(b), w), 1, 0n, St.After(Cs(b, c), u), 1, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++q:
      (read(b, c, p, t, v, w, u, Gr.U(Nat.add(0n, q)), e, tp, sw, su, tz, tc, h1, h2), words(q, b, c, p, t, v, w, u, e, tp, sw, su, tz, tc, h1, h2))
