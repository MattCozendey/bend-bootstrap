# A record when the lane has its memory
# =====================================
#
# The first code of Enter writes one link and, when the piece of the lane was a note, two words of the memory: how many frames are watched, and which pieces of its queue a host has seen. So the words of a record are as before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Code/impl.bend as Cd
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/stores.bend as St
import ../../tuning.bend as Tune
import ./lanes_again.bend as Ag
import ./lanes_begin.bend as Be
import ./lanes_enter.bend as E
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_numbers.bend as En
import ./lanes_enter_quiet.bend as Qu
import ./lanes_fresh_code.bend as Fc
import ./lanes_jumps.bend as J
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_topped.bend as Td2
import ./lanes_watch.bend as Wa

def Read(+v: Mm.Buffers, +i: U32, +x: U32) -> Data:
  {Me.Read(v, 1, i) == Some{x} : Maybe<&2, U32>}

def stays(+cs: St.Stores(), +v: Mm.Buffers, +i: U32, +x: U32, +t: St.There(cs, v), +n: {St.Not(cs, 1, i) == True{} : Bool}, h: Read(v, i, x)) -> Read(St.After(cs, v), i, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, i), Me.Read(v, 1, i), Some{x}, St.kept(cs, v, 1, i, t, n), h)

def named(+v: Mm.Buffers, +two: Nat, +id: Nat, +i: U32, +x: U32, +sz: Eb0.Sized(v, two), h: Read(v, i, x)) -> Read(E.Named(v, two, id), i, x):
  stays([St.Store{0, J.Link.word(two, G.At.own()), S.Bytes(id)}], v, i, x, Ej.own.there(v, two, id, sz), {==}, h)

# LEMMA. For a lane that has its piece: each word of the memory
def again(+i: Nat, +p: U32, +c: U32, +two: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +j: U32, +x: U32, +sz: Eb0.Sized(v, two), h: Read(v, j, x)) -> Read(Ej.Again(i, p, c, two, start, lim, old, v), j, x):
  +lo = Cd.Low8(En.Place(i, p, c))
  +pc = Gr.U(N.Piece.pages(c))
  +t = {Eb0.ended(v, two, lo, pc, sz) : St.There(Ag.Ended(lo, pc), v)}
  +v1 = St.After(Ag.Ended(lo, pc), v)
  +u = Eb0.cleaned(v1, two, start, lim, old, Eb0.sized(Ag.Ended(lo, pc), v, two, t, sz))
  stays(Be.Cleaned(start, lim, old, Eb0.Rel(two)), v1, j, x, u, {==}, stays(Ag.Ended(lo, pc), v, j, x, t, {==}, h))

# the two words
def Past(+b: Nat, +j: U32) -> Data:
  K.P2({U32.is_eq(Fc.Bells.place(Cd.Low8(b)), j) == False{} : Bool}, {U32.is_eq(Fc.Count.place(Cd.Low8(b)), j) == False{} : Bool})

def past(+b: Nat, +pc: U32, +rel: U32, +e: U32, +j: U32, h: Past(b, j)) -> {St.Not(Fc.Freshed(Cd.Low8(b), pc, rel, e), 1, j) == True{} : Bool}:
  (+f, +g) = h
  %Equal.sym(Bool, U32.is_eq(Fc.Bells.place(Cd.Low8(b)), j), False{}, f) : {Bool.and(Bool.not(_), Bool.and(Bool.not(U32.is_eq(Fc.Count.place(Cd.Low8(b)), j)), True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Fc.Count.place(Cd.Low8(b)), j), False{}, g) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}
  {==}

# LEMMA. For a lane whose piece was a note: each word of the memory but the two
def fresh(+i: Nat, +p: U32, +c: U32, +two: Nat, +e: U32, +v: Mm.Buffers, +j: U32, +x: U32, +q: Nat, +sz: Eb0.Sized(v, two), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Td2.Long(Ef.Head(En.Place(i, p, c)), q), +n: Past(En.Place(i, p, c), j), h: Read(v, j, x)) -> Read(Ej.Fresh(i, p, c, two, e, v), j, x):
  +y = Tune.layout()
  +b = En.Place(i, p, c)
  +pc = Gr.U(N.Piece.pages(c))
  +cs = Fc.Freshed(Cd.Low8(b), pc, Eb0.Rel(two), e)
  +t = {Eb0.freshed(v, two, b, pc, e, q, sz, fq, pg, le) : St.There(cs, v)}
  +v1 = Be.Placed(b, pc, Eb0.Rel(two), e, v)
  +a1 = Nat.add(Rt.Layout.start(y), b)
  +a2 = Nat.add(Eb0.Upto(), b)
  +a3 = Nat.add(Nat.add(Eb0.Nurs(), Rt.Layout.start(y)), b)
  +u = Eb0.cleaned(v1, two, a1, a2, a3, Eb0.sized(cs, v, two, t, sz))
  stays(Be.Cleaned(a1, a2, a3, Eb0.Rel(two)), v1, j, x, u, {==}, stays(cs, v, j, x, t, past(b, pc, Eb0.Rel(two), e, j, n), h))

# The word that says whether the offer was dropped
# ------------------------------------------------

# the word k of the memory is not one of the record id
def Beside(+id: Nat, +k: Nat) -> Data:
  Gc.Alt(Gc.Le(6n+id, k), Gc.Le(1n+k, id))

def half(+a: U32, +id: Nat, +k: Nat, bk: Bool, +ea: {a == U32.add(Ls.At(k), 1) : U32}, +fk: Wa.Fit31(k), +f4: Wa.Fit31(4n+id), +f5: Wa.Fit31(5n+id), +h: Beside(id, k)) -> {U32.is_eq(a, U32.add(Ls.At(id), U32.add(9, Me.Bit(bk)))) == False{} : Bool}:
  match bk:
    case False{}:
      %Equal.sym(U32, U32.add(Ls.At(id), 9), U32.add(Ls.At(4n+id), 1), Qu.nine(id)) : {U32.is_eq(a, _) == False{} : Bool}
      Qu.high(a, 4n+id, Wa.off.at(a, k, 4n+id, fk, f4, Qu.apart(id, 4n+id, k, K.le.right(4n, id), K.le.right(1n, 5n+id), h), Inr{ea}))
    case True{}:
      %Equal.sym(U32, U32.add(Ls.At(id), 10), Ls.At(5n+id), Qu.ten(id)) : {U32.is_eq(a, _) == False{} : Bool}
      Qu.low(a, 5n+id, Wa.off.at(a, k, 5n+id, fk, f5, Qu.apart(id, 5n+id, k, K.le.right(5n, id), K.le.refl(6n+id), h), Inr{ea}))

# LEMMA. b: where the piece starts
def dropped(+id: Nat, +b: Nat, +bk: Bool, +fb: {Nu.fits(Nm.n32(), Q.times2(3n, Nat.add(960n, Ef.Head(b)))) == True{} : Bool}, +f1: Wa.Fit31(Ef.Head(b)), +f2: Wa.Fit31(Td2.Late(Ef.Head(b))), +f4: Wa.Fit31(4n+id), +f5: Wa.Fit31(5n+id), +h1: Beside(id, Ef.Head(b)), +h2: Beside(id, Td2.Late(Ef.Head(b)))) -> Past(b, U32.add(Ls.At(id), U32.add(9, Me.Bit(bk)))):
  (half(Fc.Bells.place(Cd.Low8(b)), id, Td2.Late(Ef.Head(b)), bk, Ef.bells.at(b, fb), f2, f4, f5, h2), half(Fc.Count.place(Cd.Low8(b)), id, Ef.Head(b), bk, Ef.count.at(b, fb), f1, f4, f5, h1))
