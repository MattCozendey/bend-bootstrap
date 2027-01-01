# The first lane and its walk, after the host's answer
# ====================================================
#
# Before the answer the first lane had v, its walk stood at w, and t is w with the notes of the lane. After it the lane has u = Up(x, t, v), the walk stands at g = Ghost(..) of ./lanes_grow_ghost.bend, and t2 is g with the same notes. What t and v
# had in common, t2 and u have: the words of control, the places of the memory, and all from the old space on.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Qn
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_host.bend as H
import ./lanes_boots_host.bend as Bh
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_grow.bend as Q
import ./lanes_grow_lane.bend as L
import ./lanes_grow_ghost.bend as Gh
import ./lanes_grow_break.bend as B

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

# The notes
# ---------

def halves.ones(ys: N.Halfs(), +a: Nat) -> Gh.Ones(On.Halves(ys, a)):
  match ys:
    case Nil{}:
      Unit{}
    case Con{N.Half{lo, hi}, rest}:
      ({==}, ({==}, halves.ones(rest, 1n+a)))

def ones.app(ps: O.Ps(), +qs: O.Ps(), h: Gh.Ones(ps), +k: Gh.Ones(qs)) -> Gh.Ones(List.append(&2, Nc.Note, ps, qs)):
  match ps h:
    case Nil{} _:
      k
    case Con{Nc.Note{b, _, _}, +rest} Tuple{x, more}:
      (x, ones.app(rest, qs, more, k))

# all notes are in the memory
def ones(ys: N.Halfs(), +n: Nat, +s: S.Space) -> Gh.Ones(On.Notes(ys, n, s)):
  match ys:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      ones.app(On.Halves(Con{h, rest}, S.Space.watch(s, n)), [On.Cell(Nat.sub(S.Space.watch(s, 0n), 1n), 0, Gr.U(Nat.add(n, 1n+List.length(&2, N.Half, rest))))], halves.ones(Con{h, rest}, S.Space.watch(s, n)), ({==}, Unit{}))

def puts.of(+ys: N.Halfs(), +n: Nat, +s: S.Space, +w: Mm.Buffers, +t: Mm.Buffers, h: N.Notes.kept(ys, n, s, w, t)) -> {O.Puts(On.Notes(ys, n, s), w) == Some{t} : O.Ms()}:
  (e, _) = h
  %On.notes(ys, n, s, w) : {_ == Some{t} : O.Ms()}
  e

def puts.to(+ys: N.Halfs(), +n: Nat, +s: S.Space, +w: Mm.Buffers, +t: Mm.Buffers, few: Gc.Le(Nat.add(n, List.length(&2, N.Half, ys)), 24n), h: {O.Puts(On.Notes(ys, n, s), w) == Some{t} : O.Ms()}) -> N.Notes.kept(ys, n, s, w, t):
  (Equal.trans(O.Ms(), N.Notes.put(ys, n, s, w), O.Puts(On.Notes(ys, n, s), w), Some{t}, On.notes(ys, n, s, w), h), few)

# The memory
# ----------

# what is known of the six buffers: ps are the notes
def Mem(+ps: O.Ps(), +x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +u: Mm.Buffers, +m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Mm.Buffers.at(w, 1) == Some{d} : MB()}, {Mm.Buffers.at(u, 1) == Some{e} : MB()}), Gc.And(Gc.And(Gh.Short(d), Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Mm.Buffer.size(e)))),
    Gc.And(Gh.Ones(ps), Gc.And({O.Puts(ps, w) == Some{m} : O.Ms()}, {O.Puts(ps, Gh.Ghost(x, t, w, d, e)) == Some{m2} : O.Ms()}))))

def filled(+ps: O.Ps(), +x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +u: Mm.Buffers, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, h: Mem(ps, x, t, w, d, e, u, m, m2)) -> Gh.Filled(m, m2, u, i):
  match h:
    case Tuple{Tuple{+dw, +eu}, Tuple{Tuple{+sh, +le}, Tuple{+o, Tuple{+p, +q}}}}:
      Gh.fill(ps, w, Gh.Ghost(x, t, w, d, e), u, m, m2, i, o, Gh.filled(x, t, w, u, d, e, i, dw, eu, sh, le), p, q)

def word(+ps: O.Ps(), +x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +u: Mm.Buffers, +m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +h: Mem(ps, x, t, w, d, e, u, m, m2), +gr: Q.Grows(v, u, 1), +s: {Me.Read(m, 1, i) == Me.Read(v, 1, i) : Mu()}) -> {Me.Read(m2, 1, i) == Me.Read(u, 1, i) : Mu()}:
  Gh.same(m, m2, v, u, i, filled(ps, x, t, w, d, e, u, m, m2, i, h), gr, s)

def words(n: Nat, +k: Nat, +ps: O.Ps(), +x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +u: Mm.Buffers, +m: Mm.Buffers, +m2: Mm.Buffers, +h: Mem(ps, x, t, w, d, e, u, m, m2), +gr: Q.Grows(v, u, 1), s: S.Words.both(n, m, 1, k, v, 1, k)) -> S.Words.both(n, m2, 1, k, u, 1, k):
  match n s:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+a, more}:
      (word(ps, x, t, w, d, e, v, u, m, m2, Gr.U(Nat.add(k, p)), h, gr, a), words(p, k, ps, x, t, w, d, e, v, u, m, m2, h, gr, more))

# LEMMA: the places of the lane
def spots(ks: List<&2, Gc.Spot>, +ps: O.Ps(), +x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +u: Mm.Buffers, +m: Mm.Buffers, +m2: Mm.Buffers, +h: Mem(ps, x, t, w, d, e, u, m, m2), +gr: Q.Grows(v, u, 1), s: Se.Spots.both(ks, m, v)) -> Se.Spots.both(ks, m2, u):
  match ks s:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{b, more}:
      (words(Nat.double(n), Nat.double(a), ps, x, t, w, d, e, v, u, m, m2, h, gr, b), spots(rest, ps, x, t, w, d, e, v, u, m, m2, h, gr, more))

# All from the old space on
# -------------------------

# a place behind the n words, when it is counted from the word k on
def behind(+n: Nat, +k: Nat, +p: Nat, +h: Gc.Le(Nat.sub(n, k), p)) -> Gc.Le(n, Nat.add(k, p)):
  match n k:
    case 0n +k:
      K.le.of_zero(Nat.add(k, p))
    case 1n++a 0n:
      h
    case 1n++a 1n++b:
      behind(a, b, p, h)

def not.in(+i: U32, +n: U32, +s: S.Yes(Nat.is_le(U32.to_nat(n), U32.to_nat(i)))) -> {U32.is_lt(i, n) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(i, n), Nat.is_lt(U32.to_nat(i), U32.to_nat(n)), False{}, Na.lt.to(i, n), Qn.nle(U32.to_nat(n), U32.to_nat(i), s))

def none.of(b: MB(), +n: U32, +i: U32, +s: S.Yes(Nat.is_le(U32.to_nat(n), U32.to_nat(i))), e: {W.Size.of(b) == Some{n} : Mu()}) -> {W.Read.at(b, i) == None{} : Mu()}:
  match b e:
    case None{} _:
      {==}
    case Some{+d} +e:
      +l = {(%Equal.sym(U32, Mm.Buffer.size(d), n, K.some.inj(U32, Mm.Buffer.size(d), n, e)) : {U32.is_lt(i, _) == False{} : Bool}; not.in(i, n, s)) : {U32.is_lt(i, Mm.Buffer.size(d)) == False{} : Bool}}
      %Equal.sym(Bool, U32.is_lt(i, Mm.Buffer.size(d)), False{}, l) : {Bool.pick(Mu(), U32.is_lt(i, 1073741824) && _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == None{} : Mu()}
      %Equal.sym(Bool, U32.is_lt(i, 1073741824) && False{}, False{}, K.and.f(U32.is_lt(i, 1073741824))) : {Bool.pick(Mu(), _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == None{} : Mu()}
      {==}

def all.if(q: Bool, +p: Nat, +n: U32, +k: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +fp: S.Yes(Nu.fits(Nm.n32(), Nat.add(k, p))), +sm: {W.Size(m, 1) == Some{n} : Mu()}, +sv: {W.Size(v, 1) == Some{n} : Mu()}, +q0: {Nat.is_lt(p, Nat.sub(U32.to_nat(n), k)) == q : Bool}, s: S.Words.both(Nat.sub(U32.to_nat(n), k), m, 1, k, v, 1, k)) ->
  {Me.Read(m, 1, Gr.U(Nat.add(k, p))) == Me.Read(v, 1, Gr.U(Nat.add(k, p))) : Mu()}:
  match q q0:
    case True{} q0:
      Bh.both.at(Nat.sub(U32.to_nat(n), k), p, m, 1, k, v, q0, s)
    case False{} +q0:
      +i = {Gr.U(Nat.add(k, p)) : U32}
      +le = {(%Equal.sym(Nat, U32.to_nat(i), Nat.add(k, p), B.nat.of(Nat.add(k, p), fp)) : S.Yes(Nat.is_le(U32.to_nat(n), _)); behind(U32.to_nat(n), k, p, K.lt.not(p, Nat.sub(U32.to_nat(n), k), q0))) : S.Yes(Nat.is_le(U32.to_nat(n), U32.to_nat(i)))}
      Equal.trans(Mu(), Me.Read(m, 1, i), None{}, Me.Read(v, 1, i), none.of(Mm.Buffers.at(m, 1), n, i, le, sm), Equal.sym(Mu(), Me.Read(v, 1, i), None{}, none.of(Mm.Buffers.at(v, 1), n, i, le, sv)))

def old(c: Nat, +k: Nat, +n: U32, +ps: O.Ps(), +x: H.Act, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +u: Mm.Buffers, +m: Mm.Buffers, +m2: Mm.Buffers, +h: Mem(ps, x, t, w, d, e, u, m, m2), +gr: Q.Grows(v, u, 1), +sm: {W.Size(m, 1) == Some{n} : Mu()}, +sv: {W.Size(v, 1) == Some{n} : Mu()}, +fc: S.Yes(Nu.fits(Nm.n32(), Nat.add(k, c))), +s: S.Words.both(Nat.sub(U32.to_nat(n), k), m, 1, k, v, 1, k)) -> S.Words.both(c, m2, 1, k, u, 1, k):
  match c:
    case 0n:
      Unit{}
    case 1n++p:
      +fp = {Nu.fits.le(Nm.n32(), Nat.add(k, p), Nat.add(k, 1n+p), K.le.mono(k, p, 1n+p, K.le.succ(p, p, K.le.refl(p))), fc) : S.Yes(Nu.fits(Nm.n32(), Nat.add(k, p)))}
      (word(ps, x, t, w, d, e, v, u, m, m2, Gr.U(Nat.add(k, p)), h, gr, all.if(Nat.is_lt(p, Nat.sub(U32.to_nat(n), k)), p, n, k, m, v, fp, sm, sv, {==}, s)), old(p, k, n, ps, x, t, w, d, e, v, u, m, m2, h, gr, sm, sv, fp, s))
