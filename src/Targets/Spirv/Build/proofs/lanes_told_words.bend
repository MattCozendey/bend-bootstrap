# Words of the memory that the buffer has, when the buffer changes elsewhere
# =========================================================================
#
# Words.both of lanes_state.bend says that two buffers have the same halves in a place, and Ls.Words that a buffer has a list of words. LEMMA moved: the second goes from one buffer to the other in that place.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_enter_control.bend as Cc

# the halves of a place, one by one
# ---------------------------------

def both.if(q: Bool, +p: Nat, +i: Nat, +j: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +e: {Nat.is_eq(j, p) == q : Bool}, +l: {Nat.is_lt(j, 1n+p) == True{} : Bool}, x: {Me.Read(u, 1, Gr.U(Nat.add(i, p))) == Me.Read(v, 1, Gr.U(Nat.add(i, p))) : Maybe<&2, U32>},
  r: {Nat.is_lt(j, p) == True{} : Bool} -> {Me.Read(u, 1, Gr.U(Nat.add(i, j))) == Me.Read(v, 1, Gr.U(Nat.add(i, j))) : Maybe<&2, U32>}) -> {Me.Read(u, 1, Gr.U(Nat.add(i, j))) == Me.Read(v, 1, Gr.U(Nat.add(i, j))) : Maybe<&2, U32>}:
  match q:
    case True{}:
      %Equal.sym(Nat, j, p, K.eq.nat(j, p, e)) : {Me.Read(u, 1, Gr.U(Nat.add(i, _))) == Me.Read(v, 1, Gr.U(Nat.add(i, _))) : Maybe<&2, U32>}
      x
    case False{}:
      r(K.lt.before(j, p, l, e))

def both.at(n: Nat, +i: Nat, +j: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +l: {Nat.is_lt(j, n) == True{} : Bool}, h: S.Words.both(n, u, 1, i, v, 1, i)) -> {Me.Read(u, 1, Gr.U(Nat.add(i, j))) == Me.Read(v, 1, Gr.U(Nat.add(i, j))) : Maybe<&2, U32>}:
  match n h:
    case 0n _:
      K.lt.zero({Me.Read(u, 1, Gr.U(Nat.add(i, j))) == Me.Read(v, 1, Gr.U(Nat.add(i, j))) : Maybe<&2, U32>}, j, l)
    case 1n+(+p) Tuple{x, t}:
      both.if(Nat.is_eq(j, p), p, i, j, u, v, {==}, l, x, l0 => both.at(p, i, j, u, v, l0, t))

# Halves and words
# ----------------

def place(+j: Nat, +a: Nat) -> {Nat.double(Nat.add(j, a)) == Nat.add(Nat.double(a), Nat.double(j)) : Nat}:
  Equal.trans(Nat, Nat.double(Nat.add(j, a)), Nat.add(Nat.double(j), Nat.double(a)), Nat.add(Nat.double(a), Nat.double(j)), Db.double.add(j, a), K.add.comm(Nat.double(j), Nat.double(a)))

def next(+j: Nat, +a: Nat) -> {1n+Nat.double(Nat.add(j, a)) == Nat.add(Nat.double(a), 1n+Nat.double(j)) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(j)), 1n+Nat.add(Nat.double(a), Nat.double(j)), K.add.succ(Nat.double(a), Nat.double(j))) : {1n+Nat.double(Nat.add(j, a)) == _ : Nat}
  Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Nat.add(j, a)), Nat.add(Nat.double(a), Nat.double(j)), place(j, a))

# the two halves of the word j of k words from the word a on
def half(+j: Nat, +k: Nat, +a: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +l: Gc.Le(1n+j, k), +w: S.Words.both(Nat.double(k), u, 1, Nat.double(a), v, 1, Nat.double(a))) -> {Me.Read(u, 1, Ls.At(Nat.add(j, a))) == Me.Read(v, 1, Ls.At(Nat.add(j, a))) : Maybe<&2, U32>}:
  %Equal.sym(U32, Ls.At(Nat.add(j, a)), Gr.U(Nat.double(Nat.add(j, a))), Ls.at.u(Nat.add(j, a))) : {Me.Read(u, 1, _) == Me.Read(v, 1, _) : Maybe<&2, U32>}
  %Equal.sym(Nat, Nat.double(Nat.add(j, a)), Nat.add(Nat.double(a), Nat.double(j)), place(j, a)) : {Me.Read(u, 1, Gr.U(_)) == Me.Read(v, 1, Gr.U(_)) : Maybe<&2, U32>}
  both.at(Nat.double(k), Nat.double(a), Nat.double(j), u, v, K.le.lt(Nat.double(j), Nat.double(k), K.le.trans(1n+Nat.double(j), 2n+Nat.double(j), Nat.double(k), K.le.right(1n, 1n+Nat.double(j)), K.double.le(1n+j, k, l))), w)

def other(+j: Nat, +k: Nat, +a: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +l: Gc.Le(1n+j, k), +w: S.Words.both(Nat.double(k), u, 1, Nat.double(a), v, 1, Nat.double(a))) -> {Me.Read(u, 1, U32.add(Ls.At(Nat.add(j, a)), 1)) == Me.Read(v, 1, U32.add(Ls.At(Nat.add(j, a)), 1)) : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(Ls.At(Nat.add(j, a)), 1), Gr.U(1n+Nat.double(Nat.add(j, a))), Cc.one(Nat.add(j, a))) : {Me.Read(u, 1, _) == Me.Read(v, 1, _) : Maybe<&2, U32>}
  %Equal.sym(Nat, 1n+Nat.double(Nat.add(j, a)), Nat.add(Nat.double(a), 1n+Nat.double(j)), next(j, a)) : {Me.Read(u, 1, Gr.U(_)) == Me.Read(v, 1, Gr.U(_)) : Maybe<&2, U32>}
  both.at(Nat.double(k), Nat.double(a), 1n+Nat.double(j), u, v, K.le.lt(1n+Nat.double(j), Nat.double(k), K.double.le(1n+j, k, l)), w)

# The list
# --------

def has.moved(+n: Lr.Nums, +w: Nt.Wd, +u: Mm.Buffers, +v: Mm.Buffers, +i: Nat, x: {Me.Read(u, 1, Ls.At(i)) == Me.Read(v, 1, Ls.At(i)) : Maybe<&2, U32>}, y: {Me.Read(u, 1, U32.add(Ls.At(i), 1)) == Me.Read(v, 1, U32.add(Ls.At(i), 1)) : Maybe<&2, U32>}, h: Ls.Has(n, w, u, 1, i)) -> Ls.Has(n, w, v, 1, i):
  match h:
    case (+lo, (+hi, (z, (a, b)))):
      (lo, (hi, (z, (Equal.trans(Maybe<&2, U32>, Me.Read(v, 1, Ls.At(i)), Me.Read(u, 1, Ls.At(i)), Some{lo}, Equal.sym(Maybe<&2, U32>, Me.Read(u, 1, Ls.At(i)), Me.Read(v, 1, Ls.At(i)), x), a),
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 1, U32.add(Ls.At(i), 1)), Me.Read(u, 1, U32.add(Ls.At(i), 1)), Some{hi}, Equal.sym(Maybe<&2, U32>, Me.Read(u, 1, U32.add(Ls.At(i), 1)), Me.Read(v, 1, U32.add(Ls.At(i), 1)), y), b)))))

def moved.from(c: Nat, +j: Nat, +k: Nat, +m: List<&2, Nt.Wd>, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +a: Nat, +l: Gc.Le(Nat.add(c, j), k), +w: S.Words.both(Nat.double(k), u, 1, Nat.double(a), v, 1, Nat.double(a)), h: Ls.Words(Hp.Mem.words(c, m, Nat.add(j, a)), n, u, 1, Nat.add(j, a))) ->
  Ls.Words(Hp.Mem.words(c, m, Nat.add(j, a)), n, v, 1, Nat.add(j, a)):
  match c h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{x, t}:
      +l1 = {K.le.trans(1n+j, 1n+Nat.add(p, j), k, K.le.right(p, j), l) : Gc.Le(1n+j, k)}
      (has.moved(n, Nt.Mem.get(m, Nat.add(j, a)), u, v, Nat.add(j, a), half(j, k, a, u, v, l1, w), other(j, k, a, u, v, l1, w), x), moved.from(p, 1n+j, k, m, n, u, v, a, (%Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), K.add.succ(p, j)) : Gc.Le(_, k); l), w, t))

# LEMMA
def moved(+k: Nat, +m: List<&2, Nt.Wd>, +n: Lr.Nums, +u: Mm.Buffers, +v: Mm.Buffers, +a: Nat, +w: S.Words.both(Nat.double(k), u, 1, Nat.double(a), v, 1, Nat.double(a)), h: Ls.Words(Hp.Mem.words(k, m, a), n, u, 1, a)) -> Ls.Words(Hp.Mem.words(k, m, a), n, v, 1, a):
  moved.from(k, 0n, k, m, n, u, v, a, (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Gc.Le(_, k); K.le.refl(k)), w, h)
