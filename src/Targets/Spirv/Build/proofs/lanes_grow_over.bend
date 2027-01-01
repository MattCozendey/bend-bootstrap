# Two memories in one: the words of d below n, those of e from there on
# =====================================================================
#
# When the host makes the memory longer, the walk of the plain machine has its own words below the old end and the words of the host behind it. Over(n, d, e) is that buffer: e, with the first n words written over from d. It is as long as e.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ./lanes_own_view.bend as O

def Mu() -> Data:
  Maybe<&2, U32>

def word(+d: Mm.Buffer, +i: U32) -> U32:
  U32{Mm.Buffer.word(d, i)}

def Over(n: Nat, +d: Mm.Buffer, +e: Mm.Buffer) -> Mm.Buffer:
  match n:
    case 0n:
      e
    case 1n++p:
      Mm.Buffer.with_word(Over(p, d, e), Gr.U(p), Me.Word.of(word(d, Gr.U(p))))

# LEMMA
def size(n: Nat, +d: Mm.Buffer, +e: Mm.Buffer) -> {Mm.Buffer.size(Over(n, d, e)) == Mm.Buffer.size(e) : U32}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(U32, Mm.Buffer.size(Over(1n+p, d, e)), Mm.Buffer.size(Over(p, d, e)), Mm.Buffer.size(e), W.word.size(Over(p, d, e), Gr.U(p), word(d, Gr.U(p))), size(p, d, e))

def has(+n: Nat, +d: Mm.Buffer, +e: Mm.Buffer, +i: U32) -> {Me.Has(Over(n, d, e), i) == Me.Has(e, i) : Bool}:
  %Equal.sym(U32, Mm.Buffer.size(Over(n, d, e)), Mm.Buffer.size(e), size(n, d, e)) : {Bool.and(U32.is_lt(i, 1073741824), U32.is_lt(i, _)) == Me.Has(e, i) : Bool}
  {==}

def from(+i: U32) -> {Gr.U(U32.to_nat(i)) == i : U32}:
  Equal.trans(U32, Gr.U(U32.to_nat(i)), U32.from_nat(U32.to_nat(i)), i, Equal.sym(U32, U32.from_nat(U32.to_nat(i)), Gr.U(U32.to_nat(i)), N.u32.from(U32.to_nat(i))), Na.from.to(i))

# no number below p + 1 but p itself is above p - 1
def less.if(q: Bool, +p: Nat, +i: U32, +e: {Nat.is_eq(U32.to_nat(i), p) == q : Bool}, +s: {U32.is_eq(i, Gr.U(p)) == False{} : Bool}) -> {Nat.is_eq(U32.to_nat(i), p) == False{} : Bool}:
  match q e:
    case True{} e:
      +x = {K.eq.nat(U32.to_nat(i), p, e) : {U32.to_nat(i) == p : Nat}}
      +y = {Equal.trans(U32, Gr.U(p), Gr.U(U32.to_nat(i)), i, (%x : {Gr.U(_) == Gr.U(U32.to_nat(i)) : U32}; {==}), from(i)) : {Gr.U(p) == i : U32}}
      K.ft({Nat.is_eq(U32.to_nat(i), p) == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(i, Gr.U(p)), False{},
        Equal.sym(Bool, U32.is_eq(i, Gr.U(p)), True{}, (%Equal.sym(U32, Gr.U(p), i, y) : {U32.is_eq(i, _) == True{} : Bool}; Q.eq.same(i))), s))
    case False{} e:
      e

def less(+p: Nat, +i: U32, +s: {U32.is_eq(i, Gr.U(p)) == False{} : Bool}, lt: Gc.Le(1n+U32.to_nat(i), 1n+p)) -> Gc.Le(1n+U32.to_nat(i), p):
  O.le.drop(U32.to_nat(i), p, lt, less.if(Nat.is_eq(U32.to_nat(i), p), p, i, {==}, s))

# the number p is not above p: what is above it is another number
def apart(+p: Nat, +i: U32, le: Gc.Le(1n+p, U32.to_nat(i))) -> {U32.is_eq(i, Gr.U(p)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(i, Gr.U(p)), Nat.is_eq(U32.to_nat(i), U32.to_nat(Gr.U(p))), False{}, Na.eq.to(i, Gr.U(p)),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(i), U32.to_nat(Gr.U(p))), Nat.is_eq(U32.to_nat(Gr.U(p)), U32.to_nat(i)), False{}, Q.neq.sym(U32.to_nat(i), U32.to_nat(Gr.U(p))), K.lt.ne(U32.to_nat(Gr.U(p)), U32.to_nat(i), K.le.lt(U32.to_nat(Gr.U(p)), U32.to_nat(i), K.le.trans(1n+U32.to_nat(Gr.U(p)), 1n+p, U32.to_nat(i), K.le.both(U32.to_nat(Gr.U(p)), p, Na.low.le(p, 32n)), le)))))

def below.if(q: Bool, +p: Nat, +d: Mm.Buffer, +e: Mm.Buffer, +i: U32, +h: {Me.Has(e, i) == True{} : Bool}, +s: {U32.is_eq(i, Gr.U(p)) == q : Bool}, lt: Gc.Le(1n+U32.to_nat(i), 1n+p),
  go: Gc.Le(1n+U32.to_nat(i), p) -> {Me.Read.of(Over(p, d, e), i) == Some{word(d, i)} : Mu()}) -> {Me.Read.of(Over(1n+p, d, e), i) == Some{word(d, i)} : Mu()}:
  match q s:
    case True{} s:
      +x = {Q.eq.of(i, Gr.U(p), s) : {i == Gr.U(p) : U32}}
      %Equal.sym(U32, i, Gr.U(p), x) : {Me.Read.of(Over(1n+p, d, e), _) == Some{word(d, _)} : Mu()}
      W.word.same(Over(p, d, e), Gr.U(p), word(d, Gr.U(p)), (%x : {Me.Has(Over(p, d, e), _) == True{} : Bool}; Equal.trans(Bool, Me.Has(Over(p, d, e), i), Me.Has(e, i), True{}, has(p, d, e, i), h)))
    case False{} s:
      Equal.trans(Mu(), Me.Read.of(Over(1n+p, d, e), i), Me.Read.of(Over(p, d, e), i), Some{word(d, i)}, W.word.other(Over(p, d, e), Gr.U(p), word(d, Gr.U(p)), i, s), go(less(p, i, s, lt)))

# LEMMA: below n it has the words of d
def below(n: Nat, +d: Mm.Buffer, +e: Mm.Buffer, +i: U32, +h: {Me.Has(e, i) == True{} : Bool}, lt: Gc.Le(1n+U32.to_nat(i), n)) -> {Me.Read.of(Over(n, d, e), i) == Some{word(d, i)} : Mu()}:
  match n lt:
    case 0n lt:
      K.ff({Me.Read.of(Over(0n, d, e), i) == Some{word(d, i)} : Mu()}, lt)
    case 1n++p lt:
      below.if(U32.is_eq(i, Gr.U(p)), p, d, e, i, h, {==}, lt, l => below(p, d, e, i, h, l))

# LEMMA: from n on those of e. No number of e is as large as 2^32
def above(n: Nat, +d: Mm.Buffer, +e: Mm.Buffer, +i: U32, +le: Gc.Le(n, U32.to_nat(i))) -> {Me.Read.of(Over(n, d, e), i) == Me.Read.of(e, i) : Mu()}:
  match n le:
    case 0n _:
      {==}
    case 1n++p le:
      Equal.trans(Mu(), Me.Read.of(Over(1n+p, d, e), i), Me.Read.of(Over(p, d, e), i), Me.Read.of(e, i), W.word.other(Over(p, d, e), Gr.U(p), word(d, Gr.U(p)), i, apart(p, i, le)), above(p, d, e, i, K.le.trans(p, 1n+p, U32.to_nat(i), K.le.succ(p, p, K.le.refl(p)), le)))
